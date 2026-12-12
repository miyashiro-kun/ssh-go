package main

import (
	"context"
	"encoding/json"
	"fmt"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
	"unsafe"

	"github.com/armon/go-socks5"
	webview "github.com/webview/webview_go"
	"golang.org/x/crypto/ssh"
)

const (
	ConfigFile = "ssh_config.json"
	WinWidth   = 350
	WinHeight  = 548
)

type Config struct {
	Username      string `json:"username"`
	Host          string `json:"host"`
	LocalPort     string `json:"local_port"`
	Password      string `json:"password"`
	AutoReconnect bool   `json:"auto_reconnect"`
	ChromeProfile string `json:"chrome_profile"`
	Transition    string `json:"transition"`
	ThemeMode     string `json:"theme_mode"`
	AccentColor   string `json:"accent_color"`
	GlobeColor    string `json:"globe_color"`
	ChartColor    string `json:"chart_color"`
}

type Response struct {
	Status     string `json:"status"`
	Message    string `json:"message"`
	AuthFailed bool   `json:"auth_failed"`
}

type margins struct {
	cxLeftWidth    int32
	cxRightWidth   int32
	cyTopHeight    int32
	cyBottomHeight int32
}

type rect struct {
	left   int32
	top    int32
	right  int32
	bottom int32
}

type ncCalcSizeParams struct {
	rgrc  [3]rect
	lppos uintptr
}

type accentPolicy struct {
	AccentState   uint32
	AccentFlags   uint32
	GradientColor uint32
	AnimationId   uint32
}

type windowCompositionAttribData struct {
	Attrib uint32
	PvData uintptr
	CbData uintptr
}

// COM structs untuk ICoreWebView2Controller2.put_DefaultBackgroundColor
type guid struct {
	Data1 uint32
	Data2 uint16
	Data3 uint16
	Data4 [8]byte
}

type wv2Color struct {
	A byte
	R byte
	G byte
	B byte
}

type iUnknownVtbl struct {
	QueryInterface uintptr
	AddRef         uintptr
	Release        uintptr
}

type iUnknown struct {
	lpVtbl *iUnknownVtbl
}

type iCoreWebView2Controller2Vtbl struct {
	iUnknownVtbl
	GetDefaultBackgroundColor uintptr
	PutDefaultBackgroundColor uintptr
}

type iCoreWebView2Controller2 struct {
	lpVtbl *iCoreWebView2Controller2Vtbl
}

var iidICoreWebView2Controller2 = guid{
	Data1: 0xc97990be,
	Data2: 0xfe6e,
	Data3: 0x4278,
	Data4: [8]byte{0x9a, 0x5c, 0x22, 0x7e, 0xd4, 0x26, 0x3b, 0x87},
}

// Pembungkus net.Conn untuk menghitung byte Upload (Write) & Download (Read) secara akurat
type countedConn struct {
	net.Conn
}

func (c *countedConn) Read(b []byte) (int, error) {
	n, err := c.Conn.Read(b)
	if n > 0 {
		atomic.AddUint64(&rxBytesTotal, uint64(n))
	}
	return n, err
}

func (c *countedConn) Write(b []byte) (int, error) {
	n, err := c.Conn.Write(b)
	if n > 0 {
		atomic.AddUint64(&txBytesTotal, uint64(n))
	}
	return n, err
}

var (
	mu            sync.Mutex
	sshClient     *ssh.Client
	listener      net.Listener
	isRunning     bool
	manualStop    bool
	autoReconnect bool
	lastUser      string
	lastHost      string
	lastPort      string
	lastPass      string
	appWindow     webview.WebView
	origWndProc   uintptr
	mainHwnd      uintptr

	rxBytesTotal uint64
	txBytesTotal uint64

	kernel32                  = syscall.NewLazyDLL("kernel32.dll")
	user32                    = syscall.NewLazyDLL("user32.dll")
	dwmapi                    = syscall.NewLazyDLL("dwmapi.dll")
	procGetModuleHandleW      = kernel32.NewProc("GetModuleHandleW")
	procLoadImageW            = user32.NewProc("LoadImageW")
	procGetWindowLongPtrW     = user32.NewProc("GetWindowLongPtrW")
	procSetWindowLongPtrW     = user32.NewProc("SetWindowLongPtrW")
	procCallWindowProcW       = user32.NewProc("CallWindowProcW")
	procSetWindowPos          = user32.NewProc("SetWindowPos")
	procReleaseCapture        = user32.NewProc("ReleaseCapture")
	procSendMessageW          = user32.NewProc("SendMessageW")
	procEnumChildWindows      = user32.NewProc("EnumChildWindows")
	procDwmSetWindowAttr      = dwmapi.NewProc("DwmSetWindowAttribute")
	procDwmExtendFrameIntoCli = dwmapi.NewProc("DwmExtendFrameIntoClientArea")
	procSetWinCompAttr        = user32.NewProc("SetWindowCompositionAttribute")
)

func comRelease(unk uintptr) {
	if unk == 0 {
		return
	}
	u := (*iUnknown)(unsafe.Pointer(unk))
	syscall.SyscallN(u.lpVtbl.Release, unk)
}

func setWebView2TransparentBackground(hwnd uintptr) {
	if hwnd == 0 || procEnumChildWindows.Find() != nil {
		return
	}
	// Mencari child window WebView2 yang menyimpan pointer controller di user data / prop bila tersedia,
	// sekaligus memastikan sheet/frame di dalam hwnd tidak memblokir transparansi.
	cb := syscall.NewCallback(func(child uintptr, _ uintptr) uintptr {
		ptr, _, _ := procGetWindowLongPtrW.Call(child, 0)
		if ptr != 0 {
			var ctrl2 *iCoreWebView2Controller2
			u := (*iUnknown)(unsafe.Pointer(ptr))
			if u != nil && u.lpVtbl != nil && u.lpVtbl.QueryInterface != 0 {
				hr, _, _ := syscall.SyscallN(
					u.lpVtbl.QueryInterface,
					ptr,
					uintptr(unsafe.Pointer(&iidICoreWebView2Controller2)),
					uintptr(unsafe.Pointer(&ctrl2)),
				)
				if int32(hr) >= 0 && ctrl2 != nil && ctrl2.lpVtbl != nil && ctrl2.lpVtbl.PutDefaultBackgroundColor != 0 {
					transparent := wv2Color{A: 0, R: 0, G: 0, B: 0}
					syscall.SyscallN(
						ctrl2.lpVtbl.PutDefaultBackgroundColor,
						uintptr(unsafe.Pointer(ctrl2)),
						*(*uintptr)(unsafe.Pointer(&transparent)),
					)
					comRelease(uintptr(unsafe.Pointer(ctrl2)))
				}
			}
		}
		return 1
	})
	procEnumChildWindows.Call(hwnd, cb, 0)
}

func applyAppIcon(hwnd uintptr) {
	const (
		IMAGE_ICON     = 1
		LR_DEFAULTSIZE = 0x00000040
		LR_SHARED      = 0x00008000
		WM_SETICON     = 0x0080
		ICON_SMALL     = 0
		ICON_BIG       = 1
	)
	hInst, _, _ := procGetModuleHandleW.Call(0)
	hIconBig, _, _ := procLoadImageW.Call(hInst, 1, IMAGE_ICON, 0, 0, LR_DEFAULTSIZE|LR_SHARED)
	if hIconBig != 0 {
		procSendMessageW.Call(hwnd, WM_SETICON, ICON_BIG, hIconBig)
		procSendMessageW.Call(hwnd, WM_SETICON, ICON_SMALL, hIconBig)
	}
}

func wndProcSubclass(hwnd uintptr, msg uint32, wParam, lParam uintptr) uintptr {
	const (
		WM_NCCALCSIZE = 0x0083
		WM_NCHITTEST  = 0x0084
		HTCLIENT      = 1
	)
	switch msg {
	case WM_NCCALCSIZE:
		if wParam != 0 && lParam != 0 {
			params := (*ncCalcSizeParams)(unsafe.Pointer(lParam))
			params.rgrc[0].left += 0
			params.rgrc[0].top += 0
			params.rgrc[0].right -= 0
			params.rgrc[0].bottom -= 0
			return 0
		}
	case WM_NCHITTEST:
		return HTCLIENT
	}
	ret, _, _ := procCallWindowProcW.Call(origWndProc, hwnd, uintptr(msg), wParam, lParam)
	return ret
}

func applyWindowBackdropMode(hwnd uintptr, mode string) {
	if hwnd == 0 {
		return
	}
	const (
		DWMWA_SYSTEMBACKDROP_TYPE = 38
		DWMSBT_NONE               = 1
		DWMSBT_TRANSIENTWINDOW    = 3
		WCA_ACCENT_POLICY         = 19
		ACCENT_DISABLED           = 0
		ACCENT_ENABLE_BLURBEHIND  = 3
	)

	setWebView2TransparentBackground(hwnd)

	isGlass := strings.EqualFold(mode, "glass")

	if procDwmSetWindowAttr.Find() == nil {
		backdropType := uint32(DWMSBT_NONE)
		if isGlass {
			backdropType = uint32(DWMSBT_TRANSIENTWINDOW)
		}
		_, _, _ = procDwmSetWindowAttr.Call(
			hwnd,
			DWMWA_SYSTEMBACKDROP_TYPE,
			uintptr(unsafe.Pointer(&backdropType)),
			unsafe.Sizeof(backdropType),
		)
	}

	if procSetWinCompAttr.Find() == nil {
		var policy accentPolicy
		if isGlass {
			policy = accentPolicy{
				AccentState:   ACCENT_ENABLE_BLURBEHIND,
				AccentFlags:   2,
				GradientColor: 0x080f172a, // sangat bening agar halaman di belakang tetap terlihat jelas
			}
		} else {
			policy = accentPolicy{
				AccentState: ACCENT_DISABLED,
			}
		}
		data := windowCompositionAttribData{
			Attrib: WCA_ACCENT_POLICY,
			PvData: uintptr(unsafe.Pointer(&policy)),
			CbData: unsafe.Sizeof(policy),
		}
		_, _, _ = procSetWinCompAttr.Call(hwnd, uintptr(unsafe.Pointer(&data)))
	}
}

func applySmoothDwmRoundedWindow(hwnd uintptr) {
	const (
		GWL_STYLE        = ^uintptr(15) // -16
		GWLP_WNDPROC     = ^uintptr(3)  // -4
		WS_POPUP         = 0x80000000
		WS_THICKFRAME    = 0x00040000
		WS_MINIMIZEBOX   = 0x00020000
		SWP_NOMOVE       = 0x0002
		SWP_NOSIZE       = 0x0001
		SWP_NOZORDER     = 0x0004
		SWP_FRAMECHANGE  = 0x0020
		DWMWA_CORNER     = 33
		DWMWA_BORDER     = 34
		DWMWCP_ROUND     = 2
		DWMWA_COLOR_NONE = 0xFFFFFFFE
	)

	style, _, _ := procGetWindowLongPtrW.Call(hwnd, GWL_STYLE)
	style = (style &^ 0x00CF0000) | WS_POPUP | WS_THICKFRAME | WS_MINIMIZEBOX
	procSetWindowLongPtrW.Call(hwnd, GWL_STYLE, style)

	cb := syscall.NewCallback(wndProcSubclass)
	origWndProc, _, _ = procSetWindowLongPtrW.Call(hwnd, GWLP_WNDPROC, cb)

	m := margins{-1, -1, -1, -1}
	procDwmExtendFrameIntoCli.Call(hwnd, uintptr(unsafe.Pointer(&m)))

	cornerPref := uint32(DWMWCP_ROUND)
	procDwmSetWindowAttr.Call(hwnd, DWMWA_CORNER, uintptr(unsafe.Pointer(&cornerPref)), unsafe.Sizeof(cornerPref))

	borderColor := uint32(DWMWA_COLOR_NONE)
	procDwmSetWindowAttr.Call(hwnd, DWMWA_BORDER, uintptr(unsafe.Pointer(&borderColor)), unsafe.Sizeof(borderColor))

	procSetWindowPos.Call(hwnd, 0, 0, 0, WinWidth, WinHeight, SWP_NOMOVE|SWP_NOZORDER|SWP_FRAMECHANGE)
}

func dragWindow(hwnd uintptr) {
	const (
		WM_NCLBUTTONDOWN = 0x00A1
		HTCAPTION        = 2
	)
	procReleaseCapture.Call()
	procSendMessageW.Call(hwnd, WM_NCLBUTTONDOWN, HTCAPTION, 0)
}

func minimizeWindow(hwnd uintptr) {
	const (
		WM_SYSCOMMAND = 0x0112
		SC_MINIMIZE   = 0xF020
	)
	procSendMessageW.Call(hwnd, WM_SYSCOMMAND, SC_MINIMIZE, 0)
}

const htmlUI = `<!DOCTYPE html>
<html lang="id">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>SSH Tunnel</title>
<style>
  :root {
    --primary: #2563eb;
    --primary-h: #1d4ed8;
    --primary-rgb: 37, 99, 235;
    --surface: #ffffff;
    --card-bg: #ffffff;
    --dialog-bg: #ffffff;
    --input-bg: #ffffff;
    --pill-bg: rgba(241, 245, 249, 0.92);
    --text: #0f172a;
    --muted: #64748b;
    --success: #10b981;
    --danger: #ef4444;
    --border: #cbd5e1;
    --refraction-top: rgba(255, 255, 255, 0.7);
    --refraction-bottom: rgba(255, 255, 255, 0.2);
  }

  /* DARK MODE */
  .card[data-theme="dark"] {
    --surface: #0b1120;
    --card-bg: #0f172a;
    --dialog-bg: #111827;
    --input-bg: #1e293b;
    --pill-bg: rgba(30, 41, 59, 0.92);
    --text: #f8fafc;
    --muted: #94a3b8;
    --border: #334155;
    --refraction-top: rgba(255, 255, 255, 0.08);
    --refraction-bottom: rgba(15, 23, 42, 0.4);
  }

  /* TRUE SEE-THROUGH GLASS + CURVED LENS REFRACTION */
  html.glass-mode, body.glass-mode {
    background: transparent !important;
    background-color: transparent !important;
  }

  .card[data-theme="glass"] {
    --surface: transparent;
    --card-bg: transparent;
    --dialog-bg: rgba(15, 23, 42, 0.24);
    --input-bg: rgba(255, 255, 255, 0.05);
    --pill-bg: rgba(255, 255, 255, 0.06);
    --text: #f8fafc;
    --muted: #e2e8f0;
    --border: rgba(255, 255, 255, 0.36);
    --refraction-top: rgba(255, 255, 255, 0.85);
    --refraction-bottom: rgba(56, 189, 248, 0.45);
    background: transparent !important;
    backdrop-filter: blur(8px) saturate(135%);
    -webkit-backdrop-filter: blur(8px) saturate(135%);
  }

  * { box-sizing: border-box; margin: 0; padding: 0; font-family: 'Segoe UI', system-ui, sans-serif; user-select: none; }
  html, body {
    background: var(--surface);
    color: var(--text);
    width: 100%;
    height: 100%;
    margin: 0;
    padding: 0;
    overflow: hidden;
    transition: background 0.25s ease;
  }

  .card {
    background: var(--card-bg);
    width: 100%;
    height: 100%;
    padding: 46px 24px 22px 24px;
    display: flex;
    flex-direction: column;
    justify-content: center;
    position: relative;
    overflow: hidden;
    transition: background 0.35s ease, color 0.3s ease;
  }

  /* Curved lens refraction SVG distortion & specular curve layer */
  .refraction-lens-layer {
    position: absolute;
    inset: 0;
    pointer-events: none;
    z-index: 2;
    opacity: 0;
    transition: opacity 0.4s ease;
    filter: url(#glass-lens-refraction);
    background:
      radial-gradient(ellipse 140% 100% at 50% 45%,
        rgba(255, 255, 255, 0.05) 0%,
        rgba(var(--primary-rgb), 0.04) 55%,
        rgba(255, 255, 255, 0.02) 80%,
        rgba(125, 211, 252, 0.14) 100%
      );
  }
  .card[data-theme="glass"] .refraction-lens-layer {
    opacity: 1;
  }

  /* Curved meniscus & rim refraction border */
  .refraction-rim {
    position: absolute;
    inset: 0;
    pointer-events: none;
    z-index: 44;
    opacity: 0;
    transition: opacity 0.4s ease;
    box-shadow:
      inset 0 2px 5px rgba(255, 255, 255, 0.65),
      inset 0 -3px 8px rgba(56, 189, 248, 0.35),
      inset 3px 0 7px rgba(var(--primary-rgb), 0.22),
      inset -3px 0 7px rgba(244, 114, 182, 0.18);
  }
  .card[data-theme="glass"] .refraction-rim {
    opacity: 1;
  }

  /* Curved caustic highlight arc across top glass surface */
  .refraction-caustic {
    position: absolute;
    top: -38%;
    left: -18%;
    width: 136%;
    height: 68%;
    border-radius: 50%;
    pointer-events: none;
    z-index: 3;
    opacity: 0;
    transition: opacity 0.45s ease;
    background: radial-gradient(ellipse at center,
      rgba(255, 255, 255, 0.18) 0%,
      rgba(255, 255, 255, 0.04) 62%,
      transparent 74%
    );
    transform: rotate(-8deg);
  }
  .card[data-theme="glass"] .refraction-caustic {
    opacity: 1;
  }

  /* Wireframe Globe Background (aktif saat terkoneksi) */
  #globe-bg {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
    z-index: 4;
    opacity: 0;
    transition: opacity 0.65s ease;
  }
  #globe-bg.active {
    opacity: 1;
  }

  /* Particle Burst Overlay Canvas (untuk mode transisi particles) */
  #particle-fx {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
    z-index: 25;
    opacity: 0;
    transition: opacity 0.2s ease;
  }
  #particle-fx.active {
    opacity: 1;
  }

  /* Custom Titlebar - Simetris 24px kiri & kanan */
  .titlebar {
    position: absolute; top: 4px; left: 0; right: 0; height: 38px;
    display: flex; align-items: center; justify-content: space-between;
    padding: 0 24px; z-index: 40;
  }
  .drag-zone {
    flex: 1; height: 100%; display: flex; align-items: center; gap: 7px;
    cursor: grab; font-size: 11.5px; font-weight: 600; color: var(--muted);
  }
  .drag-zone:active { cursor: grabbing; }
  .dot-brand { width: 8px; height: 8px; border-radius: 50%; background: var(--primary); }
  .win-controls { display: flex; align-items: center; gap: 6px; }
  .win-btn {
    width: 26px; height: 26px; border: none; border-radius: 8px;
    background: var(--pill-bg); color: var(--muted); display: flex;
    align-items: center; justify-content: center; cursor: pointer;
    backdrop-filter: blur(8px);
    transition: background 0.18s, color 0.18s, transform 0.15s;
  }
  .win-btn:hover { background: rgba(var(--primary-rgb), 0.2); color: var(--text); }
  .win-btn.close:hover { background: rgba(239, 68, 68, 0.25); color: var(--danger); }
  .win-btn:active { transform: scale(0.9); }

  .header { text-align: center; margin-bottom: 18px; width: 100%; }
  .badge {
    width: 46px; height: 46px;
    background: rgba(var(--primary-rgb), 0.14);
    color: var(--primary);
    border-radius: 14px; display: inline-flex; align-items: center; justify-content: center;
    margin-bottom: 8px; box-shadow: 0 4px 12px rgba(var(--primary-rgb), 0.16);
    cursor: pointer; position: relative;
    border: 1px solid rgba(var(--primary-rgb), 0.25);
    transition: transform 0.3s cubic-bezier(0.34,1.56,0.64,1), box-shadow 0.3s ease, background 0.25s ease;
  }
  .badge:hover { transform: scale(1.06) rotate(-3deg); }
  .badge.holding {
    transform: scale(1.16);
    background: rgba(var(--primary-rgb), 0.24);
    box-shadow: 0 0 0 6px rgba(var(--primary-rgb), 0.22), 0 8px 20px rgba(var(--primary-rgb), 0.32);
  }
  h2 { font-size: 18px; font-weight: 700; color: var(--text); }
  .sub { font-size: 12px; color: var(--muted); margin-top: 2px; }

  .field { position: relative; margin-bottom: 14px; width: 100%; }
  .field input, .field select {
    width: 100%; padding: 12.5px 14px; font-size: 14px;
    border: 1.5px solid var(--border); border-radius: 12px;
    outline: none; background: var(--input-bg); color: var(--text);
    backdrop-filter: blur(6px);
    transition: 0.2s;
  }
  .field select {
    appearance: none;
    -webkit-appearance: none;
    padding-right: 34px;
    cursor: pointer;
    font-weight: 600;
    background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='14' height='14' viewBox='0 0 24 24' fill='none' stroke='%2394a3b8' stroke-width='2.4' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpolyline points='6 9 12 15 18 9'/%3E%3C/svg%3E");
    background-repeat: no-repeat;
    background-position: right 12px center;
  }
  .field select option {
    background: #0f172a;
    color: #f8fafc;
  }
  .card[data-theme="light"] .field select option {
    background: #ffffff;
    color: #0f172a;
  }
  .field input:focus, .field select:focus {
    border-color: var(--primary);
    box-shadow: 0 0 0 3px rgba(var(--primary-rgb), 0.2);
  }
  .field label {
    position: absolute; left: 12px; top: 50%; transform: translateY(-50%);
    background: var(--card-bg); padding: 0 6px; color: var(--muted);
    font-size: 14px; pointer-events: none; transition: 0.2s; border-radius: 4px;
  }
  .card[data-theme="glass"] .field label {
    background: rgba(15, 23, 42, 0.35);
    backdrop-filter: blur(4px);
  }
  .dialog .field label {
    background: var(--dialog-bg);
  }
  .field input:focus ~ label, .field input:not(:placeholder-shown) ~ label {
    top: 0; font-size: 11px; font-weight: 600; color: var(--primary);
  }

  .field.always-float label { top: 0; font-size: 11px; font-weight: 600; color: var(--muted); }
  .field.always-float input:focus ~ label, .field.always-float select:focus ~ label { color: var(--primary); }
  .field input::placeholder { color: var(--muted); opacity: 0.72; }

  .action-row { display: flex; align-items: center; gap: 10px; margin-top: 4px; width: 100%; }
  .btn {
    position: relative; overflow: hidden; flex: 1; padding: 13px 14px;
    border: none; border-radius: 12px; background: var(--primary); color: #fff;
    font-size: 14px; font-weight: 600; cursor: pointer;
    box-shadow: 0 4px 14px rgba(var(--primary-rgb), 0.32);
    transition: 0.2s; display: flex; align-items: center; justify-content: center; gap: 8px;
  }
  .btn:hover { background: var(--primary-h); }
  .btn:active { transform: scale(0.98); }
  .btn:disabled { background: #64748b; box-shadow: none; cursor: not-allowed; }
  .btn.danger {
    width: 100%; background: rgba(239, 68, 68, 0.22); color: #fca5a5;
    border: 1px solid rgba(239, 68, 68, 0.38); box-shadow: none; backdrop-filter: blur(6px);
  }
  .card[data-theme="light"] .btn.danger {
    background: rgba(254, 226, 226, 0.92); color: var(--danger); border-color: transparent;
  }
  .btn.danger:hover { background: rgba(239, 68, 68, 0.32); }

  .auto-pill {
    display: flex; flex-direction: column; align-items: center; justify-content: center;
    background: var(--input-bg); border: 1.5px solid var(--border); border-radius: 12px;
    padding: 6px 10px; cursor: pointer; transition: border-color 0.2s, background 0.2s; min-width: 78px;
    backdrop-filter: blur(6px);
  }
  .auto-pill.active { border-color: var(--primary); background: rgba(var(--primary-rgb), 0.16); }
  .auto-label { font-size: 10px; font-weight: 700; color: var(--muted); margin-bottom: 4px; letter-spacing: 0.2px; }
  .auto-pill.active .auto-label { color: var(--primary); }
  .md-switch { position: relative; width: 34px; height: 18px; background: #64748b; border-radius: 20px; transition: background 0.25s; }
  .md-switch::after {
    content: ""; position: absolute; top: 2px; left: 2px; width: 14px; height: 14px;
    background: white; border-radius: 50%; box-shadow: 0 1px 3px rgba(0,0,0,0.25);
    transition: transform 0.25s cubic-bezier(0.34, 1.56, 0.64, 1);
  }
  .auto-pill.active .md-switch { background: var(--primary); }
  .auto-pill.active .md-switch::after { transform: translateX(16px); }

  .edit-pass-link { text-align: right; margin-top: 10px; width: 100%; }
  .edit-pass-link span { font-size: 11.5px; color: var(--muted); cursor: pointer; font-weight: 600; }
  .edit-pass-link span:hover { color: var(--primary); text-decoration: underline; }

  span.ripple { position: absolute; border-radius: 50%; transform: scale(0); animation: ripple 0.6s linear; background: rgba(255,255,255,0.45); pointer-events: none; }
  @keyframes ripple { to { transform: scale(4); opacity: 0; } }

  /* 3D STAGE & 13 MODE TRANSISI HALAMAN */
  .stage-3d {
    position: relative;
    width: 100%;
    perspective: 1100px;
    z-index: 10;
  }
  .view {
    width: 100%;
    backface-visibility: hidden;
    -webkit-backface-visibility: hidden;
    transform-style: preserve-3d;
    will-change: transform, opacity, filter, clip-path;
    transition: transform 0.6s cubic-bezier(0.22, 1, 0.36, 1), opacity 0.45s ease, filter 0.45s ease, clip-path 0.58s cubic-bezier(0.22, 1, 0.36, 1);
  }
  .view.hidden {
    opacity: 0;
    pointer-events: none;
    position: absolute;
    top: 0;
    left: 0;
    width: 100%;
  }

  /* 1. CUBE */
  .card[data-trans="cube"] .view:not(.hidden) { transform: rotateY(0deg) scale(1); filter: none; clip-path: none; }
  .card[data-trans="cube"] #v-in.hidden { transform: translateX(-40%) rotateY(-74deg) scale(0.92); transform-origin: right center; }
  .card[data-trans="cube"] #v-ok.hidden { transform: translateX(40%) rotateY(74deg) scale(0.92); transform-origin: left center; }

  /* 2. STACK */
  .card[data-trans="stack"] .view:not(.hidden) { transform: translateY(0) scale(1); filter: none; clip-path: none; }
  .card[data-trans="stack"] #v-in.hidden { transform: translateY(-28px) scale(0.89); }
  .card[data-trans="stack"] #v-ok.hidden { transform: translateY(42px) scale(0.94); }

  /* 3. BOOK FLIP */
  .card[data-trans="flip"] .view:not(.hidden) { transform: rotateY(0deg); filter: none; clip-path: none; }
  .card[data-trans="flip"] #v-in.hidden { transform: rotateY(-95deg); transform-origin: left center; }
  .card[data-trans="flip"] #v-ok.hidden { transform: rotateY(95deg); transform-origin: left center; }

  /* 4. ACCORDION FOLD */
  .card[data-trans="fold"] .view:not(.hidden) { transform: rotateX(0deg) scaleY(1); filter: none; clip-path: none; }
  .card[data-trans="fold"] #v-in.hidden { transform: rotateX(82deg) scaleY(0.35); transform-origin: top center; }
  .card[data-trans="fold"] #v-ok.hidden { transform: rotateX(-82deg) scaleY(0.35); transform-origin: bottom center; }

  /* 5. PORTAL WARP */
  .card[data-trans="warp"] .view:not(.hidden) { transform: scale(1) translateZ(0); filter: blur(0px); clip-path: none; }
  .card[data-trans="warp"] #v-in.hidden { transform: scale(1.26) translateZ(80px); filter: blur(6px); }
  .card[data-trans="warp"] #v-ok.hidden { transform: scale(0.68) translateZ(-90px); filter: blur(6px); }

  /* 6. SWIVEL DOOR */
  .card[data-trans="door"] .view:not(.hidden) { transform: rotateY(0deg); filter: none; clip-path: none; }
  .card[data-trans="door"] #v-in.hidden { transform: rotateY(88deg); transform-origin: right center; }
  .card[data-trans="door"] #v-ok.hidden { transform: rotateY(-88deg); transform-origin: right center; }

  /* 7. PENDULUM SWING */
  .card[data-trans="pendulum"] .view:not(.hidden) { transform: rotateZ(0deg) translateY(0); filter: none; clip-path: none; }
  .card[data-trans="pendulum"] #v-in.hidden { transform: rotateZ(-18deg) translateY(-18px); transform-origin: top center; }
  .card[data-trans="pendulum"] #v-ok.hidden { transform: rotateZ(18deg) translateY(20px); transform-origin: top center; }

  /* 8. ORIGAMI UNFOLD */
  .card[data-trans="origami"] .view:not(.hidden) { transform: rotateX(0deg) rotateY(0deg) scale(1); filter: none; clip-path: none; }
  .card[data-trans="origami"] #v-in.hidden { transform: rotateX(55deg) rotateY(-45deg) scale(0.8); transform-origin: center top; }
  .card[data-trans="origami"] #v-ok.hidden { transform: rotateX(-55deg) rotateY(45deg) scale(0.8); transform-origin: center bottom; }

  /* 9. PARTICLE SCATTER */
  .card[data-trans="particles"] .view:not(.hidden) { transform: scale(1); filter: blur(0px); clip-path: none; }
  .card[data-trans="particles"] #v-in.hidden { transform: scale(1.12); filter: blur(8px); }
  .card[data-trans="particles"] #v-ok.hidden { transform: scale(0.88); filter: blur(8px); }

  /* 10. SHREDDED CURTAIN */
  .card[data-trans="shred"] .view:not(.hidden) { transform: translateX(0) skewX(0deg); filter: none; clip-path: inset(0% 0% 0% 0%); }
  .card[data-trans="shred"] #v-in.hidden { transform: translateX(-32px) skewX(-8deg); clip-path: inset(0% 100% 0% 0%); }
  .card[data-trans="shred"] #v-ok.hidden { transform: translateX(32px) skewX(8deg); clip-path: inset(0% 0% 0% 100%); }

  /* 11. VORTEX SPIN */
  .card[data-trans="vortex"] .view:not(.hidden) { transform: rotate(0deg) scale(1); filter: none; clip-path: none; }
  .card[data-trans="vortex"] #v-in.hidden { transform: rotate(-145deg) scale(0.25); }
  .card[data-trans="vortex"] #v-ok.hidden { transform: rotate(145deg) scale(0.25); }

  /* 12. GRAVITY DROP */
  .card[data-trans="gravity"] .view { transition: transform 0.68s cubic-bezier(0.34, 1.45, 0.64, 1), opacity 0.42s ease; }
  .card[data-trans="gravity"] .view:not(.hidden) { transform: translateY(0) scale(1); clip-path: none; }
  .card[data-trans="gravity"] #v-in.hidden { transform: translateY(75px) scale(0.95); }
  .card[data-trans="gravity"] #v-ok.hidden { transform: translateY(-75px) scale(0.95); }

  /* 13. LASER IRIS */
  .card[data-trans="iris"] .view:not(.hidden) { transform: scale(1); clip-path: circle(140% at 50% 50%); }
  .card[data-trans="iris"] #v-in.hidden { transform: scale(0.95); clip-path: circle(0% at 50% 50%); }
  .card[data-trans="iris"] #v-ok.hidden { transform: scale(1.04); clip-path: circle(0% at 50% 50%); }

  .conn-view { text-align: center; }
  .pulse-box { position: relative; width: 72px; height: 72px; margin: 0 auto 10px; display: flex; align-items: center; justify-content: center; cursor: pointer; }
  .ring { position: absolute; width: 100%; height: 100%; border-radius: 50%; background: rgba(16,185,129,0.25); animation: pulse 2s infinite; pointer-events: none; }
  .ring:nth-child(2) { animation-delay: 0.7s; }
  @keyframes pulse { 0% { transform: scale(0.75); opacity: 0.9; } 100% { transform: scale(1.65); opacity: 0; } }
  .check-circle {
    position: relative; width: 58px; height: 58px; background: var(--success);
    border-radius: 50%; display: flex; align-items: center; justify-content: center;
    box-shadow: 0 8px 20px rgba(16,185,129,0.35); z-index: 2;
    transition: transform 0.35s cubic-bezier(0.34, 1.56, 0.64, 1), box-shadow 0.35s ease;
  }
  .pulse-box.holding .check-circle {
    transform: scale(1.14);
    box-shadow: 0 0 0 6px rgba(16,185,129,0.28), 0 10px 24px rgba(16,185,129,0.45);
  }
  .check-svg { width: 29px; height: 29px; stroke: #fff; stroke-width: 3.5; stroke-linecap: round; stroke-linejoin: round; fill: none; }
  .check-path { stroke-dasharray: 48; stroke-dashoffset: 48; }
  .animate-check .check-path { animation: draw 0.5s 0.15s forwards; }
  @keyframes draw { to { stroke-dashoffset: 0; } }
  .status-title { font-size: 18px; font-weight: 700; color: var(--success); margin-bottom: 4px; }
  .pill {
    display: inline-block; background: var(--pill-bg); backdrop-filter: blur(8px);
    border: 1px solid var(--border); padding: 5px 12px; border-radius: 20px;
    font-size: 11.5px; font-weight: 600; color: var(--muted); margin-bottom: 5px;
    max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
  }

  /* IP Location Pill */
  .loc-row {
    display: flex;
    align-items: center;
    justify-content: center;
    margin-bottom: 5px;
  }
  .loc-pill {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    background: rgba(var(--primary-rgb), 0.16);
    backdrop-filter: blur(8px);
    border: 1px solid rgba(var(--primary-rgb), 0.32);
    color: var(--text);
    padding: 3.5px 11px;
    border-radius: 20px;
    font-size: 11px;
    font-weight: 600;
    max-width: 100%;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .loc-pill svg {
    flex-shrink: 0;
    color: var(--primary);
  }

  .auto-badge {
    display: inline-block; font-size: 10.5px; font-weight: 600; color: var(--primary);
    margin-bottom: 10px; background: var(--pill-bg); border: 1px solid var(--border);
    padding: 1.5px 9px; border-radius: 10px; backdrop-filter: blur(6px);
  }

  /* Traffic Speed Monitor Card - Muncul 2 detik setelah transisi dengan fade */
  .traffic-card {
    background: var(--pill-bg);
    backdrop-filter: blur(10px);
    border: 1px solid var(--border);
    border-radius: 16px;
    padding: 10px 12px 8px 12px;
    margin-bottom: 12px;
    box-shadow:
      0 6px 18px rgba(15, 23, 42, 0.14),
      inset 0 1.5px 1px var(--refraction-top),
      inset 0 -1.5px 2px var(--refraction-bottom);
    width: 100%;
    opacity: 0;
    transform: translateY(8px);
    pointer-events: none;
    transition: opacity 0.65s ease, transform 0.65s cubic-bezier(0.22, 1, 0.36, 1);
  }
  .traffic-card.reveal {
    opacity: 1;
    transform: translateY(0);
    pointer-events: auto;
  }
  .traffic-header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin-bottom: 6px;
    padding: 0 2px;
  }
  .speed-item {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 11.5px;
    font-weight: 700;
    color: var(--text);
    font-variant-numeric: tabular-nums;
  }
  .line-legend-solid {
    width: 14px;
    height: 3px;
    border-radius: 3px;
    background: var(--primary);
  }
  .line-legend-dash {
    width: 14px;
    height: 0;
    border-top: 2px dashed var(--muted);
  }
  .speed-label {
    color: var(--muted);
    font-weight: 600;
    font-size: 10.5px;
  }
  #speed-canvas {
    width: 100%;
    height: 88px;
    display: block;
  }

  .backdrop { position: fixed; inset: 0; background: rgba(2,6,23,0.35); backdrop-filter: blur(6px); display: flex; align-items: center; justify-content: center; opacity: 0; pointer-events: none; transition: 0.25s; z-index: 50; padding: 18px; }
  .backdrop.active { opacity: 1; pointer-events: auto; }
  .dialog {
    background: var(--dialog-bg);
    backdrop-filter: blur(14px);
    color: var(--text);
    width: 100%; max-width: 302px; border-radius: 20px; padding: 18px;
    border: 1px solid var(--border);
    box-shadow:
      0 20px 35px rgba(0,0,0,0.35),
      inset 0 1.5px 1px var(--refraction-top),
      inset 0 -1.5px 2px var(--refraction-bottom);
    transform: scale(0.88) translateY(10px);
    transition: 0.28s cubic-bezier(0.34,1.56,0.64,1);
    max-height: 92vh;
    overflow-y: auto;
  }
  .backdrop.active .dialog { transform: scale(1) translateY(0); }
  .m-title { font-size: 15.5px; font-weight: 700; margin-bottom: 4px; display: flex; align-items: center; gap: 8px; }
  .m-desc { font-size: 11.5px; color: var(--muted); margin-bottom: 12px; line-height: 1.35; }
  .m-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 10px; }
  .btn-text { background: transparent; border: none; padding: 8px 12px; border-radius: 10px; font-size: 13px; font-weight: 600; color: var(--muted); cursor: pointer; }
  .btn-text:hover { background: rgba(var(--primary-rgb), 0.14); color: var(--text); }
  .btn-sm { padding: 8px 14px; width: auto; flex: none; font-size: 13px; border-radius: 10px; }
  .spinner { width: 16px; height: 16px; border: 2.5px solid rgba(255,255,255,0.35); border-top-color: #fff; border-radius: 50%; animation: spin 0.7s linear infinite; }
  @keyframes spin { to { transform: rotate(360deg); } }

  /* Material Design Theme Controls */
  .theme-section-title {
    font-size: 10.5px;
    font-weight: 700;
    color: var(--muted);
    text-transform: uppercase;
    letter-spacing: 0.4px;
    margin: 8px 0 6px 0;
  }
  .mode-seg {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 6px;
    margin-bottom: 10px;
  }
  .mode-btn {
    padding: 7px 6px;
    border-radius: 10px;
    border: 1.5px solid var(--border);
    background: var(--input-bg);
    color: var(--text);
    font-size: 11.5px;
    font-weight: 600;
    cursor: pointer;
    transition: 0.18s;
  }
  .mode-btn.active {
    border-color: var(--primary);
    background: rgba(var(--primary-rgb), 0.18);
    color: var(--primary);
  }
  .md-swatches {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 5px;
    margin-bottom: 8px;
  }
  .swatch {
    width: 22px;
    height: 22px;
    border-radius: 50%;
    border: 2px solid transparent;
    cursor: pointer;
    transition: transform 0.18s, border-color 0.18s;
    box-shadow: 0 2px 6px rgba(0,0,0,0.22);
  }
  .swatch:hover { transform: scale(1.12); }
  .swatch.selected {
    border-color: var(--text);
    transform: scale(1.14);
  }
  .picker-grid {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 6px;
    margin-top: 6px;
  }
  .picker-box {
    display: flex;
    flex-direction: column;
    align-items: center;
    gap: 4px;
    background: var(--input-bg);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 6px 4px;
    font-size: 10px;
    font-weight: 600;
    color: var(--muted);
  }
  .picker-box input[type="color"] {
    -webkit-appearance: none;
    appearance: none;
    width: 28px;
    height: 20px;
    border: none;
    border-radius: 6px;
    background: transparent;
    cursor: pointer;
    padding: 0;
  }
  .picker-box input[type="color"]::-webkit-color-swatch-wrapper { padding: 0; }
  .picker-box input[type="color"]::-webkit-color-swatch {
    border: 1px solid rgba(255,255,255,0.35);
    border-radius: 5px;
  }

  /* Quick Profile Chips di Modal Chrome */
  .chip-row {
    display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 10px; max-height: 62px; overflow-y: auto;
  }
  .p-chip {
    background: rgba(var(--primary-rgb), 0.14); color: var(--primary);
    border: 1px solid rgba(var(--primary-rgb), 0.3);
    padding: 3px 9px; border-radius: 8px; font-size: 11px; font-weight: 600;
    cursor: pointer; transition: 0.15s;
  }
  .p-chip:hover { background: var(--primary); color: #fff; border-color: var(--primary); }
  .proxy-info {
    background: var(--input-bg); border: 1px solid var(--border); border-radius: 10px;
    padding: 7px 10px; font-size: 11px; color: var(--muted); font-family: Consolas, monospace;
    margin-bottom: 6px; word-break: break-all;
  }

  .toast {
    position: absolute;
    top: 46px;
    left: 24px;
    right: 24px;
    background: #1e293b;
    color: #fff;
    padding: 10px 14px;
    border-radius: 12px;
    font-size: 12px;
    font-weight: 500;
    line-height: 1.35;
    text-align: center;
    box-shadow: 0 10px 25px rgba(15, 23, 42, 0.25);
    opacity: 0;
    pointer-events: none;
    transform: translateY(-16px) scale(0.95);
    transition: opacity 0.25s ease, transform 0.3s cubic-bezier(0.34, 1.56, 0.64, 1);
    z-index: 100;
    word-wrap: break-word;
  }
  .toast.show {
    opacity: 1;
    transform: translateY(0) scale(1);
  }
</style>
</head>
<body>
<!-- SVG RADIAL CURVED LENS REFRACTION MAP -->
<svg width="0" height="0" style="position:absolute;pointer-events:none" aria-hidden="true">
  <defs>
    <filter id="glass-lens-refraction" x="-10%" y="-10%" width="120%" height="120%" color-interpolation-filters="sRGB">
      <feImage id="lens-map-img" href="" x="0" y="0" width="350" height="548" result="map" />
      <feDisplacementMap in="SourceGraphic" in2="map" scale="18" xChannelSelector="R" yChannelSelector="G" />
    </filter>
  </defs>
</svg>

<div class="card" id="main-card" data-trans="cube" data-theme="light">
  <!-- CURVED LENS REFRACTION LAYERS -->
  <div class="refraction-lens-layer"></div>
  <div class="refraction-caustic"></div>
  <div class="refraction-rim"></div>

  <!-- 3D WIREFRAME GLOBE BACKGROUND -->
  <canvas id="globe-bg"></canvas>

  <!-- PARTICLE BURST CANVAS -->
  <canvas id="particle-fx"></canvas>

  <!-- CUSTOM TITLEBAR -->
  <div class="titlebar">
    <div class="drag-zone" onmousedown="if(event.button===0) window.goDragWindow()">
      <span class="dot-brand"></span>
      <span>SSH Tunnel</span>
    </div>
    <div class="win-controls">
      <button class="win-btn" title="Minimize" onclick="window.goMinimizeWindow()">
        <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round"><line x1="5" y1="12" x2="19" y2="12"/></svg>
      </button>
      <button class="win-btn close" title="Tutup" onclick="window.goCloseWindow()">
        <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round"><line x1="18" y1="6" x2="6" y2="18"/><line x1="6" y1="6" x2="18" y2="18"/></svg>
      </button>
    </div>
  </div>

  <!-- TOP TOAST ALERT -->
  <div id="toast" class="toast"></div>

  <!-- 3D STAGE -->
  <div class="stage-3d">
    <!-- VIEW 1: INPUT -->
    <div id="v-in" class="view">
      <div class="header">
        <div class="badge" id="shield-hold" title="Tahan untuk transisi & tema">
          <svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg>
        </div>
        <h2>SSH SOCKS5 Tunnel</h2>
        <div class="sub" id="sub-port">127.0.0.1:1080</div>
      </div>
      <div class="field"><input type="text" id="user" placeholder=" " autocomplete="off"><label>Username</label></div>
      <div class="field"><input type="text" id="host" placeholder=" " autocomplete="off"><label>Host / IP Server</label></div>
      <div class="field always-float">
        <input type="text" id="local-port" inputmode="numeric" placeholder="1080" autocomplete="off" oninput="updateSubtitlePort()">
        <label>Port Lokal (Default 1080)</label>
      </div>

      <div class="action-row">
        <button id="btn-conn" class="btn" onclick="handleConnectClick()"><span>Connect</span></button>
        <div id="auto-toggle" class="auto-pill" onclick="toggleAuto()" title="Otomatis konek ulang jika terputus">
          <span class="auto-label">AUTO</span>
          <div class="md-switch"></div>
        </div>
      </div>

      <div class="edit-pass-link">
        <span onclick="openModal(true)">Ubah Password Tersimpan</span>
      </div>
    </div>

    <!-- VIEW 2: CONNECTED -->
    <div id="v-ok" class="view conn-view hidden">
      <div class="pulse-box" id="p-box">
        <div class="ring"></div><div class="ring"></div>
        <div class="check-circle"><svg class="check-svg" viewBox="0 0 36 36"><path class="check-path" d="M8 18.5 L15 25.5 L28 11.5"/></svg></div>
      </div>
      <div class="status-title">Terkoneksi</div>
      <div class="pill" id="detail">user@host • 127.0.0.1:1080</div>

      <!-- IP LOCATION SERVER SSH -->
      <div class="loc-row">
        <div class="loc-pill" id="server-loc">
          <svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="M21 10c0 7-9 13-9 13s-9-6-9-13a9 9 0 0 1 18 0z"/><circle cx="12" cy="10" r="3"/></svg>
          <span id="loc-text">Mendeteksi lokasi...</span>
        </div>
      </div>

      <div><span class="auto-badge" id="auto-status-badge">Auto-Reconnect: Aktif</span></div>

      <!-- LINE CHART UPLOAD & DOWNLOAD SPEED (Muncul 2 detik setelah transisi) -->
      <div id="traffic-card" class="traffic-card">
        <div class="traffic-header">
          <div class="speed-item">
            <span class="line-legend-solid" id="legend-dl"></span>
            <span class="speed-label">DL</span>
            <span id="dl-val">0 B/s</span>
          </div>
          <div class="speed-item">
            <span class="line-legend-dash"></span>
            <span class="speed-label">UL</span>
            <span id="ul-val">0 B/s</span>
          </div>
        </div>
        <canvas id="speed-canvas"></canvas>
      </div>

      <button class="btn danger" onclick="doDisconnect()">Putuskan Koneksi</button>
    </div>
  </div>
</div>

<!-- HIDDEN MODAL: TRANSITION + MATERIAL THEME + GLASS REFRACTION -->
<div id="trans-modal" class="backdrop">
  <div class="dialog">
    <div class="m-title">
      <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg>
      <span>Transisi & Tema</span>
    </div>
    <div class="m-desc">Atur transisi halaman, mode tema, dan warna Material Design.</div>

    <div class="field always-float" style="margin-bottom:8px">
      <select id="trans-select" onchange="onTransitionSelectChange()">
        <option value="cube">Cube (Rotasi Kubus 3D)</option>
        <option value="stack">Stack (Tumpukan Kedalaman)</option>
        <option value="flip">Book Flip (Lipatan Buku)</option>
        <option value="fold">Accordion Fold (Lipatan Akordeon)</option>
        <option value="warp">Portal Warp (Terowongan Zoom)</option>
        <option value="door">Swivel Door (Ayunan Pintu 3D)</option>
        <option value="pendulum">Pendulum Swing (Ayunan Bandul)</option>
        <option value="origami">Origami Unfold (Lipatan Origami)</option>
        <option value="particles">Particle Scatter (Partikel Berterbangan)</option>
        <option value="shred">Shredded Curtain (Sobekan Tirai)</option>
        <option value="vortex">Vortex Spin (Pusaran Rotasi 3D)</option>
        <option value="gravity">Gravity Drop (Pantulan Gravitasi)</option>
        <option value="iris">Laser Iris (Bukaan Lensa)</option>
      </select>
      <label>Mode Transisi</label>
    </div>

    <div class="theme-section-title">Mode Surface & Glass Refraction</div>
    <div class="mode-seg">
      <button class="mode-btn active" id="mode-light" onclick="setThemeMode('light')">Light</button>
      <button class="mode-btn" id="mode-dark" onclick="setThemeMode('dark')">Dark</button>
      <button class="mode-btn" id="mode-glass" onclick="setThemeMode('glass')">Glass</button>
    </div>

    <div class="theme-section-title">Material Design Swatches</div>
    <div class="md-swatches" id="md-swatches">
      <span class="swatch selected" data-color="#2563eb" style="background:#2563eb" title="Blue 600" onclick="applyMaterialPreset('#2563eb')"></span>
      <span class="swatch" data-color="#4f46e5" style="background:#4f46e5" title="Indigo 600" onclick="applyMaterialPreset('#4f46e5')"></span>
      <span class="swatch" data-color="#7c3aed" style="background:#7c3aed" title="Violet 600" onclick="applyMaterialPreset('#7c3aed')"></span>
      <span class="swatch" data-color="#0d9488" style="background:#0d9488" title="Teal 600" onclick="applyMaterialPreset('#0d9488')"></span>
      <span class="swatch" data-color="#059669" style="background:#059669" title="Emerald 600" onclick="applyMaterialPreset('#059669')"></span>
      <span class="swatch" data-color="#d97706" style="background:#d97706" title="Amber 600" onclick="applyMaterialPreset('#d97706')"></span>
      <span class="swatch" data-color="#e11d48" style="background:#e11d48" title="Rose 600" onclick="applyMaterialPreset('#e11d48')"></span>
      <span class="swatch" data-color="#475569" style="background:#475569" title="Slate 600" onclick="applyMaterialPreset('#475569')"></span>
    </div>

    <div class="picker-grid">
      <label class="picker-box">
        <span>Tombol & Teks</span>
        <input type="color" id="pick-accent" value="#2563eb" oninput="onCustomColorsChange()">
      </label>
      <label class="picker-box">
        <span>Globe</span>
        <input type="color" id="pick-globe" value="#2563eb" oninput="onCustomColorsChange()">
      </label>
      <label class="picker-box">
        <span>Line Chart</span>
        <input type="color" id="pick-chart" value="#3b82f6" oninput="onCustomColorsChange()">
      </label>
    </div>

    <div class="m-actions">
      <button class="btn btn-sm" onclick="closeTransitionModal()">Selesai</button>
    </div>
  </div>
</div>

<!-- MODAL PASSWORD -->
<div id="modal" class="backdrop">
  <div class="dialog">
    <div class="m-title">Autentikasi SSH</div>
    <div class="m-desc" id="m-target">Masukkan password</div>
    <div class="field" style="margin-bottom:10px"><input type="password" id="pass" placeholder=" " onkeydown="if(event.key==='Enter')doConnectFromModal()"><label>Password</label></div>
    <div class="m-actions">
      <button class="btn-text" onclick="closeModal()">Batal</button>
      <button class="btn btn-sm" onclick="doConnectFromModal()">Simpan & Masuk</button>
    </div>
  </div>
</div>

<!-- EASTER EGG MODAL: CHROME PROFILE LAUNCHER -->
<div id="chrome-modal" class="backdrop">
  <div class="dialog">
    <div class="m-title">
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2"><circle cx="12" cy="12" r="10"/><circle cx="12" cy="12" r="4"/><line x1="21.17" y1="8" x2="12" y2="8"/><line x1="3.95" y1="6.06" x2="8.54" y2="14"/><line x1="10.88" y1="21.94" x2="15.46" y2="14"/></svg>
      <span>Chrome SOCKS5 Profile</span>
    </div>
    <div class="m-desc">Buat atau buka profil Chrome terisolasi langsung dengan proxy tunnel aktif.</div>

    <div id="chrome-chips" class="chip-row"></div>

    <div class="field always-float" style="margin-bottom:10px">
      <input type="text" id="chrome-prof-input" placeholder="profile01" autocomplete="off" onkeydown="if(event.key==='Enter')launchChromeProfile()">
      <label>Nama Folder Profil</label>
    </div>

    <div class="proxy-info" id="chrome-proxy-preview">socks5://127.0.0.1:1080</div>

    <div class="m-actions">
      <button class="btn-text" onclick="closeChromeModal()">Batal</button>
      <button class="btn btn-sm" onclick="launchChromeProfile()">Luncurkan Chrome</button>
    </div>
  </div>
</div>

<script>
  let savedPass = "";
  let savedUser = "";
  let savedHost = "";
  let savedChromeProf = "profile01";
  let savedTransition = "cube";
  let savedThemeMode = "light";
  let savedAccent = "#2563eb";
  let savedGlobeColor = "#2563eb";
  let savedChartColor = "#3b82f6";
  let activeConnectedPort = "1080";
  let isAuto = false;
  let toastTimer = null;
  let holdTimer = null;
  let shieldHoldTimer = null;
  let chartRevealTimer = null;

  const VALID_TRANSITIONS = new Set([
    "cube", "stack", "flip", "fold", "warp", "door", "pendulum", "origami",
    "particles", "shred", "vortex", "gravity", "iris"
  ]);

  // Generate radial curved-lens displacement map (R = horizontal bend, G = vertical bend)
  function buildCurvedLensDisplacementDataURL(w = 350, h = 548) {
    const c = document.createElement("canvas");
    c.width = w;
    c.height = h;
    const ctx = c.getContext("2d");
    const img = ctx.createImageData(w, h);
    const d = img.data;

    for (let y = 0; y < h; y++) {
      const ny = (y / h) * 2 - 1;
      for (let x = 0; x < w; x++) {
        const nx = (x / w) * 2 - 1;
        const r2 = nx * nx + ny * ny;
        const bend = Math.min(1.35, r2 * 0.95);
        const dx = -nx * bend;
        const dy = -ny * bend;

        const rVal = Math.max(0, Math.min(255, Math.round(128 + dx * 127)));
        const gVal = Math.max(0, Math.min(255, Math.round(128 + dy * 127)));
        const idx = (y * w + x) * 4;
        d[idx] = rVal;
        d[idx + 1] = gVal;
        d[idx + 2] = 128;
        d[idx + 3] = 255;
      }
    }
    ctx.putImageData(img, 0, 0);
    return c.toDataURL("image/png");
  }

  function hexToRgb(hex) {
    const clean = (hex || "#2563eb").replace("#", "");
    if (clean.length !== 6) return { r: 37, g: 99, b: 235 };
    return {
      r: parseInt(clean.slice(0, 2), 16) || 37,
      g: parseInt(clean.slice(2, 4), 16) || 99,
      b: parseInt(clean.slice(4, 6), 16) || 235
    };
  }

  function darkenHex(hex, factor = 0.82) {
    const { r, g, b } = hexToRgb(hex);
    const d = (v) => Math.max(0, Math.min(255, Math.round(v * factor))).toString(16).padStart(2, "0");
    return "#" + d(r) + d(g) + d(b);
  }

  function applyThemeState(mode, accent, globeCol, chartCol) {
    savedThemeMode = ["light", "dark", "glass"].includes(mode) ? mode : "light";
    savedAccent = accent || "#2563eb";
    savedGlobeColor = globeCol || savedAccent;
    savedChartColor = chartCol || savedAccent;

    const card = document.getElementById("main-card");
    if (card) card.setAttribute("data-theme", savedThemeMode);

    const isGlass = savedThemeMode === "glass";
    document.documentElement.classList.toggle("glass-mode", isGlass);
    document.body.classList.toggle("glass-mode", isGlass);

    if (window.goSetWindowBackdrop) {
      window.goSetWindowBackdrop(savedThemeMode);
    }

    ["light", "dark", "glass"].forEach(m => {
      const btn = document.getElementById("mode-" + m);
      if (btn) btn.classList.toggle("active", m === savedThemeMode);
    });

    const { r, g, b } = hexToRgb(savedAccent);
    const root = document.documentElement.style;
    root.setProperty("--primary", savedAccent);
    root.setProperty("--primary-h", darkenHex(savedAccent, 0.84));
    root.setProperty("--primary-rgb", r + ", " + g + ", " + b);

    const legendDl = document.getElementById("legend-dl");
    if (legendDl) legendDl.style.background = savedChartColor;

    const pAcc = document.getElementById("pick-accent");
    const pGlb = document.getElementById("pick-globe");
    const pCh = document.getElementById("pick-chart");
    if (pAcc) pAcc.value = savedAccent;
    if (pGlb) pGlb.value = savedGlobeColor;
    if (pCh) pCh.value = savedChartColor;

    document.querySelectorAll("#md-swatches .swatch").forEach(sw => {
      sw.classList.toggle("selected", sw.getAttribute("data-color").toLowerCase() === savedAccent.toLowerCase());
    });

    renderSpeedChart();
  }

  function persistThemeConfig() {
    if (window.goSetThemeConfig) {
      window.goSetThemeConfig(savedThemeMode, savedAccent, savedGlobeColor, savedChartColor);
    }
  }

  function setThemeMode(mode) {
    applyThemeState(mode, savedAccent, savedGlobeColor, savedChartColor);
    persistThemeConfig();
  }

  function applyMaterialPreset(hex) {
    applyThemeState(savedThemeMode, hex, hex, hex);
    persistThemeConfig();
  }

  function onCustomColorsChange() {
    const acc = document.getElementById("pick-accent").value;
    const glb = document.getElementById("pick-globe").value;
    const ch = document.getElementById("pick-chart").value;
    applyThemeState(savedThemeMode, acc, glb, ch);
    persistThemeConfig();
  }

  function applyTransitionMode(mode) {
    const clean = VALID_TRANSITIONS.has(mode) ? mode : "cube";
    savedTransition = clean;
    const card = document.getElementById('main-card');
    if (card) card.setAttribute('data-trans', clean);
    const sel = document.getElementById('trans-select');
    if (sel && sel.value !== clean) sel.value = clean;
  }

  function openTransitionModal() {
    const sel = document.getElementById('trans-select');
    if (sel) sel.value = savedTransition || "cube";
    applyThemeState(savedThemeMode, savedAccent, savedGlobeColor, savedChartColor);
    document.getElementById('trans-modal').classList.add('active');
  }

  function closeTransitionModal() {
    document.getElementById('trans-modal').classList.remove('active');
  }

  function onTransitionSelectChange() {
    const sel = document.getElementById('trans-select');
    const mode = sel ? sel.value : "cube";
    applyTransitionMode(mode);
    if (window.goSetTransition) window.goSetTransition(mode);
  }

  // ==========================================
  // 0. PARTICLE SCATTER EFFECT (Transisi Partikel Berterbangan)
  // ==========================================
  let fxParticles = [];
  let fxAnimId = null;

  function triggerParticleScatter() {
    const canvas = document.getElementById('particle-fx');
    const card = document.getElementById('main-card');
    if (!canvas || !card) return;
    const dpr = window.devicePixelRatio || 1;
    const rect = card.getBoundingClientRect();
    if (rect.width === 0 || rect.height === 0) return;

    canvas.width = Math.round(rect.width * dpr);
    canvas.height = Math.round(rect.height * dpr);
    canvas.classList.add('active');

    const colors = [savedAccent, savedGlobeColor, savedChartColor, "#10b981", "#f59e0b", "#38bdf8"];
    fxParticles = [];
    const count = 68;
    const cx = rect.width * 0.5;
    const cy = rect.height * 0.45;

    for (let i = 0; i < count; i++) {
      const angle = (Math.PI * 2 * i) / count + (Math.random() - 0.5) * 0.35;
      const speed = 2.2 + Math.random() * 5.8;
      fxParticles.push({
        x: cx + (Math.random() - 0.5) * 90,
        y: cy + (Math.random() - 0.5) * 140,
        vx: Math.cos(angle) * speed,
        vy: Math.sin(angle) * speed - 1.2,
        r: 2.2 + Math.random() * 3.2,
        alpha: 0.95,
        decay: 0.018 + Math.random() * 0.015,
        color: colors[i % colors.length],
        spin: (Math.random() - 0.5) * 0.25,
        rot: Math.random() * Math.PI * 2
      });
    }

    if (fxAnimId) cancelAnimationFrame(fxAnimId);

    const step = () => {
      const ctx = canvas.getContext('2d');
      ctx.save();
      ctx.scale(dpr, dpr);
      ctx.clearRect(0, 0, rect.width, rect.height);

      let alive = false;
      for (let i = 0; i < fxParticles.length; i++) {
        const pt = fxParticles[i];
        if (pt.alpha <= 0.02) continue;
        alive = true;
        pt.x += pt.vx;
        pt.y += pt.vy;
        pt.vx *= 0.97;
        pt.vy = pt.vy * 0.97 + 0.07;
        pt.rot += pt.spin;
        pt.alpha -= pt.decay;

        ctx.save();
        ctx.translate(pt.x, pt.y);
        ctx.rotate(pt.rot);
        ctx.globalAlpha = Math.max(0, pt.alpha);
        ctx.fillStyle = pt.color;
        ctx.beginPath();
        ctx.arc(0, 0, pt.r, 0, Math.PI * 2);
        ctx.fill();
        ctx.restore();
      }

      ctx.restore();

      if (alive) {
        fxAnimId = requestAnimationFrame(step);
      } else {
        canvas.classList.remove('active');
        fxAnimId = null;
      }
    };

    fxAnimId = requestAnimationFrame(step);
  }

  // ==========================================
  // 1. HIGH-DENSITY SMOOTH 3D WIREFRAME GLOBE
  // ==========================================
  let globeActive = false;
  let globeAnimId = null;
  let pinLat = null;
  let pinLon = null;
  let pinLabel = "";
  let rotLon = 105;
  let rotLat = -10;
  let targetLon = null;
  let targetLat = null;
  let pulsePhase = 0;

  const RAW_CONTINENTS = [
    [[5.5,95.3],[4.2,96.2],[2.5,97.8],[0.8,99.0],[-1.5,100.5],[-3.8,102.2],[-5.9,105.7],[-4.5,105.9],[-2.4,104.9],[-0.8,103.5],[1.2,102.1],[3.6,98.9],[5.5,95.3]],
    [[-6.0,105.4],[-6.8,105.3],[-7.4,106.5],[-7.7,108.5],[-8.1,110.5],[-8.4,112.5],[-8.7,114.4],[-7.8,114.4],[-7.6,112.8],[-6.9,112.5],[-6.7,111.0],[-6.9,109.1],[-6.3,108.3],[-6.0,106.8],[-6.0,105.4]],
    [[-8.1,114.5],[-8.8,115.2],[-8.4,116.5],[-8.9,117.8],[-8.5,119.8],[-10.2,120.2],[-8.4,122.8],[-10.3,123.6],[-8.6,125.5],[-8.4,121.0],[-8.3,117.5],[-8.1,114.5]],
    [[4.2,117.6],[2.1,118.0],[0.9,118.9],[-1.2,116.8],[-3.5,116.0],[-3.5,114.5],[-3.0,111.2],[-1.5,109.4],[1.0,109.0],[2.1,111.3],[3.3,113.1],[5.0,115.2],[6.9,116.8],[6.2,117.7],[4.2,117.6]],
    [[1.4,125.1],[0.5,123.1],[0.4,120.8],[-1.2,119.4],[-3.5,119.0],[-5.5,119.5],[-5.2,120.3],[-3.8,120.3],[-2.6,121.1],[-4.5,122.3],[-3.5,122.6],[-1.8,121.5],[-0.9,123.3],[0.6,124.5],[1.4,125.1]],
    [[-0.8,131.2],[-2.2,132.3],[-3.4,133.5],[-4.5,136.0],[-6.2,138.4],[-8.4,139.0],[-9.1,141.0],[-8.0,143.5],[-9.5,147.2],[-10.5,150.4],[-8.3,148.2],[-6.5,147.8],[-5.2,145.8],[-3.5,143.6],[-2.6,141.0],[-1.8,138.8],[-2.4,136.4],[-1.5,134.2],[-0.8,131.2]],
    [[18.4,121.5],[16.0,120.3],[14.5,120.9],[13.0,121.5],[11.5,122.5],[9.8,123.5],[7.0,125.6],[6.1,125.2],[7.5,122.4],[9.5,125.5],[11.2,125.0],[13.5,123.5],[16.5,122.2],[18.4,121.5]],
    [[1.3,103.8],[3.1,101.6],[6.5,100.1],[10.0,98.6],[13.5,100.6],[12.5,102.5],[9.2,105.0],[11.5,109.0],[16.5,107.6],[20.8,106.8],[21.5,109.5],[22.5,114.1],[25.0,119.0],[28.5,121.6],[31.2,121.8],[34.5,120.0],[37.5,122.5],[39.8,119.5],[40.0,124.3],[35.1,129.0],[38.0,128.6],[42.5,130.8],[44.5,136.0],[51.5,140.8],[59.5,143.2],[60.5,163.0],[66.0,170.0],[69.5,178.0],[71.2,150.0],[73.5,115.0],[77.0,104.0],[73.0,80.0],[69.5,60.0],[67.0,44.0],[60.0,30.0],[54.0,38.0],[46.0,39.0],[42.0,42.0],[39.5,26.5],[36.5,35.5],[31.5,34.8],[28.0,34.5],[13.0,43.2],[16.5,53.0],[23.5,58.5],[26.2,56.2],[29.5,48.0],[27.0,51.5],[25.2,60.5],[24.8,67.0],[20.5,72.8],[15.0,74.0],[8.2,77.5],[13.0,80.3],[17.7,83.3],[21.8,88.0],[22.3,91.8],[16.5,94.3],[16.0,97.6],[10.5,99.2],[5.5,103.0],[1.3,103.8]],
    [[31.2,130.6],[33.5,130.4],[34.7,135.5],[35.6,139.8],[38.3,141.0],[41.4,140.9],[43.2,145.5],[45.3,141.7],[42.0,140.1],[37.9,139.0],[35.5,135.5],[33.5,133.5],[31.2,130.6]],
    [[22.0,120.8],[23.5,120.1],[25.2,121.6],[23.8,121.6],[22.0,120.8]],
    [[36.0,-5.6],[38.7,-9.4],[43.3,-8.4],[43.5,-1.8],[47.5,-3.0],[48.6,-4.6],[49.7,-1.5],[51.0,2.0],[53.5,7.2],[57.5,9.8],[55.0,12.5],[58.5,11.2],[60.0,5.2],[63.5,9.5],[68.5,15.5],[71.0,25.8],[69.5,31.5],[66.5,34.0],[64.5,40.5],[60.0,30.2],[55.0,21.0],[54.2,18.6],[54.5,13.5],[56.0,16.0],[63.5,20.5],[65.5,25.0],[60.2,24.8],[59.4,24.7],[54.0,14.2],[51.0,14.5],[47.5,19.0],[45.0,29.5],[41.2,29.0],[40.5,23.5],[37.0,22.5],[39.5,20.0],[42.5,18.5],[45.5,13.7],[43.5,13.6],[40.2,18.4],[38.0,15.6],[40.8,14.2],[43.8,10.2],[43.3,5.3],[41.4,2.1],[37.5,-1.0],[36.0,-5.6]],
    [[50.1,-5.5],[52.0,-5.0],[54.8,-3.5],[57.5,-5.8],[58.6,-3.1],[56.0,-2.7],[53.5,0.1],[51.4,1.3],[50.7,-1.5],[50.1,-5.5]],
    [[35.8,-5.8],[36.8,3.0],[37.2,10.2],[33.0,12.0],[32.0,20.0],[31.3,32.3],[27.5,34.0],[20.0,37.2],[13.0,42.8],[11.8,51.2],[4.5,48.0],[-1.5,41.5],[-6.8,39.3],[-11.0,40.5],[-17.5,37.5],[-24.0,35.5],[-29.8,31.0],[-34.0,25.5],[-34.8,20.0],[-33.0,17.9],[-26.5,15.0],[-17.2,11.8],[-9.0,13.2],[-1.0,9.3],[4.0,9.5],[4.5,6.0],[6.4,3.4],[5.2,-4.0],[4.5,-7.6],[8.5,-13.2],[14.7,-17.5],[21.0,-17.0],[27.5,-13.2],[33.5,-7.6],[35.8,-5.8]],
    [[-12.2,49.3],[-16.0,46.5],[-21.5,43.8],[-25.2,45.2],[-23.5,47.6],[-17.5,49.5],[-12.2,49.3]],
    [[-11.5,131.0],[-14.5,129.0],[-16.5,122.8],[-21.8,114.1],[-27.5,114.1],[-32.0,115.7],[-35.0,117.9],[-33.8,122.0],[-32.0,128.0],[-33.5,134.5],[-35.5,138.5],[-38.5,144.8],[-37.5,149.9],[-33.8,151.2],[-27.5,153.1],[-21.0,149.2],[-16.8,145.7],[-11.0,142.5],[-14.5,141.5],[-17.5,140.8],[-15.5,136.5],[-12.2,136.8],[-11.5,131.0]],
    [[-34.5,172.7],[-37.8,175.0],[-39.2,174.0],[-41.3,174.8],[-38.5,178.0],[-36.8,174.8],[-34.5,172.7]],
    [[-41.0,172.0],[-44.0,168.5],[-46.5,168.3],[-45.8,170.6],[-43.5,172.7],[-41.5,174.0],[-41.0,172.0]],
    [[71.0,-156.5],[66.0,-167.0],[60.0,-166.0],[55.0,-162.0],[59.5,-151.5],[60.5,-146.0],[58.0,-136.5],[51.0,-128.0],[48.4,-124.7],[42.0,-124.3],[37.8,-122.5],[34.0,-118.5],[28.0,-114.0],[23.0,-110.0],[27.0,-110.5],[20.5,-105.5],[16.8,-99.9],[14.5,-92.2],[10.5,-85.7],[8.5,-79.5],[9.5,-79.0],[11.0,-83.7],[15.8,-84.5],[18.5,-88.2],[21.5,-87.0],[21.2,-90.3],[18.5,-93.5],[22.2,-97.8],[26.0,-97.2],[29.5,-94.8],[29.2,-89.3],[30.3,-87.0],[25.2,-81.0],[25.8,-80.1],[30.5,-81.4],[35.2,-75.5],[38.5,-75.1],[40.7,-74.0],[41.8,-70.0],[44.5,-67.0],[45.0,-61.5],[47.5,-65.0],[49.5,-64.5],[52.0,-55.8],[58.5,-62.5],[60.5,-64.8],[58.0,-68.5],[62.5,-77.5],[55.0,-79.0],[52.0,-81.5],[57.0,-89.0],[62.0,-92.5],[67.0,-86.0],[71.5,-95.0],[70.0,-115.0],[70.0,-130.0],[70.0,-145.0],[71.0,-156.5]],
    [[11.0,-74.8],[12.2,-71.5],[10.5,-67.0],[10.2,-61.5],[6.8,-58.1],[4.5,-51.5],[0.0,-49.5],[-2.5,-44.2],[-5.2,-35.3],[-10.0,-36.0],[-13.0,-38.5],[-18.5,-39.7],[-22.9,-43.2],[-25.5,-48.5],[-30.0,-50.2],[-34.8,-55.0],[-35.0,-57.5],[-38.5,-58.0],[-42.5,-63.5],[-47.5,-65.8],[-52.0,-68.5],[-54.8,-68.0],[-53.0,-73.5],[-47.0,-75.2],[-41.5,-73.8],[-36.8,-73.1],[-33.0,-71.6],[-27.0,-70.8],[-20.2,-70.1],[-18.0,-70.9],[-14.0,-76.3],[-9.0,-78.6],[-5.0,-81.2],[-2.2,-80.9],[1.5,-78.8],[6.5,-77.4],[8.5,-77.3],[10.4,-75.5],[11.0,-74.8]]
  ];

  function subdivideContour(poly, maxStepDeg = 1.6) {
    const out = [];
    for (let i = 0; i < poly.length; i++) {
      const a = poly[i];
      out.push(a);
      if (i < poly.length - 1) {
        const b = poly[i + 1];
        const dLat = b[0] - a[0];
        const dLon = b[1] - a[1];
        const dist = Math.hypot(dLat, dLon);
        const steps = Math.max(1, Math.ceil(dist / maxStepDeg));
        for (let s = 1; s < steps; s++) {
          const t = s / steps;
          out.push([a[0] + dLat * t, a[1] + dLon * t]);
        }
      }
    }
    return out;
  }

  const CONTINENTS = RAW_CONTINENTS.map(p => subdivideContour(p, 1.5));

  function project3D(latDeg, lonDeg, rLonDeg, rLatDeg, radius, cx, cy) {
    const deg2rad = Math.PI / 180;
    const lat = latDeg * deg2rad;
    const dLon = (lonDeg - rLonDeg) * deg2rad;
    const tilt = rLatDeg * deg2rad;

    const x0 = Math.cos(lat) * Math.sin(dLon);
    const y0 = Math.sin(lat);
    const z0 = Math.cos(lat) * Math.cos(dLon);

    const y1 = y0 * Math.cos(tilt) - z0 * Math.sin(tilt);
    const z1 = y0 * Math.sin(tilt) + z0 * Math.cos(tilt);

    return {
      x: cx + x0 * radius,
      y: cy - y1 * radius,
      z: z1
    };
  }

  function drawWireframeGlobe() {
    const canvas = document.getElementById('globe-bg');
    if (!canvas) return;
    const dpr = window.devicePixelRatio || 1;
    const rect = canvas.getBoundingClientRect();
    if (rect.width === 0 || rect.height === 0) return;

    if (canvas.width !== Math.round(rect.width * dpr) || canvas.height !== Math.round(rect.height * dpr)) {
      canvas.width = Math.round(rect.width * dpr);
      canvas.height = Math.round(rect.height * dpr);
    }

    const ctx = canvas.getContext('2d');
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, rect.width, rect.height);

    const { r: gr, g: gg, b: gb } = hexToRgb(savedGlobeColor);
    const cx = rect.width * 0.5;
    const cy = rect.height * 0.44;
    const radius = Math.min(rect.width, rect.height) * 0.43;

    const halo = ctx.createRadialGradient(cx, cy, radius * 0.75, cx, cy, radius * 1.08);
    halo.addColorStop(0, "rgba(" + gr + "," + gg + "," + gb + ",0.02)");
    halo.addColorStop(0.85, "rgba(" + gr + "," + gg + "," + gb + ",0.08)");
    halo.addColorStop(1, "rgba(" + gr + "," + gg + "," + gb + ",0)");
    ctx.fillStyle = halo;
    ctx.beginPath();
    ctx.arc(cx, cy, radius * 1.08, 0, Math.PI * 2);
    ctx.fill();

    ctx.beginPath();
    ctx.arc(cx, cy, radius, 0, Math.PI * 2);
    ctx.strokeStyle = "rgba(" + gr + "," + gg + "," + gb + ",0.32)";
    ctx.lineWidth = 1.1;
    ctx.stroke();

    for (let lat = -75; lat <= 75; lat += 15) {
      ctx.beginPath();
      let started = false;
      for (let lon = -180; lon <= 180; lon += 2) {
        const p = project3D(lat, lon, rotLon, rotLat, radius, cx, cy);
        if (p.z >= 0) {
          if (!started) { ctx.moveTo(p.x, p.y); started = true; }
          else { ctx.lineTo(p.x, p.y); }
        } else {
          started = false;
        }
      }
      ctx.strokeStyle = lat === 0 ? "rgba(" + gr + "," + gg + "," + gb + ",0.22)" : "rgba(" + gr + "," + gg + "," + gb + ",0.14)";
      ctx.lineWidth = lat === 0 ? 1.0 : 0.7;
      ctx.stroke();
    }

    for (let lon = -180; lon < 180; lon += 15) {
      ctx.beginPath();
      let started = false;
      for (let lat = -90; lat <= 90; lat += 2) {
        const p = project3D(lat, lon, rotLon, rotLat, radius, cx, cy);
        if (p.z >= 0) {
          if (!started) { ctx.moveTo(p.x, p.y); started = true; }
          else { ctx.lineTo(p.x, p.y); }
        } else {
          started = false;
        }
      }
      ctx.strokeStyle = "rgba(" + gr + "," + gg + "," + gb + ",0.14)";
      ctx.lineWidth = 0.7;
      ctx.stroke();
    }

    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    CONTINENTS.forEach((poly) => {
      ctx.beginPath();
      let started = false;
      for (let i = 0; i < poly.length; i++) {
        const p = project3D(poly[i][0], poly[i][1], rotLon, rotLat, radius, cx, cy);
        if (p.z >= -0.02) {
          if (!started) { ctx.moveTo(p.x, p.y); started = true; }
          else { ctx.lineTo(p.x, p.y); }
        } else {
          started = false;
        }
      }
      ctx.strokeStyle = "rgba(" + gr + "," + gg + "," + gb + ",0.40)";
      ctx.lineWidth = 1.15;
      ctx.stroke();
    });

    if (pinLat !== null && pinLon !== null) {
      const p = project3D(pinLat, pinLon, rotLon, rotLat, radius, cx, cy);
      const isFront = p.z >= 0;
      const alpha = isFront ? 1.0 : 0.2;

      pulsePhase = (pulsePhase + 0.028) % 1;
      const pulseR = 6 + pulsePhase * 24;
      const pulseAlpha = (1 - pulsePhase) * 0.55 * alpha;

      ctx.beginPath();
      ctx.arc(p.x, p.y, pulseR, 0, Math.PI * 2);
      ctx.strokeStyle = "rgba(239, 68, 68, " + pulseAlpha.toFixed(3) + ")";
      ctx.lineWidth = 1.5;
      ctx.stroke();

      ctx.beginPath();
      ctx.arc(p.x, p.y, 4.0, 0, Math.PI * 2);
      ctx.fillStyle = "rgba(239, 68, 68, " + alpha + ")";
      ctx.fill();
      ctx.strokeStyle = "rgba(255, 255, 255, " + alpha + ")";
      ctx.lineWidth = 1.4;
      ctx.stroke();

      if (isFront) {
        const pinTopY = p.y - 16;
        ctx.beginPath();
        ctx.moveTo(p.x, p.y - 2);
        ctx.lineTo(p.x - 5.5, pinTopY);
        ctx.arc(p.x, pinTopY, 5.5, Math.PI, 0, false);
        ctx.closePath();
        ctx.fillStyle = "#ef4444";
        ctx.fill();
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.2;
        ctx.stroke();

        ctx.beginPath();
        ctx.arc(p.x, pinTopY, 2, 0, Math.PI * 2);
        ctx.fillStyle = "#ffffff";
        ctx.fill();

        if (pinLabel) {
          ctx.font = "700 9.5px 'Segoe UI', sans-serif";
          ctx.fillStyle = savedThemeMode === "light" ? "rgba(30, 64, 175, 0.85)" : "rgba(248, 250, 252, 0.92)";
          ctx.textAlign = "left";
          ctx.textBaseline = "middle";
          ctx.fillText(pinLabel, p.x + 9, pinTopY);
        }
      }
    }

    if (targetLon !== null && targetLat !== null) {
      let diffLon = ((targetLon - rotLon + 540) % 360) - 180;
      rotLon += diffLon * 0.06;
      rotLat += (targetLat * 0.65 - rotLat) * 0.06;
      targetLon += 0.07;
    } else {
      rotLon = (rotLon + 0.22) % 360;
    }

    ctx.restore();

    if (globeActive) {
      globeAnimId = requestAnimationFrame(drawWireframeGlobe);
    }
  }

  function startGlobeBackground() {
    const canvas = document.getElementById('globe-bg');
    if (canvas) canvas.classList.add('active');
    if (!globeActive) {
      globeActive = true;
      globeAnimId = requestAnimationFrame(drawWireframeGlobe);
    }
  }

  function stopGlobeBackground() {
    globeActive = false;
    if (globeAnimId) {
      cancelAnimationFrame(globeAnimId);
      globeAnimId = null;
    }
    const canvas = document.getElementById('globe-bg');
    if (canvas) canvas.classList.remove('active');
  }

  // ==========================================
  // 2. SPEED LINE CHART ENGINE (DELAY 2s + FADE)
  // ==========================================
  const MAX_POINTS = 20;
  let dlHistory = new Array(MAX_POINTS).fill(0);
  let ulHistory = new Array(MAX_POINTS).fill(0);

  function formatSpeed(bytes) {
    if (bytes < 1024) return bytes + " B/s";
    if (bytes < 1024 * 1024) return (bytes / 1024).toFixed(1) + " KB/s";
    return (bytes / (1024 * 1024)).toFixed(2) + " MB/s";
  }

  function formatAxisLabel(bytes) {
    if (bytes === 0) return "0";
    if (bytes < 1024) return Math.round(bytes) + "B";
    if (bytes < 1024 * 1024) return Math.round(bytes / 1024) + "K";
    return (bytes / (1024 * 1024)).toFixed(1) + "M";
  }

  function drawSmoothSpline(ctx, pts) {
    if (pts.length === 0) return;
    ctx.beginPath();
    ctx.moveTo(pts[0].x, pts[0].y);
    for (let i = 0; i < pts.length - 1; i++) {
      const p0 = pts[i === 0 ? i : i - 1];
      const p1 = pts[i];
      const p2 = pts[i + 1];
      const p3 = pts[i + 2 < pts.length ? i + 2 : i + 1];

      const cp1x = p1.x + (p2.x - p0.x) / 6;
      const cp1y = p1.y + (p2.y - p0.y) / 6;
      const cp2x = p2.x - (p3.x - p1.x) / 6;
      const cp2y = p2.y - (p3.y - p1.y) / 6;

      ctx.bezierCurveTo(cp1x, cp1y, cp2x, cp2y, p2.x, p2.y);
    }
    ctx.stroke();
  }

  function renderSpeedChart() {
    const canvas = document.getElementById('speed-canvas');
    if (!canvas) return;
    const dpr = window.devicePixelRatio || 1;
    const rect = canvas.getBoundingClientRect();
    if (rect.width === 0 || rect.height === 0) return;

    if (canvas.width !== Math.round(rect.width * dpr) || canvas.height !== Math.round(rect.height * dpr)) {
      canvas.width = Math.round(rect.width * dpr);
      canvas.height = Math.round(rect.height * dpr);
    }

    const ctx = canvas.getContext('2d');
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, rect.width, rect.height);

    const padLeft = 32;
    const padRight = 6;
    const padTop = 8;
    const padBottom = 16;
    const chartW = rect.width - padLeft - padRight;
    const chartH = rect.height - padTop - padBottom;

    const rawMax = Math.max(...dlHistory, ...ulHistory, 10240);
    const maxVal = rawMax * 1.15;

    ctx.font = "600 9.5px 'Segoe UI', sans-serif";
    ctx.fillStyle = savedThemeMode === "light" ? "#94a3b8" : "#cbd5e1";
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";

    const levels = [1, 0.5, 0];
    levels.forEach((lvl) => {
      const y = padTop + chartH * (1 - lvl);
      ctx.beginPath();
      ctx.strokeStyle = savedThemeMode === "light" ? "rgba(226, 232, 240, 0.7)" : "rgba(148, 163, 184, 0.22)";
      ctx.lineWidth = 1;
      ctx.setLineDash([]);
      ctx.moveTo(padLeft, y);
      ctx.lineTo(padLeft + chartW, y);
      ctx.stroke();

      ctx.fillText(formatAxisLabel(maxVal * lvl), padLeft - 6, y);
    });

    ctx.textAlign = "center";
    ctx.textBaseline = "top";
    const xMarks = [
      { idx: 0, text: "-20s" },
      { idx: 6, text: "-14s" },
      { idx: 13, text: "-7s" },
      { idx: MAX_POINTS - 1, text: "Now" }
    ];
    xMarks.forEach((m) => {
      const x = padLeft + (m.idx / (MAX_POINTS - 1)) * chartW;
      ctx.fillText(m.text, x, padTop + chartH + 4);
    });

    const toPoints = (arr) =>
      arr.map((v, i) => {
        const x = padLeft + (i / (MAX_POINTS - 1)) * chartW;
        const clamped = Math.max(0, Math.min(v, maxVal));
        const y = padTop + chartH - (clamped / maxVal) * chartH;
        return { x, y };
      });

    const ulPts = toPoints(ulHistory);
    const dlPts = toPoints(dlHistory);

    ctx.save();
    ctx.strokeStyle = savedThemeMode === "light" ? "#94a3b8" : "#cbd5e1";
    ctx.lineWidth = 1.8;
    ctx.lineCap = "round";
    ctx.setLineDash([4, 4]);
    drawSmoothSpline(ctx, ulPts);
    ctx.restore();

    ctx.save();
    ctx.strokeStyle = savedChartColor;
    ctx.lineWidth = 2.4;
    ctx.lineCap = "round";
    ctx.setLineDash([]);
    drawSmoothSpline(ctx, dlPts);
    ctx.restore();

    ctx.restore();
  }

  function scheduleDelayedChartFade() {
    if (chartRevealTimer) {
      clearTimeout(chartRevealTimer);
      chartRevealTimer = null;
    }
    const card = document.getElementById('traffic-card');
    if (card) card.classList.remove('reveal');

    chartRevealTimer = setTimeout(() => {
      const c = document.getElementById('traffic-card');
      if (c) {
        renderSpeedChart();
        requestAnimationFrame(() => {
          c.classList.add('reveal');
        });
      }
    }, 2000);
  }

  function cancelDelayedChartFade() {
    if (chartRevealTimer) {
      clearTimeout(chartRevealTimer);
      chartRevealTimer = null;
    }
    const card = document.getElementById('traffic-card');
    if (card) card.classList.remove('reveal');
  }

  window.onTrafficUpdate = (dlBytesPerSec, ulBytesPerSec) => {
    document.getElementById('dl-val').textContent = formatSpeed(dlBytesPerSec);
    document.getElementById('ul-val').textContent = formatSpeed(ulBytesPerSec);

    dlHistory.push(dlBytesPerSec);
    if (dlHistory.length > MAX_POINTS) dlHistory.shift();

    ulHistory.push(ulBytesPerSec);
    if (ulHistory.length > MAX_POINTS) ulHistory.shift();

    renderSpeedChart();
  };

  window.onServerLocationUpdate = (locText, lat, lon, shortCity) => {
    const el = document.getElementById('loc-text');
    if (el) el.textContent = locText || "Lokasi tidak diketahui";
    if (typeof lat === 'number' && typeof lon === 'number' && (lat !== 0 || lon !== 0)) {
      pinLat = lat;
      pinLon = lon;
      targetLat = lat;
      targetLon = lon;
      pinLabel = shortCity || "";
    }
  };

  function resetTrafficChart() {
    dlHistory = new Array(MAX_POINTS).fill(0);
    ulHistory = new Array(MAX_POINTS).fill(0);
    document.getElementById('dl-val').textContent = "0 B/s";
    document.getElementById('ul-val').textContent = "0 B/s";
    renderSpeedChart();
  }

  document.querySelectorAll('.btn').forEach(b => b.addEventListener('click', e => {
    const c = document.createElement('span'), d = Math.max(b.clientWidth, b.clientHeight), r = b.getBoundingClientRect();
    c.style.width = c.style.height = d + 'px'; c.style.left = (e.clientX - r.left - d/2) + 'px'; c.style.top = (e.clientY - r.top - d/2) + 'px';
    c.className = 'ripple'; const o = b.querySelector('.ripple'); if (o) o.remove(); b.appendChild(c);
  }));

  function getActivePort() {
    const raw = document.getElementById('local-port').value.trim();
    return raw === "" ? "1080" : raw;
  }

  function updateSubtitlePort() {
    const val = document.getElementById('local-port').value.replace(/[^0-9]/g, '');
    document.getElementById('local-port').value = val;
    document.getElementById('sub-port').textContent = "127.0.0.1:" + (val === "" ? "1080" : val);
  }

  window.addEventListener('DOMContentLoaded', async () => {
    const lensImg = document.getElementById("lens-map-img");
    if (lensImg) {
      lensImg.setAttribute("href", buildCurvedLensDisplacementDataURL(350, 548));
    }

    if (window.goGetConfig) {
      const c = await window.goGetConfig();
      if (c.username) { document.getElementById('user').value = c.username; savedUser = c.username; }
      if (c.host) { document.getElementById('host').value = c.host; savedHost = c.host; }
      if (c.local_port && c.local_port !== "1080") {
        document.getElementById('local-port').value = c.local_port;
      }
      if (c.chrome_profile) {
        savedChromeProf = c.chrome_profile;
      }
      if (c.transition) {
        applyTransitionMode(c.transition);
      }
      applyThemeState(c.theme_mode, c.accent_color, c.globe_color, c.chart_color);
      updateSubtitlePort();
      if (c.password) { savedPass = c.password; }
      isAuto = !!c.auto_reconnect;
      updateAutoUI();
    }
    setupShieldHoldEasterEgg();
    setupCheckHoldEasterEgg();
  });

  function setupShieldHoldEasterEgg() {
    const badge = document.getElementById('shield-hold');
    if (!badge) return;
    const startHold = (e) => {
      if (e.type === 'mousedown' && e.button !== 0) return;
      badge.classList.add('holding');
      clearTimeout(shieldHoldTimer);
      shieldHoldTimer = setTimeout(() => {
        badge.classList.remove('holding');
        openTransitionModal();
      }, 600);
    };
    const cancelHold = () => {
      badge.classList.remove('holding');
      clearTimeout(shieldHoldTimer);
    };
    badge.addEventListener('mousedown', startHold);
    badge.addEventListener('touchstart', startHold, { passive: true });
    badge.addEventListener('mouseup', cancelHold);
    badge.addEventListener('mouseleave', cancelHold);
    badge.addEventListener('touchend', cancelHold);
  }

  function setupCheckHoldEasterEgg() {
    const pBox = document.getElementById('p-box');
    const startHold = (e) => {
      if (e.type === 'mousedown' && e.button !== 0) return;
      pBox.classList.add('holding');
      clearTimeout(holdTimer);
      holdTimer = setTimeout(() => {
        pBox.classList.remove('holding');
        openChromeModal();
      }, 600);
    };
    const cancelHold = () => {
      pBox.classList.remove('holding');
      clearTimeout(holdTimer);
    };
    pBox.addEventListener('mousedown', startHold);
    pBox.addEventListener('touchstart', startHold, { passive: true });
    pBox.addEventListener('mouseup', cancelHold);
    pBox.addEventListener('mouseleave', cancelHold);
    pBox.addEventListener('touchend', cancelHold);
  }

  async function openChromeModal() {
    const port = activeConnectedPort || getActivePort();
    document.getElementById('chrome-proxy-preview').textContent = "Proxy: socks5://127.0.0.1:" + port;
    const inp = document.getElementById('chrome-prof-input');
    inp.value = savedChromeProf || "profile01";

    const chipBox = document.getElementById('chrome-chips');
    chipBox.innerHTML = "";
    if (window.goListChromeProfiles) {
      const profiles = await window.goListChromeProfiles();
      if (profiles && profiles.length > 0) {
        profiles.forEach(name => {
          const span = document.createElement('span');
          span.className = 'p-chip';
          span.textContent = name;
          span.onclick = () => { inp.value = name; inp.focus(); };
          chipBox.appendChild(span);
        });
      }
    }

    document.getElementById('chrome-modal').classList.add('active');
    setTimeout(() => { inp.focus(); inp.select(); }, 150);
  }

  function closeChromeModal() {
    document.getElementById('chrome-modal').classList.remove('active');
  }

  async function launchChromeProfile() {
    const inp = document.getElementById('chrome-prof-input');
    let profName = inp.value.trim().replace(/[\\/:*?"<>|]/g, '');
    if (!profName) profName = "profile01";
    savedChromeProf = profName;
    const port = activeConnectedPort || getActivePort();

    if (window.goLaunchChromeProfile) {
      const res = await window.goLaunchChromeProfile(profName, port);
      if (res.status === "ok") {
        closeChromeModal();
        toast(res.message);
      } else {
        toast(res.message || "Gagal membuka Chrome");
      }
    }
  }

  function updateAutoUI() {
    const el = document.getElementById('auto-toggle');
    if (isAuto) el.classList.add('active');
    else el.classList.remove('active');
    document.getElementById('auto-status-badge').textContent = isAuto ? "Auto-Reconnect: Aktif" : "Auto-Reconnect: Nonaktif";
  }

  function toggleAuto() {
    isAuto = !isAuto;
    updateAutoUI();
    if (window.goSetAutoReconnect) window.goSetAutoReconnect(isAuto);
  }

  function toast(m) {
    const t = document.getElementById('toast');
    t.textContent = m;
    t.classList.add('show');
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(() => t.classList.remove('show'), 3600);
  }

  function handleConnectClick() {
    const u = document.getElementById('user').value.trim();
    const h = document.getElementById('host').value.trim();
    const port = getActivePort();
    if (!u || !h) return toast("Username dan Host wajib diisi!");
    if (isNaN(port) || Number(port) < 1 || Number(port) > 65535) return toast("Port harus antara 1 - 65535!");

    if (savedPass && u === savedUser && h === savedHost) {
      startConnect(u, h, port, savedPass);
    } else {
      openModal(false);
    }
  }

  function openModal(prefill) {
    const u = document.getElementById('user').value.trim(), h = document.getElementById('host').value.trim();
    if (!u || !h) return toast("Username dan Host wajib diisi!");
    document.getElementById('m-target').textContent = "Password untuk " + u + "@" + h;
    const p = document.getElementById('pass');
    p.value = prefill ? savedPass : "";
    document.getElementById('modal').classList.add('active');
    setTimeout(() => p.focus(), 150);
  }

  function closeModal() { document.getElementById('modal').classList.remove('active'); }

  function setLoad(l, labelText) {
    const b = document.getElementById('btn-conn'); b.disabled = l;
    b.innerHTML = l ? '<div class="spinner"></div><span>' + (labelText || 'Menghubungkan...') + '</span>' : '<span>Connect</span>';
  }

  function doConnectFromModal() {
    const u = document.getElementById('user').value.trim();
    const h = document.getElementById('host').value.trim();
    const port = getActivePort();
    const p = document.getElementById('pass').value;
    closeModal();
    startConnect(u, h, port, p);
  }

  function startConnect(u, h, port, p) {
    savedUser = u; savedHost = h; savedPass = p;
    setLoad(true, 'Menghubungkan...');
    window.goStartConnect(u, h, port, p, isAuto);
  }

  window.onConnectResult = (res, u, h, port) => {
    setLoad(false);
    if (res.status === "ok") {
      activeConnectedPort = port;
      pinLat = null;
      pinLon = null;
      targetLat = null;
      targetLon = null;
      pinLabel = "";
      document.getElementById('detail').textContent = u + "@" + h + " • 127.0.0.1:" + port;
      document.getElementById('loc-text').textContent = "Mendeteksi lokasi...";
      resetTrafficChart();
      scheduleDelayedChartFade();
      if (savedTransition === "particles") {
        triggerParticleScatter();
      }
      document.getElementById('v-in').classList.add('hidden');
      document.getElementById('v-ok').classList.remove('hidden');
      startGlobeBackground();
      const pb = document.getElementById('p-box'); pb.classList.remove('animate-check'); void pb.offsetWidth; pb.classList.add('animate-check');
    } else {
      cancelDelayedChartFade();
      toast(res.message || "Gagal terhubung");
      if (res.auth_failed) {
        savedPass = "";
        openModal(false);
      }
    }
  };

  function toInput(r, reconnecting) {
    cancelDelayedChartFade();
    closeChromeModal();
    closeTransitionModal();
    stopGlobeBackground();
    if (savedTransition === "particles") {
      triggerParticleScatter();
    }
    document.getElementById('v-ok').classList.add('hidden');
    document.getElementById('v-in').classList.remove('hidden');
    if (reconnecting) {
      setLoad(true, 'Auto-Reconnect...');
    } else {
      setLoad(false);
    }
    if (r) toast(r);
  }

  function doDisconnect() {
    window.goDisconnectSSH();
    toInput("Koneksi diputuskan", false);
  }

  window.onUnexpectedDisconnect = (r, willAuto) => toInput(r, willAuto);
</script>
</body>
</html>`

func normalizeTransition(t string) string {
	switch strings.TrimSpace(t) {
	case "cube", "stack", "flip", "fold", "warp", "door", "pendulum", "origami",
		"particles", "shred", "vortex", "gravity", "iris":
		return strings.TrimSpace(t)
	default:
		return "cube"
	}
}

func normalizeThemeMode(m string) string {
	switch strings.TrimSpace(strings.ToLower(m)) {
	case "dark", "glass":
		return strings.TrimSpace(strings.ToLower(m))
	default:
		return "light"
	}
}

func normalizeHexColor(c string, fallback string) string {
	clean := strings.TrimSpace(c)
	if matched, _ := regexp.MatchString(`^#[0-9a-fA-F]{6}$`, clean); matched {
		return clean
	}
	return fallback
}

func getConfig() Config {
	data, err := os.ReadFile(ConfigFile)
	if err != nil {
		return Config{
			LocalPort:     "1080",
			ChromeProfile: "profile01",
			Transition:    "cube",
			ThemeMode:     "light",
			AccentColor:   "#2563eb",
			GlobeColor:    "#2563eb",
			ChartColor:    "#3b82f6",
		}
	}
	var cfg Config
	_ = json.Unmarshal(data, &cfg)
	if strings.TrimSpace(cfg.LocalPort) == "" {
		cfg.LocalPort = "1080"
	}
	if strings.TrimSpace(cfg.ChromeProfile) == "" {
		cfg.ChromeProfile = "profile01"
	}
	cfg.Transition = normalizeTransition(cfg.Transition)
	cfg.ThemeMode = normalizeThemeMode(cfg.ThemeMode)
	cfg.AccentColor = normalizeHexColor(cfg.AccentColor, "#2563eb")
	cfg.GlobeColor = normalizeHexColor(cfg.GlobeColor, cfg.AccentColor)
	cfg.ChartColor = normalizeHexColor(cfg.ChartColor, "#3b82f6")
	return cfg
}

func saveConfigFromStruct(cfg Config) {
	if strings.TrimSpace(cfg.LocalPort) == "" {
		cfg.LocalPort = "1080"
	}
	if strings.TrimSpace(cfg.ChromeProfile) == "" {
		cfg.ChromeProfile = "profile01"
	}
	cfg.Transition = normalizeTransition(cfg.Transition)
	cfg.ThemeMode = normalizeThemeMode(cfg.ThemeMode)
	cfg.AccentColor = normalizeHexColor(cfg.AccentColor, "#2563eb")
	cfg.GlobeColor = normalizeHexColor(cfg.GlobeColor, cfg.AccentColor)
	cfg.ChartColor = normalizeHexColor(cfg.ChartColor, "#3b82f6")
	data, _ := json.Marshal(cfg)
	_ = os.WriteFile(ConfigFile, data, 0644)
}

func saveConfig(user, host, localPort, pass string, auto bool, chromeProf string, transition string) {
	prev := getConfig()
	prev.Username = user
	prev.Host = host
	prev.LocalPort = localPort
	prev.Password = pass
	prev.AutoReconnect = auto
	prev.ChromeProfile = chromeProf
	prev.Transition = transition
	saveConfigFromStruct(prev)
}

func getChromeBaseUserDataDir() string {
	localAppData := os.Getenv("LOCALAPPDATA")
	if localAppData == "" {
		home, _ := os.UserHomeDir()
		localAppData = filepath.Join(home, "AppData", "Local")
	}
	return filepath.Join(localAppData, "Google", "Chrome", "User Data")
}

func findChromeExecutable() string {
	candidates := []string{
		filepath.Join(os.Getenv("ProgramFiles"), "Google", "Chrome", "Application", "chrome.exe"),
		filepath.Join(os.Getenv("ProgramFiles(x86)"), "Google", "Chrome", "Application", "chrome.exe"),
		filepath.Join(os.Getenv("LOCALAPPDATA"), "Google", "Chrome", "Application", "chrome.exe"),
	}
	for _, path := range candidates {
		if path != "" {
			if _, err := os.Stat(path); err == nil {
				return path
			}
		}
	}
	if p, err := exec.LookPath("chrome.exe"); err == nil {
		return p
	}
	return ""
}

func listCustomChromeProfiles() []string {
	baseDir := getChromeBaseUserDataDir()
	entries, err := os.ReadDir(baseDir)
	if err != nil {
		return nil
	}
	ignore := map[string]bool{
		"Default": true, "System Profile": true, "Guest Profile": true,
		"Crashpad": true, "ShaderCache": true, "GrShaderCache": true,
		"GraphiteDawnCache": true, "WidevineCdm": true, "ZxcvbnData": true,
		"BrowserMetrics": true, "CertificateRevocation": true, "Crowd Deny": true,
		"FileTypePolicies": true, "FirstPartySetsPreloaded": true, "Hyphenation": true,
		"MEIPreload": true, "OnDeviceHeadSuggestModel": true, "OptimizationHints": true,
		"OriginTrials": true, "PKIMetadata": true, "PrivacySandboxAttestationsPreloaded": true,
		"RecoveryImproved": true, "Safe Browsing": true, "SafetyTips": true,
		"SSLErrorAssistant": true, "Subresource Filter": true, "SwReporter": true,
		"ThirdPartyModuleList64": true, "TLSDeprecationConfig": true, "TrustTokenKeyCommitments": true,
	}

	var result []string
	for _, e := range entries {
		if !e.IsDir() {
			continue
		}
		name := e.Name()
		if ignore[name] || strings.HasPrefix(name, "Profile ") || strings.HasPrefix(name, ".") {
			continue
		}
		if _, err := os.Stat(filepath.Join(baseDir, name, "Local State")); err == nil {
			result = append(result, name)
		} else if _, err := os.Stat(filepath.Join(baseDir, name, "Default")); err == nil {
			result = append(result, name)
		}
	}
	return result
}

func launchChromeWithSocksProfile(profileName, port string) Response {
	reInvalid := regexp.MustCompile(`[\\/:*?"<>|]`)
	cleanName := strings.TrimSpace(reInvalid.ReplaceAllString(profileName, ""))
	if cleanName == "" {
		cleanName = "profile01"
	}
	cleanPort := strings.TrimSpace(port)
	if cleanPort == "" {
		cleanPort = "1080"
	}

	chromeExe := findChromeExecutable()
	if chromeExe == "" {
		return Response{
			Status:  "error",
			Message: "Google Chrome (chrome.exe) tidak ditemukan di PC ini!",
		}
	}

	baseDir := getChromeBaseUserDataDir()
	profileDir := filepath.Join(baseDir, cleanName)
	_ = os.MkdirAll(profileDir, 0755)

	cfg := getConfig()
	saveConfig(cfg.Username, cfg.Host, cfg.LocalPort, cfg.Password, cfg.AutoReconnect, cleanName, cfg.Transition)

	cmd := exec.Command(
		chromeExe,
		"--user-data-dir="+profileDir,
		"--proxy-server=socks5://127.0.0.1:"+cleanPort,
		"--no-first-run",
	)
	if err := cmd.Start(); err != nil {
		return Response{
			Status:  "error",
			Message: "Gagal menjalankan Chrome: " + err.Error(),
		}
	}

	return Response{
		Status:  "ok",
		Message: "Chrome (" + cleanName + ") berjalan di port " + cleanPort,
	}
}

func sendLocationUpdate(loc string, lat, lon float64, shortCity string) {
	if appWindow == nil {
		return
	}
	locJSON, _ := json.Marshal(loc)
	cityJSON, _ := json.Marshal(shortCity)
	script := fmt.Sprintf("window.onServerLocationUpdate(%s,%f,%f,%s)", string(locJSON), lat, lon, string(cityJSON))
	appWindow.Dispatch(func() {
		appWindow.Eval(script)
	})
}

func lookupServerLocation(hostInput string) {
	hostname := strings.TrimSpace(hostInput)
	if h, _, err := net.SplitHostPort(hostname); err == nil {
		hostname = h
	}

	ipAddr := hostname
	if net.ParseIP(hostname) == nil {
		ips, err := net.LookupIP(hostname)
		if err == nil && len(ips) > 0 {
			for _, ip := range ips {
				if v4 := ip.To4(); v4 != nil {
					ipAddr = v4.String()
					break
				}
			}
			if ipAddr == hostname {
				ipAddr = ips[0].String()
			}
		}
	}

	client := &http.Client{Timeout: 6 * time.Second}

	if resp, err := client.Get("https://ipwho.is/" + ipAddr); err == nil {
		defer resp.Body.Close()
		var data struct {
			Success   bool    `json:"success"`
			Country   string  `json:"country"`
			Region    string  `json:"region"`
			City      string  `json:"city"`
			Latitude  float64 `json:"latitude"`
			Longitude float64 `json:"longitude"`
		}
		if json.NewDecoder(resp.Body).Decode(&data) == nil && data.Success && data.Country != "" {
			place := data.City
			if place == "" {
				place = data.Region
			}
			locLabel := data.Country
			if place != "" && !strings.EqualFold(place, data.Country) {
				locLabel = data.Country + " - " + place
			}
			shortPin := place
			if shortPin == "" {
				shortPin = data.Country
			}
			sendLocationUpdate(locLabel, data.Latitude, data.Longitude, shortPin)
			return
		}
	}

	if resp, err := client.Get("http://ip-api.com/json/" + ipAddr + "?fields=status,country,regionName,city,lat,lon"); err == nil {
		defer resp.Body.Close()
		var data struct {
			Status     string  `json:"status"`
			Country    string  `json:"country"`
			RegionName string  `json:"regionName"`
			City       string  `json:"city"`
			Lat        float64 `json:"lat"`
			Lon        float64 `json:"lon"`
		}
		if json.NewDecoder(resp.Body).Decode(&data) == nil && data.Status == "success" && data.Country != "" {
			place := data.City
			if place == "" {
				place = data.RegionName
			}
			locLabel := data.Country
			if place != "" && !strings.EqualFold(place, data.Country) {
				locLabel = data.Country + " - " + place
			}
			shortPin := place
			if shortPin == "" {
				shortPin = data.Country
			}
			sendLocationUpdate(locLabel, data.Lat, data.Lon, shortPin)
			return
		}
	}

	sendLocationUpdate("IP: "+ipAddr, 0, 0, "")
}

func cleanup(isManual bool) {
	mu.Lock()
	defer mu.Unlock()
	isRunning = false
	if isManual {
		manualStop = true
	}
	if listener != nil {
		_ = listener.Close()
		listener = nil
	}
	if sshClient != nil {
		_ = sshClient.Close()
		sshClient = nil
	}
}

func sendConnectResult(res Response, user, host, port string) {
	if appWindow == nil {
		return
	}
	resJSON, _ := json.Marshal(res)
	userJSON, _ := json.Marshal(user)
	hostJSON, _ := json.Marshal(host)
	portJSON, _ := json.Marshal(port)
	script := "window.onConnectResult(" + string(resJSON) + "," + string(userJSON) + "," + string(hostJSON) + "," + string(portJSON) + ")"
	appWindow.Dispatch(func() {
		appWindow.Eval(script)
	})
}

func connectWorker(user, host, localPort, password string, auto bool, isRetry bool) {
	localPort = strings.TrimSpace(localPort)
	if localPort == "" {
		localPort = "1080"
	}

	mu.Lock()
	manualStop = false
	autoReconnect = auto
	lastUser = user
	lastHost = host
	lastPort = localPort
	lastPass = password
	mu.Unlock()

	existingCfg := getConfig()
	saveConfig(user, host, localPort, password, auto, existingCfg.ChromeProfile, existingCfg.Transition)
	cleanup(false)

	target := host
	if !strings.Contains(host, ":") {
		target = host + ":22"
	}

	sshCfg := &ssh.ClientConfig{
		User: user,
		Auth: []ssh.AuthMethod{
			ssh.Password(password),
		},
		HostKeyCallback: ssh.InsecureIgnoreHostKey(),
		Timeout:         10 * time.Second,
	}

	client, err := ssh.Dial("tcp", target, sshCfg)
	if err != nil {
		errMsg := err.Error()
		authErr := strings.Contains(errMsg, "unable to authenticate")
		if authErr {
			saveConfig(user, host, localPort, "", auto, existingCfg.ChromeProfile, existingCfg.Transition)
		}
		if !isRetry || authErr {
			sendConnectResult(Response{
				Status:     "error",
				Message:    "Gagal: " + errMsg,
				AuthFailed: authErr,
			}, user, host, localPort)
		}
		if !authErr {
			triggerAutoReconnectLoop()
		}
		return
	}

	socksConf := &socks5.Config{
		Dial: func(ctx context.Context, network, addr string) (net.Conn, error) {
			rawConn, err := client.Dial(network, addr)
			if err != nil {
				return nil, err
			}
			return &countedConn{Conn: rawConn}, nil
		},
	}
	server, err := socks5.New(socksConf)
	if err != nil {
		_ = client.Close()
		sendConnectResult(Response{Status: "error", Message: "Gagal init SOCKS5: " + err.Error()}, user, host, localPort)
		return
	}

	ln, err := net.Listen("tcp", "127.0.0.1:"+localPort)
	if err != nil {
		_ = client.Close()
		sendConnectResult(Response{Status: "error", Message: "Port " + localPort + " sedang dipakai!"}, user, host, localPort)
		return
	}

	atomic.StoreUint64(&rxBytesTotal, 0)
	atomic.StoreUint64(&txBytesTotal, 0)

	mu.Lock()
	sshClient = client
	listener = ln
	isRunning = true
	mu.Unlock()

	go func() {
		_ = server.Serve(ln)
	}()

	go lookupServerLocation(host)

	go func(c *ssh.Client) {
		ticker := time.NewTicker(1 * time.Second)
		defer ticker.Stop()
		prevRx := atomic.LoadUint64(&rxBytesTotal)
		prevTx := atomic.LoadUint64(&txBytesTotal)

		for range ticker.C {
			mu.Lock()
			active := isRunning && sshClient == c
			mu.Unlock()
			if !active {
				return
			}

			currRx := atomic.LoadUint64(&rxBytesTotal)
			currTx := atomic.LoadUint64(&txBytesTotal)
			dlRate := currRx - prevRx
			ulRate := currTx - prevTx
			prevRx = currRx
			prevTx = currTx

			if appWindow != nil {
				js := fmt.Sprintf("window.onTrafficUpdate(%d,%d)", dlRate, ulRate)
				appWindow.Dispatch(func() {
					appWindow.Eval(js)
				})
			}
		}
	}(client)

	go func(c *ssh.Client) {
		ticker := time.NewTicker(8 * time.Second)
		defer ticker.Stop()
		for range ticker.C {
			mu.Lock()
			active := isRunning && sshClient == c
			shouldAuto := autoReconnect && !manualStop
			mu.Unlock()
			if !active {
				return
			}
			_, _, err := c.SendRequest("keepalive@openssh.com", true, nil)
			if err != nil {
				cleanup(false)
				if appWindow != nil {
					willAutoStr := "false"
					msg := `"Koneksi ke server terputus!"`
					if shouldAuto {
						willAutoStr = "true"
						msg = `"Koneksi terputus, menyambungkan ulang..."`
					}
					appWindow.Dispatch(func() {
						appWindow.Eval("window.onUnexpectedDisconnect(" + msg + "," + willAutoStr + ")")
					})
				}
				triggerAutoReconnectLoop()
				return
			}
		}
	}(client)

	sendConnectResult(Response{Status: "ok"}, user, host, localPort)
}

func triggerAutoReconnectLoop() {
	mu.Lock()
	should := autoReconnect && !manualStop && !isRunning
	u, h, pt, p := lastUser, lastHost, lastPort, lastPass
	mu.Unlock()

	if !should || u == "" || h == "" || p == "" {
		return
	}

	go func() {
		time.Sleep(3 * time.Second)
		mu.Lock()
		stillShould := autoReconnect && !manualStop && !isRunning
		mu.Unlock()
		if stillShould {
			connectWorker(u, h, pt, p, true, true)
		}
	}()
}

func main() {
	w := webview.New(false)
	defer w.Destroy()
	appWindow = w

	w.SetTitle("SSH SOCKS5 Tunnel")
	w.SetSize(WinWidth, WinHeight, webview.HintFixed)

	hwnd := uintptr(w.Window())
	mainHwnd = hwnd
	applyAppIcon(hwnd)
	applySmoothDwmRoundedWindow(hwnd)

	initCfg := getConfig()
	applyWindowBackdropMode(hwnd, initCfg.ThemeMode)

	_ = w.Bind("goGetConfig", func() Config {
		cfg := getConfig()
		mu.Lock()
		autoReconnect = cfg.AutoReconnect
		mu.Unlock()
		return cfg
	})

	_ = w.Bind("goSetWindowBackdrop", func(mode string) {
		applyWindowBackdropMode(mainHwnd, mode)
	})

	_ = w.Bind("goSetAutoReconnect", func(enabled bool) {
		mu.Lock()
		autoReconnect = enabled
		mu.Unlock()
		cfg := getConfig()
		saveConfig(cfg.Username, cfg.Host, cfg.LocalPort, cfg.Password, enabled, cfg.ChromeProfile, cfg.Transition)
	})

	_ = w.Bind("goSetTransition", func(mode string) {
		cfg := getConfig()
		saveConfig(cfg.Username, cfg.Host, cfg.LocalPort, cfg.Password, cfg.AutoReconnect, cfg.ChromeProfile, mode)
	})

	_ = w.Bind("goSetThemeConfig", func(mode, accent, globeCol, chartCol string) {
		cfg := getConfig()
		cfg.ThemeMode = mode
		cfg.AccentColor = accent
		cfg.GlobeColor = globeCol
		cfg.ChartColor = chartCol
		saveConfigFromStruct(cfg)
		applyWindowBackdropMode(mainHwnd, mode)
	})

	_ = w.Bind("goStartConnect", func(user, host, localPort, password string, auto bool) bool {
		go connectWorker(user, host, localPort, password, auto, false)
		return true
	})

	_ = w.Bind("goDisconnectSSH", func() bool {
		go cleanup(true)
		return true
	})

	_ = w.Bind("goListChromeProfiles", func() []string {
		return listCustomChromeProfiles()
	})

	_ = w.Bind("goLaunchChromeProfile", func(profileName, port string) Response {
		return launchChromeWithSocksProfile(profileName, port)
	})

	_ = w.Bind("goDragWindow", func() {
		dragWindow(hwnd)
	})

	_ = w.Bind("goMinimizeWindow", func() {
		minimizeWindow(hwnd)
	})

	_ = w.Bind("goCloseWindow", func() {
		cleanup(true)
		w.Terminate()
	})

	w.SetHtml(htmlUI)
	w.Run()
	cleanup(true)
}
