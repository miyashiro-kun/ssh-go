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
	procDwmSetWindowAttr      = dwmapi.NewProc("DwmSetWindowAttribute")
	procDwmExtendFrameIntoCli = dwmapi.NewProc("DwmExtendFrameIntoClientArea")
)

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

	m := margins{0, 0, 1, 0}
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
    --primary: #2563eb; --primary-h: #1d4ed8; --surface: #ffffff;
    --bg: #f1f5f9; --text: #0f172a; --muted: #64748b;
    --success: #10b981; --danger: #ef4444; --border: #cbd5e1;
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
  }
  .card {
    background: var(--surface);
    width: 100%;
    height: 100%;
    padding: 46px 24px 22px 24px;
    display: flex;
    flex-direction: column;
    justify-content: center;
    position: relative;
    overflow: hidden;
  }

  /* Wireframe Globe Background (aktif saat terkoneksi) */
  #globe-bg {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
    z-index: 1;
    opacity: 0;
    transition: opacity 0.65s ease;
  }
  #globe-bg.active {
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
    background: rgba(248, 250, 252, 0.85); color: var(--muted); display: flex;
    align-items: center; justify-content: center; cursor: pointer;
    backdrop-filter: blur(4px);
    transition: background 0.18s, color 0.18s, transform 0.15s;
  }
  .win-btn:hover { background: #e2e8f0; color: var(--text); }
  .win-btn.close:hover { background: #fee2e2; color: var(--danger); }
  .win-btn:active { transform: scale(0.9); }

  .header { text-align: center; margin-bottom: 16px; width: 100%; }
  .badge { width: 42px; height: 42px; background: #eff6ff; color: var(--primary); border-radius: 14px; display: inline-flex; align-items: center; justify-content: center; margin-bottom: 7px; box-shadow: 0 4px 12px rgba(37,99,235,0.12); transition: transform 0.3s cubic-bezier(0.34,1.56,0.64,1); }
  .badge:hover { transform: scale(1.08) rotate(-4deg); }
  h2 { font-size: 18px; font-weight: 700; }
  .sub { font-size: 12px; color: var(--muted); margin-top: 2px; }

  .field { position: relative; margin-bottom: 13px; width: 100%; }
  .field input, .field select {
    width: 100%; padding: 12px 14px; font-size: 13.5px;
    border: 1.5px solid var(--border); border-radius: 12px;
    outline: none; background: var(--surface); color: var(--text);
    transition: 0.2s;
  }
  .field select {
    appearance: none;
    -webkit-appearance: none;
    padding-right: 34px;
    cursor: pointer;
    font-weight: 600;
    background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='14' height='14' viewBox='0 0 24 24' fill='none' stroke='%2364748b' stroke-width='2.4' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpolyline points='6 9 12 15 18 9'/%3E%3C/svg%3E");
    background-repeat: no-repeat;
    background-position: right 12px center;
  }
  .field input:focus, .field select:focus { border-color: var(--primary); box-shadow: 0 0 0 3px rgba(37,99,235,0.15); }
  .field label { position: absolute; left: 12px; top: 50%; transform: translateY(-50%); background: var(--surface); padding: 0 6px; color: var(--muted); font-size: 13.5px; pointer-events: none; transition: 0.2s; }
  .field input:focus ~ label, .field input:not(:placeholder-shown) ~ label { top: 0; font-size: 11px; font-weight: 600; color: var(--primary); }

  .field.always-float label { top: 0; font-size: 11px; font-weight: 600; color: var(--muted); }
  .field.always-float input:focus ~ label, .field.always-float select:focus ~ label { color: var(--primary); }
  .field input::placeholder { color: #94a3b8; opacity: 1; }

  .action-row { display: flex; align-items: center; gap: 10px; margin-top: 2px; width: 100%; }
  .btn { position: relative; overflow: hidden; flex: 1; padding: 12.5px 14px; border: none; border-radius: 12px; background: var(--primary); color: #fff; font-size: 14px; font-weight: 600; cursor: pointer; box-shadow: 0 4px 14px rgba(37,99,235,0.3); transition: 0.2s; display: flex; align-items: center; justify-content: center; gap: 8px; }
  .btn:hover { background: var(--primary-h); }
  .btn:active { transform: scale(0.98); }
  .btn:disabled { background: #94a3b8; box-shadow: none; cursor: not-allowed; }
  .btn.danger { width: 100%; background: rgba(254, 226, 226, 0.92); color: var(--danger); box-shadow: none; backdrop-filter: blur(4px); }
  .btn.danger:hover { background: #fecaca; }

  .auto-pill {
    display: flex; flex-direction: column; align-items: center; justify-content: center;
    background: #f8fafc; border: 1.5px solid var(--border); border-radius: 12px;
    padding: 5px 10px; cursor: pointer; transition: border-color 0.2s, background 0.2s; min-width: 78px;
  }
  .auto-pill.active { border-color: var(--primary); background: #eff6ff; }
  .auto-label { font-size: 10px; font-weight: 700; color: var(--muted); margin-bottom: 4px; letter-spacing: 0.2px; }
  .auto-pill.active .auto-label { color: var(--primary); }
  .md-switch { position: relative; width: 34px; height: 18px; background: #cbd5e1; border-radius: 20px; transition: background 0.25s; }
  .md-switch::after {
    content: ""; position: absolute; top: 2px; left: 2px; width: 14px; height: 14px;
    background: white; border-radius: 50%; box-shadow: 0 1px 3px rgba(0,0,0,0.25);
    transition: transform 0.25s cubic-bezier(0.34, 1.56, 0.64, 1);
  }
  .auto-pill.active .md-switch { background: var(--primary); }
  .auto-pill.active .md-switch::after { transform: translateX(16px); }

  .edit-pass-link { text-align: right; margin-top: 8px; width: 100%; }
  .edit-pass-link span { font-size: 11.5px; color: var(--muted); cursor: pointer; font-weight: 600; }
  .edit-pass-link span:hover { color: var(--primary); text-decoration: underline; }

  span.ripple { position: absolute; border-radius: 50%; transform: scale(0); animation: ripple 0.6s linear; background: rgba(255,255,255,0.45); pointer-events: none; }
  @keyframes ripple { to { transform: scale(4); opacity: 0; } }

  /* 3D STAGE & 8 MODE TRANSISI HALAMAN */
  .stage-3d {
    position: relative;
    width: 100%;
    perspective: 1050px;
    z-index: 10;
  }
  .view {
    width: 100%;
    backface-visibility: hidden;
    -webkit-backface-visibility: hidden;
    transform-style: preserve-3d;
    will-change: transform, opacity, filter;
    transition: transform 0.58s cubic-bezier(0.22, 1, 0.36, 1), opacity 0.44s ease, filter 0.44s ease;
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
  .card[data-trans="cube"] .view:not(.hidden) { transform: rotateY(0deg) scale(1); filter: none; }
  .card[data-trans="cube"] #v-in.hidden { transform: translateX(-40%) rotateY(-74deg) scale(0.92); transform-origin: right center; }
  .card[data-trans="cube"] #v-ok.hidden { transform: translateX(40%) rotateY(74deg) scale(0.92); transform-origin: left center; }

  /* 2. STACK */
  .card[data-trans="stack"] .view:not(.hidden) { transform: translateY(0) scale(1); filter: none; }
  .card[data-trans="stack"] #v-in.hidden { transform: translateY(-28px) scale(0.89); }
  .card[data-trans="stack"] #v-ok.hidden { transform: translateY(42px) scale(0.94); }

  /* 3. BOOK FLIP */
  .card[data-trans="flip"] .view:not(.hidden) { transform: rotateY(0deg); filter: none; }
  .card[data-trans="flip"] #v-in.hidden { transform: rotateY(-95deg); transform-origin: left center; }
  .card[data-trans="flip"] #v-ok.hidden { transform: rotateY(95deg); transform-origin: left center; }

  /* 4. ACCORDION FOLD */
  .card[data-trans="fold"] .view:not(.hidden) { transform: rotateX(0deg) scaleY(1); filter: none; }
  .card[data-trans="fold"] #v-in.hidden { transform: rotateX(82deg) scaleY(0.35); transform-origin: top center; }
  .card[data-trans="fold"] #v-ok.hidden { transform: rotateX(-82deg) scaleY(0.35); transform-origin: bottom center; }

  /* 5. PORTAL WARP */
  .card[data-trans="warp"] .view:not(.hidden) { transform: scale(1) translateZ(0); filter: blur(0px); }
  .card[data-trans="warp"] #v-in.hidden { transform: scale(1.26) translateZ(80px); filter: blur(6px); }
  .card[data-trans="warp"] #v-ok.hidden { transform: scale(0.68) translateZ(-90px); filter: blur(6px); }

  /* 6. SWIVEL DOOR */
  .card[data-trans="door"] .view:not(.hidden) { transform: rotateY(0deg); filter: none; }
  .card[data-trans="door"] #v-in.hidden { transform: rotateY(88deg); transform-origin: right center; }
  .card[data-trans="door"] #v-ok.hidden { transform: rotateY(-88deg); transform-origin: right center; }

  /* 7. PENDULUM SWING */
  .card[data-trans="pendulum"] .view:not(.hidden) { transform: rotateZ(0deg) translateY(0); filter: none; }
  .card[data-trans="pendulum"] #v-in.hidden { transform: rotateZ(-18deg) translateY(-18px); transform-origin: top center; }
  .card[data-trans="pendulum"] #v-ok.hidden { transform: rotateZ(18deg) translateY(20px); transform-origin: top center; }

  /* 8. ORIGAMI UNFOLD */
  .card[data-trans="origami"] .view:not(.hidden) { transform: rotateX(0deg) rotateY(0deg) scale(1); filter: none; }
  .card[data-trans="origami"] #v-in.hidden { transform: rotateX(55deg) rotateY(-45deg) scale(0.8); transform-origin: center top; }
  .card[data-trans="origami"] #v-ok.hidden { transform: rotateX(-55deg) rotateY(45deg) scale(0.8); transform-origin: center bottom; }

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
  .status-title { font-size: 18px; font-weight: 700; color: var(--success); margin-bottom: 4px; text-shadow: 0 1px 8px rgba(255,255,255,0.9); }
  .pill { display: inline-block; background: rgba(241, 245, 249, 0.9); backdrop-filter: blur(4px); padding: 5px 12px; border-radius: 20px; font-size: 11.5px; font-weight: 600; color: var(--muted); margin-bottom: 5px; max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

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
    background: rgba(239, 246, 255, 0.92);
    backdrop-filter: blur(4px);
    border: 1px solid #dbeafe;
    color: #1e40af;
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

  .auto-badge { display: inline-block; font-size: 10.5px; font-weight: 600; color: var(--primary); margin-bottom: 10px; background: rgba(255,255,255,0.75); padding: 1px 8px; border-radius: 10px; }

  /* Traffic Speed Monitor Card - Muncul 2 detik setelah transisi dengan fade */
  .traffic-card {
    background: rgba(255, 255, 255, 0.86);
    backdrop-filter: blur(6px);
    border: 1px solid rgba(226, 232, 240, 0.9);
    border-radius: 16px;
    padding: 10px 12px 8px 12px;
    margin-bottom: 12px;
    box-shadow: 0 2px 10px rgba(15, 23, 42, 0.04);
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
    background: linear-gradient(90deg, #ef6c57, #8b5cf6, #3b82f6);
  }
  .line-legend-dash {
    width: 14px;
    height: 0;
    border-top: 2px dashed #94a3b8;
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

  .backdrop { position: fixed; inset: 0; background: rgba(15,23,42,0.45); backdrop-filter: blur(4px); display: flex; align-items: center; justify-content: center; opacity: 0; pointer-events: none; transition: 0.25s; z-index: 50; padding: 24px; }
  .backdrop.active { opacity: 1; pointer-events: auto; }
  .dialog { background: var(--surface); width: 100%; max-width: 286px; border-radius: 20px; padding: 20px; box-shadow: 0 20px 35px rgba(0,0,0,0.2); transform: scale(0.88) translateY(10px); transition: 0.28s cubic-bezier(0.34,1.56,0.64,1); }
  .backdrop.active .dialog { transform: scale(1) translateY(0); }
  .m-title { font-size: 16px; font-weight: 700; margin-bottom: 6px; display: flex; align-items: center; gap: 8px; }
  .m-desc { font-size: 12px; color: var(--muted); margin-bottom: 14px; line-height: 1.4; }
  .m-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 10px; }
  .btn-text { background: transparent; border: none; padding: 8px 12px; border-radius: 10px; font-size: 13px; font-weight: 600; color: var(--muted); cursor: pointer; }
  .btn-text:hover { background: #f1f5f9; }
  .btn-sm { padding: 8px 14px; width: auto; flex: none; font-size: 13px; border-radius: 10px; }
  .spinner { width: 16px; height: 16px; border: 2.5px solid rgba(255,255,255,0.35); border-top-color: #fff; border-radius: 50%; animation: spin 0.7s linear infinite; }
  @keyframes spin { to { transform: rotate(360deg); } }

  /* Quick Profile Chips di Modal Chrome */
  .chip-row {
    display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 10px; max-height: 62px; overflow-y: auto;
  }
  .p-chip {
    background: #eff6ff; color: var(--primary); border: 1px solid #bfdbfe;
    padding: 3px 9px; border-radius: 8px; font-size: 11px; font-weight: 600;
    cursor: pointer; transition: 0.15s;
  }
  .p-chip:hover { background: var(--primary); color: #fff; border-color: var(--primary); }
  .proxy-info {
    background: #f8fafc; border: 1px solid #e2e8f0; border-radius: 10px;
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
<div class="card" id="main-card" data-trans="cube">
  <!-- 3D WIREFRAME GLOBE BACKGROUND -->
  <canvas id="globe-bg"></canvas>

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
        <div class="badge"><svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg></div>
        <h2>SSH SOCKS5 Tunnel</h2>
        <div class="sub" id="sub-port">127.0.0.1:1080</div>
      </div>
      <div class="field"><input type="text" id="user" placeholder=" " autocomplete="off"><label>Username</label></div>
      <div class="field"><input type="text" id="host" placeholder=" " autocomplete="off"><label>Host / IP Server</label></div>
      <div class="field always-float">
        <input type="text" id="local-port" inputmode="numeric" placeholder="1080" autocomplete="off" oninput="updateSubtitlePort()">
        <label>Port Lokal (Default 1080)</label>
      </div>
      <div class="field always-float" style="margin-bottom:10px">
        <select id="trans-select" onchange="onTransitionSelectChange()">
          <option value="cube">Cube (Rotasi Kubus 3D)</option>
          <option value="stack">Stack (Tumpukan Kedalaman)</option>
          <option value="flip">Book Flip (Lipatan Buku)</option>
          <option value="fold">Accordion Fold (Lipatan Akordeon)</option>
          <option value="warp">Portal Warp (Terowongan Zoom)</option>
          <option value="door">Swivel Door (Ayunan Pintu 3D)</option>
          <option value="pendulum">Pendulum Swing (Ayunan Bandul)</option>
          <option value="origami">Origami Unfold (Lipatan Origami)</option>
        </select>
        <label>Mode Transisi Halaman</label>
      </div>

      <div class="action-row">
        <sakuga-button id="btn-conn" onclick="handleConnectClick()"><span>Connect</span></sakuga-button>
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
            <span class="line-legend-solid"></span>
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
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="#2563eb" stroke-width="2.2"><circle cx="12" cy="12" r="10"/><circle cx="12" cy="12" r="4"/><line x1="21.17" y1="8" x2="12" y2="8"/><line x1="3.95" y1="6.06" x2="8.54" y2="14"/><line x1="10.88" y1="21.94" x2="15.46" y2="14"/></svg>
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

<script >

function component(fx) {
const { rnd, later, at, esc, squashy, Spring, ticks, wob, lines, burst, shards, puff, sfx, donut, kira } = fx;

class SakugaButton extends fx.Base {
  static delegates = true;
  static observedAttributes = ['disabled'];
  static css = `
    .btn { position: relative; padding: 14px 30px; border: var(--sk-bw) solid var(--sk-btn-line); border-radius: var(--sk-r); background: var(--sk-card); color: var(--sk-ink); font: italic 800 19px/1.1 "Avenir Next", "Nunito", -apple-system, "Segoe UI", system-ui, sans-serif; letter-spacing: -.01em; box-shadow: var(--sk-btn-sh); cursor: pointer; user-select: none; -webkit-user-select: none; touch-action: manipulation; will-change: transform; }
    .btn.alt { border-color: var(--sk-alt-line); box-shadow: var(--sk-alt-sh); }
    .btn.inv { background: var(--sk-ink); color: var(--sk-card); box-shadow: none; }   /* the impact frame */
    .btn:disabled { opacity: .45; cursor: not-allowed; }
    .ok { display: inline-block; width: calc(var(--ok, 0) * 24px); height: 18px; margin-left: calc(var(--ok, 0) * 6px); vertical-align: -2px; overflow: visible; fill: none; stroke: var(--sk-acc); stroke-width: 4.4; stroke-linecap: round; stroke-linejoin: round; transform: scale(var(--ok, 0)); }`;

  get primary() { return this.getAttribute('variant') !== 'secondary'; }
  get disabled() { return this.hasAttribute('disabled'); }
  set disabled(v) { this.toggleAttribute('disabled', !!v); }
  attributeChangedCallback() { if (this.b) this.b.disabled = this.disabled; }

  render() {
    return `<button class="btn${this.primary ? '' : ' alt'}" type="button" part="button"${this.disabled ? ' disabled' : ''}><slot>${this.primary ? 'Confirm' : 'Cancel'}</slot>`
      + (this.primary ? '<svg class="ok" viewBox="0 0 24 18" aria-hidden="true"><path d="M3 9.5l6 6L21 2.5"/></svg>' : '') + '</button>';
  }
  setup() {
    const b = this.b = this.$('.btn');
    this.ok = new Spring(0, 420, 14); this.seq = 0;
    if (!this.primary) {
      this.sq = squashy(b, { low: 0.72, wide: 0.3 });
      b.addEventListener('click', () => { this.sq.s.x = Math.min(this.sq.s.x, 0.8); this.sq.s.v += 4; const c = at(b, 1, 0); ticks(c.x - 8, c.y - 4, { dir: -1.05, n: 3, r: 5, len: 17, fan: 0.36, life: 0.5 }); });
    } else {
      this.sq = squashy(b, { low: 0.5, wide: 0.24 }); this.back = this.backLayer();
      b.addEventListener('pointerdown', () => { if (b.disabled) return; const c = at(b); ticks(c.x, c.y - c.h / 2 - 6, { dir: -Math.PI / 2, n: 3, r: 4, len: 14, fan: 0.5 }); wob(c.x - c.w / 2 - 6, c.y, { dir: -1, r: 10, life: 0.3 }); wob(c.x + c.w / 2 + 6, c.y, { dir: 1, r: 10, life: 0.3 }); lines(c.x, c.y + c.h / 2 + 10, { n: 3, dir: 0, len: 16, spread: 0.1, life: 0.25 }); });
      b.addEventListener('click', () => this.impact());
    }
    b.addEventListener('click', () => { if (this.getAttribute('type') === 'submit') this.closest('form')?.requestSubmit(); });
  }
  // the impact: what a click does. You can call it yourself.
  impact() {
    const b = this.b, sq = this.sq, c = at(b), n = ++this.seq; this.ok.to = 0; this.ok.x = 0;
    sq.s.x = Math.min(sq.s.x, 0.6); sq.pop.x = 1.24; sq.tilt.x = -5; b.classList.add('inv'); later(190, () => b.classList.remove('inv'));
    burst(c.x, c.y, { r: 98, spikes: 17, life: 0.48, layer: this.back }); shards(c.x, c.y, { n: 11, speed: 260, size: 9, life: 0.95, arc: 6.28, grav: 300 });
      for (const [dx, dy] of [[-1, -0.5], [1, -1], [-1, 0.9], [1, 1]]) puff(c.x + dx * (c.w / 2 + 6), c.y + dy * 26, { size: rnd(12, 16), n: 5, vx: dx * 46, vy: dy * 30 - 6, life: rnd(0.75, 1.05) });
      sfx('don', c.x + 10, c.y - 84, { size: 176, rot: -0.12, life: 1.05 }); ticks(c.x - 96, c.y - 70, { dir: -2.4, n: 2, r: 4, len: 22, life: 0.45 }); ticks(c.x + 110, c.y - 60, { dir: -0.7, n: 2, r: 4, len: 22, life: 0.45 });
    later(200, () => { if (n !== this.seq) return; sq.s.x = 1.22; wob(c.x - c.w / 2 - 8, c.y, { dir: -1 }); wob(c.x + c.w / 2 + 8, c.y, { dir: 1 });
      donut(c.x + 6, c.y - 44, { r: 30, vx: 22, vy: -52, life: 1.25 }); later(90, () => donut(c.x + 54, c.y - 50, { r: 18, vx: 34, vy: -40, life: 1.1 })); later(170, () => donut(c.x + 86, c.y - 46, { r: 10, vx: 40, vy: -30, life: 0.95 }));
        shards(c.x - 30, c.y + 30, { n: 2, speed: 20, size: 6, dir: Math.PI / 2, arc: 1, grav: 380 }); shards(c.x + 34, c.y + 30, { n: 2, speed: 20, size: 6, dir: Math.PI / 2, arc: 1, grav: 380 }); });
  }
  // a check lands on the button with a glint, and goes after a while. hold is how long it stays, in seconds.
  done(hold = 1.8) {
    if (!this.primary || !this.b) return; const n = this.seq; this.ok.to = 1; const q = at(this.b, 1, 0);
    kira(q.x - 16, q.y + 2, { r: 15, life: 1 }); ticks(q.x - 2, q.y - 12, { dir: -0.8, n: 2, r: 6, len: 12 });
    if (hold > 0) later(hold * 1000, () => { if (n === this.seq) this.ok.to = 0; });
  }
  frame(dt) { this.sq.step(dt); if (this.primary) this.b.style.setProperty('--ok', Math.max(0, this.ok.step(dt)).toFixed(3)); }
}
fx.define('sakuga-button', SakugaButton);
}

// >>> sakuga core (copied from core.js by tools/build.mjs: edit core.js, not this block)
// Sakuga VFX core: springs, the effects layer and the lettering, shared by every component.
// Each component file carries a copy of this between its core markers, so any one file works on its own. The first one loaded
// sets window.SakugaFX and the others use it. Edit this file, then run `node tools/build.mjs` to stamp it into the components.
(() => {
'use strict';
if (window.SakugaFX) return;
const TAU = Math.PI * 2;
const clamp = (v, a = 0, b = 1) => Math.min(b, Math.max(a, v));
const lerp = (a, b, t) => a + (b - a) * t;
const rnd = (a = 1, b) => (b === undefined ? Math.random() * a : a + Math.random() * (b - a));
const out = (t) => 1 - (1 - t) ** 3, inn = (t) => t * t * t, back = (t) => 1 + 2.70158 * (t - 1) ** 3 + 1.70158 * (t - 1) ** 2;

// A spring: the thing that makes a control overshoot and settle instead of stopping dead.
class Spring {
  constructor(x = 0, k = 300, d = 20) { this.x = x; this.v = 0; this.to = x; this.k = k; this.d = d; }
  step(dt) { if (!(dt > 0)) return this.x; for (let n = Math.ceil(dt / 0.008), h = dt / n; n--;) { this.v += (-this.k * (this.x - this.to) - this.d * this.v) * h; this.x += this.v * h; } return this.x; }
}

// ───────── the palette ─────────
// P is for the effects; the CSS variables below are for the controls.
const P = { fill: '#ffffff', shade: '#b8b3ff', line: '#5a4fd8', accent: '#ff5fa8', ink: '#1d1a4a', sfx: ['#1d1a4a', '#ffffff'] };
const VARS = '--sk-card:#fff;--sk-ink:#1d1a4a;--sk-dim:#8580b0;--sk-soft:#b8b3ff;--sk-pri:#8f8df7;--sk-pri-ink:#1d1a4a;--sk-acc:#ff5fa8;--sk-track:#c9cbe0;--sk-r:15px;--sk-bw:3.2px;--sk-sh:6px 7px 0 var(--sk-soft);--sk-btn-sh:var(--sk-sh);--sk-btn-line:var(--sk-ink);--sk-alt-sh:var(--sk-sh);--sk-alt-line:var(--sk-ink);--sk-tick:var(--sk-ink);--sk-fill:var(--sk-acc);--sk-on-pri:#fff;';
// :where() keeps these at no specificity, so a page's own :root { --sk-acc: ... } wins.
const pageCss = `:where(:root){${VARS}}
canvas.sakuga-fx{position:fixed;inset:0;width:100vw;height:100vh;pointer-events:none;z-index:2147483000}`;
document.head.append(Object.assign(document.createElement('style'), { textContent: pageCss }));

const reduce = matchMedia('(prefers-reduced-motion: reduce)');
let calm = reduce.matches; reduce.addEventListener?.('change', (e) => { calm = e.matches; });

// ───────── layers ─────────
// The front layer is one fixed canvas over the whole page. A component can also have a back layer: a canvas inside it, behind the control.
// Effects are placed in page coordinates, so they scroll with their control.
let g = null, dpr = 1;
const front = { c: null, g: null, live: [], dirty: false }, layers = [front];
function ensureFront() {
  if (front.c || !document.body) return;
  front.c = Object.assign(document.createElement('canvas'), { className: 'sakuga-fx' }); front.c.setAttribute('aria-hidden', 'true');
  document.body.append(front.c); front.g = front.c.getContext('2d'); size();
}
function size() { dpr = Math.min(2.5, devicePixelRatio || 1); if (front.c) { front.c.width = innerWidth * dpr; front.c.height = innerHeight * dpr; } }
addEventListener('resize', size);
function backLayer(canvas) { const L = { c: canvas, g: canvas.getContext('2d'), live: [], dirty: false }; layers.push(L); return L; }
const add = (life, draw, L) => { const p = { t: 0, life, draw }; if (!calm) { L = L || front; if (L === front) ensureFront(); L.live.push(p); start(); } return p; };
// an effect with no end: it draws every frame until its handle is marked dead. layer puts it on a component's back layer.
const persist = (draw, layer) => add(Infinity, draw, layer);
function tick(dt) {
  for (const L of layers) {
    if (!L.c || (!L.live.length && !L.dirty)) continue;
    let ox = scrollX, oy = scrollY;
    if (L !== front) {   // a back layer: keep its pixels matched to where it sits
      if (!L.c.isConnected) { L.live = []; L.dirty = false; continue; }
      const r = L.c.getBoundingClientRect(), w = Math.round(r.width * dpr), h = Math.round(r.height * dpr);
      if (L.c.width !== w) L.c.width = w; if (L.c.height !== h) L.c.height = h; ox += r.left; oy += r.top;
    }
    g = L.g; g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, L.c.width / dpr, L.c.height / dpr);
    g.translate(-ox, -oy); g.lineJoin = g.lineCap = 'round';
    L.live = L.live.filter((p) => !p.dead && (p.t += dt) < p.life);
    for (const p of L.live) { g.save(); p.draw(p.t / p.life, p.t, dt); g.restore(); }
    L.dirty = L.live.length > 0;
  }
}

// ───────── the clock ─────────
// One loop for every component. later() runs on this clock, not on setTimeout, so a film can step it a frame at a time.
let now = 0, last = 0, running = false;
const frames = new Set(), timers = [];
const later = (ms, f) => { timers.push({ at: now + ms / 1000, f }); start(); };
function advance(dt) {
  now += dt;
  const due = timers.filter((q) => q.at <= now).sort((a, b) => a.at - b.at); if (due.length) for (const q of due) timers.splice(timers.indexOf(q), 1);
  for (const q of due) q.f();
  for (const f of frames) f(dt);
  tick(dt);
}
function loop(ms) {
  if (!running) return;
  const dt = clamp((ms - last) / 1000, 0, 0.034); last = ms;   // a frame's timestamp can be earlier than the moment the loop started
  if (!api.paused) advance(dt);
  if (!frames.size && !timers.length && layers.every((L) => !L.live.length && !L.dirty)) { running = false; return; }
  requestAnimationFrame(loop);
}
function start() { if (running) return; running = true; last = performance.now(); requestAnimationFrame(loop); }

// ───────── the effects ─────────
// circles drawn as one shape: outline, shadow tone, then the light side slid up and to the left
function blob(cs, lw = 1.5, _, { lx = -1, arcs = false, deep = 1 } = {}) {
  const u = new Path2D(); for (const [x, y, r] of cs) if (r > 0.3) { u.moveTo(x + r, y); u.arc(x, y, r, 0, TAU); }
  g.save(); g.lineWidth = lw * 2; g.strokeStyle = P.line; g.stroke(u); g.restore();
  g.save(); g.clip(u); g.fillStyle = P.shade; g.fillRect(-1e4, -1e4, 2e4, 2e4); const r = cs[0] ? cs[0][2] : 8;
  g.save(); g.translate(lx * r * 0.2 * deep, -r * 0.26 * deep); g.fillStyle = P.fill; g.fill(u); g.restore();
  if (arcs) { g.strokeStyle = P.line; g.lineWidth = lw * 0.75; g.beginPath(); for (const [x, y, rr] of cs) if (rr > 3) { g.moveTo(x + Math.cos(-2.7) * rr, y + Math.sin(-2.7) * rr); g.arc(x, y, rr, -2.7, -0.5); } g.stroke(); }   // the cumulus lines inside the cloud
  g.restore();
}
function shape(path, lw = 1.5, off = 3, fill = P.fill) {
  g.save(); g.lineWidth = lw * 2; g.strokeStyle = P.line; g.stroke(path); g.restore();
  g.save(); g.clip(path); g.fillStyle = P.shade; g.fillRect(-1e4, -1e4, 2e4, 2e4); g.translate(-off * 0.7, -off); g.fillStyle = fill; g.fill(path); g.restore();
}
// a puff of smoke: lobes swell out with a little overshoot, roll, and shrink away
function puff(x, y, { n = 5, size = 13, vx = 0, vy = -18, life = 0.8, spread = 1 } = {}) {
  const lobes = Array.from({ length: n }, (_, i) => ({ a: (i / n) * TAU + rnd(0.6), d: rnd(0.25, 0.9) * size * spread, r: rnd(0.55, 1) * size, ph: rnd(TAU), sp: rnd(0.6, 1.3) }));
  lobes.unshift({ a: 0, d: 0, r: size, ph: 0, sp: 1 });
  add(life, (k, t) => {
    const grow = back(clamp(t / 0.22)), die = 1 - inn(clamp((k - 0.55) / 0.45)), px = x + vx * out(k) * life, py = y + vy * out(k) * life;
    blob(lobes.map((l) => [px + Math.cos(l.a + t * 0.9 * l.sp) * l.d * (0.5 + out(k) * 0.9), py + Math.sin(l.a + t * 0.9 * l.sp) * l.d * (0.5 + out(k) * 0.9) - out(k) * 5 * l.sp, l.r * grow * die * (1 + Math.sin(t * 9 + l.ph) * 0.05)]), 1.5, true, { lx: 0.5, arcs: size > 6.5, deep: 1.5 });
  });
}
// the impact: pink needles, a star in the shadow tone, and a white star on top; it leaves by its points thinning to nothing
function burst(x, y, { r = 44, spikes = 13, life = 0.34, layer } = {}) {
  const j = Array.from({ length: spikes * 2 }, (_, i) => (i % 2 ? rnd(0.34, 0.5) : rnd(0.75, 1.15))), rot = rnd(TAU), pins = Array.from({ length: 8 }, (_, i) => ({ a: i / 8 * TAU + rnd(0.5), l: rnd(1.25, 1.75), w: rnd(0.03, 0.055) }));
  const star = (R, turn, inner = 1) => { const p = new Path2D(); j.forEach((m, i) => { const a = rot + turn + (i / j.length) * TAU, rr = R * (i % 2 ? m * inner : m); p[i ? 'lineTo' : 'moveTo'](x + Math.cos(a) * rr, y + Math.sin(a) * rr); }); p.closePath(); return p; };
  add(life, (k) => {
    const R = r * out(clamp(k / 0.3)), hollow = 1 + inn(clamp((k - 0.35) / 0.65)) * 1.3, r0 = R * 0.6 * Math.min(1.9, hollow);
    g.save(); g.fillStyle = P.accent; g.beginPath(); for (const n of pins) { const l = R * n.l; if (l <= r0) continue; g.moveTo(x + Math.cos(n.a - n.w) * r0, y + Math.sin(n.a - n.w) * r0); g.lineTo(x + Math.cos(n.a) * l, y + Math.sin(n.a) * l); g.lineTo(x + Math.cos(n.a + n.w) * r0, y + Math.sin(n.a + n.w) * r0); } g.fill(); g.restore();
    const big = star(R * 1.16, 0.19, hollow); g.save(); g.fillStyle = P.shade; g.fill(big); g.strokeStyle = P.line; g.lineWidth = 1.2; g.stroke(big); g.restore();
    shape(star(R * 0.84, 0, hollow), 1.4, 3);
  }, layer);
}
// chips of crystal: long facets with one edge line, tumbling and falling
function shards(x, y, { n = 7, speed = 190, size = 5, life = 0.75, dir = -Math.PI / 2, arc = Math.PI, grav = 420 } = {}) {
  for (let i = 0; i < n; i++) {
    const a = dir + rnd(-arc, arc) / 2, v = speed * rnd(0.5, 1.15), s = size * rnd(0.6, 1.4), spin = rnd(-7, 7), pts = [[-1.4, 0.1], [-0.6, -0.7], [1.2, -0.45], [1.5, 0.15], [0.4, 0.75]].map(([px, py]) => [px * rnd(0.8, 1.2), py * rnd(0.8, 1.2)]);
    add(life * rnd(0.7, 1), (k, t) => {
      const px = x + Math.cos(a) * v * t, py = y + Math.sin(a) * v * t + grav * t * t, sc = s * (1 - inn(clamp((k - 0.6) / 0.4)));
      g.translate(px, py); g.rotate(spin * t + a); const p = new Path2D(); pts.forEach(([u, w], q) => p[q ? 'lineTo' : 'moveTo'](u * sc, w * sc)); p.closePath(); shape(p, 1.1, sc * 0.45, P.fill);
      if (sc > 2.5) { g.strokeStyle = P.line; g.lineWidth = 0.9; g.beginPath(); g.moveTo(pts[1][0] * sc, pts[1][1] * sc); g.lineTo(pts[4][0] * sc, pts[4][1] * sc); g.stroke(); }
    });
  }
}
function ring(x, y, { rx = 40, ry = 12, life = 0.5, w = 5 } = {}) {
  add(life, (k) => { const s = out(k), lw = w * (1 - k); g.beginPath(); g.ellipse(x, y, rx * (0.3 + s), ry * (0.3 + s), 0, 0, TAU); g.strokeStyle = P.line; g.lineWidth = lw + 2.4; g.stroke(); g.strokeStyle = P.fill; g.lineWidth = lw; if (lw > 0.3) g.stroke(); });
}
// a splash crown: tongues of water rise out of a line and fall back with foam on their tips, drops fly
function splash(x, y, { w = 34, h = 26, life = 0.7 } = {}) {
  const n = 7, ts = Array.from({ length: n }, (_, i) => ({ u: i / (n - 1) - 0.5, h: h * rnd(0.55, 1.1) * (1 - Math.abs(i / (n - 1) - 0.5) * 0.7), lean: rnd(-0.4, 0.4), d: rnd(0, 0.14) }));
  add(life, (k) => {
    const p = new Path2D(), tips = []; p.moveTo(x - w * 0.62, y);
    ts.forEach((s) => { const kk = clamp((k - s.d) / 0.8), up = Math.sin(kk * Math.PI) * s.h * (1 - kk * 0.25), bx = x + s.u * w, half = w / n * 0.62, tx = bx + (s.u * 1.6 + s.lean) * up * 0.5; tips.push([tx, y - up, up]); p.quadraticCurveTo(bx - half, y - up * 0.25, tx, y - up); p.quadraticCurveTo(bx + half * 0.5, y - up * 0.3, bx + half, y); });
    p.lineTo(x + w * 0.62, y); p.closePath();
    g.save(); g.lineWidth = 2.8; g.strokeStyle = P.line; g.stroke(p); g.restore(); g.fillStyle = P.shade; g.fill(p);
    g.save(); g.clip(p); g.fillStyle = P.fill; for (const [tx, ty, up] of tips) if (up > 4) { g.beginPath(); g.ellipse(tx, ty + up * 0.2, up * 0.2 + 1.4, up * 0.34, 0, 0, TAU); g.fill(); } g.restore();
  });
  for (let i = 0; i < 7; i++) { const a = -Math.PI / 2 + rnd(-1.1, 1.1), v = rnd(100, 210), r0 = rnd(2, 4);   // drops are teardrops, pointed the way they came from
    add(life * rnd(0.8, 1.15), (k, t) => { const px = x + Math.cos(a) * v * t, py = y - 6 + Math.sin(a) * v * t + 520 * t * t, r = r0 * (1 - inn(clamp((k - 0.6) / 0.4))), ang = Math.atan2(Math.sin(a) * v + 1040 * t, Math.cos(a) * v), d = new Path2D();
      g.translate(px, py); g.rotate(ang); d.moveTo(-r * 2.6, 0); d.quadraticCurveTo(-r * 0.6, -r * 1.05, r * 0.5, -r * 0.9); d.arc(r * 0.4, 0, r * 0.95, -1.4, 1.4); d.quadraticCurveTo(-r * 0.6, r * 1.05, -r * 2.6, 0); if (r > 0.5) shape(d, 1, r * 0.5); }); }
}
// a slash: a crescent whose head races ahead and whose tail catches up
function slash(x, y, { len = 110, ang = -0.5, life = 0.42, thick = 15, col } = {}) {
  const R = len * 0.9, cx = x - Math.cos(ang - Math.PI / 2) * R * 0.86, cy = y - Math.sin(ang - Math.PI / 2) * R * 0.86, a0 = ang - Math.PI / 2 - 0.62, sweep = 1.24, c = col || P.accent;
  add(life, (k) => {
    const head = out(clamp(k / 0.42)), tail = inn(clamp((k - 0.22) / 0.78)); if (head - tail < 0.01) return;
    const cres = (T) => { const p = new Path2D(), N = 26; for (let i = 0; i <= N; i++) { const u = lerp(tail, head, i / N), a = a0 + sweep * u; p[i ? 'lineTo' : 'moveTo'](cx + Math.cos(a) * R, cy + Math.sin(a) * R); } for (let i = N; i >= 0; i--) { const q = i / N, u = lerp(tail, head, q), a = a0 + sweep * u, rr = R - T * Math.sin(q * Math.PI) ** 0.7; p.lineTo(cx + Math.cos(a) * rr, cy + Math.sin(a) * rr); } p.closePath(); return p; };
    g.save(); g.fillStyle = c; g.fill(cres(thick)); g.restore(); g.fillStyle = P.fill; g.fill(cres(thick * 0.42));
    g.strokeStyle = P.line; g.lineWidth = 1.3; g.stroke(cres(thick));
  });
}
// speed lines: strokes that shoot out one way and thin away
function lines(x, y, { n = 7, dir = Math.PI, len = 46, spread = 26, life = 0.3 } = {}) {
  for (let i = 0; i < n; i++) { const o = rnd(-spread, spread), l = len * rnd(0.5, 1.3), d = rnd(0, 0.25), w = rnd(1, 2.6); add(life, (k) => { const kk = clamp((k - d) / (1 - d)), a = out(kk), b = inn(kk), px = x - Math.sin(dir) * o, py = y + Math.cos(dir) * o; g.strokeStyle = P.line; g.lineWidth = w * (1 - b); g.beginPath(); g.moveTo(px + Math.cos(dir) * l * b * 1.4, py + Math.sin(dir) * l * b * 1.4); g.lineTo(px + Math.cos(dir) * l * (0.2 + a * 1.2), py + Math.sin(dir) * l * (0.2 + a * 1.2)); if (kk > 0) g.stroke(); }); }
}
// accent ticks: little wedges that point at something and fly off it
function ticks(x, y, { n = 3, r = 16, len = 9, dir = -0.9, life = 0.4, fan = 0.42 } = {}) {
  add(life, (k) => { const a = out(clamp(k / 0.5)), b = inn(clamp((k - 0.4) / 0.6)); g.save(); g.fillStyle = P.accent; g.beginPath();
    for (let i = 0; i < n; i++) { const an = dir + (i - (n - 1) / 2) * fan, r0 = r + len * b * 1.25, r1 = r + len * a * 1.25, hw = 0.07 + 2.2 / (r1 + 8); if (r1 - r0 < 0.6) continue; g.moveTo(x + Math.cos(an) * r0, y + Math.sin(an) * r0); g.lineTo(x + Math.cos(an - hw) * r1, y + Math.sin(an - hw) * r1); g.lineTo(x + Math.cos(an + hw) * r1, y + Math.sin(an + hw) * r1); g.closePath(); }
    g.fill(); g.restore(); });
}
// a smoke ring: a lumpy hoop that drifts off and shrinks
function donut(x, y, { r = 20, vx = 30, vy = -50, life = 1, tilt = -0.25 } = {}) {
  const ph = rnd(TAU);
  add(life, (k, t) => { const s = back(clamp(t / 0.22)) * (1 - inn(clamp((k - 0.6) / 0.4))), px = x + vx * out(k) * life, py = y + vy * out(k) * life, hole = 0.42 + 0.22 * k, p = new Path2D(); if (s < 0.03) return;
    for (const [m, bump] of [[1, 0.09], [hole, 0.05]]) for (let i = 0; i <= 48; i++) { const a = i / 48 * TAU, rr = r * s * m * (1 + bump * Math.sin(a * 9 + ph + t * 2)), ex = Math.cos(a) * rr, ey = Math.sin(a) * rr * 0.52; p[i ? 'lineTo' : 'moveTo'](px + ex * Math.cos(tilt) - ey * Math.sin(tilt), py + ex * Math.sin(tilt) + ey * Math.cos(tilt)); }
    g.save(); g.lineWidth = 3; g.strokeStyle = P.line; g.stroke(p); g.restore(); g.save(); g.clip(p, 'evenodd'); g.fillStyle = P.shade; g.fillRect(-1e4, -1e4, 2e4, 2e4); g.translate(r * 0.06, -r * 0.2); g.fillStyle = P.fill; g.fill(p, 'evenodd'); g.restore(); });
}
// wobble marks: the two little arcs beside something that has just stopped
function wob(x, y, { dir = 1, r = 16, life = 0.45 } = {}) {
  add(life, (k) => { g.strokeStyle = P.line; g.lineWidth = 2.2 * (1 - k); if (g.lineWidth < 0.2) return; g.beginPath(); for (const d of [0, 7]) { const rr = r + d + out(k) * 8, c = dir > 0 ? 0 : Math.PI; g.moveTo(x - dir * r + Math.cos(c - 0.45) * rr, y + Math.sin(c - 0.45) * rr); g.arc(x - dir * r, y, rr, c - 0.45, c + 0.45); } g.stroke(); });
}
// a glint: a four-pointed sparkle that opens and closes
function kira(x, y, { r = 9, life = 0.6, col } = {}) {
  add(life, (k, t) => { const s = r * Math.sin(k * Math.PI) ** 0.6, q = s * 0.16, p = new Path2D(); g.translate(x, y); g.rotate(Math.sin(t * 3) * 0.2); p.moveTo(0, -s); p.quadraticCurveTo(q, -q, s * 0.7, 0); p.quadraticCurveTo(q, q, 0, s); p.quadraticCurveTo(-q, q, -s * 0.7, 0); p.quadraticCurveTo(-q, -q, 0, -s);
    g.save(); g.fillStyle = col || P.fill; g.fill(p); g.restore(); g.strokeStyle = P.accent; g.lineWidth = 2; g.stroke(p); });
}

// ───────── the lettering ─────────
// Six sound-effect words, painted with GPT Image and traced into paths by tools/trace.py: [width, height, path].
// >>> words (written by tools/trace.py)
const WORDS = {"don":[520,297,"M3 290C4 287 6 283 7 281C9 277 18 252 19 248C20 246 19 246 15 250C13 253 11 255 11 254C12 253 15 242 19 230C24 218 30 195 34 180C38 165 43 144 46 133C49 122 51 113 51 113C50 113 50 110 51 107C52 104 52 98 52 94C53 86 57 69 63 54C69 41 69 40 70 41C71 42 72 42 74 40L76 38L75 40C75 43 76 42 85 34C90 28 94 24 95 24C95 24 94 27 92 30C87 40 88 40 100 28C106 22 111 18 111 18C111 18 110 20 109 22C107 28 108 28 114 23C123 15 124 15 122 19C120 21 120 22 121 21C124 20 132 14 136 10C141 5 141 5 136 14C132 23 132 23 135 23C136 22 136 22 135 24C133 29 131 36 132 36C132 36 133 35 135 34C136 32 138 31 138 31C138 31 136 39 132 48C123 71 97 147 98 148C98 148 101 147 105 145C108 144 116 141 122 138C128 136 141 131 150 128C179 117 232 98 234 98C235 98 233 101 229 104C226 108 223 111 223 111C224 111 222 114 219 117C213 124 213 124 216 123C218 123 218 124 214 128C209 133 205 139 204 142C203 143 203 143 205 142C208 140 208 141 204 147C201 150 200 152 201 152C204 151 203 152 197 159C193 163 192 166 194 166C196 166 192 169 182 173C176 175 172 177 170 176C169 176 166 177 163 178C157 180 144 185 143 185C143 185 143 184 144 184C144 183 144 183 143 183C142 183 137 185 132 186C122 189 99 198 90 201L85 204L80 216C73 232 61 258 59 261C57 263 57 263 58 258L58 252L55 255C54 256 52 259 51 260C50 261 49 262 50 261C51 258 48 261 43 267C37 274 36 274 39 268C40 265 41 262 41 262C41 261 36 266 29 273C23 280 18 285 17 285C17 284 18 282 19 279C23 271 22 272 14 281C10 286 5 291 4 292L1 296L3 290ZM223 274C222 274 221 273 220 273C219 273 218 272 218 271C218 266 214 260 212 260C211 261 210 260 210 258C208 251 208 247 208 247C208 246 208 246 207 246C207 246 206 243 207 239C207 234 207 232 206 232C205 233 205 232 206 227C207 225 210 222 214 218C222 213 223 212 220 217C218 221 220 220 233 211C244 203 247 201 243 205C242 207 241 208 241 208C242 210 296 172 333 144C343 137 352 131 353 130C356 129 382 110 397 98C403 94 408 90 408 90C408 91 403 99 397 107C393 112 393 116 396 111C397 111 398 110 398 110C398 111 394 116 390 122C379 135 379 136 382 134C384 133 384 133 383 134C379 140 373 148 372 149C371 151 371 151 381 143C385 140 388 138 389 138C389 138 386 142 382 147C378 151 375 155 375 156C377 158 353 182 344 189C342 191 332 199 323 206C304 222 280 241 277 242C276 242 273 244 269 247C259 255 226 276 225 276C225 276 224 275 223 274ZM373 264C372 264 372 263 372 262C372 261 371 259 370 259C369 257 369 257 370 252C373 244 372 243 370 246C366 249 366 248 369 243C373 237 378 226 378 225C378 222 386 217 398 211C411 204 415 202 413 204C412 205 412 206 412 207C413 207 429 203 432 202C434 201 435 200 429 212C425 222 425 222 432 217C436 214 436 214 428 226C424 231 420 238 418 242L414 249L403 255C397 258 391 261 389 263C384 266 384 266 385 263C385 261 383 261 378 264C375 265 374 265 373 264ZM392 199C392 196 438 54 441 46C444 41 453 28 458 23C463 18 463 18 462 21C461 23 460 25 459 27L458 29L461 27C462 26 467 22 470 19C477 13 477 13 473 21C471 24 470 27 470 27C471 27 476 24 483 20C496 12 497 11 495 14C491 17 494 16 505 9C512 5 517 2 517 2C518 2 515 6 512 10C507 17 500 29 502 29C502 29 504 28 506 26C509 25 511 23 512 23C514 22 514 21 507 32C499 44 497 49 502 44C505 41 504 44 498 55C488 70 483 79 477 92C473 98 470 103 470 104C467 107 455 132 456 131C460 128 459 131 450 145C446 153 438 166 434 174C425 190 425 191 426 184L426 179L420 184C416 188 412 191 411 193C409 196 408 194 410 189C411 185 410 185 405 191C403 193 401 195 401 194C402 191 401 192 396 196C394 199 392 200 392 199ZM226 147C228 140 228 140 226 141C225 141 225 140 227 136C232 128 235 122 234 121C234 120 235 118 237 115C245 103 245 103 242 104C241 105 241 104 244 102C250 96 260 88 264 87C268 86 282 87 281 88C281 89 283 89 285 89C287 89 289 90 289 90C289 91 294 92 299 94C304 95 309 96 309 97C310 98 319 102 325 102C331 103 331 103 326 108C325 110 323 113 323 113C323 114 320 118 316 121C312 125 309 129 309 129C310 129 307 132 304 136L299 142L290 142C279 141 265 142 245 148C235 150 226 152 225 153L223 153L226 147ZM133 121C133 103 157 28 160 39C160 41 161 41 166 35C173 28 174 28 173 32C171 36 172 36 180 32C184 30 188 28 188 29C189 29 192 28 195 26C201 22 202 22 199 29C197 31 196 36 195 39C192 46 167 99 165 101C164 102 164 102 164 100C164 99 163 100 158 104C153 109 153 109 153 107L153 104L149 107C147 108 143 112 139 116C136 120 133 122 133 121ZM180 104C180 97 192 64 203 43C210 29 220 16 218 22L218 25L225 21C231 16 233 15 231 18C226 25 230 23 245 13C251 10 255 7 255 8C255 8 253 12 251 15C246 22 245 25 248 22C251 20 250 22 246 30C241 38 240 39 243 38C245 37 245 36 228 62C212 85 208 91 209 87C209 85 208 84 207 86C206 86 204 88 202 90L198 93L199 90C200 87 198 88 188 98C184 102 180 105 180 104Z"],"gogo":[520,288,"M1 284C1 281 1 274 1 268L2 257L15 253C22 250 32 247 37 246C42 245 46 244 46 243C47 243 50 217 49 216C48 215 31 222 19 228C4 235 6 235 6 231C7 229 7 229 6 229C4 230 4 231 6 220C8 215 9 208 10 206C10 202 10 201 13 201C15 200 24 197 34 194C43 190 51 187 52 187C52 187 52 189 52 192C52 198 53 199 60 196C66 193 79 190 80 190C80 191 79 198 77 207C73 225 70 242 70 254C69 263 72 261 44 270C28 275 18 279 1 288C0 288 0 286 1 284ZM84 281C84 280 85 273 87 263C88 254 89 245 89 243L88 239L102 234C109 232 122 228 129 226C136 224 143 222 143 222C143 221 149 189 149 187C149 185 148 186 133 192C119 197 105 204 97 209L93 211L93 207C94 203 94 202 93 203C91 203 91 202 93 198C98 186 102 173 102 169C102 167 103 166 103 166C109 164 125 159 137 154C145 151 151 149 152 149C152 149 153 152 154 156C154 160 154 163 155 163C155 163 159 161 164 159C171 156 190 152 191 153C191 153 189 164 185 178C179 205 174 231 174 240L174 245L163 248C157 250 148 253 142 255C131 258 101 271 90 278C85 281 84 281 84 281ZM191 269C191 268 192 260 193 251C195 241 196 230 196 225L196 217L200 216C203 215 217 211 233 206C249 200 263 196 265 196C267 195 268 194 269 194C269 193 276 149 276 148C275 147 241 160 230 166C226 168 219 172 214 175C201 182 202 183 205 165C206 159 208 147 209 140L211 126L215 125C217 125 231 121 247 116C263 110 276 106 278 106C280 105 280 105 281 114C281 122 281 123 283 123C284 122 289 120 294 118C307 113 327 109 327 112C327 113 324 125 321 139C312 173 305 212 307 219L307 223L298 226C293 228 283 231 276 232C259 237 209 259 196 267C192 269 192 269 191 269ZM321 255C321 253 333 202 333 201C334 201 333 199 332 197C330 192 331 191 338 191C342 190 357 187 372 184C387 180 404 176 410 175C415 174 420 173 420 172C421 172 433 117 433 115C433 113 430 114 418 118C396 124 369 136 353 146C348 150 344 152 343 152C343 151 343 148 344 144C346 137 346 136 343 138C340 139 340 139 344 124C349 108 352 94 352 88C352 83 353 81 356 81C359 81 381 75 402 69C421 63 436 59 437 59C437 60 437 65 438 70C438 76 439 81 439 82C440 82 446 80 454 77C466 72 469 72 481 70C500 68 498 68 496 73C496 76 493 84 491 92C489 99 485 112 483 119C478 132 470 167 469 178C468 182 467 187 466 191C465 195 465 200 465 203L464 209L455 211C450 212 441 215 435 216C429 218 420 221 415 223C395 228 372 237 353 246C332 257 332 257 332 254C333 251 331 251 326 254C322 257 321 258 321 255ZM55 179L56 164L64 160C69 158 74 156 74 157C74 157 73 164 71 173L67 188L62 191C59 193 56 194 56 194C55 194 55 187 55 179ZM72 188C72 186 78 162 79 161C80 160 93 155 94 155C95 155 93 162 89 173L85 184L79 186C73 188 72 188 72 188ZM157 140C157 130 157 121 156 119C156 116 156 115 159 115C160 114 166 112 171 109C176 107 181 105 181 106C182 106 181 111 179 116C178 122 176 132 175 138C174 145 173 151 173 151C172 151 158 158 158 158C157 158 157 150 157 140ZM178 149C178 146 185 115 186 114C187 113 202 107 204 107C206 107 205 113 199 131L195 146L188 148C184 149 180 150 179 150C179 150 178 150 178 149ZM285 103C285 95 285 84 285 78C285 67 285 67 288 66C293 65 300 63 308 59C320 54 319 54 315 69C311 81 308 93 306 102C305 108 305 109 302 109C301 110 296 112 292 114C288 115 285 117 285 117C284 117 284 111 285 103ZM311 106C311 105 313 97 316 87C318 77 320 68 321 67C321 66 322 65 323 64C325 63 345 56 346 56C348 56 347 62 341 78C332 104 334 102 323 105C318 106 313 107 312 108C312 108 311 107 311 106ZM443 74C442 73 442 15 442 14C443 14 445 13 447 13C450 13 458 10 466 6C474 3 481 0 481 1C482 1 480 10 478 20C475 30 472 45 470 52C469 60 467 66 467 66C466 66 461 68 455 71C442 76 443 75 443 74ZM475 64C475 64 478 52 481 37L487 11L503 5C512 2 519 0 519 1C521 2 505 55 502 59C502 59 497 61 490 62C484 63 478 64 477 65C476 65 475 65 475 64Z"],"kachi":[520,295,"M28 292C28 290 53 225 68 186C72 175 75 167 75 167C73 167 30 186 15 193C8 196 2 199 1 199C1 198 25 138 26 137C26 136 41 132 59 127C76 122 91 118 92 118C92 117 97 103 102 85C108 68 113 53 114 53C114 52 118 51 122 51C126 50 138 48 147 46C157 45 166 43 166 44C168 45 167 49 156 74C149 89 144 101 144 102C144 103 171 94 195 86C218 78 216 78 220 84C221 87 224 92 227 96L231 102L221 122C208 150 203 160 188 196C163 260 160 265 148 265C143 265 139 262 125 247C114 235 111 231 102 228C97 226 97 226 111 223C117 223 125 221 130 220L139 218L141 213C143 208 168 136 168 135C167 135 157 138 145 142L124 149L108 180C90 219 84 232 82 236C80 241 79 243 73 246C70 248 60 259 49 270C26 295 28 294 28 292ZM258 263C258 261 271 217 281 187C287 168 292 152 292 151C291 151 235 175 220 183C214 186 210 188 209 188C209 187 217 151 219 145C220 142 221 142 262 126C285 117 304 110 304 110C304 109 310 81 310 80C309 80 289 89 263 101C252 106 244 110 243 110C243 109 245 106 247 102C252 92 252 92 245 92C242 92 239 92 239 92C240 88 378 1 383 1C384 1 383 3 382 5C379 10 379 11 384 15C387 17 387 18 387 20C386 25 388 28 395 35L402 42L399 43C396 44 358 60 357 60C357 61 347 94 347 95C347 96 359 92 373 87C403 77 428 69 429 69C429 69 425 75 419 82C413 89 406 98 403 101C398 109 401 108 362 124C348 129 336 134 336 134C336 135 333 141 330 150C307 205 308 203 301 210C297 214 292 221 288 226C273 245 258 264 258 263ZM427 204C427 199 485 90 490 84C491 84 494 84 500 85C505 86 512 87 514 87C517 88 519 89 520 90C520 90 510 105 497 124L475 156L451 180C438 194 427 204 427 204ZM406 136C407 124 408 114 408 113C409 112 433 98 435 98C436 98 437 96 432 121L427 143L417 150C412 155 407 158 406 158C406 158 406 148 406 136ZM439 135C440 124 445 90 445 89C447 88 469 80 470 81C470 81 468 91 465 103L460 124L450 134C445 139 440 143 440 143C439 143 439 140 439 135Z"],"pon":[520,297,"M323 296C302 290 292 271 300 254C305 244 313 239 330 234C383 222 420 197 456 149C473 126 477 123 490 123C502 123 515 131 518 142C527 165 495 216 452 248C410 280 348 303 323 296ZM154 295C141 292 137 288 134 273C132 265 125 222 120 190C116 160 116 163 113 164C112 164 99 168 85 172C41 186 32 187 19 183C4 179-3 162 2 147C10 127 29 118 84 107C96 104 107 102 107 101C107 101 106 98 105 94C99 74 97 61 101 53C107 40 128 29 147 29C169 29 177 40 177 73C177 83 177 88 178 88C179 88 185 86 193 84L207 81L204 76C191 56 197 29 217 14C242-4 271-4 289 15C314 42 302 84 266 96L260 98L260 105C259 125 245 133 191 145C180 148 180 147 182 159C186 175 192 223 194 242C197 276 193 286 175 293C169 295 157 296 154 295ZM42 292C26 286 21 269 27 246C35 221 50 196 62 189C69 185 86 185 93 189C109 197 110 213 97 249C85 281 74 292 55 293C48 293 44 293 42 292ZM240 251C227 246 218 234 203 204C192 183 192 175 203 165C220 149 242 154 266 178C284 196 288 209 282 227C276 243 253 256 240 251ZM366 172C350 167 309 151 303 147C289 136 289 116 303 100C316 85 333 83 360 94C389 106 404 122 404 138C404 160 386 177 366 172ZM256 63C268 57 270 40 258 34C244 26 226 43 234 56C238 64 248 67 256 63Z"],"shu":[520,266,"M8 258C11 255 14 252 14 251C14 251 15 250 16 249C17 248 19 244 19 242C19 242 20 241 20 240C22 237 22 236 19 238C16 239 16 238 21 234C25 231 26 229 26 227C26 226 27 225 27 224C28 223 29 222 28 222C28 221 60 197 61 198C62 198 86 181 120 157C144 140 146 138 171 118C216 81 246 58 270 42C277 37 277 37 256 58C235 78 217 98 182 138C139 187 131 194 76 230C56 242 57 242 63 236C66 233 68 230 68 230C67 230 67 230 51 240C45 244 38 249 36 250L32 252L36 247L42 242L37 245C35 246 31 249 28 250C24 253 22 254 24 252C24 251 24 251 23 252C22 252 17 255 12 258L2 264L8 258ZM24 221C28 216 42 207 40 209C38 212 30 218 24 221L20 223L24 221ZM192 189C192 188 194 187 197 185C202 182 203 180 200 181C199 182 202 179 206 175C210 171 213 168 212 168C211 168 211 168 212 166C216 161 216 160 213 161C211 162 209 162 209 162C209 161 217 156 218 156C218 156 220 155 222 153C227 149 250 140 277 132C287 129 290 128 291 127C291 125 294 118 298 109C301 101 304 94 304 93C304 93 291 99 276 106C261 113 247 119 244 120L240 122L242 120C243 118 244 117 244 116C244 116 245 115 246 114C246 113 247 112 247 111C246 111 247 109 247 108C249 106 248 103 246 103C245 104 246 102 248 100C253 94 253 94 249 94C247 95 245 95 245 95C245 94 257 88 258 88C258 89 262 87 266 86C282 78 340 57 341 58C341 59 340 60 338 62C335 67 336 67 344 64C347 63 349 62 350 62C350 62 346 68 342 74C333 88 313 122 314 123C314 123 325 121 336 118C361 111 367 110 366 111C366 112 365 112 364 112C363 112 363 112 364 113C365 114 366 115 365 115C365 116 368 116 373 116L380 115L376 117C373 118 360 123 348 127C336 132 323 136 321 138C319 139 300 146 280 154C259 162 233 172 222 177C192 189 192 189 192 189ZM38 158C43 153 46 150 46 150C45 150 46 148 46 146C47 145 47 143 47 143C46 143 46 142 47 141C48 139 48 139 47 139C45 140 45 139 47 137L49 133L44 136L40 138L46 132C54 124 55 120 48 124C43 127 42 127 46 122C53 115 77 103 108 91C123 85 138 79 150 73C156 71 163 68 166 68C168 67 172 66 174 65C180 62 180 63 172 69C164 76 160 80 164 79C165 78 164 79 162 81C161 82 160 84 160 84C159 85 155 89 149 93C138 100 132 105 135 103C145 98 108 124 82 139C63 150 61 151 66 147C71 143 68 144 56 151C50 155 45 158 44 158C43 158 40 159 36 161L30 165L38 158ZM379 158C380 157 386 149 392 141C411 116 432 84 453 48C463 32 471 22 472 22C472 23 475 22 477 20C480 18 482 17 483 17C483 17 487 15 492 13C497 11 501 9 502 9C503 10 513 5 516 3C526-6 468 68 451 84C441 95 413 124 392 146C384 154 378 160 379 158ZM380 93C380 90 380 81 380 73C381 55 384 41 386 45C386 46 388 45 390 43C392 41 393 40 393 41C393 41 394 41 395 40C396 39 398 38 399 37C400 37 403 36 405 34C407 33 409 32 410 32C410 32 412 30 415 28C417 26 419 25 419 25C419 29 398 75 395 78C394 79 392 82 390 84C388 86 386 89 385 90C384 91 383 93 382 95C379 99 379 99 380 93ZM46 88C57 78 59 76 62 73C63 71 66 69 67 68C69 66 69 66 66 68C62 69 61 69 64 67C66 65 67 62 65 63C63 65 64 62 67 58L70 53L67 54C65 54 62 55 61 55C60 56 61 54 65 52C69 50 72 47 74 46C80 40 154 13 159 15C160 15 160 15 160 14C159 13 159 13 160 14C161 14 167 12 174 9C186 5 189 4 184 7C174 14 168 21 172 21C173 21 171 24 167 28C164 32 162 34 164 34C168 32 160 38 147 45C140 49 132 54 128 57C124 59 115 64 107 69C99 73 90 78 86 80C82 82 80 82 81 82C81 81 82 80 82 80C82 80 83 79 84 78C85 76 82 77 73 82C66 86 60 89 60 89C59 89 60 88 64 81C65 79 64 80 58 82C55 85 49 87 47 89L42 91L46 88ZM412 83C412 82 416 59 418 50C420 41 425 30 426 31C426 32 432 28 433 26C434 25 439 23 451 17C453 16 456 14 457 13C461 10 461 10 448 35C434 60 433 61 425 69C421 73 416 78 415 80C413 84 412 85 412 83Z"],"zuza":[520,287,"M3 282C6 279 27 251 63 203C78 183 99 155 109 141C119 128 128 115 129 113C130 111 131 110 131 110C130 108 61 142 35 157C28 161 22 164 22 164C22 163 23 161 25 158C31 146 40 118 40 112C40 111 39 109 38 108C38 107 37 106 37 106C37 105 48 101 67 94C82 89 92 85 155 61C177 53 195 46 195 46C195 46 195 52 193 60C192 67 190 79 189 85L188 97L166 126C153 142 143 155 143 156C143 156 148 159 154 162C172 171 213 194 215 196C215 197 213 199 211 202C203 210 189 236 189 241C189 242 189 243 188 243C188 243 152 217 132 201L119 191L101 207C79 226 53 248 52 248C52 248 52 247 53 247C53 246 54 245 54 245C54 244 52 245 26 266C16 275 6 282 4 283L2 285L3 282ZM287 256C297 230 308 203 314 189C326 161 340 127 340 126C339 126 307 137 306 138C306 138 303 147 299 158L293 176L285 183C281 187 274 193 271 197C268 201 266 204 265 204C265 204 270 173 273 154C273 151 273 148 273 148C270 148 223 167 211 173C203 177 202 177 205 171C207 167 217 136 217 134C217 133 216 131 216 130C214 128 214 128 247 119C265 114 280 110 280 110C280 109 281 102 283 93C290 64 289 66 295 63C303 59 336 45 336 45C337 45 334 52 330 61C322 81 316 99 316 100C317 100 325 98 334 95L351 90L356 77C363 57 368 44 370 42C372 39 412 20 413 21C413 22 411 28 408 35C400 52 391 78 391 79C391 80 395 80 407 77C416 75 428 72 434 71L445 68L443 71C417 103 415 105 410 106C407 107 399 109 393 111L381 114L372 136C354 181 351 186 344 194C340 197 333 205 328 212C323 218 311 231 302 242C293 252 286 261 285 261C285 261 286 259 287 256ZM424 202C426 200 436 184 447 166C459 147 472 126 477 119L486 105L493 103C502 100 517 97 518 97C519 97 516 102 512 107C508 112 498 126 489 138C474 159 473 160 458 173C450 180 439 190 435 194C431 197 426 201 425 203L423 204L424 202ZM411 154C411 146 412 136 412 131L412 123L426 115C442 107 443 107 442 110C438 130 431 152 428 153C427 155 422 158 418 162L410 168L411 154ZM442 145C449 108 449 108 454 104C459 101 478 91 479 91C479 91 468 117 462 132C461 134 457 137 452 141C441 149 442 149 442 145ZM193 104C193 103 195 89 198 74C204 36 204 33 207 31C211 28 241 11 242 11C243 11 242 14 240 19C239 23 234 37 229 49C223 68 221 72 218 76C208 88 196 102 194 104L192 106L193 104ZM223 87C223 85 243 31 246 24C247 21 250 19 256 15C270 7 282 1 282 2C281 3 278 11 274 20C270 29 264 42 261 50L256 62L248 68C244 71 237 76 232 81C227 85 223 88 223 87ZM408 70C408 66 425 22 429 18C431 15 457 1 458 2C458 3 453 13 446 26C435 48 434 50 429 54C426 56 420 61 416 65C411 68 408 71 408 70ZM437 63C444 43 455 20 458 18C462 14 488 0 489 1C489 2 470 37 465 44C464 45 458 50 451 54C436 66 436 66 437 63Z"]};
// <<< words
const shapes = {}, baked = new Map();
const word = (name) => shapes[name] || (WORDS[name] && (shapes[name] = { w: WORDS[name][0], h: WORDS[name][1], p: new Path2D(WORDS[name][2]) }));
// The outline and fill are painted once per word and colour, so a word on screen costs one drawImage a frame.
function bake(name, fc, oc, dots) {
  const key = name + fc + oc + dots; let c = baked.get(key); if (c) return c;
  const s = word(name), pad = 24, e = s.w * 0.035;
  c = document.createElement('canvas'); c.width = s.w + pad * 2; c.height = s.h + pad * 2;
  const x = c.getContext('2d'); x.translate(pad, pad); x.lineJoin = 'round';
  x.strokeStyle = x.fillStyle = oc; x.lineWidth = e * 2; x.stroke(s.p); x.fill(s.p);
  if (dots) {   // screentone letters: dots in the outline colour on white
    const t = document.createElement('canvas'); t.width = 22; t.height = 44; const y = t.getContext('2d'); y.fillStyle = '#fff'; y.fillRect(0, 0, 22, 44); y.fillStyle = oc; y.beginPath();
    for (const [px, py] of [[0, 0], [22, 0], [0, 44], [22, 44], [11, 22]]) { y.moveTo(px + 5.2, py); y.arc(px, py, 5.2, 0, TAU); } y.fill(); x.fillStyle = x.createPattern(t, 'repeat');
  } else x.fillStyle = fc;
  x.fill(s.p); baked.set(key, c); return c;
}
// A word lands a size too big and wobbles while it stays. col: fill colour. edge: outline colour. dots: screentone letters.
function sfx(name, x, y, { size = 64, rot = -0.14, life = 0.95, col, edge, dots } = {}) {
  if (!word(name)) return; const s = new Spring(0.2, 520, 17); s.to = 1; let lastT = 0;
  const c = bake(name, col || P.sfx[0], edge || P.sfx[1], !!dots), k0 = size / WORDS[name][0];
  add(life, (k, t) => {
    const sc = s.step(t - lastT) * (1 - inn(clamp((k - 0.86) / 0.14))) * k0; lastT = t;
    g.translate(x + Math.sin(t * 31) * 0.8, y + Math.cos(t * 27) * 0.8); g.rotate(rot + Math.sin(t * 6) * 0.03);
    g.drawImage(c, -c.width / 2 * sc, -c.height / 2 * sc, c.width * sc, c.height * sc);
  });
}
// two lettering styles: hollow (white with an ink edge) and dotted (screentone letters)
const hollow = () => ({ col: '#ffffff', edge: '#1d1a4a' }), dotted = () => ({ dots: true, edge: '#1d1a4a' });

// ───────── for components ─────────
const at = (el, fx = 0.5, fy = 0.5) => { const b = el.getBoundingClientRect(); return { x: b.left + scrollX + b.width * fx, y: b.top + scrollY + b.height * fy, w: b.width, h: b.height }; };
const esc = (s) => String(s ?? '').replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
// a press: squash flat while held, overshoot on release. Call step(dt) every frame.
function squashy(el, { low = 0.82, k = 520, d = 15, wide = 0.55 } = {}) {
  const s = new Spring(1, k, d), pop = new Spring(1, 300, 12), tilt = new Spring(0, 260, 10);
  el.addEventListener('pointerdown', () => { if (!el.disabled) s.to = low; });
  for (const e of ['pointerup', 'pointerleave', 'pointercancel', 'blur']) el.addEventListener(e, () => { s.to = 1; });
  return { s, pop, tilt, step(dt) { const y = s.step(dt), p = pop.step(dt), r = tilt.step(dt), still = Math.abs(y - 1) < 0.001 && Math.abs(s.v) < 0.01 && Math.abs(p - 1) < 0.001 && Math.abs(r) < 0.02;
    el.style.transform = still ? '' : `rotate(${r}deg) scale(${(1 + (1 - y) * wide) * p}, ${y * p})`; } };
}
const BASE_CSS = `:host{display:inline-block;position:relative;isolation:isolate;vertical-align:middle;color:var(--sk-ink);font:500 15px/1.4 -apple-system,BlinkMacSystemFont,"Inter","Segoe UI",system-ui,sans-serif;-webkit-tap-highlight-color:transparent}
:host([hidden]){display:none}*{box-sizing:border-box}button,input{font:inherit;color:inherit;-webkit-tap-highlight-color:transparent}
:focus-visible{outline:2.5px solid var(--sk-acc);outline-offset:3px}.sr{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%);white-space:nowrap}
canvas.back{position:absolute;left:-160px;top:-160px;width:calc(100% + 320px);height:calc(100% + 320px);pointer-events:none;z-index:-1}`;
// The base for every component: a shadow root built on first connect, one frame callback on the shared clock while it is on the page.
class Base extends HTMLElement {
  constructor() { super(); this.root = this.attachShadow({ mode: 'open', delegatesFocus: !!this.constructor.delegates }); if (this.constructor.formAssociated) this.internals = this.attachInternals(); }
  connectedCallback() {
    // a component built from its <option>s waits until the parser has read them
    if (!this.ready && this.constructor.fromChildren && document.readyState === 'loading') { if (!this.waiting) { this.waiting = true; document.addEventListener('DOMContentLoaded', () => { this.waiting = false; if (this.isConnected) this.connectedCallback(); }, { once: true }); } return; }
    if (!this.ready) { this.ready = true; this.root.innerHTML = `<style>${BASE_CSS}${this.constructor.css || ''}</style>${this.render()}`; this.setup(); }
    this.tickFn ||= (dt) => this.frame(dt); frames.add(this.tickFn); start();
  }
  disconnectedCallback() { frames.delete(this.tickFn); }
  $(s) { return this.root.querySelector(s); }
  $$(s) { return [...this.root.querySelectorAll(s)]; }
  render() { return ''; } setup() {} frame() {}
  backLayer() { const c = document.createElement('canvas'); c.className = 'back'; c.setAttribute('aria-hidden', 'true'); this.root.prepend(c); return backLayer(c); }
  emit(type, detail) { this.dispatchEvent(new CustomEvent(type, { bubbles: true, composed: true, detail })); }
}
const define = (tag, cls) => { if (!customElements.get(tag)) customElements.define(tag, cls); };

const api = window.SakugaFX = {
  version: 1, paused: false,
  get P() { return P; }, get calm() { return calm; }, get now() { return now; },
  TAU, clamp, lerp, rnd, Spring,
  advance, later, persist, blob, shape, get g() { return g; },
  puff, burst, shards, ring, splash, slash, lines, ticks, donut, wob, kira, sfx, hollow, dotted,
  at, esc, squashy, Base, define,
  // the lettering as data: words[name] is [width, height, SVG path], and paint(name, { col, edge, dots }) returns the finished word on a canvas
  words: WORDS, paint: (name, { col, edge, dots } = {}) => word(name) && bake(name, col || P.sfx[0], edge || P.sfx[1], !!dots),
};
})();
// <<< sakuga core
component(window.SakugaFX);
})();

</script>

<script>
  let savedPass = "";
  let savedUser = "";
  let savedHost = "";
  let savedChromeProf = "profile01";
  let savedTransition = "cube";
  let activeConnectedPort = "1080";
  let isAuto = false;
  let toastTimer = null;
  let holdTimer = null;
  let chartRevealTimer = null;

  const VALID_TRANSITIONS = new Set(["cube", "stack", "flip", "fold", "warp", "door", "pendulum", "origami"]);

  function applyTransitionMode(mode) {
    const clean = VALID_TRANSITIONS.has(mode) ? mode : "cube";
    savedTransition = clean;
    const card = document.getElementById('main-card');
    if (card) card.setAttribute('data-trans', clean);
    const sel = document.getElementById('trans-select');
    if (sel && sel.value !== clean) sel.value = clean;
  }

  function onTransitionSelectChange() {
    const sel = document.getElementById('trans-select');
    const mode = sel ? sel.value : "cube";
    applyTransitionMode(mode);
    if (window.goSetTransition) window.goSetTransition(mode);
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

    const cx = rect.width * 0.5;
    const cy = rect.height * 0.44;
    const radius = Math.min(rect.width, rect.height) * 0.43;

    const halo = ctx.createRadialGradient(cx, cy, radius * 0.75, cx, cy, radius * 1.08);
    halo.addColorStop(0, "rgba(37, 99, 235, 0.02)");
    halo.addColorStop(0.85, "rgba(37, 99, 235, 0.055)");
    halo.addColorStop(1, "rgba(37, 99, 235, 0)");
    ctx.fillStyle = halo;
    ctx.beginPath();
    ctx.arc(cx, cy, radius * 1.08, 0, Math.PI * 2);
    ctx.fill();

    ctx.beginPath();
    ctx.arc(cx, cy, radius, 0, Math.PI * 2);
    ctx.strokeStyle = "rgba(148, 163, 184, 0.26)";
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
      ctx.strokeStyle = lat === 0 ? "rgba(37, 99, 235, 0.14)" : "rgba(148, 163, 184, 0.11)";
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
      ctx.strokeStyle = "rgba(148, 163, 184, 0.11)";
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
      ctx.strokeStyle = "rgba(37, 99, 235, 0.25)";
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
          ctx.fillStyle = "rgba(30, 64, 175, 0.8)";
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
    ctx.fillStyle = "#94a3b8";
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";

    const levels = [1, 0.5, 0];
    levels.forEach((lvl) => {
      const y = padTop + chartH * (1 - lvl);
      ctx.beginPath();
      ctx.strokeStyle = "rgba(226, 232, 240, 0.7)";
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
    ctx.strokeStyle = "#94a3b8";
    ctx.lineWidth = 1.8;
    ctx.lineCap = "round";
    ctx.setLineDash([4, 4]);
    drawSmoothSpline(ctx, ulPts);
    ctx.restore();

    ctx.save();
    const grad = ctx.createLinearGradient(padLeft, 0, padLeft + chartW, 0);
    grad.addColorStop(0.0, "#ef6c57");
    grad.addColorStop(0.45, "#a855f7");
    grad.addColorStop(1.0, "#3b82f6");
    ctx.strokeStyle = grad;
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
      updateSubtitlePort();
      if (c.password) { savedPass = c.password; }
      isAuto = !!c.auto_reconnect;
      updateAutoUI();
    }
    setupCheckHoldEasterEgg();
  });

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
    stopGlobeBackground();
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
	case "cube", "stack", "flip", "fold", "warp", "door", "pendulum", "origami":
		return strings.TrimSpace(t)
	default:
		return "cube"
	}
}

func getConfig() Config {
	data, err := os.ReadFile(ConfigFile)
	if err != nil {
		return Config{LocalPort: "1080", ChromeProfile: "profile01", Transition: "cube"}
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
	return cfg
}

func saveConfig(user, host, localPort, pass string, auto bool, chromeProf string, transition string) {
	if strings.TrimSpace(localPort) == "" {
		localPort = "1080"
	}
	if strings.TrimSpace(chromeProf) == "" {
		chromeProf = "profile01"
	}
	data, _ := json.Marshal(Config{
		Username:      user,
		Host:          host,
		LocalPort:     localPort,
		Password:      pass,
		AutoReconnect: auto,
		ChromeProfile: chromeProf,
		Transition:    normalizeTransition(transition),
	})
	_ = os.WriteFile(ConfigFile, data, 0644)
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

	// Sumber 1: ipwho.is (HTTPS, menyertakan latitude & longitude)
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

	// Fallback Sumber 2: ip-api.com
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

	// Deteksi lokasi IP & koordinat server SSH secara asinkron
	go lookupServerLocation(host)

	// Goroutine pemantau kecepatan Upload & Download tiap 1 detik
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

	// Goroutine Keepalive SSH tiap 8 detik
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
	applyAppIcon(hwnd)
	applySmoothDwmRoundedWindow(hwnd)

	_ = w.Bind("goGetConfig", func() Config {
		cfg := getConfig()
		mu.Lock()
		autoReconnect = cfg.AutoReconnect
		mu.Unlock()
		return cfg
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
