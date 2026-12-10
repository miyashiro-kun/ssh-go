package main

import (
	"context"
	"encoding/json"
	"net"
	"os"
	"strings"
	"sync"
	"syscall"
	"time"
	"unsafe"

	"github.com/armon/go-socks5"
	webview "github.com/webview/webview_go"
	"golang.org/x/crypto/ssh"
)

const (
	ConfigFile = "ssh_config.json"
	SocksPort  = "1080"
)

type Config struct {
	Username string `json:"username"`
	Host     string `json:"host"`
}

type Response struct {
	Status  string `json:"status"`
	Message string `json:"message"`
}

var (
	mu        sync.Mutex
	sshClient *ssh.Client
	listener  net.Listener
	isRunning bool
	appWindow webview.WebView

	user32               = syscall.NewLazyDLL("user32.dll")
	dwmapi               = syscall.NewLazyDLL("dwmapi.dll")
	procGetWindowLongW   = user32.NewProc("GetWindowLongW")
	procSetWindowLongW   = user32.NewProc("SetWindowLongW")
	procSetWindowPos     = user32.NewProc("SetWindowPos")
	procReleaseCapture   = user32.NewProc("ReleaseCapture")
	procSendMessageW     = user32.NewProc("SendMessageW")
	procDwmSetWindowAttr = dwmapi.NewProc("DwmSetWindowAttribute")
)

func applyFramelessRounded(hwnd uintptr) {
	const (
		GWL_STYLE       = ^uintptr(15) // -16
		WS_CAPTION      = 0x00C00000
		WS_THICKFRAME   = 0x00040000
		WS_POPUP        = 0x80000000
		SWP_NOMOVE      = 0x0002
		SWP_NOSIZE      = 0x0001
		SWP_NOZORDER    = 0x0004
		SWP_FRAMECHANGE = 0x0020
		DWMWA_CORNER    = 33
		DWMWCP_ROUND    = 2
	)

	style, _, _ := procGetWindowLongW.Call(hwnd, GWL_STYLE)
	style = (style &^ (WS_CAPTION | WS_THICKFRAME)) | WS_POPUP
	procSetWindowLongW.Call(hwnd, GWL_STYLE, style)

	cornerPref := uint32(DWMWCP_ROUND)
	procDwmSetWindowAttr.Call(hwnd, DWMWA_CORNER, uintptr(unsafe.Pointer(&cornerPref)), unsafe.Sizeof(cornerPref))

	procSetWindowPos.Call(hwnd, 0, 0, 0, 0, 0, SWP_NOMOVE|SWP_NOSIZE|SWP_NOZORDER|SWP_FRAMECHANGE)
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
    background: transparent;
    color: var(--text);
    height: 100vh;
    overflow: hidden;
  }
  .card {
    background: var(--surface);
    width: 100%;
    height: 100%;
    border-radius: 20px;
    border: 1px solid rgba(148, 163, 184, 0.35);
    padding: 44px 26px 26px;
    display: flex;
    flex-direction: column;
    justify-content: center;
    position: relative;
    overflow: hidden;
  }

  /* Custom Titlebar & Drag Area */
  .titlebar {
    position: absolute;
    top: 0;
    left: 0;
    right: 0;
    height: 40px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    padding: 0 12px 0 16px;
    z-index: 40;
  }
  .drag-zone {
    flex: 1;
    height: 100%;
    display: flex;
    align-items: center;
    gap: 6px;
    cursor: grab;
    font-size: 11.5px;
    font-weight: 600;
    color: var(--muted);
  }
  .drag-zone:active { cursor: grabbing; }
  .dot-brand {
    width: 8px;
    height: 8px;
    border-radius: 50%;
    background: var(--primary);
  }
  .win-controls {
    display: flex;
    align-items: center;
    gap: 6px;
  }
  .win-btn {
    width: 28px;
    height: 28px;
    border: none;
    border-radius: 8px;
    background: transparent;
    color: var(--muted);
    display: flex;
    align-items: center;
    justify-content: center;
    cursor: pointer;
    transition: background 0.18s, color 0.18s, transform 0.15s;
  }
  .win-btn:hover {
    background: #f1f5f9;
    color: var(--text);
  }
  .win-btn.close:hover {
    background: #fee2e2;
    color: var(--danger);
  }
  .win-btn:active { transform: scale(0.9); }

  .header { text-align: center; margin-bottom: 22px; }
  .badge { width: 48px; height: 48px; background: #eff6ff; color: var(--primary); border-radius: 16px; display: inline-flex; align-items: center; justify-content: center; margin-bottom: 10px; box-shadow: 0 4px 12px rgba(37,99,235,0.12); transition: transform 0.3s cubic-bezier(0.34,1.56,0.64,1); }
  .badge:hover { transform: scale(1.08) rotate(-4deg); }
  h2 { font-size: 19px; font-weight: 700; }
  .sub { font-size: 12px; color: var(--muted); margin-top: 2px; }
  .field { position: relative; margin-bottom: 16px; }
  .field input { width: 100%; padding: 13px 14px; font-size: 14px; border: 1.5px solid var(--border); border-radius: 12px; outline: none; background: transparent; color: var(--text); transition: 0.2s; }
  .field input:focus { border-color: var(--primary); box-shadow: 0 0 0 3px rgba(37,99,235,0.15); }
  .field label { position: absolute; left: 12px; top: 50%; transform: translateY(-50%); background: var(--surface); padding: 0 6px; color: var(--muted); font-size: 14px; pointer-events: none; transition: 0.2s; }
  .field input:focus ~ label, .field input:not(:placeholder-shown) ~ label { top: 0; font-size: 11px; font-weight: 600; color: var(--primary); }
  .btn { position: relative; overflow: hidden; width: 100%; padding: 13px; border: none; border-radius: 12px; background: var(--primary); color: #fff; font-size: 14px; font-weight: 600; cursor: pointer; box-shadow: 0 4px 14px rgba(37,99,235,0.3); transition: 0.2s; display: flex; align-items: center; justify-content: center; gap: 8px; }
  .btn:hover { background: var(--primary-h); }
  .btn:active { transform: scale(0.98); }
  .btn:disabled { background: #94a3b8; box-shadow: none; cursor: not-allowed; }
  .btn.danger { background: #fee2e2; color: var(--danger); box-shadow: none; }
  .btn.danger:hover { background: #fecaca; }
  span.ripple { position: absolute; border-radius: 50%; transform: scale(0); animation: ripple 0.6s linear; background: rgba(255,255,255,0.45); pointer-events: none; }
  @keyframes ripple { to { transform: scale(4); opacity: 0; } }
  .view { transition: opacity 0.35s ease, transform 0.35s cubic-bezier(0.22,1,0.36,1); }
  .view.hidden { opacity: 0; pointer-events: none; position: absolute; transform: translateY(16px) scale(0.97); }
  .conn-view { text-align: center; }
  .pulse-box { position: relative; width: 84px; height: 84px; margin: 0 auto 18px; display: flex; align-items: center; justify-content: center; }
  .ring { position: absolute; width: 100%; height: 100%; border-radius: 50%; background: rgba(16,185,129,0.25); animation: pulse 2s infinite; }
  .ring:nth-child(2) { animation-delay: 0.7s; }
  @keyframes pulse { 0% { transform: scale(0.75); opacity: 0.9; } 100% { transform: scale(1.65); opacity: 0; } }
  .check-circle { position: relative; width: 68px; height: 68px; background: var(--success); border-radius: 50%; display: flex; align-items: center; justify-content: center; box-shadow: 0 8px 20px rgba(16,185,129,0.35); z-index: 2; }
  .check-svg { width: 34px; height: 34px; stroke: #fff; stroke-width: 3.5; stroke-linecap: round; stroke-linejoin: round; fill: none; }
  .check-path { stroke-dasharray: 48; stroke-dashoffset: 48; }
  .animate-check .check-path { animation: draw 0.5s 0.15s forwards; }
  @keyframes draw { to { stroke-dashoffset: 0; } }
  .status-title { font-size: 20px; font-weight: 700; color: var(--success); margin-bottom: 4px; }
  .pill { display: inline-block; background: #f1f5f9; padding: 6px 12px; border-radius: 20px; font-size: 12px; font-weight: 600; color: var(--muted); margin-bottom: 24px; }
  .backdrop { position: fixed; inset: 0; border-radius: 20px; background: rgba(15,23,42,0.45); backdrop-filter: blur(4px); display: flex; align-items: center; justify-content: center; opacity: 0; pointer-events: none; transition: 0.25s; z-index: 50; padding: 20px; }
  .backdrop.active { opacity: 1; pointer-events: auto; }
  .dialog { background: var(--surface); width: 100%; max-width: 290px; border-radius: 20px; padding: 22px; box-shadow: 0 20px 35px rgba(0,0,0,0.2); transform: scale(0.88) translateY(10px); transition: 0.28s cubic-bezier(0.34,1.56,0.64,1); }
  .backdrop.active .dialog { transform: scale(1) translateY(0); }
  .m-title { font-size: 16px; font-weight: 700; margin-bottom: 6px; }
  .m-desc { font-size: 12.5px; color: var(--muted); margin-bottom: 16px; }
  .m-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 8px; }
  .btn-text { background: transparent; border: none; padding: 8px 14px; border-radius: 10px; font-size: 13px; font-weight: 600; color: var(--muted); cursor: pointer; }
  .btn-text:hover { background: #f1f5f9; }
  .btn-sm { padding: 8px 16px; width: auto; font-size: 13px; border-radius: 10px; }
  .spinner { width: 16px; height: 16px; border: 2.5px solid rgba(255,255,255,0.35); border-top-color: #fff; border-radius: 50%; animation: spin 0.7s linear infinite; }
  @keyframes spin { to { transform: rotate(360deg); } }
  .toast { position: fixed; bottom: 14px; left: 50%; transform: translateX(-50%) translateY(60px); background: #1e293b; color: #fff; padding: 10px 16px; border-radius: 10px; font-size: 12px; box-shadow: 0 8px 20px rgba(0,0,0,0.2); transition: 0.3s cubic-bezier(0.34,1.56,0.64,1); z-index: 100; max-width: 90%; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .toast.show { transform: translateX(-50%) translateY(0); }
</style>
</head>
<body>
<div class="card">
  <!-- CUSTOM TITLEBAR -->
  <div class="titlebar">
    <div class="drag-zone" onmousedown="if(event.button===0) window.goDragWindow()">
      <span class="dot-brand"></span>
      <span>SSH Tunnel</span>
    </div>
    <div class="win-controls">
      <button class="win-btn" title="Minimize" onclick="window.goMinimizeWindow()">
        <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round"><line x1="5" y1="12" x2="19" y2="12"/></svg>
      </button>
      <button class="win-btn close" title="Tutup" onclick="window.goCloseWindow()">
        <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round"><line x1="18" y1="6" x2="6" y2="18"/><line x1="6" y1="6" x2="18" y2="18"/></svg>
      </button>
    </div>
  </div>

  <!-- VIEW 1: INPUT -->
  <div id="v-in" class="view">
    <div class="header">
      <div class="badge"><svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/></svg></div>
      <h2>SSH SOCKS5 Tunnel</h2>
      <div class="sub">127.0.0.1:1080</div>
    </div>
    <div class="field"><input type="text" id="user" placeholder=" " autocomplete="off"><label>Username</label></div>
    <div class="field"><input type="text" id="host" placeholder=" " autocomplete="off"><label>Host / IP Server</label></div>
    <button id="btn-conn" class="btn" onclick="openModal()"><span>Connect</span></button>
  </div>

  <!-- VIEW 2: CONNECTED -->
  <div id="v-ok" class="view conn-view hidden">
    <div class="pulse-box" id="p-box">
      <div class="ring"></div><div class="ring"></div>
      <div class="check-circle"><svg class="check-svg" viewBox="0 0 36 36"><path class="check-path" d="M8 18.5 L15 25.5 L28 11.5"/></svg></div>
    </div>
    <div class="status-title">Terkoneksi</div>
    <div class="pill" id="detail">user@host • :1080</div>
    <button class="btn danger" onclick="doDisconnect()">Putuskan Koneksi</button>
  </div>
</div>

<!-- MODAL PASSWORD -->
<div id="modal" class="backdrop">
  <div class="dialog">
    <div class="m-title">Autentikasi SSH</div>
    <div class="m-desc" id="m-target">Masukkan password</div>
    <div class="field" style="margin-bottom:10px"><input type="password" id="pass" placeholder=" " onkeydown="if(event.key==='Enter')doConnect()"><label>Password</label></div>
    <div class="m-actions">
      <button class="btn-text" onclick="closeModal()">Batal</button>
      <button class="btn btn-sm" onclick="doConnect()">Masuk</button>
    </div>
  </div>
</div>

<div id="toast" class="toast"></div>

<script>
  document.querySelectorAll('.btn').forEach(b => b.addEventListener('click', e => {
    const c = document.createElement('span'), d = Math.max(b.clientWidth, b.clientHeight), r = b.getBoundingClientRect();
    c.style.width = c.style.height = d + 'px'; c.style.left = (e.clientX - r.left - d/2) + 'px'; c.style.top = (e.clientY - r.top - d/2) + 'px';
    c.className = 'ripple'; const o = b.querySelector('.ripple'); if (o) o.remove(); b.appendChild(c);
  }));
  window.addEventListener('DOMContentLoaded', async () => {
    if (window.goGetConfig) {
      const c = await window.goGetConfig();
      if (c.username) document.getElementById('user').value = c.username;
      if (c.host) document.getElementById('host').value = c.host;
    }
  });
  function toast(m) {
    const t = document.getElementById('toast'); t.textContent = m; t.classList.add('show');
    setTimeout(() => t.classList.remove('show'), 3200);
  }
  function openModal() {
    const u = document.getElementById('user').value.trim(), h = document.getElementById('host').value.trim();
    if (!u || !h) return toast("Username dan Host wajib diisi!");
    document.getElementById('m-target').textContent = "Password untuk " + u + "@" + h;
    const p = document.getElementById('pass'); p.value = "";
    document.getElementById('modal').classList.add('active');
    setTimeout(() => p.focus(), 150);
  }
  function closeModal() { document.getElementById('modal').classList.remove('active'); }
  function setLoad(l) {
    const b = document.getElementById('btn-conn'); b.disabled = l;
    b.innerHTML = l ? '<div class="spinner"></div><span>Menghubungkan...</span>' : '<span>Connect</span>';
  }
  function doConnect() {
    const u = document.getElementById('user').value.trim(), h = document.getElementById('host').value.trim(), p = document.getElementById('pass').value;
    closeModal(); setLoad(true);
    window.goStartConnect(u, h, p);
  }
  window.onConnectResult = (res, u, h) => {
    setLoad(false);
    if (res.status === "ok") {
      document.getElementById('detail').textContent = u + "@" + h + " • 127.0.0.1:1080";
      document.getElementById('v-in').classList.add('hidden');
      document.getElementById('v-ok').classList.remove('hidden');
      const pb = document.getElementById('p-box'); pb.classList.remove('animate-check'); void pb.offsetWidth; pb.classList.add('animate-check');
    } else toast(res.message || "Gagal terhubung");
  };
  function toInput(r) {
    document.getElementById('v-ok').classList.add('hidden');
    document.getElementById('v-in').classList.remove('hidden');
    setLoad(false); if (r) toast(r);
  }
  function doDisconnect() { window.goDisconnectSSH(); toInput("Koneksi diputuskan"); }
  window.onUnexpectedDisconnect = r => toInput(r);
</script>
</body>
</html>`

func getConfig() Config {
	data, err := os.ReadFile(ConfigFile)
	if err != nil {
		return Config{}
	}
	var cfg Config
	_ = json.Unmarshal(data, &cfg)
	return cfg
}

func saveConfig(user, host string) {
	data, _ := json.Marshal(Config{Username: user, Host: host})
	_ = os.WriteFile(ConfigFile, data, 0644)
}

func cleanup() {
	mu.Lock()
	defer mu.Unlock()
	isRunning = false
	if listener != nil {
		_ = listener.Close()
		listener = nil
	}
	if sshClient != nil {
		_ = sshClient.Close()
		sshClient = nil
	}
}

func sendConnectResult(res Response, user, host string) {
	if appWindow == nil {
		return
	}
	resJSON, _ := json.Marshal(res)
	userJSON, _ := json.Marshal(user)
	hostJSON, _ := json.Marshal(host)
	script := "window.onConnectResult(" + string(resJSON) + "," + string(userJSON) + "," + string(hostJSON) + ")"
	appWindow.Dispatch(func() {
		appWindow.Eval(script)
	})
}

func connectWorker(user, host, password string) {
	saveConfig(user, host)
	cleanup()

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
		sendConnectResult(Response{Status: "error", Message: "Gagal: " + err.Error()}, user, host)
		return
	}

	socksConf := &socks5.Config{
		Dial: func(ctx context.Context, network, addr string) (net.Conn, error) {
			return client.Dial(network, addr)
		},
	}
	server, err := socks5.New(socksConf)
	if err != nil {
		_ = client.Close()
		sendConnectResult(Response{Status: "error", Message: "Gagal init SOCKS5: " + err.Error()}, user, host)
		return
	}

	ln, err := net.Listen("tcp", "127.0.0.1:"+SocksPort)
	if err != nil {
		_ = client.Close()
		sendConnectResult(Response{Status: "error", Message: "Port 1080 sedang dipakai!"}, user, host)
		return
	}

	mu.Lock()
	sshClient = client
	listener = ln
	isRunning = true
	mu.Unlock()

	go func() {
		_ = server.Serve(ln)
	}()

	go func(c *ssh.Client) {
		ticker := time.NewTicker(10 * time.Second)
		defer ticker.Stop()
		for range ticker.C {
			mu.Lock()
			active := isRunning && sshClient == c
			mu.Unlock()
			if !active {
				return
			}
			_, _, err := c.SendRequest("keepalive@openssh.com", true, nil)
			if err != nil {
				cleanup()
				if appWindow != nil {
					appWindow.Dispatch(func() {
						appWindow.Eval(`window.onUnexpectedDisconnect("Koneksi ke server terputus!")`)
					})
				}
				return
			}
		}
	}(client)

	sendConnectResult(Response{Status: "ok"}, user, host)
}

func main() {
	w := webview.New(false)
	defer w.Destroy()
	appWindow = w

	w.SetTitle("SSH SOCKS5 Tunnel")
	w.SetSize(350, 420, webview.HintFixed)

	hwnd := uintptr(w.Window())
	applyFramelessRounded(hwnd)

	_ = w.Bind("goGetConfig", func() Config {
		return getConfig()
	})

	_ = w.Bind("goStartConnect", func(user, host, password string) bool {
		go connectWorker(user, host, password)
		return true
	})

	_ = w.Bind("goDisconnectSSH", func() bool {
		go cleanup()
		return true
	})

	_ = w.Bind("goDragWindow", func() {
		dragWindow(hwnd)
	})

	_ = w.Bind("goMinimizeWindow", func() {
		minimizeWindow(hwnd)
	})

	_ = w.Bind("goCloseWindow", func() {
		cleanup()
		w.Terminate()
	})

	w.SetHtml(htmlUI)
	w.Run()
	cleanup()
}
