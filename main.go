package main

import (
	"context"
	"encoding/json"
	"fmt"
	"net"
	"os"
	"strings"
	"sync"
	"time"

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
	mu         sync.Mutex
	sshClient  *ssh.Client
	listener   net.Listener
	isRunning  bool
	appWindow  webview.WebView
)

const htmlUI = `<!DOCTYPE html>
<html lang="id">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>SSH Tunnel</title>
<style>
  :root {
    --md-primary: #2563eb;
    --md-primary-hover: #1d4ed8;
    --md-surface: #ffffff;
    --md-bg: #f1f5f9;
    --md-text: #0f172a;
    --md-text-muted: #64748b;
    --md-success: #10b981;
    --md-danger: #ef4444;
    --md-border: #cbd5e1;
  }

  * {
    box-sizing: border-box;
    margin: 0;
    padding: 0;
    font-family: 'Segoe UI', system-ui, -apple-system, sans-serif;
    user-select: none;
  }

  body {
    background: var(--md-bg);
    color: var(--md-text);
    height: 100vh;
    display: flex;
    align-items: center;
    justify-content: center;
    overflow: hidden;
  }

  .card {
    background: var(--md-surface);
    width: 100%;
    height: 100%;
    padding: 28px 26px;
    display: flex;
    flex-direction: column;
    justify-content: center;
    position: relative;
    overflow: hidden;
  }

  .header {
    text-align: center;
    margin-bottom: 24px;
  }

  .shield-badge {
    width: 48px;
    height: 48px;
    background: #eff6ff;
    color: var(--md-primary);
    border-radius: 16px;
    display: inline-flex;
    align-items: center;
    justify-content: center;
    margin-bottom: 10px;
    box-shadow: 0 4px 12px rgba(37, 99, 235, 0.12);
    transition: transform 0.3s cubic-bezier(0.34, 1.56, 0.64, 1);
  }

  .shield-badge:hover {
    transform: scale(1.08) rotate(-4deg);
  }

  h2 {
    font-size: 19px;
    font-weight: 700;
    letter-spacing: -0.3px;
  }

  .subtitle {
    font-size: 12px;
    color: var(--md-text-muted);
    margin-top: 2px;
  }

  .md-field {
    position: relative;
    margin-bottom: 18px;
  }

  .md-field input {
    width: 100%;
    padding: 14px 14px;
    font-size: 14px;
    border: 1.5px solid var(--md-border);
    border-radius: 12px;
    outline: none;
    background: transparent;
    color: var(--md-text);
    transition: border-color 0.2s, box-shadow 0.2s;
  }

  .md-field input:focus {
    border-color: var(--md-primary);
    box-shadow: 0 0 0 3px rgba(37, 99, 235, 0.15);
  }

  .md-field label {
    position: absolute;
    left: 12px;
    top: 50%;
    transform: translateY(-50%);
    background: var(--md-surface);
    padding: 0 6px;
    color: var(--md-text-muted);
    font-size: 14px;
    pointer-events: none;
    transition: 0.2s cubic-bezier(0.4, 0, 0.2, 1);
  }

  .md-field input:focus ~ label,
  .md-field input:not(:placeholder-shown) ~ label {
    top: 0;
    font-size: 11px;
    font-weight: 600;
    color: var(--md-primary);
  }

  .md-btn {
    position: relative;
    overflow: hidden;
    width: 100%;
    padding: 13px;
    border: none;
    border-radius: 12px;
    background: var(--md-primary);
    color: white;
    font-size: 14px;
    font-weight: 600;
    cursor: pointer;
    box-shadow: 0 4px 14px rgba(37, 99, 235, 0.3);
    transition: background 0.2s, transform 0.15s, box-shadow 0.2s;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
  }

  .md-btn:hover {
    background: var(--md-primary-hover);
    box-shadow: 0 6px 18px rgba(37, 99, 235, 0.38);
  }

  .md-btn:active {
    transform: scale(0.98);
  }

  .md-btn:disabled {
    background: #94a3b8;
    box-shadow: none;
    cursor: not-allowed;
  }

  .md-btn.danger {
    background: #fee2e2;
    color: var(--md-danger);
    box-shadow: none;
  }

  .md-btn.danger:hover {
    background: #fecaca;
  }

  span.ripple {
    position: absolute;
    border-radius: 50%;
    transform: scale(0);
    animation: ripple-anim 0.6s linear;
    background-color: rgba(255, 255, 255, 0.45);
    pointer-events: none;
  }

  @keyframes ripple-anim {
    to { transform: scale(4); opacity: 0; }
  }

  .view {
    transition: opacity 0.35s ease, transform 0.35s cubic-bezier(0.22, 1, 0.36, 1);
  }

  .view.hidden {
    opacity: 0;
    pointer-events: none;
    position: absolute;
    transform: translateY(16px) scale(0.97);
  }

  .connected-view {
    text-align: center;
  }

  .pulse-wrapper {
    position: relative;
    width: 84px;
    height: 84px;
    margin: 0 auto 18px;
    display: flex;
    align-items: center;
    justify-content: center;
  }

  .pulse-ring {
    position: absolute;
    width: 100%;
    height: 100%;
    border-radius: 50%;
    background: rgba(16, 185, 129, 0.25);
    animation: pulse-wave 2s infinite cubic-bezier(0.24, 0, 0.38, 1);
  }

  .pulse-ring:nth-child(2) {
    animation-delay: 0.7s;
  }

  @keyframes pulse-wave {
    0% { transform: scale(0.75); opacity: 0.9; }
    100% { transform: scale(1.65); opacity: 0; }
  }

  .check-circle {
    position: relative;
    width: 68px;
    height: 68px;
    background: var(--md-success);
    border-radius: 50%;
    display: flex;
    align-items: center;
    justify-content: center;
    box-shadow: 0 8px 20px rgba(16, 185, 129, 0.35);
    z-index: 2;
  }

  .checkmark-svg {
    width: 34px;
    height: 34px;
    stroke: white;
    stroke-width: 3.5;
    stroke-linecap: round;
    stroke-linejoin: round;
    fill: none;
  }

  .checkmark-path {
    stroke-dasharray: 48;
    stroke-dashoffset: 48;
  }

  .animate-check .checkmark-path {
    animation: draw-check 0.5s 0.15s cubic-bezier(0.65, 0, 0.45, 1) forwards;
  }

  @keyframes draw-check {
    to { stroke-dashoffset: 0; }
  }

  .status-title {
    font-size: 20px;
    font-weight: 700;
    color: var(--md-success);
    margin-bottom: 4px;
  }

  .pill-info {
    display: inline-block;
    background: #f1f5f9;
    padding: 6px 12px;
    border-radius: 20px;
    font-size: 12px;
    font-weight: 600;
    color: var(--md-text-muted);
    margin-bottom: 24px;
  }

  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: rgba(15, 23, 42, 0.45);
    backdrop-filter: blur(4px);
    display: flex;
    align-items: center;
    justify-content: center;
    opacity: 0;
    pointer-events: none;
    transition: opacity 0.25s ease;
    z-index: 50;
    padding: 20px;
  }

  .modal-backdrop.active {
    opacity: 1;
    pointer-events: auto;
  }

  .modal-dialog {
    background: var(--md-surface);
    width: 100%;
    max-width: 290px;
    border-radius: 20px;
    padding: 22px;
    box-shadow: 0 20px 35px rgba(0, 0, 0, 0.2);
    transform: scale(0.88) translateY(10px);
    transition: transform 0.28s cubic-bezier(0.34, 1.56, 0.64, 1);
  }

  .modal-backdrop.active .modal-dialog {
    transform: scale(1) translateY(0);
  }

  .modal-title {
    font-size: 16px;
    font-weight: 700;
    margin-bottom: 6px;
  }

  .modal-desc {
    font-size: 12.5px;
    color: var(--md-text-muted);
    margin-bottom: 16px;
    line-height: 1.4;
  }

  .modal-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    margin-top: 8px;
  }

  .btn-text {
    background: transparent;
    border: none;
    padding: 8px 14px;
    border-radius: 10px;
    font-size: 13px;
    font-weight: 600;
    color: var(--md-text-muted);
    cursor: pointer;
  }

  .btn-text:hover {
    background: #f1f5f9;
  }

  .btn-small {
    padding: 8px 16px;
    width: auto;
    font-size: 13px;
    border-radius: 10px;
  }

  .spinner {
    width: 16px;
    height: 16px;
    border: 2.5px solid rgba(255,255,255,0.35);
    border-top-color: white;
    border-radius: 50%;
    animation: spin 0.7s linear infinite;
  }

  @keyframes spin {
    to { transform: rotate(360deg); }
  }

  .snackbar {
    position: fixed;
    bottom: 14px;
    left: 50%;
    transform: translateX(-50%) translateY(60px);
    background: #1e293b;
    color: white;
    padding: 10px 16px;
    border-radius: 10px;
    font-size: 12px;
    font-weight: 500;
    box-shadow: 0 8px 20px rgba(0,0,0,0.2);
    transition: transform 0.3s cubic-bezier(0.34, 1.56, 0.64, 1);
    z-index: 100;
    white-space: nowrap;
    max-width: 90%;
    overflow: hidden;
    text-overflow: ellipsis;
  }

  .snackbar.show {
    transform: translateX(-50%) translateY(0);
  }
</style>
</head>
<body>

<div class="card">
  <div id="view-input" class="view">
    <div class="header">
      <div class="shield-badge">
        <svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">
          <path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/>
        </svg>
      </div>
      <h2>SSH SOCKS5 Tunnel</h2>
      <div class="subtitle">Native Go • 127.0.0.1:1080</div>
    </div>

    <div class="md-field">
      <input type="text" id="username" placeholder=" " autocomplete="off" />
      <label for="username">Username</label>
    </div>

    <div class="md-field">
      <input type="text" id="host" placeholder=" " autocomplete="off" />
      <label for="host">Host / IP Server</label>
    </div>

    <button id="btn-connect" class="md-btn" onclick="openPasswordModal()">
      <span>Connect</span>
    </button>
  </div>

  <div id="view-connected" class="view connected-view hidden">
    <div class="pulse-wrapper" id="pulse-box">
      <div class="pulse-ring"></div>
      <div class="pulse-ring"></div>
      <div class="check-circle">
        <svg class="checkmark-svg" viewBox="0 0 36 36">
          <path class="checkmark-path" d="M8 18.5 L15 25.5 L28 11.5" />
        </svg>
      </div>
    </div>

    <div class="status-title">Terkoneksi</div>
    <div class="pill-info" id="conn-detail">user@host • :1080</div>

    <button class="md-btn danger" onclick="disconnectSSH()">
      Putuskan Koneksi
    </button>
  </div>
</div>

<div id="modal-password" class="modal-backdrop">
  <div class="modal-dialog">
    <div class="modal-title">Autentikasi SSH</div>
    <div class="modal-desc" id="modal-target">Masukkan password server</div>
    <div class="md-field" style="margin-bottom: 10px;">
      <input type="password" id="password-input" placeholder=" " onkeydown="if(event.key==='Enter') submitConnect()" />
      <label for="password-input">Password</label>
    </div>
    <div class="modal-actions">
      <button class="btn-text" onclick="closePasswordModal()">Batal</button>
      <button class="md-btn btn-small" onclick="submitConnect()">Masuk</button>
    </div>
  </div>
</div>

<div id="snackbar" class="snackbar">Pesan notifikasi</div>

<script>
  document.querySelectorAll('.md-btn').forEach(btn => {
    btn.addEventListener('click', function(e) {
      const circle = document.createElement('span');
      const diameter = Math.max(this.clientWidth, this.clientHeight);
      const radius = diameter / 2;
      const rect = this.getBoundingClientRect();
      circle.style.width = circle.style.height = diameter + 'px';
      circle.style.left = (e.clientX - rect.left - radius) + 'px';
      circle.style.top = (e.clientY - rect.top - radius) + 'px';
      circle.classList.add('ripple');
      const old = this.querySelector('.ripple');
      if (old) old.remove();
      this.appendChild(circle);
    });
  });

  window.addEventListener('DOMContentLoaded', async () => {
    if (window.goGetConfig) {
      const cfg = await window.goGetConfig();
      if (cfg.username) document.getElementById('username').value = cfg.username;
      if (cfg.host) document.getElementById('host').value = cfg.host;
    }
  });

  function showToast(msg) {
    const sb = document.getElementById('snackbar');
    sb.textContent = msg;
    sb.classList.add('show');
    setTimeout(() => sb.classList.remove('show'), 3200);
  }

  function openPasswordModal() {
    const user = document.getElementById('username').value.trim();
    const host = document.getElementById('host').value.trim();
    if (!user || !host) {
      showToast("Username dan Host wajib diisi!");
      return;
    }
    document.getElementById('modal-target').textContent = "Password untuk " + user + "@" + host;
    const passInput = document.getElementById('password-input');
    passInput.value = "";
    document.getElementById('modal-password').classList.add('active');
    setTimeout(() => passInput.focus(), 150);
  }

  function closePasswordModal() {
    document.getElementById('modal-password').classList.remove('active');
  }

  async function submitConnect() {
    const user = document.getElementById('username').value.trim();
    const host = document.getElementById('host').value.trim();
    const pass = document.getElementById('password-input').value;

    closePasswordModal();
    setLoading(true);

    const res = await window.goConnectSSH(user, host, pass);
    setLoading(false);

    if (res.status === "ok") {
      switchToConnected(user, host);
    } else {
      showToast(res.message || "Gagal terhubung");
    }
  }

  function setLoading(isLoading) {
    const btn = document.getElementById('btn-connect');
    btn.disabled = isLoading;
    btn.innerHTML = isLoading
      ? '<div class="spinner"></div><span>Menghubungkan...</span>'
      : '<span>Connect</span>';
  }

  function switchToConnected(user, host) {
    document.getElementById('conn-detail').textContent = user + "@" + host + " • 127.0.0.1:1080";
    document.getElementById('view-input').classList.add('hidden');
    document.getElementById('view-connected').classList.remove('hidden');

    const pulseBox = document.getElementById('pulse-box');
    pulseBox.classList.remove('animate-check');
    void pulseBox.offsetWidth;
    pulseBox.classList.add('animate-check');
  }

  function switchToInput(reason) {
    document.getElementById('view-connected').classList.add('hidden');
    document.getElementById('view-input').classList.remove('hidden');
    setLoading(false);
    if (reason) showToast(reason);
  }

  async function disconnectSSH() {
    await window.goDisconnectSSH();
    switchToInput("Koneksi diputuskan");
  }

  window.onUnexpectedDisconnect = function(reason) {
    switchToInput(reason);
  };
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

func connectSSH(user, host, password string) Response {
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
		HostKeyCallback: ssh.InsecureIgnoreHostKey(), // Otomatis 'yes' saat pertama kali konek
		Timeout:         10 * time.Second,
	}

	client, err := ssh.Dial("tcp", target, sshCfg)
	if err != nil {
		return Response{Status: "error", Message: "Gagal: " + err.Error()}
	}

	// Buat server SOCKS5 yang mem-forward koneksi lewat SSH
	socksConf := &socks5.Config{
		Dial: func(ctx context.Context, network, addr string) (net.Conn, error) {
			return client.Dial(network, addr)
		},
	}
	server, err := socks5.New(socksConf)
	if err != nil {
		_ = client.Close()
		return Response{Status: "error", Message: "Gagal init SOCKS5: " + err.Error()}
	}

	ln, err := net.Listen("tcp", "127.0.0.1:"+SocksPort)
	if err != nil {
		_ = client.Close()
		return Response{Status: "error", Message: "Port 1080 sedang dipakai!"}
	}

	mu.Lock()
	sshClient = client
	listener = ln
	isRunning = true
	mu.Unlock()

	// Jalankan SOCKS5 listener di background
	go func() {
		_ = server.Serve(ln)
	}()

	// Keepalive & pantau jika koneksi putus mendadak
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

	return Response{Status: "ok"}
}

func main() {
	w := webview.New(false)
	defer w.Destroy()
	appWindow = w

	w.SetTitle("SSH SOCKS5 Tunnel")
	w.SetSize(360, 430, webview.HintFixed)

	_ = w.Bind("goGetConfig", func() Config {
		return getConfig()
	})

	_ = w.Bind("goConnectSSH", func(user, host, password string) Response {
		return connectSSH(user, host, password)
	})

	_ = w.Bind("goDisconnectSSH", func() bool {
		cleanup()
		return true
	})

	w.SetHtml(htmlUI)
	w.Run()
	cleanup()
}
