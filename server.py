#!/usr/bin/env python3
"""
Simple HTTP server that serves DOT graphs from the Lean backward solver.

Usage:
    python server.py [port]

Endpoints:
    GET /graph         - Get DOT graph with default fuel (50)
    GET /graph?fuel=N  - Get DOT graph with specified fuel

    # New BackwardSearch endpoints (stateful):
    GET /new/init      - Initialize new exploration
    GET /new/choices   - Get available choices
    GET /new/apply?idx=N - Apply choice at index N
    GET /new/back      - Go back one step
    GET /new/dot       - Get DOT visualization
    GET /new/state     - Get current state summary
    GET /new/reset     - Reset to initial state

Example:
    curl http://localhost:8080/graph?fuel=20
    curl http://localhost:8080/new/choices
"""

from http.server import HTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs
import subprocess
import os
import threading
import socketserver
import signal
import json
import sys
import time


class BackwardSearchREPL:
    """Manages a long-running Lean REPL process for BackwardSearch using a queue."""

    def __init__(self):
        self.process = None
        self.lock = threading.Lock()
        self.cwd = os.path.dirname(os.path.abspath(__file__))
        self.output_queue = None
        self.reader_thread = None
        self.stderr_thread = None
        self.master_file = None
        self.current_lemma = "secrecy"

    def start(self, lemma=None):
        """Start the Lean REPL process."""
        if self.process is not None and self.process.poll() is None:
            return True

        if lemma:
            self.current_lemma = lemma

        print(f"[REPL] Starting Lean REPL process (lemma: {self.current_lemma})...", file=sys.stderr)
        print(f"[REPL] Working directory: {self.cwd}", file=sys.stderr)
        try:
            import queue
            import pty
            import io
            self.output_queue = queue.Queue()

            # Use full path to lake in case PATH isn't set correctly
            import shutil
            lake_path = shutil.which("lake") or "/Users/arquintlinard/.elan/bin/lake"
            cmd = [lake_path, "env", "lean", "--run", "TamaleanMinimal/BackwardSearchServer.lean", self.current_lemma]
            print(f"[REPL] Command: {' '.join(cmd)}", file=sys.stderr)

            # Use PTY to make Lean think it's running in a terminal (forces line buffering)
            master_fd, slave_fd = pty.openpty()

            self.process = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=slave_fd,
                stderr=subprocess.PIPE,
                text=True,
                cwd=self.cwd,
                bufsize=1
            )
            os.close(slave_fd)  # Close slave in parent

            # Wrap master fd as a file object for reading
            self.master_file = os.fdopen(master_fd, 'r')
            print(f"[REPL] Process started with PID {self.process.pid}", file=sys.stderr)

            # Start reader threads
            # IMPORTANT: Capture queue/file as local variables so old reader threads
            # from a previous REPL process don't write EOF into the new queue
            local_queue = self.output_queue
            local_master = self.master_file
            local_process = self.process

            def stdout_reader(q=local_queue, f=local_master):
                print("[REPL] Stdout reader thread started (PTY)", file=sys.stderr)
                try:
                    while True:
                        line = f.readline()
                        if not line:
                            print("[REPL] Stdout reader: got empty line, EOF", file=sys.stderr)
                            break
                        line = line.rstrip('\n\r')
                        print(f"[REPL] Stdout reader: got '{line}'", file=sys.stderr)
                        q.put(line)
                except Exception as e:
                    print(f"[REPL] Stdout reader error: {e}", file=sys.stderr)
                q.put(None)  # Signal EOF
                print("[REPL] Stdout reader thread exiting", file=sys.stderr)

            def stderr_reader(p=local_process):
                print("[REPL] Stderr reader thread started", file=sys.stderr)
                try:
                    while True:
                        line = p.stderr.readline()
                        if not line:
                            break
                        print(f"[REPL stderr] {line.rstrip()}", file=sys.stderr)
                except Exception as e:
                    print(f"[REPL] Stderr reader error: {e}", file=sys.stderr)
                print("[REPL] Stderr reader thread exiting", file=sys.stderr)

            self.reader_thread = threading.Thread(target=stdout_reader, daemon=True)
            self.reader_thread.start()
            self.stderr_thread = threading.Thread(target=stderr_reader, daemon=True)
            self.stderr_thread.start()
            print("[REPL] Reader threads started", file=sys.stderr)

            # Read the initial banner lines with timeout
            if self._read_until_ready(timeout=60):
                print("[REPL] Started successfully", file=sys.stderr)
                return True
            else:
                print("[REPL] Failed to start - timeout waiting for READY", file=sys.stderr)
                self._kill_process()
                return False
        except Exception as e:
            print(f"[REPL] Failed to start: {e}", file=sys.stderr)
            return False

    def _kill_process(self):
        """Kill the process if it exists."""
        if hasattr(self, 'master_file') and self.master_file:
            try:
                self.master_file.close()
            except:
                pass
            self.master_file = None
        if self.process:
            try:
                self.process.kill()
                self.process.wait(timeout=2)
            except:
                pass
            self.process = None

    def _read_until_ready(self, timeout=30):
        """Read output until we see READY. Returns True on success."""
        import queue
        start_time = time.time()
        lines = []

        while True:
            remaining = timeout - (time.time() - start_time)
            if remaining <= 0:
                print(f"[REPL] Timeout after {timeout}s, lines so far: {lines}", file=sys.stderr)
                return False

            try:
                line = self.output_queue.get(timeout=min(remaining, 1.0))
                if line is None:
                    print("[REPL] EOF on stdout", file=sys.stderr)
                    return False
                print(f"[REPL] Read: {line}", file=sys.stderr)
                if line == "READY":
                    return True
                lines.append(line)
            except queue.Empty:
                if self.process and self.process.poll() is not None:
                    print(f"[REPL] Process died, return code: {self.process.returncode}", file=sys.stderr)
                    return False

    def _read_response(self, timeout=30):
        """Read response until ---END---. Returns (success, response)."""
        import queue
        start_time = time.time()
        lines = []

        while True:
            remaining = timeout - (time.time() - start_time)
            if remaining <= 0:
                return (False, "Timeout waiting for response")

            try:
                line = self.output_queue.get(timeout=min(remaining, 1.0))
                if line is None:
                    return (False, "EOF")
                if line == "---END---":
                    return (True, '\n'.join(lines))
                lines.append(line)
            except queue.Empty:
                if self.process and self.process.poll() is not None:
                    return (False, "Process died")

    def send_command(self, cmd):
        """Send a command and get the response."""
        with self.lock:
            if self.process is None or self.process.poll() is not None:
                if not self.start():
                    return json.dumps({"status": "error", "message": "Failed to start REPL"})

            try:
                print(f"[REPL] Sending: {cmd}", file=sys.stderr)
                self.process.stdin.write(cmd + "\n")
                self.process.stdin.flush()

                success, response = self._read_response()
                if not success:
                    print(f"[REPL] Read response failed: {response}", file=sys.stderr)
                    self._kill_process()
                    return json.dumps({"status": "error", "message": response})

                print(f"[REPL] Response: {response[:100]}...", file=sys.stderr)

                if not self._read_until_ready(timeout=10):
                    print("[REPL] Failed to get READY after response", file=sys.stderr)
                    self._kill_process()
                    return json.dumps({"status": "error", "message": "REPL not ready after command"})

                return response
            except Exception as e:
                print(f"[REPL] Error: {e}", file=sys.stderr)
                self._kill_process()
                return json.dumps({"status": "error", "message": f"REPL error: {str(e)}"})

    def stop(self):
        """Stop the REPL process."""
        with self.lock:
            if self.process:
                try:
                    self.process.stdin.write("quit\n")
                    self.process.stdin.flush()
                    self.process.wait(timeout=5)
                except:
                    pass
                self._kill_process()

    def restart_with_lemma(self, lemma):
        """Restart the REPL with a different lemma. Returns True on success."""
        with self.lock:
            self.current_lemma = lemma
            # Kill existing process
            if self.process:
                try:
                    self.process.stdin.write("quit\n")
                    self.process.stdin.flush()
                    self.process.wait(timeout=2)
                except:
                    pass
                self._kill_process()
            self.process = None  # Force start() to create a new process
        # start() acquires its own lock
        return self.start(lemma)


# Global REPL instance
backward_search_repl = BackwardSearchREPL()


class GraphHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        parsed = urlparse(self.path)

        if parsed.path == "/graph":
            # Parse query params
            params = parse_qs(parsed.query)
            fuel = params.get("fuel", ["50"])[0]
            style = params.get("style", ["tree"])[0]  # "tree", "tamarin", or "html"
            # Path is like a directory structure (Tamarin-style): /b2Send/r1Receive
            # The path determines how deep to show - no separate depth parameter needed
            path = params.get("path", [""])[0]
            lemma = params.get("lemma", ["secrecy"])[0]  # "secrecy", "running_fresh", "agreement_a", "agreement_b"

            # Run Lean to generate DOT or HTML
            cwd = os.path.dirname(os.path.abspath(__file__))
            result = subprocess.run(
                ["lake", "env", "lean", "--run", "TamaleanMinimal/GenDOT.lean", fuel, style, path, lemma],
                capture_output=True,
                text=True,
                cwd=cwd
            )

            if result.returncode != 0:
                self.send_response(500)
                self.send_header("Content-Type", "text/plain")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                self.wfile.write(f"Error: {result.stderr}".encode())
            else:
                content_type = "text/html" if style == "html" else "text/plain"
                self.send_response(200)
                self.send_header("Content-Type", content_type)
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                self.wfile.write(result.stdout.encode())

        elif parsed.path == "/":
            # Interactive exploration: dynamic tree on left (grows as you explore), graph on right
            self.send_response(200)
            self.send_header("Content-Type", "text/html")
            self.end_headers()
            html = """<!DOCTYPE html>
<html>
<head>
    <title>Tamalean Proof Explorer</title>
    <script src="https://unpkg.com/@viz-js/viz@3.12.0/lib/viz-standalone.js"></script>
    <style>
        * { box-sizing: border-box; }
        body { font-family: monospace; margin: 0; padding: 10px; height: 100vh; font-size: 12px; }
        h1 { margin: 0 0 10px 0; font-size: 16px; }
        #container { display: flex; height: calc(100vh - 60px); gap: 10px; }
        #tree-panel { width: 35%; overflow: auto; border: 1px solid #ccc; padding: 10px; background: #fff; }
        #right-panel { width: 65%; display: flex; flex-direction: column; gap: 10px; }
        #graph-panel { flex: 1; overflow: auto; border: 1px solid #ccc; background: #fff; }
        #lean-panel { height: 220px; min-height: 100px; border: 1px solid #ccc; background: #1e1e1e; color: #d4d4d4; padding: 10px; overflow: auto; }
        #lean-panel pre { margin: 0; white-space: pre-wrap; font-size: 11px; }
        #lean-panel .panel-header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 5px; }
        #lean-panel .panel-header span { color: #888; font-size: 10px; }
        #lean-panel button { background: #333; color: #ccc; border: 1px solid #555; padding: 2px 8px; cursor: pointer; font-size: 10px; }
        #lean-panel button:hover { background: #444; }
        #controls { margin-bottom: 10px; }

        /* Tamarin-style proof tree */
        .proof-tree { font-family: monospace; font-size: 11px; line-height: 1.6; }
        .solve { margin-left: 16px; }
        .solve-keyword { color: #000; }
        .goal-text { color: #666; }
        .case { margin-left: 16px; }
        .case-link { color: #0066cc; text-decoration: none; cursor: pointer; }
        .case-link:hover { text-decoration: underline; }
        .case-link.current { background: #FFD700; padding: 1px 4px; border-radius: 2px; }
        .case-link.next-step { color: #0066cc; font-weight: bold; }
        .sorry { color: #cc6600; font-style: italic; margin-left: 8px; }
        .qed { color: #006600; font-weight: bold; }
        .closed-reason { color: #006600; font-size: 10px; margin-left: 16px; }

        /* Graph panel */
        #graph-panel svg { max-width: 100%; height: auto; }

        /* Controls */
        #controls button { margin-right: 8px; padding: 4px 12px; cursor: pointer; }
        #status { color: #666; }
    </style>
</head>
<body>
    <h1>Tamalean Proof Explorer</h1>
    <div id="controls">
        <select id="lemma-select" onchange="switchLemma()">
            <option value="secrecy">Nonce Secrecy</option>
            <option value="running_fresh">Running → Fresh</option>
            <option value="agreement_a">Agreement A</option>
            <option value="agreement_b">Agreement B</option>
        </select>
        <button onclick="reset()">Reset</button>
        <button onclick="goBack()">Back</button>
        <span id="status" style="margin-left: 20px;"></span>
    </div>
    <div id="container">
        <div id="tree-panel"></div>
        <div id="right-panel">
            <div id="graph-panel">Loading...</div>
            <div id="lean-panel">
                <div class="panel-header">
                    <span>BackwardProofTree (Lean)</span>
                    <button onclick="copyLean()">Copy</button>
                </div>
                <pre id="lean-code">-- Loading...</pre>
            </div>
        </div>
    </div>
    <script>
        let vizInstance = null;
        let currentPath = '';
        let explorationTree = {}; // Stores the explored tree structure

        async function initViz() {
            vizInstance = await Viz.instance();
        }
        initViz();

        // Get path from URL query parameter
        function getPathFromURL() {
            const params = new URLSearchParams(window.location.search);
            return params.get('path') || '';
        }

        // Update URL to reflect current path
        function updateURL(path, pushState = true) {
            const url = path ? '/?path=' + encodeURIComponent(path) : '/';
            if (pushState) {
                history.pushState({ path: path }, '', url);
            } else {
                history.replaceState({ path: path }, '', url);
            }
        }

        // Handle browser back/forward buttons
        window.addEventListener('popstate', async (event) => {
            const path = event.state?.path || getPathFromURL();
            await loadGraph(path, false); // false = don't push to history
        });

        function copyLean() {
            const code = document.getElementById('lean-code').textContent;
            navigator.clipboard.writeText(code).then(() => {
                const btn = document.querySelector('#lean-panel button');
                btn.textContent = 'Copied!';
                setTimeout(() => btn.textContent = 'Copy', 1500);
            });
        }

        function switchLemma() {
            explorationTree = {};
            loadGraph('');
        }

        function reset() {
            explorationTree = {};
            loadGraph('');
        }

        function goBack() {
            history.back();
        }

        function renderTree() {
            const container = document.getElementById('tree-panel');
            container.innerHTML = '<div class="proof-tree">' + renderNode('', explorationTree, 0) + '</div>';
        }

        // Tamarin-style proof tree rendering
        function renderNode(path, node, depth) {
            if (!node || !node.goal) return '';

            const isCurrent = path === currentPath;
            let html = '';

            // Show solve( goal ) - Tamarin style
            html += '<div class="solve">';
            html += '<span class="solve-keyword">solve</span>( ';
            html += `<span class="goal-text">${escapeHtml(node.goal)}</span>`;
            html += ' )';

            // Show cases (rules) - each as a clickable link
            if (node.rules && node.rules.length > 0) {
                for (const rule of node.rules) {
                    const rulePath = path ? path + '/' + rule : rule;
                    const isExplored = node.children && node.children[rule];
                    const isCurrentRule = currentPath === rulePath || currentPath.startsWith(rulePath + '/');

                    html += '<div class="case">';
                    const linkClass = isCurrentRule ? 'case-link current' : (isExplored ? 'case-link' : 'case-link next-step');
                    html += `<a class="${linkClass}" onclick="selectRule('${rulePath}')">case ${rule}</a>`;

                    if (isExplored && node.children[rule]) {
                        // Recursively render the explored subtree
                        html += renderNode(rulePath, node.children[rule], depth + 1);
                    } else if (!isExplored) {
                        // Not explored yet - show "by sorry"
                        html += '<span class="sorry">by sorry</span>';
                    }
                    html += '</div>';
                }
            }

            // Show closed status (qed or contradiction)
            if (node.closed) {
                if (node.closedType === 'forbidden-satisfied') {
                    html += '<div class="qed">qed</div>';
                } else {
                    html += `<div class="closed-reason">(${escapeHtml(node.closed)})</div>`;
                }
            }

            html += '</div>';
            return html;
        }

        function escapeHtml(str) {
            return str.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
        }

        async function selectRule(path) {
            await loadGraph(path);
        }

        async function loadGraph(path, updateBrowserHistory = true) {
            currentPath = path;

            // Update browser URL
            if (updateBrowserHistory) {
                updateURL(path, true);
            }

            document.getElementById('graph-panel').innerHTML = 'Loading...';
            document.getElementById('status').textContent = path ? 'Path: ' + path : 'Initial state';

            try {
                // Use moderate fuel - path controls depth but we need enough for the search
                const lemma = document.getElementById('lemma-select').value;
                const url = '/graph?fuel=20&style=tamarin&path=' + encodeURIComponent(path) + '&lemma=' + lemma;
                const response = await fetch(url);
                const fullResponse = await response.text();

                if (fullResponse.startsWith('Error:')) {
                    document.getElementById('graph-panel').innerHTML = '<pre>' + fullResponse + '</pre>';
                    return;
                }

                // Split response: DOT ===LEAN=== Lean expression
                const parts = fullResponse.split('\\n===LEAN===\\n');
                const dot = parts[0];
                const leanCode = parts.length > 1 ? parts[1] : '-- No Lean expression';
                document.getElementById('lean-code').textContent = leanCode;

                // Extract info from DOT to update exploration tree
                updateExplorationTree(path, dot);
                renderTree();

                // Render graph
                if (!vizInstance) vizInstance = await Viz.instance();
                const svg = vizInstance.renderSVGElement(dot);
                document.getElementById('graph-panel').innerHTML = '';
                document.getElementById('graph-panel').appendChild(svg);

                // Make next step nodes clickable
                svg.querySelectorAll('a').forEach(link => {
                    const href = link.getAttribute('xlink:href') || link.getAttribute('href');
                    if (href && href.startsWith('/graph')) {
                        link.style.cursor = 'pointer';
                        link.addEventListener('click', async (e) => {
                            e.preventDefault();
                            const linkUrl = new URL(href, window.location.origin);
                            const newPath = linkUrl.searchParams.get('path') || '';
                            await loadGraph(newPath);
                        });
                    }
                });
                // Lean expression is already extracted from the tamarin response above
            } catch (e) {
                document.getElementById('graph-panel').innerHTML = 'Error: ' + e;
            }
        }

        function updateExplorationTree(path, dot) {
            // Parse next steps from metadata comment in DOT
            // Format: // META_NEXT_RULES: rule1, rule2, rule3
            const nextSteps = [];
            const metaMatch = dot.match(/META_NEXT_RULES: ([^\\n]+)/);
            if (metaMatch) {
                const rulesStr = metaMatch[1].trim();
                if (rulesStr) {
                    rulesStr.split(', ').forEach(r => nextSteps.push(r.trim()));
                }
            }

            // Parse the current goal from metadata
            let currentSubgoal = '';
            const goalMetaMatch = dot.match(/META_CURRENT_GOAL: ([^\\n]*)/);
            if (goalMetaMatch && goalMetaMatch[1].trim()) {
                currentSubgoal = goalMetaMatch[1].trim();
            }

            // Fallback: for initial state, get the goal from initial_goal node
            if (!currentSubgoal) {
                const goalMatch = dot.match(/initial_goal.*?label="Goal: ([^"]+)"/);
                if (goalMatch) {
                    currentSubgoal = goalMatch[1];
                }
            }

            // Check if closed
            let closedReason = null;
            let closedType = null;
            const closedMatch = dot.match(/closed_\\d+.*?label="([^"]+)"/);
            if (closedMatch) {
                closedReason = closedMatch[1];
                if (closedReason.includes('forbidden')) closedType = 'forbidden-satisfied';
                else if (closedReason.includes('noSource')) closedType = 'no-source';
                else if (closedReason.includes('constraint')) closedType = 'constraint-conflict';
                else if (closedReason.includes('cycle')) closedType = 'cycle';
                else if (closedReason.includes('FUEL')) closedType = 'fuel-exhausted';
                currentSubgoal = '✓ Closed';
            }

            // Navigate to the correct node in the tree
            const pathParts = path ? path.split('/') : [];
            let node = explorationTree;

            // Initialize root if needed
            if (!node.goal) {
                node.goal = currentSubgoal || 'Start';
                node.rules = nextSteps;
                node.children = {};
            }

            // Walk down the path, creating nodes as needed
            for (let i = 0; i < pathParts.length; i++) {
                const part = pathParts[i];
                if (!node.children) node.children = {};
                if (!node.children[part]) {
                    node.children[part] = { goal: '...', rules: [], children: {} };
                }
                node = node.children[part];
            }

            // Update current node with fetched info
            node.goal = currentSubgoal || (pathParts.length > 0 ? pathParts[pathParts.length - 1] : 'Start');
            node.rules = nextSteps;
            if (closedReason) {
                node.closed = closedReason;
                node.closedType = closedType;
            }
        }

        // Load a path and all its prefixes to populate the tree correctly
        async function loadPathWithPrefixes(path) {
            if (!path) {
                await loadGraph('', false);
                return;
            }

            // Build list of prefixes: '', 'a', 'a/b', 'a/b/c', etc.
            const parts = path.split('/');
            const prefixes = [''];
            for (let i = 0; i < parts.length; i++) {
                prefixes.push(parts.slice(0, i + 1).join('/'));
            }

            // Load each prefix in order to populate the tree
            for (const prefix of prefixes) {
                await loadGraph(prefix, false);
            }
        }

        // Start with path from URL (if any) or initial state
        const initialPath = getPathFromURL();
        loadPathWithPrefixes(initialPath).then(() => {
            // Replace current history entry with proper state
            history.replaceState({ path: initialPath }, '', window.location.href);
        });
    </script>
</body>
</html>"""
            self.wfile.write(html.encode())

        # === New BackwardSearch routes ===
        elif parsed.path.startswith("/new/"):
            self._handle_new_route(parsed)

        elif parsed.path == "/new":
            # Serve the new explorer UI
            self._serve_new_explorer()

        else:
            self.send_error(404)

    def _handle_new_route(self, parsed):
        """Handle /new/* routes for the new BackwardSearch implementation."""
        params = parse_qs(parsed.query)
        route = parsed.path[5:]  # Remove "/new/" prefix

        if route == "init":
            lemma = params.get("lemma", ["secrecy"])[0] or "secrecy"
            if backward_search_repl.restart_with_lemma(lemma):
                response = json.dumps({"status": "ok", "message": f"Initialized with {lemma}"})
            else:
                response = json.dumps({"status": "error", "message": f"Failed to restart REPL with {lemma}"})
        elif route == "choices":
            response = backward_search_repl.send_command("choices")
        elif route == "apply":
            idx = params.get("idx", ["0"])[0]
            response = backward_search_repl.send_command(f"apply {idx}")
        elif route == "goal":
            idx = params.get("idx", ["0"])[0]
            response = backward_search_repl.send_command(f"goal {idx}")
        elif route == "lean":
            response = backward_search_repl.send_command("lean")
        elif route == "apply_name":
            rule = params.get("rule", [""])[0]
            response = backward_search_repl.send_command(f"apply_name {rule}")
        elif route == "path":
            path = params.get("p", [""])[0]
            response = backward_search_repl.send_command(f"path {path}")
        elif route == "back":
            response = backward_search_repl.send_command("back")
        elif route == "dot":
            response = backward_search_repl.send_command("dot")
        elif route == "state":
            response = backward_search_repl.send_command("state")
        elif route == "subst":
            response = backward_search_repl.send_command("subst")
        elif route == "reset":
            lemma = params.get("lemma", [""])[0]
            if lemma and lemma != backward_search_repl.current_lemma:
                # Different lemma: restart the REPL
                if backward_search_repl.restart_with_lemma(lemma):
                    response = json.dumps({"status": "ok", "message": f"Reset with {lemma}"})
                else:
                    response = json.dumps({"status": "error", "message": f"Failed to restart REPL with {lemma}"})
            else:
                # Same lemma or no lemma: use REPL reset command
                response = backward_search_repl.send_command("reset")
        else:
            self.send_error(404)
            return

        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(response.encode())

    def _serve_new_explorer(self):
        """Serve the new BackwardSearch explorer UI with Tamarin-style tree view and path navigation."""
        self.send_response(200)
        self.send_header("Content-Type", "text/html")
        self.end_headers()
        html = """<!DOCTYPE html>
<html>
<head>
    <title>Tamalean Proof Explorer (Fast)</title>
    <script src="https://unpkg.com/@viz-js/viz@3.12.0/lib/viz-standalone.js"></script>
    <style>
        * { box-sizing: border-box; }
        body { font-family: monospace; margin: 0; padding: 10px; height: 100vh; font-size: 12px; }
        h1 { margin: 0 0 10px 0; font-size: 16px; }
        #container { display: flex; height: calc(100vh - 60px); gap: 10px; }
        #tree-panel { width: 35%; overflow: auto; border: 1px solid #ccc; padding: 10px; background: #fff; }
        #right-panel { width: 65%; display: flex; flex-direction: column; gap: 10px; }
        #graph-panel { flex: 1; overflow: auto; border: 1px solid #ccc; background: #fff; }
        #lean-panel { height: 220px; min-height: 100px; border: 1px solid #ccc; background: #1e1e1e; color: #d4d4d4; padding: 10px; overflow: auto; }
        #lean-panel pre { margin: 0; white-space: pre-wrap; font-size: 11px; }
        #lean-panel .panel-header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 5px; }
        #lean-panel .panel-header span { color: #888; font-size: 10px; }
        #lean-panel button { background: #333; color: #ccc; border: 1px solid #555; padding: 2px 8px; cursor: pointer; font-size: 10px; }
        #lean-panel button:hover { background: #444; }
        #controls { margin-bottom: 10px; }

        /* Tamarin-style proof tree */
        .proof-tree { font-family: monospace; font-size: 11px; line-height: 1.6; }
        .solve { margin-left: 16px; }
        .solve-keyword { color: #000; }
        .goal-text { color: #666; }
        .case { margin-left: 16px; }
        .case-link { color: #0066cc; text-decoration: none; cursor: pointer; }
        .case-link:hover { text-decoration: underline; }
        .case-link.current { background: #FFD700; padding: 1px 4px; border-radius: 2px; }
        .case-link.next-step { color: #0066cc; font-weight: bold; }
        .sorry { color: #cc6600; font-style: italic; margin-left: 8px; }
        .qed { color: #006600; font-weight: bold; }
        .no-source { color: #990000; font-size: 10px; margin-left: 8px; }
        .contradiction { color: #FF0000; font-weight: bold; font-size: 11px; margin-left: 8px; background: #FFE0E0; padding: 2px 6px; border-radius: 3px; }

        /* Graph panel */
        #graph-panel svg { max-width: 100%; height: auto; }

        /* Controls */
        #controls button { margin-right: 8px; padding: 4px 12px; cursor: pointer; }
        #status { color: #666; margin-left: 20px; }

        /* Goal picker */
        #goal-picker { margin-bottom: 10px; padding: 8px; background: #f5f5f5; border: 1px solid #ddd; border-radius: 4px; }
        #goal-picker h3 { margin: 0 0 8px 0; font-size: 12px; color: #333; }
        .goal-item { padding: 4px 8px; margin: 2px 0; cursor: pointer; border-radius: 3px; }
        .goal-item:hover { background: #e0e0e0; }
        .goal-item.selected { background: #FFD700; font-weight: bold; }
        .goal-index { color: #666; font-size: 10px; margin-right: 6px; }

        /* Constraints panel */
        #constraints-panel { margin-top: 15px; padding: 10px; background: #fafafa; border: 1px solid #ddd; border-radius: 4px; }
        #constraints-panel h3 { margin: 0 0 8px 0; font-size: 12px; color: #333; }
        #fr-constraints { font-family: monospace; font-size: 11px; color: #555; }
        #fr-constraints .constraint { display: inline-block; margin: 2px 4px; padding: 2px 6px; background: #e8e8e8; border-radius: 3px; }
    </style>
</head>
<body>
    <h1>Tamalean Proof Explorer <span style="color: #080; font-size: 12px;">(Fast)</span></h1>
    <div id="controls">
        <select id="lemma-select">
            <option value="secrecy">Nonce Secrecy</option>
            <option value="running_fresh">Running &rarr; Fresh</option>
            <option value="agreement_a">Agreement A</option>
            <option value="agreement_b">Agreement B</option>
        </select>
        <button onclick="switchLemma()">Load Lemma</button>
        <button onclick="reset()">Reset</button>
        <button onclick="goBack()">Back</button>
        <span id="status"></span>
    </div>
    <div id="goal-picker">
        <h3>Goals (click to select):</h3>
        <div id="goal-list">Loading...</div>
    </div>
    <div id="container">
        <div id="tree-panel"></div>
        <div id="right-panel">
            <div id="graph-panel">Loading...</div>
            <div id="lean-panel">
                <div class="panel-header">
                    <span>BackwardProofTree (Lean)</span>
                    <button onclick="copyLean()">Copy</button>
                </div>
                <pre id="lean-code">-- Loading...</pre>
            </div>
        </div>
    </div>
    <div id="constraints-panel">
        <h3>Accumulated Constraints:</h3>
        <div id="fr-constraints"></div>
    </div>
    <script>
        let vizInstance = null;
        let currentPath = '';
        let currentGoalIdx = 0;
        let allGoals = [];
        let explorationTree = {};

        async function initViz() {
            vizInstance = await Viz.instance();
        }
        initViz();

        function copyLean() {
            const code = document.getElementById('lean-code').textContent;
            navigator.clipboard.writeText(code).then(() => {
                const btn = document.querySelector('#lean-panel button');
                btn.textContent = 'Copied!';
                setTimeout(() => btn.textContent = 'Copy', 1500);
            });
        }

        async function updateLeanPanel() {
            try {
                const response = await fetch('/new/lean');
                const data = await response.json();
                if (data.status === 'ok' && data.lean) {
                    document.getElementById('lean-code').textContent = data.lean;
                } else {
                    document.getElementById('lean-code').textContent = '-- ' + (data.message || 'No tree');
                }
            } catch (e) {
                document.getElementById('lean-code').textContent = '-- Error: ' + e;
            }
        }

        async function switchLemma() {
            const lem = document.getElementById('lemma-select').value;
            document.getElementById('status').textContent = 'Switching to ' + lem + '...';
            explorationTree = {};
            try {
                await fetch('/new/init?lemma=' + lem);
                await navigateToPath('');
            } catch (e) {
                document.getElementById('status').textContent = 'Error: ' + e;
            }
        }

        function renderGoalPicker() {
            const container = document.getElementById('goal-list');
            if (!allGoals || allGoals.length === 0) {
                container.innerHTML = '<div style="color: #666;">No goals</div>';
                return;
            }
            let html = '';
            for (let i = 0; i < allGoals.length; i++) {
                const goal = allGoals[i];
                const selectedClass = goal.selected === 'true' || i === currentGoalIdx ? 'selected' : '';
                html += '<div class="goal-item ' + selectedClass + '" onclick="selectGoal(' + i + ')">';
                html += '<span class="goal-index">[' + i + ']</span>' + escapeHtml(goal.content);
                html += '</div>';
            }
            container.innerHTML = html;
        }

        async function selectGoal(idx) {
            currentGoalIdx = idx;
            try {
                const response = await fetch('/new/goal?idx=' + idx);
                const data = await response.json();
                if (data.status === 'ok') {
                    if (data.allGoals) {
                        allGoals = data.allGoals;
                    }
                    updateTreeFromResponse(currentPath, data);
                    renderGoalPicker();
                    renderTree();
                    await updateLeanPanel();
                    // Reload DOT to update URLs with @goalIdx suffix
                    await loadDOT();
                }
            } catch (e) {
                console.error('Error selecting goal:', e);
            }
        }

        function getPathFromURL() {
            const params = new URLSearchParams(window.location.search);
            return params.get('path') || '';
        }

        function getLemmaFromURL() {
            const params = new URLSearchParams(window.location.search);
            return params.get('lemma') || '';
        }

        function getCurrentLemma() {
            return document.getElementById('lemma-select').value;
        }

        function updateURL(path, pushState = true) {
            const lem = getCurrentLemma();
            let url = '/new';
            const params = [];
            if (lem && lem !== 'secrecy') params.push('lemma=' + encodeURIComponent(lem));
            if (path) params.push('path=' + encodeURIComponent(path));
            if (params.length > 0) url += '?' + params.join('&');
            if (pushState) {
                history.pushState({ path: path, lemma: lem }, '', url);
            } else {
                history.replaceState({ path: path, lemma: lem }, '', url);
            }
        }

        window.addEventListener('popstate', async (event) => {
            const path = event.state?.path || getPathFromURL();
            const lem = event.state?.lemma || getLemmaFromURL() || 'secrecy';
            if (lem !== getCurrentLemma()) {
                document.getElementById('lemma-select').value = lem;
                await fetch('/new/init?lemma=' + lem);
                explorationTree = {};
            }
            await navigateToPath(path, false);
        });

        async function reset() {
            explorationTree = {};
            const lem = document.getElementById('lemma-select').value;
            await fetch('/new/reset?lemma=' + lem);
            await navigateToPath('');
        }

        async function goBack() {
            if (!currentPath) {
                document.getElementById('status').textContent = 'Already at root';
                return;
            }
            const parts = currentPath.split('/');
            parts.pop();
            const newPath = parts.join('/');
            await navigateToPath(newPath);
        }

        function renderTree() {
            const container = document.getElementById('tree-panel');
            if (!explorationTree.goal) {
                container.innerHTML = '<div style="color: #666;">Loading...</div>';
                return;
            }
            container.innerHTML = '<div class="proof-tree">' + renderNode('', explorationTree, 0) + '</div>';
        }

        function renderNode(path, node, depth) {
            if (!node || !node.goal) return '';

            const displayGoal = node.goalOverride || node.goal;
            let html = '<div class="solve">';
            html += '<span class="solve-keyword">solve</span>( ';
            html += '<span class="goal-text">' + escapeHtml(displayGoal) + '</span>';
            html += ' )';

            // Check for contradiction FIRST - if present, show it instead of goals/rules
            if (node.contradiction) {
                const orig = node.contradiction.originalDepth;
                const origRule = node.contradiction.originalRule || 'unknown';
                const conflictType = node.contradiction.type || 'frLinearityViolation';

                if (conflictType === 'freshConstConflict') {
                    html += '<span class="contradiction">⊥ Fr(' + escapeHtml(node.contradiction.term) + ') fresh from #' + orig + ' (' + escapeHtml(origRule) + '), but pub requires const</span>';
                } else {
                    const conf = node.contradiction.conflictDepth;
                    html += '<span class="contradiction">⊥ Fr(' + escapeHtml(node.contradiction.term) + ') claimed at #' + orig + ' (' + escapeHtml(origRule) + ') and #' + conf + '</span>';
                }
            } else {
                // Collect all rules to render: current goal's rules + explored children from other goals
                const renderedRules = new Set();
                const allRules = [];

                // First: rules for the currently selected goal
                if (node.rules) {
                    for (const rule of node.rules) {
                        allRules.push(rule);
                        renderedRules.add(rule);
                    }
                }

                // Then: explored children not already in the rules list (from other goals)
                if (node.children) {
                    for (const childKey of Object.keys(node.children)) {
                        if (!renderedRules.has(childKey)) {
                            allRules.push(childKey);
                            renderedRules.add(childKey);
                        }
                    }
                }

                if (allRules.length > 0) {
                    for (const rule of allRules) {
                        const rulePath = path ? path + '/' + rule : rule;
                        const isExplored = node.children && node.children[rule];
                        const isCurrentRule = currentPath === rulePath || currentPath.startsWith(rulePath + '/');

                        html += '<div class="case">';
                        const linkClass = isCurrentRule ? 'case-link current' : (isExplored ? 'case-link' : 'case-link next-step');
                        html += '<a class="' + linkClass + '" onclick="selectRule(\\'' + escapePath(rulePath) + '\\')">case ' + escapeHtml(rule) + '</a>';

                        if (isExplored && node.children[rule]) {
                            // For @N rules, override the child goal with the correct goal from parent's allGoals
                            const childNode = node.children[rule];
                            const atIdx = rule.indexOf('@');
                            if (atIdx >= 0 && node.allGoals) {
                                const goalIdx = parseInt(rule.substring(atIdx + 1));
                                if (node.allGoals[goalIdx] && node.allGoals[goalIdx].content) {
                                    childNode.goalOverride = node.allGoals[goalIdx].content;
                                }
                            }
                            html += renderNode(rulePath, childNode, depth + 1);
                        } else if (!isExplored) {
                            html += '<span class="sorry">by sorry</span>';
                        }
                        html += '</div>';
                    }
                } else if (node.noSource) {
                    html += '<span class="no-source">(no source)</span>';
                } else if (node.complete) {
                    html += '<span class="qed">qed</span>';
                }
            }

            html += '</div>';
            return html;
        }

        function escapeHtml(str) {
            if (!str) return '';
            return str.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
        }

        function escapePath(str) {
            return str.replace(/'/g, "\\\\'");
        }

        async function selectRule(path) {
            await navigateToPath(path);
        }

        async function navigateToPath(path, updateBrowserHistory = true) {
            currentPath = path;
            if (updateBrowserHistory) {
                updateURL(path, true);
            }

            document.getElementById('graph-panel').innerHTML = 'Loading...';
            document.getElementById('status').textContent = path ? 'Path: ' + path : 'Initial state';

            try {
                const response = await fetch('/new/path?p=' + encodeURIComponent(path));
                const data = await response.json();

                if (data.status === 'error') {
                    document.getElementById('graph-panel').innerHTML = '<pre style="color: red;">' + escapeHtml(data.message) + '</pre>';
                    return;
                }

                updateTreeFromResponse(path, data);
                renderTree();
                updateLeanPanel();
                await loadDOT();
            } catch (e) {
                document.getElementById('graph-panel').innerHTML = 'Error: ' + e;
            }
        }

        function updateTreeFromResponse(path, data) {
            // Update goals list for goal picker
            if (data.allGoals) {
                allGoals = data.allGoals;
                currentGoalIdx = data.selectedGoalIdx || 0;
                renderGoalPicker();
            }

            const pathParts = path ? path.split('/') : [];
            let node = explorationTree;

            if (!node.goal && pathParts.length === 0) {
                node.goal = data.goal || 'Start';
                node.rules = (data.choices || []).map(c => c.rule);
                node.allGoals = data.allGoals || [];
                node.children = {};
                if (data.status === 'complete') node.complete = true;
                if (data.choices && data.choices.length === 0 && !data.contradiction) node.noSource = true;
                if (data.contradiction) node.contradiction = data.contradiction;
                return;
            }

            for (let i = 0; i < pathParts.length; i++) {
                const part = pathParts[i];
                if (!node.children) node.children = {};
                if (!node.children[part]) {
                    node.children[part] = { goal: '...', rules: [], children: {} };
                }
                node = node.children[part];
            }

            node.goal = data.goal || (pathParts.length > 0 ? pathParts[pathParts.length - 1] : 'Start');
            node.rules = (data.choices || []).map(c => c.rule);
            node.allGoals = data.allGoals || [];
            if (data.status === 'complete') node.complete = true;
            if (data.choices && data.choices.length === 0 && data.status !== 'complete' && !data.contradiction) node.noSource = true;
            if (data.contradiction) node.contradiction = data.contradiction;

            // Detect when the applied rule added 0 new subgoals (leaf resolution).
            // Compare parent's goal count with current goal count:
            //   newSubgoalCount = currentGoals - parentGoals + 1
            // If <= 0, this step resolved a goal without adding children.
            if (pathParts.length > 0 && !data.contradiction) {
                let parent = explorationTree;
                for (let i = 0; i < pathParts.length - 1; i++) {
                    if (parent.children && parent.children[pathParts[i]]) {
                        parent = parent.children[pathParts[i]];
                    }
                }
                if (parent && parent.allGoals && parent.allGoals.length > 0) {
                    const parentGoalCount = parent.allGoals.length;
                    const currentGoalCount = (data.allGoals || []).length;
                    const newSubgoalCount = currentGoalCount - parentGoalCount + 1;
                    if (newSubgoalCount <= 0) {
                        node.complete = true;
                        node.rules = [];
                    }
                }
            }
        }

        async function loadDOT() {
            try {
                const response = await fetch('/new/dot');
                const data = await response.json();
                if (data.status === 'ok' && data.dot) {
                    if (!vizInstance) vizInstance = await Viz.instance();
                    const svg = vizInstance.renderSVGElement(data.dot);
                    document.getElementById('graph-panel').innerHTML = '';
                    document.getElementById('graph-panel').appendChild(svg);

                    // Parse and display Fr constraints
                    updateConstraintsDisplay(data.dot);
                }
            } catch (e) {
                document.getElementById('graph-panel').innerHTML = 'Error loading graph: ' + e;
            }
        }

        function updateConstraintsDisplay(dot) {
            const container = document.getElementById('fr-constraints');
            const match = dot.match(/META_FR_CONSTRAINTS: ([^\\n]*)/);
            if (match && match[1].trim()) {
                const constraints = match[1].trim().split(', ').filter(c => c);
                if (constraints.length > 0) {
                    container.innerHTML = constraints.map(c =>
                        '<span class="constraint">' + escapeHtml(c) + '</span>'
                    ).join('');
                    return;
                }
            }
            container.innerHTML = '<span style="color: #999;">None</span>';
        }

        async function loadPathWithPrefixes(path, lemma) {
            // Init REPL with the correct lemma
            if (lemma && lemma !== 'secrecy') {
                await fetch('/new/init?lemma=' + encodeURIComponent(lemma));
            } else {
                await fetch('/new/reset');
            }
            explorationTree = {};

            if (!path) {
                await navigateToPath('', false);
                return;
            }

            const parts = path.split('/');
            const prefixes = [''];
            for (let i = 0; i < parts.length; i++) {
                prefixes.push(parts.slice(0, i + 1).join('/'));
            }

            for (const prefix of prefixes) {
                await navigateToPath(prefix, false);
            }
        }

        // On load: read lemma from URL, set dropdown, init REPL
        const initialLemma = getLemmaFromURL() || 'secrecy';
        document.getElementById('lemma-select').value = initialLemma;
        const initialPath = getPathFromURL();
        loadPathWithPrefixes(initialPath, initialLemma).then(() => {
            history.replaceState({ path: initialPath, lemma: initialLemma }, '', window.location.href);
        });
    </script>
</body>
</html>"""
        self.wfile.write(html.encode())

    def log_message(self, format, *args):
        print(f"[{self.log_date_time_string()}] {format % args}")


def kill_existing_server(port):
    """Kill any existing server.py process using the specified port."""
    import sys
    try:
        # Use lsof to find the process using the port
        result = subprocess.run(
            ["lsof", "-ti", f":{port}"],
            capture_output=True,
            text=True
        )
        if result.returncode == 0 and result.stdout.strip():
            pids = result.stdout.strip().split('\n')
            for pid_str in pids:
                try:
                    pid = int(pid_str)
                    # Check if it's a Python process (likely our server)
                    ps_result = subprocess.run(
                        ["ps", "-p", str(pid), "-o", "command="],
                        capture_output=True,
                        text=True
                    )
                    if ps_result.returncode == 0:
                        cmd = ps_result.stdout.strip()
                        if "python" in cmd.lower() and "server.py" in cmd:
                            print(f"[Server] Killing existing server.py process (PID {pid}) on port {port}", flush=True)
                            os.kill(pid, signal.SIGTERM)
                            time.sleep(0.5)  # Give it time to shut down
                except (ValueError, ProcessLookupError):
                    pass
    except FileNotFoundError:
        # lsof not available (non-Unix system)
        pass


def main():
    import sys
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8080

    # Kill any existing server.py process on this port
    kill_existing_server(port)

    print(f"Starting server at http://localhost:{port}")
    print(f"  - Open http://localhost:{port}/ for the original viewer")
    print(f"  - Open http://localhost:{port}/new for the new BackwardSearch explorer")
    print(f"  - GET http://localhost:{port}/graph?fuel=N for raw DOT")
    print(f"  - /new/init, /new/choices, /new/apply?idx=N, /new/back, /new/dot, /new/state, /new/reset")

    # Build the module first to avoid slow compilation when REPL starts
    print("\n[Server] Building BackwardSearchServer module (this may take a while the first time)...")
    cwd = os.path.dirname(os.path.abspath(__file__))
    build_start = time.time()
    build_result = subprocess.run(
        ["lake", "build", "TamaleanMinimal.BackwardSearchServer"],
        capture_output=True,
        text=True,
        cwd=cwd
    )
    build_time = time.time() - build_start
    if build_result.returncode != 0:
        print(f"[Server] Warning: Build failed after {build_time:.1f}s: {build_result.stderr}", file=sys.stderr)
    else:
        print(f"[Server] Build complete in {build_time:.1f}s.")

    # Pre-start the REPL BEFORE accepting connections
    print("[Server] Pre-starting BackwardSearch REPL...")
    repl_start = time.time()
    if backward_search_repl.start():
        repl_time = time.time() - repl_start
        print(f"[Server] REPL is ready! (started in {repl_time:.1f}s)")
    else:
        repl_time = time.time() - repl_start
        print(f"[Server] Warning: Failed to pre-start REPL after {repl_time:.1f}s - will retry on first request")

    class ThreadingHTTPServer(socketserver.ThreadingMixIn, HTTPServer):
        daemon_threads = True

    server = ThreadingHTTPServer(("", port), GraphHandler)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down...")
        server.shutdown()


if __name__ == "__main__":
    main()
