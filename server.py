#!/usr/bin/env python3
"""
Simple HTTP server that serves DOT graphs from the Lean backward solver.

Usage:
    python server.py [port]

Endpoints:
    GET /graph         - Get DOT graph with default fuel (50)
    GET /graph?fuel=N  - Get DOT graph with specified fuel

Example:
    curl http://localhost:8080/graph?fuel=20
"""

from http.server import HTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs
import subprocess
import os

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

            # Run Lean to generate DOT or HTML
            cwd = os.path.dirname(os.path.abspath(__file__))
            result = subprocess.run(
                ["lake", "env", "lean", "--run", "TamaleanMinimal/GenDOT.lean", fuel, style, path],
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
        #graph-panel { width: 65%; overflow: auto; border: 1px solid #ccc; background: #fff; }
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
        <button onclick="reset()">Reset</button>
        <button onclick="goBack()">Back</button>
        <span id="status" style="margin-left: 20px;"></span>
    </div>
    <div id="container">
        <div id="tree-panel"></div>
        <div id="graph-panel">Loading...</div>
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
                const url = '/graph?fuel=20&style=tamarin&path=' + encodeURIComponent(path);
                const response = await fetch(url);
                const dot = await response.text();

                if (dot.startsWith('Error:')) {
                    document.getElementById('graph-panel').innerHTML = '<pre>' + dot + '</pre>';
                    return;
                }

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

        else:
            self.send_error(404)

    def log_message(self, format, *args):
        print(f"[{self.log_date_time_string()}] {format % args}")


def main():
    import sys
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8080

    print(f"Starting server at http://localhost:{port}")
    print(f"  - Open http://localhost:{port}/ for the viewer")
    print(f"  - GET http://localhost:{port}/graph?fuel=N for raw DOT")

    server = HTTPServer(("", port), GraphHandler)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down...")
        server.shutdown()


if __name__ == "__main__":
    main()
