#!/usr/bin/env bash
# The full gate: layer order, WALL.md freshness, the hash lock, the package check, the titles of
# the closed routes, certificates, build (incl. Guardrails), source audit, blueprint name check.
# Ends `check: ALL PASSED`. The `lowest` line is a report and cannot fail the gate.
# Same as: python3 -m tools.obelisk gate full
#
# It builds the live package only. The archive (archive/, its own Lake package) is read by the
# checks that need no build (layer check, WALL freshness, audit, package check) and is built and
# guard-checked by: python3 -m tools.obelisk gate archive
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/layers.py
python3 scripts/wall.py --check
bash scripts/check_primitives.sh
python3 -m tools.obelisk packages
python3 -m tools.obelisk closed --check
python3 -m tools.obelisk lowest || true
python3 engine/arena/check_certs.py
python3 engine/dynamics/check.py
python3 engine/games/check.py
python3 engine/sandwich/check.py
python3 engine/information/check.py
python3 engine/emergence/check.py
lake build
python3 scripts/audit.py
python3 scripts/lean_decls.py
lake exe checkdecls blueprint/lean_decls
# Record which commit passed, for `python3 -m tools.obelisk push` (only when the tree is clean).
if [ -z "$(git status --porcelain)" ]; then git rev-parse HEAD > .lake/obelisk-check-passed; fi
echo "check: ALL PASSED"
