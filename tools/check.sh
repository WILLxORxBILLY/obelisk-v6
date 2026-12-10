#!/usr/bin/env bash
# The full gate: layer order, WALL.md freshness, the hash lock, the package check, certificates,
# build (incl. Guardrails), source audit, blueprint name check. Ends `check: ALL PASSED`.
# Same as: python3 -m tools.obelisk gate full
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/layers.py
python3 scripts/wall.py --check
bash scripts/check_primitives.sh
python3 -m tools.obelisk packages
python3 engine/arena/check_certs.py
lake build
python3 scripts/audit.py
python3 scripts/lean_decls.py
lake exe checkdecls blueprint/lean_decls
echo "check: ALL PASSED"
