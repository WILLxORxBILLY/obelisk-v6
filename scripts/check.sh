#!/usr/bin/env bash
# One command for v6: layer order, WALL.md freshness, hash lock on the primitives,
# build (incl. Guardrails), source audit, blueprint name check.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/layers.py
python3 scripts/wall.py --check
bash scripts/check_primitives.sh
python3 engine/arena/check_certs.py
lake build
python3 scripts/audit.py
python3 scripts/lean_decls.py
lake exe checkdecls blueprint/lean_decls
echo "check: ALL PASSED"
