#!/usr/bin/env bash
# One command for the v6 scaffold: build (incl. Guardrails), source audit, blueprint name check.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
bash scripts/check_primitives.sh
lake build
python3 scripts/audit.py
python3 scripts/lean_decls.py
lake exe checkdecls blueprint/lean_decls
echo "check: ALL PASSED"
