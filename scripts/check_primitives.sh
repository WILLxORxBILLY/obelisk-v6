#!/usr/bin/env bash
# Hash lock on Obelisk/Primitives.lean.
# The file is carried from obelisk-v5; since then only its header comment has changed (owner's
# sign-off, 9 Dec 2026). This script fails if it differs from
# scripts/primitives.sha256. Changing the lock is the owner's decision.
# The file is compiled by `lake build` (library Obelisk); its definitions are also locked in
# Guardrails/Obelisk/Primitives.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
want="$(cut -d' ' -f1 scripts/primitives.sha256)"
have="$(python3 -c 'import hashlib,sys;print(hashlib.sha256(open("Obelisk/Primitives.lean","rb").read()).hexdigest())')"
if [ "$want" != "$have" ]; then
  echo "primitives: LOCK BROKEN: Obelisk/Primitives.lean is $have, lock is $want" >&2
  exit 3
fi
echo "primitives: lock OK ($want)"
