#!/usr/bin/env bash
# Hash lock on Obelisk/Primitives.lean.
# The file is byte-identical to obelisk-v5's locked file. This script fails if it differs from
# scripts/primitives.sha256. Changing the lock is the owner's decision.
# The file is compiled by `lake build` (library Obelisk); its definitions are also locked in
# Guardrails/Obelisk.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
want="$(cut -d' ' -f1 scripts/primitives.sha256)"
have="$(python3 -c 'import hashlib,sys;print(hashlib.sha256(open("Obelisk/Primitives.lean","rb").read()).hexdigest())')"
if [ "$want" != "$have" ]; then
  echo "primitives: LOCK BROKEN: Obelisk/Primitives.lean is $have, lock is $want" >&2
  exit 3
fi
echo "primitives: lock OK ($want)"
