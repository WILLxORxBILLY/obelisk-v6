#!/usr/bin/env bash
# Hash lock on core/Obelisk/Primitives.lean (module Obelisk.Primitives, in the core package).
# The file is carried from obelisk-v5; since then only its header comment has changed (owner's
# sign-off, 9 Dec 2026). This script fails if it differs from
# scripts/primitives.sha256. Changing the lock is the owner's decision.
# The file is compiled by `lake build` (library Obelisk of the core package); its definitions are
# also locked in core/Guardrails/Obelisk/Primitives.lean. Its move into core/ on 10 Dec 2026
# changed its path and not one byte: the hash is the one it had at Obelisk/Primitives.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
want="$(cut -d' ' -f1 scripts/primitives.sha256)"
file="$(cut -d' ' -f3 scripts/primitives.sha256)"
if [ "$file" != "core/Obelisk/Primitives.lean" ] || [ ! -f "$file" ]; then
  echo "primitives: LOCK BROKEN: scripts/primitives.sha256 names '$file'; the locked file is core/Obelisk/Primitives.lean and must exist" >&2
  exit 3
fi
have="$(python3 -c 'import hashlib,sys;print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$file")"
if [ "$want" != "$have" ]; then
  echo "primitives: LOCK BROKEN: $file is $have, lock is $want" >&2
  exit 3
fi
echo "primitives: lock OK ($want)"
