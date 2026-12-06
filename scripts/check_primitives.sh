#!/usr/bin/env bash
# Obelisk's primitives: hash lock + compile.
# Obelisk/Primitives.lean is Will's locked file, byte-identical to obelisk-v5 (hash below).
# Any edit needs Will's sign-off; this script fails if the file differs from the lock.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
want="$(cut -d' ' -f1 scripts/primitives.sha256)"
have="$(python3 -c 'import hashlib,sys;print(hashlib.sha256(open("Obelisk/Primitives.lean","rb").read()).hexdigest())')"
if [ "$want" != "$have" ]; then
  echo "primitives: LOCK BROKEN: Obelisk/Primitives.lean is $have, lock is $want" >&2
  exit 3
fi
echo "primitives: lock OK ($want)"
out=.lake/obelisk-core
mkdir -p "$out/Obelisk"
lean -o "$out/Obelisk/Primitives.olean" Obelisk/Primitives.lean
LEAN_PATH="$out" lean -o "$out/Obelisk/Geometry.olean" Obelisk/Geometry.lean
echo "primitives: Primitives.lean and Geometry.lean compile"
