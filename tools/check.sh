#!/usr/bin/env bash
# The full gate: layer order, WALL.md freshness, the hash lock, the package check, the titles of
# the closed routes, the frozen names of the core package, certificates, the build of the core
# package alone, the build of the root package (incl. every guard file of both), source audit,
# blueprint name check.
# Ends `check: ALL PASSED`. The `lowest` line is a report and cannot fail the gate.
# Same as: python3 -m tools.obelisk gate full
#
# Two builds, one after the other. `lake build` in core/ builds the core package (Obelisk, the
# core-only layers, their guard files) with nothing but Lean core: core/lakefile.toml has no
# `require`, and that build never reads .lake/packages. `lake build` at the root then builds the
# Mathlib layer and Guardrails.lean, which imports every guard file of both packages; the core
# modules are already built and are not built again. Both packages build into .lake/build
# (core/lakefile.toml sets `buildDir = "../.lake/build"`; it says why).
#
# It builds the two live packages only. The archive (archive/, its own Lake package) is read by the
# checks that need no build (layer check, WALL freshness, audit, package check) and is built and
# guard-checked by: python3 -m tools.obelisk gate archive
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# One full check at a time on this machine. Each check builds Lean in its own worktree, and several
# at once run the 24 GB machine out of memory and kill the app that runs the sessions. A lock shared
# by every worktree (in the repository's common git folder) makes the others wait their turn. A lock
# whose process is gone is removed. OBELISK_CHECK_LOCK_HELD=1 skips it (the caller holds it).
if [ "${OBELISK_CHECK_LOCK_HELD:-0}" != 1 ]; then
  CHECK_LOCK="$(git rev-parse --path-format=absolute --git-common-dir)/obelisk-check.lock"
  said=0
  PUSH_LOCK="$(dirname "$CHECK_LOCK")/obelisk-push.lock"
  while :; do
    # A push waiting for the build lock goes first (see tools/obelisk/machinelock.py).
    if [ "${OBELISK_PUSHING:-0}" != 1 ] && [ -f "$PUSH_LOCK/owner" ]; then
      ppid_="$(cut -d' ' -f1 "$PUSH_LOCK/owner" 2>/dev/null || true)"
      mine=0; a=$$
      while [ -n "$a" ] && [ "$a" -gt 1 ]; do
        [ "$a" = "$ppid_" ] && { mine=1; break; }
        a="$(ps -o ppid= -p "$a" 2>/dev/null | tr -d ' ')"
      done
      if [ "$mine" = 0 ] && [ -n "$ppid_" ] && kill -0 "$ppid_" 2>/dev/null; then
        if [ "$said" = 0 ]; then echo "check: a push is waiting for the build lock; letting it go first"; said=1; fi
        sleep 15; continue
      fi
    fi
    mkdir "$CHECK_LOCK" 2>/dev/null && break
    owner="$(cat "$CHECK_LOCK/owner" 2>/dev/null || true)"
    pid="${owner%% *}"
    if [ -n "$pid" ] && ! kill -0 "$pid" 2>/dev/null; then rm -rf "$CHECK_LOCK"; continue; fi
    if [ "$said" = 0 ]; then echo "check: another full check is running ($owner); waiting for it"; said=1; fi
    sleep 15
  done
  echo "$$ $(pwd)" > "$CHECK_LOCK/owner"
  trap 'rm -rf "$CHECK_LOCK"' EXIT
  export OBELISK_CHECK_LOCK_HELD=1
fi
python3 scripts/layers.py
python3 scripts/wall.py --check
bash scripts/check_primitives.sh
python3 -m tools.obelisk packages
python3 -m tools.obelisk closed --check
python3 -m tools.obelisk names --check
python3 -m tools.obelisk vocab --check
python3 -m tools.obelisk lowest || true
python3 engine/arena/check_certs.py
python3 engine/dynamics/check.py
python3 engine/games/check.py
python3 engine/sandwich/check.py
python3 engine/information/check.py
python3 engine/emergence/check.py
(cd core && lake build)
python3 -m tools.obelisk sat --bridges --check
lake build
python3 scripts/audit.py
python3 scripts/lean_decls.py
lake exe checkdecls blueprint/lean_decls
# Record which commit passed, for `python3 -m tools.obelisk push` (only when the tree is clean).
if [ -z "$(git status --porcelain)" ]; then git rev-parse HEAD > .lake/obelisk-check-passed; fi
echo "check: ALL PASSED"
