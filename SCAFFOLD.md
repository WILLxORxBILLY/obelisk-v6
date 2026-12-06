# v6 scaffold: libraries and tools

One Lean root (`ObeliskV6`) on Physlib and its Mathlib. The Lean-core lemmas in `lemmas/` are untouched; CI compiles each of them on this toolchain.

## Pins
- Toolchain `leanprover/lean4:v4.36.0` (Physlib's).
- `physlib` @ `22985cd1281c320ebf6a3dc30a2032c5b55ae83d` (master, 2026-12-06).
- `mathlib` inherited from Physlib's manifest: `fc4f59e5…` (tag v4.36.0). Do not pin Mathlib separately.
- `checkdecls` @ `3d425859…` for blueprint name checks.

## Commands
```
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get        # prebuilt Mathlib (~9k files, ~1 GB in ~/.cache/mathlib)
lake build                # builds ObeliskV6 (+ needed Physlib modules)
python3 scripts/audit.py  # source scan: axiom/sorry/admit/native_decide/unsafe/implemented_by/extern
```

## Layout
- `ObeliskV6.lean`: the one import root.
- `ObeliskV6/Smoke/Wick.lean`: smoke test, not a result.
- `ObeliskV6/Guardrails.lean`: kernel-level guard; `lake build` fails if a headline's axiom footprint changes.
- `scripts/audit.py`: source-level guard, no build needed.
- `lemmas/`: Lean-core lemmas, compiled by CI but not imported by the root.
- `Obelisk/Primitives.lean`, `Obelisk/Geometry.lean`: Will's locked primitives and their geometry, byte-identical to obelisk-v5; hash-locked and compiled by `scripts/check_primitives.sh`.

## Beside the root (never imported)
Blueprint, arena/certificates, paper. See "Tools" below for status.

## Tools and their status (checked 2026-12-06 on this Mac)
| Tool | Status | Evidence |
|---|---|---|
| `lake build` + `ObeliskV6/Guardrails.lean` | works | `#guard_msgs` on `#print axioms` and `#check`; a planted wrong axiom list fails with exit 1 |
| `scripts/audit.py` | works | planted `sorry` → exit 2; clean tree → exit 0 |
| `checkdecls` (`blueprint/lean_decls`) | works | real names → exit 0; a missing name → exit 1 |
| `lake check` / `lake comparator` (Lean core since v4.35, replaces standalone comparator) | **blocked on macOS** | needs `bwrap` (Linux namespaces). Run in Linux CI or a Linux VM |
| `leanblueprint` (blueprint PDF/web + dependency graph) | **not installed** | pip build of `pygraphviz` fails: no Graphviz, no Homebrew. Needs `brew install graphviz` (your call) or Linux CI |

`scripts/check.sh` runs build + audit + checkdecls in one go.

## Notes
- Lake warns that Mathlib modules are built for the module system; new v6 files should start with `module` (Physlib does). Harmless now.
- To add a headline: add it to `Guardrails.lean` with the exact `#print axioms` and `#check` output, and its name to `blueprint/lean_decls`.
- To bump: move the Physlib rev, copy its `lean-toolchain`, `lake update`, `lake exe cache get`, `scripts/check.sh`.

## CI
`.github/workflows/ci.yml`. Three jobs on `ubuntu-latest`:
- **build**: `leanprover/lean-action@v1.7.1` (Mathlib cache + `lake build`, so Guardrails run), then `scripts/audit.py` and `checkdecls`.
- **kernel**: installs `bubblewrap`, lifts Ubuntu 24.04's AppArmor block on unprivileged user namespaces, runs `lake check` (manual runs can set `paranoid` for `lake check --paranoid`).
- **blueprint**: installs Graphviz + `leanblueprint`, runs `leanblueprint web` and `leanblueprint checkdecls`, uploads the site as an artifact. No GitHub Pages deploy.

Blueprint source is `blueprint/src/` (the `leanblueprint new` template). Locally, `scripts/lean_decls.py` regenerates `blueprint/lean_decls` from every `\lean{...}`, and `scripts/check.sh` runs it.
