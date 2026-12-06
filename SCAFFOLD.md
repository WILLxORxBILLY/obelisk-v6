# v6 scaffold: libraries and tools

One Lean root (`ObeliskV6`), layered, on Physlib and its Mathlib. Lemmas 0–11 are in the root's layers.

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
- `ObeliskV6/<Layer>/…`: the layers, in import order `Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges`. A module imports only its own layer and earlier layers.
  - `ObeliskV6/Sums.lean`: finite sums over `Nat` and `Fin n`.
  - `ObeliskV6/Cocycles/`: `Loop.lean` (coboundary, loop sum), `Cyclic.lean` (Lemma 8: the 3-cocycle on ℤ/n), `Z3.lean` (Lemma 0), `Z2xZ2.lean` (Lemma 4: a 4-cocycle), `BraidedZ2.lean` (Lemma 5), `Hexagon.lean` (Lemma 10).
  - `ObeliskV6/Forms/`: `Enum.lean` (shared enumeration), `Hyperbolic.lean` (Lemma 9, and Lemma 2's counts), `Bilinear.lean` (Lemma 2's table), `PrimeSquare.lean` (ℤ/p²), `Mu4.lean` (Lemma 6), `Orthogonal.lean` (Lemma 3, part 4).
  - `ObeliskV6/Fusion/`: `Ising.lean` (Lemma 3, parts 1–3), `Convolution.lean` (Lemma 7), `TermCount.lean` (Lemma 11).
  - `ObeliskV6/Cited/`: facts taken from papers. `ENO.lean` (arXiv:0909.3140v2).
  - `ObeliskV6/Bridges/`: `IsingExchange.lean` (Lemma 3, part 5).
  - `ObeliskV6/Tables.lean`: Lemma 1.
- `ObeliskV6/Smoke/Wick.lean`: dependency smoke test, not a result and not a layer.
- `Guardrails.lean`, `Guardrails/<Layer>.lean`: the one list of results. `lake build` fails if a registered definition, statement or axiom footprint changes.
- `scripts/layers.py`: import-order check, no build needed. The declared order and the core-only flags are at the top of the script.
- `WALL.md`: what is proved, for a person to read. `scripts/wall.py` generates it from `Guardrails/`; `scripts/wall.py --check` (in `scripts/check.sh` and CI) fails if it is out of date. "Not built" goes in `lemmas/OPEN-ITEMS.md`.
- `scripts/audit.py`: source-level guard, no build needed.
- `lemmas/`: no Lean files. `README.md` (index by lemma number), `DEFINITIONS.md` (sourced vocabulary), `OPEN-ITEMS.md`.
- `Obelisk/Primitives.lean`, `Obelisk/Geometry.lean`: Will's locked primitives and their geometry, byte-identical to obelisk-v5; hash-locked and compiled by `scripts/check_primitives.sh`.

## Layers
- **Core-only.** All seven layers are marked core-only: they import nothing but Lean core and earlier layers. `scripts/layers.py` fails on a Mathlib or Physlib import there. To let a layer use Mathlib, change its flag in `LAYERS`; that edit is the decision.
- **Guard coverage.** Every module under `ObeliskV6/` must be imported by `ObeliskV6.lean` and by its layer's guard file. An unbuilt or unguarded module fails the check.
- **Cited.** A fact taken from a paper is a `def … : Prop` in `ObeliskV6/Cited/`, with the quotation and its location, and a note on what the Lean statement does not capture. It is never an `axiom`. A theorem that uses it takes it as a hypothesis, so the hypothesis shows in the statement that `Guardrails/` locks. Read the paper before you write the `def`.
- **Adding a result.** Put it in its layer, add its entries to `Guardrails/<Layer>.lean`, add its blueprint node, and add it to `lemmas/README.md` if it has a lemma number. Do not add a Lean file under `lemmas/`.

## Beside the root (never imported)
Blueprint, arena/certificates, paper. See "Tools" below for status.

## Tools and their status (checked 2026-12-06 on this Mac)
| Tool | Status | Evidence |
|---|---|---|
| `lake build` + `Guardrails/` | works | `#guard_msgs` on `#print`, `#print axioms` and `#check`; a weakened statement or a planted `sorry` fails the build |
| `scripts/layers.py` | works | backward import, Mathlib in a core-only layer, unbuilt module, unguarded module → exit 2; clean tree → exit 0 |
| `scripts/audit.py` | works | planted `sorry` → exit 2; clean tree → exit 0 |
| `checkdecls` (`blueprint/lean_decls`) | works | real names → exit 0; a missing name → exit 1 |
| `lake check` / `lake comparator` (Lean core since v4.35, replaces standalone comparator) | **blocked on macOS** | needs `bwrap` (Linux namespaces). Run in Linux CI or a Linux VM |
| `leanblueprint` (blueprint PDF/web + dependency graph) | **not installed** | pip build of `pygraphviz` fails: no Graphviz, no Homebrew. Needs `brew install graphviz` (your call) or Linux CI |

`scripts/check.sh` runs layer order + build + audit + checkdecls in one go.

## Notes
- Lake warns that Mathlib modules are built for the module system; new v6 files should start with `module` (Physlib does). Harmless now.
- To add a headline: add it to `Guardrails/<Layer>.lean` with the exact output Lean prints, and a `\lean{...}` node to `blueprint/src/content.tex`. `blueprint/lean_decls` is generated, not committed.
- To bump: move the Physlib rev, copy its `lean-toolchain`, `lake update`, `lake exe cache get`, `scripts/check.sh`.

## CI
`.github/workflows/ci.yml`. Three jobs on `ubuntu-latest`:
- **build**: `scripts/layers.py`, then `leanprover/lean-action@v1.7.1` (Mathlib cache + `lake build`, so Guardrails run), then `scripts/audit.py` and `checkdecls`.
- **kernel**: installs `bubblewrap`, lifts Ubuntu 24.04's AppArmor block on unprivileged user namespaces, runs `lake check` (manual runs can set `paranoid` for `lake check --paranoid`).
- **blueprint**: installs Graphviz + `leanblueprint`, runs `leanblueprint web` and `leanblueprint checkdecls`, uploads the site as an artifact. No GitHub Pages deploy.

Blueprint source is `blueprint/src/` (the `leanblueprint new` template). Locally, `scripts/lean_decls.py` regenerates `blueprint/lean_decls` from every `\lean{...}`, and `scripts/check.sh` runs it.
