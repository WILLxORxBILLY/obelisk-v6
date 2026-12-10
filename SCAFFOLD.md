# v6 scaffold: libraries and tools

Obelisk is a metric-free model of the boundary between two fields, built as the boundary of a SymTFT sandwich and aimed at a fusion 2-category.

Two Lean libraries. `Obelisk` holds the locked invariants and the theorems about them, Lean core only. `ObeliskV6` holds the sandwich side in layers, Lean core only (the numbers "Lemma 0" to "Lemma 11" name the first twelve results carried in; `WALL.md` has the full count, over 2,500 theorems), plus a dependency smoke test on Physlib and its Mathlib (`test/Smoke/`). The archive of older Lean (`archive/`, over 6,700 theorems, listed in `archive/PROVED-archive.md`) is its own package.

## Pins
- Toolchain `leanprover/lean4:v4.36.0` (Physlib's).
- `physlib` @ `22985cd1281c320ebf6a3dc30a2032c5b55ae83d` (master, 2026-12-06).
- `mathlib` inherited from Physlib's manifest: `fc4f59e5…` (tag v4.36.0). Do not pin Mathlib separately.
- `checkdecls` @ `3d425859…` for blueprint name checks.

## Commands
```
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get        # prebuilt Mathlib (~9k files, ~1 GB in ~/.cache/mathlib)
lake build                # builds Obelisk, ObeliskV6, the smoke test (+ needed Physlib modules) and Guardrails
python3 -m tools.obelisk gate archive   # builds and checks the archive package (archive/); not part of `lake build`
python3 scripts/audit.py  # source scan: axiom/sorry/admit/native_decide/unsafe/implemented_by/extern
```

## Layout
- `Obelisk.lean`, `Obelisk/…`: the library of the invariants. `Primitives.lean` is hash-locked (`scripts/check_primitives.sh`). Every module imports only `Obelisk.*` and Lean core. `Obelisk/Readings/` holds the modules that add something the invariants do not give; nothing else in `Obelisk/` may import them.
- `ObeliskV6.lean`: the import root of the layers.
- `ObeliskV6/<Layer>/…`: the layers, in import order `Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges → Analysis`. A module imports only its own layer and earlier layers.
  - `ObeliskV6/Sums.lean`: finite sums over `Nat` and `Fin n`.
  - `ObeliskV6/Cocycles/`: `Loop.lean` (coboundary, loop sum), `Cyclic.lean` (Lemma 8: the 3-cocycle on ℤ/n), `Z3.lean` (Lemma 0), `Z2xZ2.lean` (Lemma 4: a 4-cocycle), `BraidedZ2.lean` (Lemma 5), `SymmetricZ2.lean` (which of Lemma 5's structures are symmetric; the carry cocycle of ℤ/4), `Hexagon.lean` (Lemma 10), `OrderThree.lean` (what pairwise marginals miss on three sites; the frustrated 3-cycle).
  - `ObeliskV6/Forms/`: `Enum.lean` (shared enumeration), `Hyperbolic.lean` (Lemma 9, and Lemma 2's counts), `Bilinear.lean` (Lemma 2's table), `PrimeSquare.lean` (ℤ/p²), `Mu4.lean` (Lemma 6), `Orthogonal.lean` (Lemma 3, part 4).
  - `ObeliskV6/Fusion/`: `Ising.lean` (Lemma 3, parts 1–3), `Convolution.lean` (Lemma 7), `TermCount.lean` (Lemma 11), `KramersWannier.lean` (the lattice duality defect on 3 and 4 sites: `D†D = 1 + η`, `D² = (1 + η)T`).
  - `ObeliskV6/Cited/`: facts taken from papers. `ENO.lean` (arXiv:0909.3140v2).
  - `ObeliskV6/Analysis/`: real analysis on Mathlib. `Bethe.lean` (2×2 blocks, the block angle), `BetheN.lean` (the `n × n` Bethe permanent, support, relabelling), `BetheBlock.lean` (block sums, Theorem A "if"), `BetheCycle.lean` (a single cycle), `BetheCited.lean` (Narang–Perkins Lemma 4.5 as a hypothesis; Theorem A "only if", Theorem B), `FoldBit.lean`, `LogBarrier.lean`, `KrylovPBH.lean`, `Substrate/`. The only layer that may import Mathlib and Physlib; it may also import `Obelisk`.
  - `ObeliskV6/Bridges/`: `IsingExchange.lean` (Lemma 3, part 5); `Meridian.lean` and `Exchange.lean`, the two modules that import `Obelisk` (only this layer may).
  - `ObeliskV6/Tables.lean`: Lemma 1.
- `test/Smoke/Wick.lean`: dependency smoke test, library `Smoke`, the test driver (`lake test` builds it). Not a result and not a layer.
- `archive/`: the archive, its own Lake package `obelisk_archive`, checked weekly and on change. `archive/ObeliskArchive/V1/` holds obelisk v1's Lean (namespace `ObeliskV1`) and `archive/ObeliskArchive/V3/` obelisk-v3's (namespaces `ObeliskV3`, `ObeliskV3M`); `archive/ArchiveGuardrails/` holds their guard entries and `archive/PROVED-archive.md` lists their results. It imports only Mathlib (the root's revision; `python3 -m tools.obelisk packages` checks that) and its own modules, and no live module imports it. Its `lakefile.toml` sets `packagesDir = "../.lake/packages"`, so it uses the root's downloaded Mathlib.
- `Guardrails.lean` and `Guardrails/`: the one list of results. Each module has its own guard file at the mirror of its path (`Guardrails/ObeliskV6/Fusion/Ising.lean` for `ObeliskV6/Fusion/Ising.lean`), and `Guardrails.lean` imports them all; its import lines are generated. `lake build` fails if a registered definition, statement or axiom footprint changes.
- `scripts/layers.py`: import-order check, no build needed. The declared order and the core-only flags are at the top of the script.
- `WALL.md`: what is proved, for a person to read. `scripts/wall.py` generates it from `Guardrails/`; `scripts/wall.py --check` (in `scripts/check.sh` and CI) fails if it is out of date. "Not built" goes in `OPEN.md`.
- `scripts/audit.py`: source-level guard over `Obelisk/`, `ObeliskV6/`, `test/` and `archive/ObeliskArchive/`, no build needed.
- `lemmas/`: no Lean files. `README.md` (index by lemma number), `DEFINITIONS.md` (sourced vocabulary), `WORDS.md` (the chosen words, and words with more than one meaning here).
- `ontology/`: `vocabulary.toml`, the chosen word for each thing and the words it replaces; `vocabulary.md` is the same table to read. `python3 -m tools.obelisk vocab` counts retired words in the prose (warning only).

## Layers
- **Core-only.** The first seven layers are marked core-only; `Analysis` is not: they import nothing but Lean core and earlier layers. `scripts/layers.py` fails on a Mathlib or Physlib import there. To let a layer use Mathlib, change its flag in `LAYERS`; that edit is the decision.
- **Guard coverage.** Every module under `ObeliskV6/` must be imported by `ObeliskV6.lean` and by its own guard file, at the mirror of its path under `Guardrails/`; every module under `archive/ObeliskArchive/` by `archive/ObeliskArchive.lean` and by `archive/ArchiveGuardrails/V1.lean` or `V3.lean`; every module under `Obelisk/` by `Obelisk.lean` and by its own guard file. `Guardrails.lean` imports exactly the guard files, and a guard file with no module fails the check. An unbuilt or unguarded module fails the check.
- **Cited.** A fact taken from a paper is a `def … : Prop` in `ObeliskV6/Cited/`, with the quotation and its location, and a note on what the Lean statement does not capture. It is never an `axiom`. A theorem that uses it takes it as a hypothesis, so the hypothesis shows in the statement that `Guardrails/` locks. Read the paper before you write the `def`.
- **Adding a Mathlib result.** Put the module in `ObeliskV6/Analysis/`, import it from `ObeliskV6.lean`, and run `python3 -m tools.obelisk land ObeliskV6.Analysis.<Module>`: it makes the module's guard file `Guardrails/ObeliskV6/Analysis/<Module>.lean`, with a `#print axioms` and a `#check` entry for each theorem holding the exact output Lean prints, and adds its import to `Guardrails.lean`. Mathlib is the version Physlib pins (`fc4f59e5…`, Lean v4.36.0). Run `bash scripts/check.sh`.
- **Adding a result.** Put it in its layer, write its entries into the module's guard file (`python3 -m tools.obelisk guardgen <Module>`), add its blueprint node, and add it to `lemmas/README.md` if it has a lemma number. Do not add a Lean file under `lemmas/`.

## Beside the root (never imported)
Blueprint, arena/certificates, paper. See "Tools" below for status.

## Tools and their status (checked 2026-12-06 on macOS)
| Tool | Status | Evidence |
|---|---|---|
| `lake build` + `Guardrails/` | works | `#guard_msgs` on `#print`, `#print axioms` and `#check`; a weakened statement or a planted `sorry` fails the build |
| `scripts/layers.py` | works | backward import, Mathlib in a core-only layer, unbuilt module, unguarded module → exit 2; clean tree → exit 0 |
| `scripts/audit.py` | works | planted `sorry` → exit 2; clean tree → exit 0 |
| `checkdecls` (`blueprint/lean_decls`) | works | real names → exit 0; a missing name → exit 1 |
| `lake check` / `lake comparator` (Lean core since v4.35, replaces standalone comparator) | **blocked on macOS** | needs `bwrap` (Linux namespaces). Run in Linux CI or a Linux VM |
| `leanblueprint` (blueprint PDF/web + dependency graph) | **not installed** | pip build of `pygraphviz` fails: no Graphviz on the machine used. Runs in Linux CI |

`scripts/check.sh` runs layer order + hash lock + build + audit + checkdecls in one go, for the live package. `python3 -m tools.obelisk gate archive` builds the archive and its guards.

## Notes
- Lake warns that Mathlib modules are built for the module system; new v6 files should start with `module` (Physlib does). Harmless now.
- To add a headline: add it to its module's guard file with the exact output Lean prints, and a `\lean{...}` node to `blueprint/src/content.tex`. `blueprint/lean_decls` is generated, not committed.
- To bump: move the Physlib rev, copy its `lean-toolchain`, `lake update`, `lake exe cache get`, `scripts/check.sh`.

## CI
`.github/workflows/ci.yml`, on every push and pull request; it builds the live package only. Three jobs on `ubuntu-latest`:
- **build**: `scripts/layers.py`, `scripts/wall.py --check`, `scripts/check_primitives.sh` (hash lock), then `leanprover/lean-action@v1.7.1` (Mathlib cache + `lake build`, so Guardrails run), then `scripts/audit.py` and `checkdecls`.
- **kernel**: installs `bubblewrap`, lifts Ubuntu 24.04's AppArmor block on unprivileged user namespaces, runs `lake check` (manual runs can set `paranoid` for `lake check --paranoid`).
- **blueprint**: installs Graphviz + `leanblueprint`, runs `leanblueprint web` and `leanblueprint checkdecls`, uploads the site as an artifact. No GitHub Pages deploy.

`.github/workflows/archive.yml` runs weekly, on a change under `archive/`, to `lean-toolchain` or to `lake-manifest.json`, and by hand. Two jobs: **build** (`lake build` in `archive/` with the Mathlib cache, so `ArchiveGuardrails` run) and **kernel** (`lake check` in `archive/`).

Blueprint source is `blueprint/src/` (the `leanblueprint new` template). Locally, `scripts/lean_decls.py` regenerates `blueprint/lean_decls` from every `\lean{...}`, and `scripts/check.sh` runs it.
