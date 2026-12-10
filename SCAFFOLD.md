# v6 scaffold: libraries and tools

Obelisk is a metric-free model of the boundary between two fields, built as the boundary of a SymTFT sandwich and aimed at a fusion 2-category.

Two Lean libraries. `Obelisk` holds the locked invariants and the theorems about them, Lean core only. `ObeliskV6` holds the sandwich side in layers, Lean core only up to its last layer (the numbers "Lemma 0" to "Lemma 11" name the first twelve results carried in; `WALL.md` has the full count, over 2,500 theorems), plus a dependency smoke test on Physlib and its Mathlib (`test/Smoke/`). The archive of older Lean (`archive/`, over 6,700 theorems, listed in `archive/PROVED-archive.md`) is its own package.

## Two live packages
- **The core package, `core/`** (Lake package `obelisk`). No `[[require]]`: it builds with Lean core alone. It holds the library `Obelisk` (`core/Obelisk.lean`, `core/Obelisk/`), the core-only layers of `ObeliskV6` (`core/ObeliskV6/{Sums.lean, Cocycles/, Forms/, Fusion/, Tables.lean, Cited/, Bridges/}`) and the guard files of both (`core/Guardrails/`). `cd core && lake build` builds and guard-checks all of it with no Mathlib on the machine. Another repository depends on it with `[[require]] name = "obelisk"`, `git = "<this repository>"`, `rev = "<commit>"`, `subDir = "core"`, and then `import Obelisk`: `core/Obelisk.lean` imports every module of the core package.
- **The root package** (Lake package `obelisk_v6`, the repository root). It requires the core package by path (`path = "core"`), Physlib (which pins Mathlib) and `checkdecls`. It holds the layer that may import Mathlib (`ObeliskV6/Analysis/`), the root file `ObeliskV6.lean` (it imports every layer, of both packages), the guard files of the Analysis modules and of the smoke test (`Guardrails/`), `Guardrails.lean` (it imports every guard file of both packages), `BlueprintNames.lean` (the module the blueprint name check loads), the smoke test and the blueprint.
- **Module names do not say which package a module is in.** `Obelisk.Primitives` is `core/Obelisk/Primitives.lean`; `ObeliskV6.Forms.BinaryForm` is `core/ObeliskV6/Forms/BinaryForm.lean`; `ObeliskV6.Analysis.Bethe` is `ObeliskV6/Analysis/Bethe.lean`; the guard module of `X` is `Guardrails.X`, in the package of `X`. `python3 -m tools.obelisk where <Module>` prints the folder. The rule is `in_core` in `tools/obelisk/config.py`.
- **How one module prefix is split across two packages.** Lake looks for a module in the root package first, and a library whose root module is `ObeliskV6` claims every `ObeliskV6.*` module. So the root package's libraries `ObeliskV6` and `Guardrails` have `roots = []` and name what they hold by glob, and the core package's libraries `ObeliskV6Core` and `CoreGuardrails` name each core-only layer by glob. `scripts/layers.py` checks that every module is claimed by a library of its own package and by no library of the other.
- **One build folder.** Both packages build into `.lake/build` at the repository root: `core/lakefile.toml` sets `buildDir = "../.lake/build"`. The reason is Lean's search path, which `lake env lean` (the guard generator), `lake exe checkdecls` and the export step of `lake check` use: it looks for every module with one first name (`ObeliskV6`, `Guardrails`) in the first folder that has that name, so the two halves of a split prefix must be in one folder. A build started in `core/` and a build started at the root write the same files, and neither rebuilds the other's. `.lake/packages` (Mathlib, Physlib) belongs to the root package only; the core package never reads it. `lake clean` in `core/` removes the root package's build too.
- **A file at a place that moved.** The folder `Obelisk` at the repository root, the folders of the core-only layers under the root's `ObeliskV6`, and the guard files of both under the root's `Guardrails` are no longer places for files: those files are under `core/` now. `scripts/layers.py` fails on a file there and names the command that moves it: `python3 -m tools.obelisk port` (it uses `git mv`, changes no byte of a module or guard file, and adds the import lines the root files lack).

## Pins
- Toolchain `leanprover/lean4:v4.36.0` (Physlib's).
- `physlib` @ `22985cd1281c320ebf6a3dc30a2032c5b55ae83d` (master, 2026-12-06).
- `mathlib` inherited from Physlib's manifest: `fc4f59e5…` (tag v4.36.0). Do not pin Mathlib separately.
- `checkdecls` @ `3d425859…` for blueprint name checks.

## Commands
```
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get        # prebuilt Mathlib (~9k files, ~1 GB in ~/.cache/mathlib)
(cd core && lake build)   # the core package alone: Obelisk, the core-only layers, their guard files. No Mathlib needed
lake build                # the root package: Analysis, the smoke test (+ needed Physlib modules), every guard file of both packages
python3 -m tools.obelisk gate archive   # builds and checks the archive package (archive/); not part of `lake build`
python3 scripts/audit.py  # source scan: axiom/sorry/admit/native_decide/unsafe/implemented_by/extern
```

## Layout
- `core/Obelisk.lean`, `core/Obelisk/…`: the library of the invariants. `Primitives.lean` is hash-locked (`scripts/check_primitives.sh`). Every module imports only `Obelisk.*` and Lean core. `core/Obelisk/Readings/` holds the modules that add something the invariants do not give; nothing else in `core/Obelisk/` may import them.
- `ObeliskV6.lean`: the import root of the layers, in the root package.
- `core/ObeliskV6/<Layer>/…` and `ObeliskV6/Analysis/…`: the layers, in import order `Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges → Analysis`. A module imports only its own layer and earlier layers. The first seven are in the core package; `Analysis` is in the root package.
  - `core/ObeliskV6/Sums.lean`: finite sums over `Nat` and `Fin n`.
  - `core/ObeliskV6/Cocycles/`: `Loop.lean` (coboundary, loop sum), `Cyclic.lean` (Lemma 8: the 3-cocycle on ℤ/n), `Z3.lean` (Lemma 0), `Z2xZ2.lean` (Lemma 4: a 4-cocycle), `BraidedZ2.lean` (Lemma 5), `SymmetricZ2.lean` (which of Lemma 5's structures are symmetric; the carry cocycle of ℤ/4), `Hexagon.lean` (Lemma 10), `OrderThree.lean` (what pairwise marginals miss on three sites; the frustrated 3-cycle).
  - `core/ObeliskV6/Forms/`: `Enum.lean` (shared enumeration), `Hyperbolic.lean` (Lemma 9, and Lemma 2's counts), `Bilinear.lean` (Lemma 2's table), `PrimeSquare.lean` (ℤ/p²), `Mu4.lean` (Lemma 6), `Orthogonal.lean` (Lemma 3, part 4).
  - `core/ObeliskV6/Fusion/`: `Ising.lean` (Lemma 3, parts 1–3), `Convolution.lean` (Lemma 7), `TermCount.lean` (Lemma 11), `KramersWannier.lean` (the lattice duality defect on 3 and 4 sites: `D†D = 1 + η`, `D² = (1 + η)T`).
  - `core/ObeliskV6/Cited/`: facts taken from papers. `ENO.lean` (arXiv:0909.3140v2).
  - `ObeliskV6/Analysis/`: real analysis on Mathlib. `Bethe.lean` (2×2 blocks, the block angle), `BetheN.lean` (the `n × n` Bethe permanent, support, relabelling), `BetheBlock.lean` (block sums, Theorem A "if"), `BetheCycle.lean` (a single cycle), `BetheCited.lean` (Narang–Perkins Lemma 4.5 as a hypothesis; Theorem A "only if", Theorem B), `FoldBit.lean`, `LogBarrier.lean`, `KrylovPBH.lean`, `Substrate/`. The only layer that may import Mathlib and Physlib; it may also import `Obelisk`.
  - `core/ObeliskV6/Bridges/`: `IsingExchange.lean` (Lemma 3, part 5); `Meridian.lean` and `Exchange.lean`, the two modules that import `Obelisk` (only this layer may).
  - `core/ObeliskV6/Tables.lean`: Lemma 1.
- `test/Smoke/Wick.lean`: dependency smoke test, library `Smoke`, the test driver (`lake test` builds it). Not a result and not a layer.
- `archive/`: the archive, its own Lake package `obelisk_archive`, checked weekly and on change. `archive/ObeliskArchive/V1/` holds obelisk v1's Lean (namespace `ObeliskV1`) and `archive/ObeliskArchive/V3/` obelisk-v3's (namespaces `ObeliskV3`, `ObeliskV3M`); `archive/ArchiveGuardrails/` holds their guard entries and `archive/PROVED-archive.md` lists their results. It imports only Mathlib (the root's revision; `python3 -m tools.obelisk packages` checks that) and its own modules, and no live module imports it. Its `lakefile.toml` sets `packagesDir = "../.lake/packages"`, so it uses the root's downloaded Mathlib.
- `Guardrails.lean`, `core/Guardrails/` and `Guardrails/`: the one list of results. Each module has its own guard file at the mirror of its path, in its own package (`core/Guardrails/ObeliskV6/Fusion/Ising.lean` for `core/ObeliskV6/Fusion/Ising.lean`; `Guardrails/ObeliskV6/Analysis/Bethe.lean` for `ObeliskV6/Analysis/Bethe.lean`), and `Guardrails.lean` imports them all; its import lines are generated. `lake build` fails if a registered definition, statement or axiom footprint changes.
- `scripts/layers.py`: import-order check, no build needed. The declared order and the core-only flags are at the top of the script.
- `WALL.md`: what is proved, for a person to read. `scripts/wall.py` generates it from the guard files; `scripts/wall.py --check` (in `scripts/check.sh` and CI) fails if it is out of date. "Not built" goes in `OPEN.md`.
- `scripts/audit.py`: source-level guard over `core/Obelisk/`, `core/ObeliskV6/`, `ObeliskV6/`, `test/` and `archive/ObeliskArchive/`, no build needed.
- `lemmas/`: no Lean files. `README.md` (index by lemma number), `DEFINITIONS.md` (sourced vocabulary), `WORDS.md` (the chosen words, and words with more than one meaning here).
- `ontology/`: `vocabulary.toml`, the chosen word for each thing and the words it replaces; `vocabulary.md` is the same table to read. `python3 -m tools.obelisk vocab` counts retired words in the prose (warning only).

## Layers
- **Core-only.** The first seven layers are marked core-only; `Analysis` is not: they import nothing but Lean core and earlier layers. `scripts/layers.py` fails on a Mathlib or Physlib import there, on any import under `core/` of a module outside `core/`, and on a `[[require]]` in `core/lakefile.toml`. A layer that is not core-only is in the root package: to let a layer use Mathlib, change its flag in `LAYERS` and move its folder out of `core/` (and its globs from `core/lakefile.toml` to `lakefile.toml`); that edit is the decision.
- **Guard coverage.** Every module of `ObeliskV6` (in `core/ObeliskV6/` or `ObeliskV6/`) must be imported by `ObeliskV6.lean` and by its own guard file, at the mirror of its path under `Guardrails/` in its own package; every module of the core package also by `core/Obelisk.lean`; every module under `archive/ObeliskArchive/` by `archive/ObeliskArchive.lean` and by `archive/ArchiveGuardrails/V1.lean` or `V3.lean`; every module under `core/Obelisk/` by `core/Obelisk.lean` and by its own guard file. `Guardrails.lean` imports exactly the guard files, and a guard file with no module fails the check. An unbuilt or unguarded module fails the check.
- **Cited.** A fact taken from a paper is a `def … : Prop` in `core/ObeliskV6/Cited/`, with the quotation and its location, and a note on what the Lean statement does not capture. It is never an `axiom`. A theorem that uses it takes it as a hypothesis, so the hypothesis shows in the statement that its guard file locks. Read the paper before you write the `def`.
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

`scripts/check.sh` runs layer order + hash lock + the build of the core package alone + the build of the root package + audit + checkdecls in one go, for the two live packages. `python3 -m tools.obelisk gate archive` builds the archive and its guards.

## Notes
- Lake warns that Mathlib modules are built for the module system; new v6 files should start with `module` (Physlib does). Harmless now.
- To add a headline: add it to its module's guard file with the exact output Lean prints, and a `\lean{...}` node to `blueprint/src/content.tex`. `blueprint/lean_decls` is generated, not committed.
- To bump: move the Physlib rev, copy its `lean-toolchain`, `lake update`, `lake exe cache get`, `scripts/check.sh`.

## CI
`.github/workflows/ci.yml`, on every push and pull request; it builds the two live packages. Four jobs on `ubuntu-latest`:
- **core**: the core package alone. Checks that `core/lakefile.toml` has no `require` and `core/lake-manifest.json` lists no package, runs `lake build` in `core/` with no Mathlib cache and no root build before it, then checks that no `packages` folder appeared. This is the proof that the core package needs no Mathlib. Minutes.
- **build**: `scripts/layers.py`, `scripts/wall.py --check`, `scripts/check_primitives.sh` (hash lock), then `leanprover/lean-action@v1.7.1` (Mathlib cache + `lake build` at the root, so every guard file of both packages runs), then `lake build` in `core/` (its default targets, already built but for the root file), `scripts/audit.py` and `checkdecls`.
- **kernel**: installs `bubblewrap`, lifts Ubuntu 24.04's AppArmor block on unprivileged user namespaces, runs `lake check` at the root, which exports everything the root package's default targets import, so every module of the core package too (manual runs can set `paranoid` for `lake check --paranoid`).
- **blueprint**: installs Graphviz + `leanblueprint`, runs `leanblueprint web` and `leanblueprint checkdecls`, uploads the site as an artifact. No GitHub Pages deploy.

`.github/workflows/archive.yml` runs weekly, on a change under `archive/`, to `lean-toolchain` or to `lake-manifest.json`, and by hand. Two jobs: **build** (`lake build` in `archive/` with the Mathlib cache, so `ArchiveGuardrails` run) and **kernel** (`lake check` in `archive/`).

Blueprint source is `blueprint/src/` (the `leanblueprint new` template). Locally, `scripts/lean_decls.py` regenerates `blueprint/lean_decls` from every `\lean{...}`, and `scripts/check.sh` runs it.
