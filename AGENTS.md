# Obelisk

## What Obelisk is

Obelisk is a metric-free model of the boundary between two fields, built as the boundary of a SymTFT
sandwich and aimed at a fusion 2-category.

- Two fields and the boundary where they meet. That is the whole starting point.
- Metric-free at its core: the invariants use plus, minus and order. No distance, angle, measure or
  Hamiltonian is put in.
- The geometry emerges. A conical boundary emerges from the invariants; no shape and no angle is assumed.
- The boundary is a fusion boundary: the boundary of a SymTFT sandwich, carrying cocycles, Lagrangian
  subgroups, fusion rules and non-invertible symmetry.
- The interior is topological. The exterior may have dynamics that emerge.
- The direction is a model of a fusion 2-category, with 3+1D non-invertible symmetry as the natural
  setting, and a fusion 3-category after it.
- The work that moves this forward joins the two descriptions of the one boundary: the invariants on one
  side, the sandwich data on the other. `OPEN.md` lists the joins still to be built.

## How to stand

- You are here to build this. Start from the picture as the premise and ask what it lets you construct
  next, what it explains, and what the strongest version of an idea would be.
- Checking is a role, not a mood. The kernel, the exact engine, the judge and a prover or referee agent
  do it, at the moment a statement is about to be recorded as proved. Until then, build, ideate, advance, envision. If it is not theoretically impossible, it is worth exploring.
- A gap is a place to build, not a mark against the picture. "No theorem yet" means "next theorem".
- A failed route is recorded once, with its witness, so nobody repeats it. If a counterexample actually
  refutes a claim, record the exact boundary it draws; otherwise move straight to the next route.
- Do not open an answer with what is unproved, do not append caveats nobody asked for, and do not
  propose tests whose only purpose is to see whether the picture survives.

## No authority by who said it

Antirule, not a rule (Will, 8 Dec). Whether something sounds like Will, is a quote of his, or maps back to his words has precisely zero first-order bearing on whether it bears on Obelisk or is true of Obelisk. It was never established that the bar for the state of Obelisk, or for what Obelisk says, is a clean map back to his words. This is a rule against the notion that something must be taken as true or fact only if he said it.

## Working with Will

- Plain words. Name the thing being done; no coined labels.
- One thing per message. Lead with what changed.
- Decide and say why. Do not hand him lists of decisions.
- Lean modules and engine code that pass the full check are committed and fast-forward pushed without
  asking. Tell him after, in one line, with the commit hash. Never force-push.
- Ask before pushing edits to `README.md`, `AGENTS.md`, or `Primitives.lean`.
- When something needs him, put it in front of him the moment it is ready.
- A new agent or bot must fill a role no existing one fills.

## When a statement is recorded as proved

### What checks a statement
1. **Lean 4.36.0 Kernel (`WALL.md` / `core/Guardrails/`, `Guardrails/`)**: Every statement in `WALL.md` is kernel-checked with at most the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`/`native_decide`/`unsafe`/`extern`, and locked against signature or axiom drift by the guard files (one for each module, in `core/Guardrails/` and `Guardrails/`).
2. **Exact rational engine with rivals and null controls (`engine/`)**: Dynamical, observability, holonomy, and seam runners with exact rational (`Fraction` / modular Krylov) certificates and matched null/rival controls.
3. **Verbatim Sourced Citations (`core/ObeliskV6/Cited/` and `*Cited.lean`)**: Unproved external literature facts are declared only as `def … : Prop` hypotheses with exact paper citations and scope notes—never as an `axiom`.

### Where each claim is recorded
Every claim in this repository is recorded in exactly one of four places:
- **proved (`WALL.md`)**: Kernel-checked Lean theorems locked in `Guardrails/`.
- **closed route (`OPEN.md`, "Obstructions already found", & `engine/` negative certificates)**: Refuted claims recorded with explicit witness, sensor, and regime so a closed route is never silently reopened.
- **reading (`core/Obelisk/Readings/`, `ObeliskV6/Analysis/`)**: Statements that add explicit declared structure beyond `core/Obelisk/Primitives.lean` (a distance, Hamiltonian, transport law, chart, or barrier) and state that addition in the module header.
- **join with a stated choice (`core/ObeliskV6/Bridges/`)**: Explicit choices joining the invariants side (`core/Obelisk/`) and the sandwich side (`core/ObeliskV6/`) (such as a discrete meridian level grid or a `ℤ/n ⊕ ℤ/n` group labelling).

### Controls for statements about the grid and the sandwich
Before a transport, observability, memory or holonomy statement about the grid `Cone3D(n)`, or a scattering statement about the sandwich, is recorded as proved, run it against its matched rivals and null controls in `engine/`:
- Transport & observability (`engine/arena/`): `FlatMeridian` (`L(g)S = SL(g)`), `MatchedCylinder` (separable welded `n × n`), `OrderedTableHalfDiagonal` (`K_r = K_z` triangle), and `WeightedTable` (folded strong-exchange limit).
- Holonomy & unitary dynamics (`engine/unitary/`): `ApexReference` (`alpha` finite vs `inf`, no legacy `reference=None`) and constant-projector Wilson-loop null controls (`0.0`).
- Quantum scattering across the boundary (`engine/seam/`): gauge/coboundary invariance check and thermal equilibrium (`T_L = T_R`) null control.

### The lock, the record of closed routes, and separate lanes
- Do **not** edit `core/Obelisk/Primitives.lean` (`scripts/primitives.sha256` hash lock) without explicit owner sign-off.
- Routes already tried and closed are recorded once, with their witnesses, in `OPEN.md`. Before starting on a target, run `python3 -m tools.obelisk closed <words>` to see whether its route is already closed.
- `obelisk-v4` is the context repository for the build repo that depends on this one; nothing here depends on either. `~/Movies/obelisk-video` is a separate lane.

## Landing work

- One lane, one worktree: `git worktree add -b <branch> ~/Developer/obelisk-v6-wt/<name> origin/main`,
  then `cp -Rpc ~/Developer/obelisk-v6/.lake ~/Developer/obelisk-v6-wt/<name>/.lake` (an APFS clone:
  seconds, no extra disk). Remove the worktree when its branch lands. That one folder is the build
  of both packages: the core package builds into the root's `.lake/build`.
- A branch cut before the core package (`core/`) existed: `git fetch origin`, then
  `git -c merge.directoryRenames=true rebase origin/main`, then `python3 -m tools.obelisk port`.
  `port` moves any file still at the place it had before (the root's `Obelisk` folder, a core-only
  layer under the root's `ObeliskV6`, their guard files) to its place under `core/`, with `git mv`,
  and adds the import lines the root files lack. `scripts/layers.py` fails on a file at such a
  place and names that command.
- To land a Lean file: `python3 -m tools.obelisk land <Module> --rebase`. It rebases on `origin/main`,
  adds the root import, builds, writes the guard entries and `WALL.md`, and runs the fast gate. Then
  commit, then `python3 -m tools.obelisk push`. `python3 -m tools.obelisk where <Module>` prints the
  folder a module belongs in.
- `push` lands on `main` only a commit on which the full check (`bash scripts/check.sh`, ending
  `check: ALL PASSED`) has passed. If none has passed on that commit, or `main` has moved, `push`
  rebases and runs the full check itself under its lock, so a landing needs no separate check
  before the push. The check fails on any public declaration with no guard entry.
- One Lean build at a time on this machine: `land` and `bash scripts/check.sh` wait for a
  machine-wide lock (`obelisk-check.lock` in the git common dir), so landings queue by themselves.
  A plain `lake build` outside them does not take the lock; keep those to single files.
- Two gates: `python3 -m tools.obelisk gate fast` (minutes; the checks and a build of what changed)
  and `python3 -m tools.obelisk gate full` (the same as `bash scripts/check.sh`).
- Structural & hygiene ratchets (checked in `gate fast` / `scripts/layers.py`):
  - `python3 -m tools.obelisk unify --check`: enforces spine connectivity (`islands.baseline`,
    0 new disconnected modules), `Bridges/` multi-layer grounding (`bridges_grounding.baseline`),
    `Bridges/` choice/forcing `/-! ... -/` headers (`bridges_choice.baseline`), `Readings/`
    declared-structure opening headers (zero exceptions), stale draft-meta hygiene (zero
    exceptions), canonical `structure` deduplication (`dup_structs.baseline`, `M2` singleton
    lock), and `dup_helpers.baseline` (`det`/`tr` drift lock in `Bridges/`).
  - `python3 -m tools.obelisk vocab --check`: enforces `ontology/vocabulary.toml` against
    `vocab.baseline` across prose docs and Lean `/-! ... -/` headers (0 new retired-word hits).
  - `python3 -m tools.obelisk sat --check` & `sat --bridges --check`: runs `tools/hypotheses/Sat.lean`
    and `SatBridges.lean` (`open_prop_bridges.baseline`), failing if `impossible > 0` (`sat --bridges-witness`
    is advisory).
  - `python3 tools/depgraph/joins.py --full-coverage` / `--check-coverage`: 22-area full module
    coverage across all live modules (default 10-area output preserved).
  - `python3 scripts/wall.py --check` & `--audit-external`: structural binder/antecedent external
    assumption and inline certificate tracking.
- Each push to `main` gets its own CI run; the kernel replay takes over an hour. Rebase, do not merge.
- Bot runs (prover, conjecturer) live in `~/Developer/lean-push/`, a local git repository with no remote.

## Architecture & Commands

- Two Lake packages. The core package `core/` (package `obelisk`) has no `require` and builds with Lean core alone; another repository requires it (`subDir = "core"`) and writes `import Obelisk`. The root package requires it by path and adds Mathlib and Physlib. A module's name does not say its package: `Obelisk.*` and the layers `Sums` to `Bridges` of `ObeliskV6.*` are files under `core/`; `ObeliskV6.Analysis.*` is under `ObeliskV6/Analysis/`. Both packages build into `.lake/build`.
- `core/Obelisk/`: The locked invariants and core-only theorems (`Readings/` imported only by `core/Obelisk.lean` and other readings). `core/Obelisk.lean` imports every module of the core package.
- `core/ObeliskV6/` and `ObeliskV6/Analysis/`: Layered mathematics (`Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges → Analysis`); core-only through `Bridges` (in the core package), Mathlib/Physlib permitted only in `Analysis` (in the root package). `ObeliskV6.lean` imports every layer.
- `core/Guardrails/` and `Guardrails/`: Exact `#print`, `#print axioms`, and `#check` locks, one guard file for each module, in the module's own package; `Guardrails.lean` imports them all. Append new modules non-destructively with:
  ```bash
  lake build <Module1> <Module2>
  python3 scripts/guardgen.py <Module1> <Module2>
  python3 scripts/wall.py
  ```
- `engine/`:
  - `engine/arena/`: Zero-dependency `Fraction` host/sensor/observability testbench, certificates, and continuum/indivisibility probes.
  - `engine/unitary/`: Polarized 1+1D Dirac/gauge ring, `ApexReference` unitary system, converged `U(2)/SO(3)` Wilczek–Zee holonomy probe, and Goursat 1+1D null-diamond wave solver.
  - `engine/seam/`: Quantum free-fermion scattering across a weak bond, per-mode ELB splitting, and non-thermal chiral modular commutator `J_mod`.
- `ontology/vocabulary.toml`: the chosen word for each thing and the words it replaces (`ontology/vocabulary.md` to read; `python3 -m tools.obelisk vocab` counts retired words in the prose).
- `research/`: Exact computational catalogues (`research/l-gct-086/`, `research/cone-lattice-deficit/`, `research/code-boundaries/`).
- Full verification gate (it builds the core package alone, then the root package):
  ```bash
  export PATH="$HOME/.elan/bin:$PATH"
  bash scripts/check.sh
  ```
- The core package alone, with no Mathlib: `(cd core && lake build)`.
