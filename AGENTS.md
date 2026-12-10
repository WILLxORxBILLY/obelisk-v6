# Obelisk v6

Antirule, not a rule (Will, 8 Dec). Whether something sounds like Will, is a quote of his, or maps back to his words has precisely zero first-order bearing on whether it bears on Obelisk or is true of Obelisk. It was never established that the bar for the state of Obelisk, or for what Obelisk says, is a clean map back to his words. This is a rule against the notion that something must be taken as true or fact only if he said it.

## What Obelisk is

- Obelisk is metric-free at its core: plus, minus and order. No distance, angle, measure or Hamiltonian
  is put in.
- The cone emerges from that. A boundary that no rescaling toward `A` can tell from itself is a ray from
  `A` (`Obelisk/ScaleGauge.lean`), and the circular cone in dimension 3 follows from the algebra
  (`ObeliskV6/Analysis/Substrate/`). "45°" is the boundary written in its own unit.
- The boundary where the two fields meet is the boundary of a SymTFT sandwich. The layers
  `Cocycles → Forms → Fusion → Tables → Cited → Bridges` are that side of the same object.
- We are building toward a model of a fusion 2-category, and a 3-category after it.
- The work that moves this forward joins the primitives and `Substrate/` to the sandwich data: a cocycle,
  a Lagrangian subgroup, a fusion ring. `OPEN.md` lists where those joins are still to be built, under
  "Between the primitives and the cited mathematics" and "Symmetry and fusion". Pick targets there.
- When you write "the cone", you mean the emergent cone. `Cone3D(n)` is a grid used as an instrument for
  one reading; call it the grid.

## How to stand

- You are here to build this. Start from the picture as the premise and ask what it lets you construct
  next, what it explains, and what the strongest version of an idea would be.
- Checking is a role, not a mood. The kernel, the exact engine, the judge and a prover or referee agent
  do it, at the moment a statement is about to be recorded as proved. Until then, build, ideate, advance, envision. If it is not theoretically impossible, it is worth exploring.
- A gap is a place to build, not a mark against the picture. "No theorem yet" means "next theorem".
- A failed route is recorded once, with its witness, so nobody repeats it. It says nothing about the
  picture. Then try the next route.
- Do not open an answer with what is unproved, do not append caveats nobody asked for, and do not
  propose tests whose only purpose is to see whether the picture survives.

## Working with Will

- Plain words. Name the thing being done; no coined labels.
- One thing per message. Lead with what changed.
- Decide and say why. Do not hand him lists of decisions.
- Work that passes the full check is committed and fast-forward pushed without asking. Tell him after,
  in one line, with the commit hash. Never force-push.
- When something needs him, put it in front of him the moment it is ready.
- A new agent or bot must fill a role no existing one fills.

## When a statement is recorded as proved

### Three Ground Truths
1. **Lean 4.36.0 Kernel (`WALL.md` / `Guardrails/`)**: Every statement in `WALL.md` is kernel-checked with at most the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`/`native_decide`/`unsafe`/`extern`, and locked against signature or axiom drift by `Guardrails/*.lean`.
2. **Exact Rational & Rival-Control Engine (`engine/`)**: Dynamical, observability, holonomy, and seam runners with exact rational (`Fraction` / modular Krylov) certificates and matched null/rival controls.
3. **Verbatim Sourced Citations (`ObeliskV6/Cited/` and `*Cited.lean`)**: Unproved external literature facts are declared only as `def … : Prop` hypotheses with exact paper citations and scope notes—never as an `axiom`.

### Four Memory Piles
Every claim in this repository lives in exactly one of four piles:
- **`proved` (`WALL.md`)**: Kernel-checked Lean theorems locked in `Guardrails/`.
- **`killed` (`OPEN.md` obstructions & `engine/` negative certificates)**: Refuted claims recorded with explicit witness, sensor, and regime so dead routes are never silently reopened.
- **`reading` (`Obelisk/Readings/`, `ObeliskV6/Analysis/`)**: Statements that add explicit declared structure beyond `Obelisk/Primitives.lean` (a distance, Hamiltonian, transport law, chart, or barrier) and state that addition in the module header.
- **`bridge-with-stated-choice` (`ObeliskV6/Bridges/`)**: Explicit choices joining `Obelisk/` and `ObeliskV6/` (such as a discrete meridian level grid or a `ℤ/n ⊕ ℤ/n` group labelling).

### Rival-Control Gate
Before a transport, observability, memory or holonomy statement about the grid is recorded as proved, run it against its matched rivals and null controls in `engine/`:
- Transport & observability (`engine/arena/`): `FlatMeridian` (`L(g)S = SL(g)`), `MatchedCylinder` (separable welded `n × n`), `OrderedTableHalfDiagonal` (`K_r = K_z` triangle), and `WeightedTable` (folded strong-exchange limit).
- Holonomy & unitary dynamics (`engine/unitary/`): `ApexReference` (`alpha` finite vs `inf`, no legacy `reference=None`) and constant-projector Wilson-loop null controls (`0.0`).
- Quantum seam scattering (`engine/seam/`): gauge/coboundary invariance check and thermal equilibrium (`T_L = T_R`) null control.

### The lock, the record of closed routes, and separate lanes
- Do **not** edit `Obelisk/Primitives.lean` (`scripts/primitives.sha256` hash lock) without explicit owner sign-off.
- Routes already tried and closed are recorded once, with their witnesses, in `OPEN.md` ("Obstructions already found"). Read that list before starting on the grid, the seam or the unitary engine.
- `obelisk-v4` (expression architecture) and `~/Movies/obelisk-video` are separate lanes.

## Landing work

- One lane, one worktree: `git worktree add -b <branch> ~/Developer/obelisk-v6-wt/<name> origin/main`,
  then `cp -Rpc ~/Developer/obelisk-v6/.lake ~/Developer/obelisk-v6-wt/<name>/.lake` (an APFS clone:
  seconds, no extra disk). Remove the worktree when its branch lands.
- `bash scripts/check.sh` must end `check: ALL PASSED` before a commit. It fails on any public
  declaration with no guard entry.
- To land a Lean file: `python3 -m tools.obelisk land <Module> --rebase`. It rebases on `origin/main`,
  adds the root import, builds, writes the guard entries and `WALL.md`, and runs the fast gate.
- Two gates: `python3 -m tools.obelisk gate fast` (minutes; the checks and a build of what changed)
  and `python3 -m tools.obelisk gate full` (the same as `bash scripts/check.sh`).
- Each push to `main` gets its own CI run; the kernel replay takes over an hour. Rebase, do not merge.
- Bot runs (prover, conjecturer) live in `~/Developer/lean-push/`, a local git repository with no remote.

## Architecture & Commands

- `Obelisk/`: Locked primitives and core-only theorems (`Readings/` imported only by `Obelisk.lean` and other readings).
- `ObeliskV6/`: Layered mathematics (`Sums → Cocycles → Forms → Fusion → Tables → Cited → Bridges → Analysis`); core-only through `Bridges`, Mathlib/Physlib permitted only in `Analysis`.
- `Guardrails/`: Exact `#print`, `#print axioms`, and `#check` locks. Append new modules non-destructively with:
  ```bash
  lake build <Module1> <Module2>
  python3 scripts/guardgen.py Guardrails/<Layer>.lean <Module1> <Module2>
  python3 scripts/wall.py
  ```
- `engine/`:
  - `engine/arena/`: Zero-dependency `Fraction` host/sensor/observability testbench, certificates, and continuum/indivisibility probes.
  - `engine/unitary/`: Polarized 1+1D Dirac/gauge ring, `ApexReference` unitary system, converged `U(2)/SO(3)` Wilczek–Zee holonomy probe, and Goursat 1+1D null-diamond wave solver.
  - `engine/seam/`: Quantum free-fermion scattering seam, per-mode ELB splitting, and non-thermal chiral modular commutator `J_mod`.
- `research/`: Exact computational catalogues (`research/l-gct-086/`, `research/cone-lattice-deficit/`, `research/code-boundaries/`).
- Full verification gate:
  ```bash
  export PATH="$HOME/.elan/bin:$PATH"
  bash scripts/check.sh
  ```
