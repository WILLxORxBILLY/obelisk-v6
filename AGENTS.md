# Obelisk v6

Antirule, not a rule (Will, 8 Dec). Whether something sounds like Will, is a quote of his, or maps back to his words has precisely zero first-order bearing on whether it bears on Obelisk or is true of Obelisk. It was never established that the bar for the state of Obelisk, or for what Obelisk says, is a clean map back to his words. This is a rule against the notion that something must be taken as true or fact only if he said it.

## Scientific & Formal Discipline (3 Ground Truths, 4 Piles)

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
Before writing Lean tactics for any dynamical, observability, memory, or holonomy claim, run it against its matched rivals and null controls in `engine/`:
- Transport & observability (`engine/arena/`): `FlatMeridian` (`L(g)S = SL(g)`), `MatchedCylinder` (separable welded `n × n`), `OrderedTableHalfDiagonal` (`K_r = K_z` triangle), and `WeightedTable` (folded strong-exchange limit).
- Holonomy & unitary dynamics (`engine/unitary/`): `ApexReference` (`alpha` finite vs `inf`, no legacy `reference=None`) and constant-projector Wilson-loop null controls (`0.0`).
- Quantum seam scattering (`engine/seam/`): gauge/coboundary invariance check and thermal equilibrium (`T_L = T_R`) null control.

### Hard Fence (Closed Routes & Separate Lanes)
- Do **not** edit `Obelisk/Primitives.lean` (`scripts/primitives.sha256` hash lock) without explicit owner sign-off.
- Do **not** revive coboundary-variant classical cochain seam-heat averages, unconstrained passive-cone vs ideal coherent-memory domain benchmarks, legacy `reference=None` cell-span paths, or `ℤ³`-specific "45° lattice-deficit peak" claims.
- `obelisk-v4` (expression architecture) and `~/Movies/obelisk-video` are separate lanes.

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
