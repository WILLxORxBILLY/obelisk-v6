# Words used with more than one meaning in this repository

## The chosen words

One word is used for each thing. The full table, with the literature's terms and the Lean names that
keep a retired word, is [`ontology/vocabulary.md`](../ontology/vocabulary.md) (source:
`ontology/vocabulary.toml`). Each line below gives the chosen word, then the words it replaces in
prose. Lean identifiers, paths and commands in backticks are not changed.

<!-- vocab: off -->
- **the two fields: the interior field, the exterior field**: not domains; field domains; regions; exterior sites (in prose).
- **the boundary Γ (Γ₀ below A)**: not interface; lateral interface; surface; wall; seam; cut; screen (when this boundary is meant); the cone (when the boundary is meant).
- **the invariants**: not primitives; constitutional primitives; floor (in prose).
- **the point A**: not apex; apex reference; fixed reference; tip.
- **the closed region C (the interior field, Γ₀ and A)**: not solid cone; unit cone; closed cone; finite cone.
- **the point A lies in neither field**: not cone outside fields.
- **cell (an admissible exterior site, IsCell only)**: not cell (for anything else).
- **radial setpoint, vertical setpoint; setpoint totals; the hidden part**: not kernel (in prose); what totals lose.
- **endpoint table**: not grid (for the abbrev Obelisk.Grid := Nat → Nat → Rat).
- **the swap Φ (exchanges the two fields)**: not mirror (when Φ is meant); exchange (when Φ is meant).
- **function on points**: not field (for SwapFields.Field, in prose).
- **rescaling toward A**: not contraction (in prose); scale gauge.
- **emergence, emerges; the emergent boundary**: not substrate; emergent cone; cone chain.
- **conical (said once, of the emergent boundary, where ScaleGauge proves it)**: not 45°; unit 45°; fixed cone angle; the cone (as subject).
- **slope 1, i.e. r = 1 − h, the boundary in its own unit**: not 45°; FortyFive.
- **the grid**: not cone (for Cone3D(n)); Track T; cone lattice; arena (as a name).
- **solid of revolution (the restated V1 geometry)**: not V1 cone (as a live name); V1 cylinder (as a live name).
- **gapped boundary condition**: not seal; boundary condition (unqualified).
- **fusion ring, fusion category, simple object**: not sector (sandwich sense).
- **rung (one step of the sandwich ladder)**: not layer (for sandwich steps).
- **join; join with a stated choice**: not bridge; bridge-with-stated-choice.
- **reading (adds one declared structure)**: not lens.
- **invariants side, sandwich side**: not primitives side.
- **target (planned statement; idea → conjecture → stated → proved, or closed)**: not open item; to-do; next to build.
- **milestone, goal**: not track (for planned work); lane (for planned work).
- **closed route (with witness)**: not killed; dead route; obstruction (as a pile name).
- **kernel-checked; the proved list**: not wall; WALL; the wall.
- **the archive**: not v1 (as a place); v3 (as a place).
<!-- vocab: on -->

Chosen words that replace nothing: mirror (reserved for reflections of a pairing space); the law of the boundary; the sandwich (the SymTFT sandwich); bulk; symmetry boundary; physical boundary; cocycle, associator, braiding, hexagon, pentagon; metric group, quadratic form; topological defect (duality defect, condensation defect); non-invertible symmetry; fusion 2-category, fusion 3-category; slot (bulk, symmetry boundary, physical boundary, defect); choice (declared chart, level grid or labelling); certificate (exact), probe (floating point), rival, null control; ledger.

## Words with more than one meaning

Each entry lists where the word is defined in Lean. No entry assigns a meaning that the files do
not already have.

## Swap
- `Obelisk.swap` (`core/Obelisk/Geometry.lean`): `Φ(r, θ, h) = (1 − h, θ, 1 − r)`. It exchanges the two
  setpoint depths of a point (`Obelisk.SwapFields.x_swap`, `y_swap`).
- `Obelisk.Slope.slopeSwap` (`core/Obelisk/SlopeFamily.lean`): the same exchange of depths at slope `m`.
- `Obelisk.swapped_pairs_same_totals` (`core/Obelisk/Pairs.lean`): two assignments of weight to pairs,
  `(i, j), (i′, j′)` against `(i, j′), (i′, j)`. Not a map on points and not a step in time.
- `ObeliskV6.Forms.Orthogonal.exch`: `(a, b) ↦ (b, a)` on `ℤ/n ⊕ ℤ/n`. Under the labelling chosen in
  `core/ObeliskV6/Bridges/Exchange.lean` it is `Obelisk.swap` on the grid (`exch_is_swap`).
- `ObeliskV6.Cocycles.BraidedZ2.swap`: `(w, t) ↦ (w + 1, t + 2)` on pairs of parameters.
- `ObeliskV6.Forms.Mu4.swap`: exchanges the first two of the three stored values of a quadratic
  form.
- `ObeliskV6.Tables.S_swap`: the order of a double sum.

## Boundary
- In `core/Obelisk/`: the set `r = 1 − h` where the two fields meet (`OnLateralInterface`). The
  cylinder `r = 1` is derived, not typed in (`core/Obelisk/ImpliedBoundary.lean`).
- In the cited papers: a boundary condition of a topological field theory (`DEFINITIONS.md`
  entries 39, 48, 49). Module headers under `ObeliskV6/` use it only in passages marked *reading*.
- No theorem identifies the two. See `OPEN.md`.

## Interior and exterior
- In `core/Obelisk/`: the two fields, `InInterior` and `IsExteriorSite` of the locked file.
- "Bulk" (`DEFINITIONS.md` entry 50) is a literature word. No theorem identifies it with either
  field.

## Fermion
- Three sourced meanings (`DEFINITIONS.md` entry 55):
  - an object with twist `θ = −1` in a braided category (DGNO §2.11.5 for `θ = q`; Gaiotto–Kulp §3
    for the word);
  - local fermionic degrees of freedom that need a spin structure (Gaiotto–Kapustin);
  - a fermionic fusion 2-category (DHJF Def. 1.3).
- Sources that place fermions at a boundary: Bhardwaj–Inamura–Tiwari ("symmetry TFTs for fermionic
  symmetries remain bosonic, while their symmetry boundaries are taken to be fermionic");
  Gaiotto–Kulp (the fermionic boundary is the Dirichlet one); Zhao et al. (the "fermionic f
  charge" at a string end on the boundary).
- In Lean: `ObeliskV6.Forms.Bilinear.extra_not_isotropic` and
  `ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian` state that `(1, 1) ∈ ℤ/2 ⊕ ℤ/2` has
  `q = 1/2`. No theorem places a fermion in the interior, the exterior or the boundary of
  `core/Obelisk/`.

## Words that are the agents', not the owner's
These words are used in this repository but did not come from the owner. Each is listed with what
it names here.
<!-- vocab: off -->
- **Meridian**: the half-plane of fixed `θ`. From v5's Lean (`Bridges/Meridian.lean`,
  `MeridianSymmetry`, "each meridian of the cone").
- **Outer wall**: v5's name for the outer face of a host in a heat-law statement (v5 commit
  `66b2204`, 4 December). Not part of the invariants.
<!-- vocab: on -->
- **Flat bottom**: an agent's word from one message on 6 December. Not part of the invariants.
- **Partner map**, **right angle**, **1:2:3**: an agent's list of what Obelisk "imposes"
  (6 December). Not adopted here.
- **The table** (Lemma 1): cells listed by their two setpoint depths, with no space, no fields and no
  boundary. It is the agents' substitute for the space, not the owner's object.
- **Lemmas 2 and 9 as "the interior field"**: an agent's identification. Not adopted here.
  The lemmas are literature counts (see `README.md`), not a field.

