# The chosen words

One word for each thing in Obelisk, with the words it replaces, the literature's term, and the Lean names that still carry a retired word.
The source is [`vocabulary.toml`](vocabulary.toml); `python3 -m tools.obelisk vocab` counts retired words in the prose documents (warning only). Text inside backticks is a Lean identifier, a path or a command and is exempt.

| Chosen word | Retired words (prose) | Literature term | Lean names that keep a retired word | obelisk-v4's word | Note |
|---|---|---|---|---|---|
| the two fields: the interior field, the exterior field | domains; field domains; regions; exterior sites (in prose) | bulk regions of the sandwich picture (see slot) | `InInterior`, `InStrictInterior`, `IsExteriorSite`, `InCellDomain` | IsStrictInterior, IsExteriorCell | — |
| the boundary Γ (Γ₀ below A) | interface; lateral interface; surface; wall; seam; cut; screen (when this boundary is meant); the cone (when the boundary is meant) | boundary of the SymTFT sandwich | `OnLateralInterface`, `interface_iff`, `InGamma`, `lateralInterface_nonempty`, `sampleInterfacePt` | OnGamma0 | — |
| the invariants | primitives; constitutional primitives; floor (in prose) | — | `Primitives.lean` (the file keeps its name) | floor | — |
| the point A | apex; apex reference; fixed reference; tip | — | `apex`, `apex_in_cone`, `apex_in_neither_domain`, `sqDistApex*`, `contraction_fixes_only_apex` | apexPair (0,0) | — |
| the closed region C (the interior field, Γ₀ and A) | solid cone; unit cone; closed cone; finite cone | — | `InCone`, `InConeCart` | — | — |
| the point A lies in neither field | cone outside fields | — | `cone_outside_fields_iff`, `cone_outside_fields_eq_apex` | — | — |
| cell (an admissible exterior site, IsCell only) | cell (for anything else) | — | `IsCell` | Cell4 becomes "the four-value reply" | — |
| radial setpoint, vertical setpoint; setpoint totals; the hidden part | kernel (in prose); what totals lose | — | `radialSetpoint`, `verticalSetpoint`, `EndpointKernel` | — | — |
| endpoint table | grid (for the abbrev Obelisk.Grid := Nat → Nat → Rat) | — | `Obelisk.Grid` | — | — |
| the swap Φ (exchanges the two fields) | mirror (when Φ is meant); exchange (when Φ is meant) | — | `swap` | mirror | — |
| mirror (reserved for reflections of a pairing space) | — | — | `PairingMirrors.*` | — | — |
| function on points | field (for SwapFields.Field, in prose) | — | `SwapFields.Field` | — | — |
| rescaling toward A | contraction (in prose); scale gauge | — | `contract` | — | — |
| emergence, emerges; the emergent boundary | substrate; emergent cone; cone chain | — | `Obelisk.Substrate` (namespace) | — | — |
| conical (said once, of the emergent boundary, where ScaleGauge proves it) | 45°; unit 45°; fixed cone angle; the cone (as subject) | — | `contraction_invariant_is_cone` | conical (in 04-conical-cohomology.md) | — |
| slope 1, i.e. r = 1 − h, the boundary in its own unit | 45°; FortyFive | — | `Obelisk.FortyFive` (namespace) | — | — |
| the law of the boundary | — | quadratic (spin-factor) law | `QuadraticLaw`, `spin3Law` | — | — |
| the grid | cone (for Cone3D(n)); Track T; cone lattice; arena (as a name) | — | `Cone3D`, `cone_pbh_*` | — | — |
| solid of revolution (the restated V1 geometry) | V1 cone (as a live name); V1 cylinder (as a live name) | — | `Revolution.solidC`, `fromRevolution` | — | — |
| the sandwich (the SymTFT sandwich) | — | SymTFT sandwich: bulk σ, symmetry boundary ρ, physical boundary | — | — | — |
| bulk | — | the SymTFT, Drinfeld centre Z(C) | `Center` (Mathlib) | — | — |
| symmetry boundary | — | topological boundary ρ | — | — | — |
| physical boundary | — | non-topological boundary | — | — | — |
| gapped boundary condition | seal; boundary condition (unqualified) | Lagrangian subgroup / Lagrangian algebra / module category | `Forms.Hyperbolic.lagrangians` | seal | — |
| cocycle, associator, braiding, hexagon, pentagon | — | same | — | — | — |
| metric group, quadratic form | — | same | — | — | — |
| fusion ring, fusion category, simple object | sector (sandwich sense) | same | `FusionRules` | "ledger sector" stays v4-only | — |
| topological defect (duality defect, condensation defect) | — | same | `KramersWannier.D` | — | — |
| non-invertible symmetry | — | same | — | — | — |
| fusion 2-category, fusion 3-category | — | same (DEFINITIONS entries 35, 38) | — | — | — |
| rung (one step of the sandwich ladder) | layer (for sandwich steps) | — | — | — | — |
| slot (bulk, symmetry boundary, physical boundary, defect) | — | sandwich part | — | — | — |
| join; join with a stated choice | bridge; bridge-with-stated-choice | — | `ObeliskV6.Bridges` (namespace) | — | — |
| choice (declared chart, level grid or labelling) | — | — | — | — | — |
| reading (adds one declared structure) | lens | — | — | lens ("combinatorial lenses") | — |
| invariants side, sandwich side | primitives side | — | — | — | — |
| target (planned statement; idea → conjecture → stated → proved, or closed) | open item; to-do; next to build | — | — | — | — |
| milestone, goal | track (for planned work); lane (for planned work) | — | — | — | — |
| closed route (with witness) | killed; dead route; obstruction (as a pile name) | — | — | — | "obstruction" stays as a mathematical term |
| kernel-checked; the proved list | wall; WALL; the wall | — | — | "wall" stays v4-only (sandbox hardness) | the generated file is still WALL.md until it is renamed |
| certificate (exact), probe (floating point), rival, null control | — | — | `ApexReference` (engine class) | — | — |
| the archive | v1 (as a place); v3 (as a place) | — | `ObeliskV1`, `ObeliskV3`, `ObeliskV3M` | — | — |
| ledger | — | — | — | v4's word for resources | not used in v6 |

Lean identifiers that carry a retired word are not renamed here; renaming one is the owner's decision.
