# Words used with more than one meaning in this repository

Each entry lists where the word is defined in Lean. No entry assigns a meaning that the files do
not already have.

## Swap
- `Obelisk.swap` (`Obelisk/Geometry.lean`): `Φ(r, θ, h) = (1 − h, θ, 1 − r)`. It exchanges the two
  setpoint depths of a point (`Obelisk.SwapFields.x_swap`, `y_swap`).
- `Obelisk.Slope.slopeSwap` (`Obelisk/SlopeFamily.lean`): the same exchange of depths at slope `m`.
- `Obelisk.swapped_pairs_same_totals` (`Obelisk/Pairs.lean`): two assignments of weight to pairs,
  `(i, j), (i′, j′)` against `(i, j′), (i′, j)`. Not a map on points and not a step in time.
- `ObeliskV6.Forms.Orthogonal.exch`: `(a, b) ↦ (b, a)` on `ℤ/n ⊕ ℤ/n`. Under the labelling chosen in
  `ObeliskV6/Bridges/Exchange.lean` it is `Obelisk.swap` on the grid (`exch_is_swap`).
- `ObeliskV6.Cocycles.BraidedZ2.swap`: `(w, t) ↦ (w + 1, t + 2)` on pairs of parameters.
- `ObeliskV6.Forms.Mu4.swap`: exchanges the first two of the three stored values of a quadratic
  form.
- `ObeliskV6.Tables.S_swap`: the order of a double sum.

## Boundary
- In `Obelisk/`: the surface `r = 1 − h` where the two fields meet (`OnLateralInterface`). The
  cylinder `r = 1` is derived, not typed in (`Obelisk/ImpliedBoundary.lean`).
- In the cited papers: a boundary condition of a topological field theory (`DEFINITIONS.md`
  entries 39, 48, 49). Module headers under `ObeliskV6/` use it only in passages marked *reading*.
- No theorem identifies the two. See `OPEN.md`.

## Interior and exterior
- In `Obelisk/`: the domains `InInterior` and `IsExteriorSite` of the locked file.
- "Bulk" (`DEFINITIONS.md` entry 50) is a literature word. No theorem identifies it with either
  domain.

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
  `Obelisk/`.

## Words that are the agents', not the owner's
These words are used in this repository but did not come from the owner. Each is listed with what
it names here.
- **Meridian**: the half-plane of fixed `θ`. From v5's Lean (`Bridges/Meridian.lean`,
  `MeridianSymmetry`, "each meridian of the cone").
- **Outer wall**: v5's name for the outer face of a host in a heat-law statement (v5 commit
  `66b2204`, 4 December). Not part of the primitives.
- **Flat bottom**: an agent's word from one message on 6 December. Not part of the primitives.
- **Partner map**, **right angle**, **1:2:3**: an agent's list of what Obelisk "imposes"
  (6 December), which the owner rejected as not SymTFT.
- **The table** (Lemma 1): cells listed by their two setpoint depths, with no space, no fields and no
  boundary. It is the agents' substitute for the space, not the owner's object.
- **Lemmas 2 and 9 as "the interior field"**: an agent's identification, which the owner rejected.
  The lemmas are literature counts (see `README.md`), not the fields.

