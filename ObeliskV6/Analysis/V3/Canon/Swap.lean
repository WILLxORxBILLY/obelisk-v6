/-
Obelisk Stage 3, Slice 1: `canon/geometry.md` 6.5, the meridional swap, order and algebra
only.

Lean 4.34.0 core, no dependencies. Representation as in `Obelisk/Geometry.lean`.

What is proved here, by item of geometry 6.5:

* Item 1 (bijection): in full.
* Item 2 (fixed interface): in full.
* Item 3 (apex): only the algebraic half. The swap preserves squared Euclidean distance to
  the apex, and the formula sends apex coordinates to apex coordinates. The continuous
  extension itself is a statement about limits and is not proved here.
* Item 4 (centerline below the apex): only that the formula sends such a point outside the
  cell domain and outside the interior. The absence of a continuous extension is not proved
  here.
* Item 5 (meridional plane): the swap is the affine map with linear part `[[0, -1], [-1, 0]]`,
  that matrix has determinant `-1` and is orthogonal, and the swap is the reflection across
  `r + h = 1` and preserves squared meridional distance. The statement that this matrix is
  the derivative of the swap, and the statement about area, are not proved here.
* Item 6 (three dimensions): only that `0 < 1 - h < r` on `E°`, which is what puts the volume
  factor `(1 - h)/r` strictly between `0` and `1`. No volume is computed here.
-/

import ObeliskV6.Analysis.V3.Canon.Geometry

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Swap.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3

open Lean.Grind

/-! ### Definitions -/

section Definitions

variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- `E°`: `0 ≤ h < 1`, `1 - h < r ≤ 1`. The cell domain without the conical surface. -/
def InEo (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1

/-- `I°`: `0 ≤ h < 1`, `0 < r < 1 - h`. The interior points without the centerline. -/
def InIo (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < 1 - p.h

/-- `Γ₀`: `0 ≤ h < 1`, `r = 1 - h`. The conical surface below the apex. -/
def InGamma0 (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ p.r = 1 - p.h

/-- The interior points of geometry 3.3: `0 ≤ h < 1`, `0 ≤ r < 1 - h`. -/
def InInterior (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 0 ≤ p.r ∧ p.r < 1 - p.h

/-- The meridional swap `Φ(r, θ, h) = (1 - h, θ, 1 - r)`. -/
def swap (p : Pt α Θ) : Pt α Θ := ⟨1 - p.h, p.θ, 1 - p.r⟩

end Definitions

/-! ### Identities that use no order -/

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- The swap keeps `θ`. -/
theorem swap_keeps_θ (p : Pt α Θ) : (swap p).θ = p.θ := rfl

/-- In the coordinates `(r, D)` the swap is `(r, D) ↦ (D, r)`. -/
theorem swap_exchanges_r_D (p : Pt α Θ) :
    (swap p).r = D p.h ∧ D (swap p).h = p.r := by
  simp only [swap, D]; grind

/-- Item 1: `Φ ∘ Φ` is the identity. -/
theorem swap_swap (p : Pt α Θ) : swap (swap p) = p := by
  cases p; simp only [swap, Pt.mk.injEq]; grind

/-- Item 1: the swap is one-to-one. -/
theorem swap_injective (p q : Pt α Θ) (hpq : swap p = swap q) : p = q := by
  rw [← swap_swap p, ← swap_swap q, hpq]

/-- Item 3, algebraic half: the squared Euclidean distance to the apex `r = 0, h = 1` is the
same for a point and for its image. -/
theorem swap_preserves_sq_dist_to_apex (p : Pt α Θ) :
    (swap p).r ^ 2 + (1 - (swap p).h) ^ 2 = p.r ^ 2 + (1 - p.h) ^ 2 := by
  simp only [swap]; grind

/-- Item 3: the formula sends the apex coordinates `r = 0, h = 1` to themselves, at every
`θ`. -/
theorem swap_apex (θ : Θ) : swap (⟨0, θ, 1⟩ : Pt α Θ) = ⟨0, θ, 1⟩ := by
  simp only [swap, Pt.mk.injEq]; grind

/-- Item 5: the swap is the affine map `(r, h) ↦ (0·r + (-1)·h + 1, (-1)·r + 0·h + 1)`. -/
theorem swap_affine (p : Pt α Θ) :
    (swap p).r = 0 * p.r + (-1) * p.h + 1 ∧ (swap p).h = (-1) * p.r + 0 * p.h + 1 := by
  simp only [swap]; grind

/-- Item 5: the linear part `[[0, -1], [-1, 0]]` has determinant `-1`. -/
theorem swap_linear_part_det : (0 : α) * 0 - (-1) * (-1) = -1 := by grind

/-- Item 5: the linear part `M = [[0, -1], [-1, 0]]` is orthogonal: the four entries of
`Mᵀ M` are `1, 0, 0, 1`. -/
theorem swap_linear_part_orthogonal :
    (0 : α) * 0 + (-1) * (-1) = 1 ∧ (0 : α) * (-1) + (-1) * 0 = 0 ∧
    (-1 : α) * 0 + 0 * (-1) = 0 ∧ (-1 : α) * (-1) + 0 * 0 = 1 := by
  grind

/-- Item 5: the swap is `(r, h) - (r + h - 1)·(1, 1)`, the reflection formula across the
line `r + h = 1`. -/
theorem swap_reflection_formula (p : Pt α Θ) :
    (swap p).r = p.r - departure p * 1 ∧ (swap p).h = p.h - departure p * 1 := by
  simp only [swap, departure]; grind

/-- Item 5: the displacement from a point to its image is along the normal direction
`(1, 1)`, and the point and its image together satisfy `r + h = 1` twice over, so their
midpoint is on the mirror line wherever halving is possible. -/
theorem swap_mirror (p : Pt α Θ) :
    (swap p).r - p.r = (swap p).h - p.h ∧ (p.r + (swap p).r) + (p.h + (swap p).h) = 2 := by
  simp only [swap]; grind

/-- Item 5: the swap preserves squared Euclidean distance in the meridional plane. -/
theorem swap_meridional_isometry (p q : Pt α Θ) :
    ((swap p).r - (swap q).r) ^ 2 + ((swap p).h - (swap q).h) ^ 2 =
      (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2 := by
  simp only [swap]; grind

/-- The swap reverses the sign of `r + h - 1`. -/
theorem swap_departure (p : Pt α Θ) : departure (swap p) = - departure p := by
  simp only [swap, departure]; grind

end Algebra

/-! ### Statements that use the order -/

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-! #### The three domains and the canonical domains -/

/-- `E°` is the cell domain without the conical surface. -/
theorem inEo_iff (p : Pt α Θ) : InEo p ↔ (InCellDomain p ∧ p.r ≠ 1 - p.h) := by
  simp only [InEo, InCellDomain]; grind

/-- `I°` is the interior without the centerline. -/
theorem inIo_iff (p : Pt α Θ) : InIo p ↔ (InInterior p ∧ p.r ≠ 0) := by
  simp only [InIo, InInterior]; grind

/-- `Γ₀` is the conical surface below the apex. -/
theorem inGamma0_iff (p : Pt α Θ) : InGamma0 p ↔ (OnConicalSurface p ∧ p.h ≠ 1) := by
  simp only [InGamma0, OnConicalSurface, InCone]; grind

/-- The cell domain is the union of `E°` and `Γ₀`. -/
theorem inCellDomain_iff (p : Pt α Θ) : InCellDomain p ↔ (InEo p ∨ InGamma0 p) := by
  simp only [InCellDomain, InEo, InGamma0]; grind

/-- No point is in two of `E°`, `I°`, `Γ₀`. -/
theorem domains_disjoint (p : Pt α Θ) :
    ¬ (InEo p ∧ InIo p) ∧ ¬ (InEo p ∧ InGamma0 p) ∧ ¬ (InIo p ∧ InGamma0 p) := by
  simp only [InEo, InIo, InGamma0]; grind

/-- Both `E°` and `I°` have `r > 0`, so `θ` is unique on them (geometry 2.5). -/
theorem domains_off_centerline (p : Pt α Θ) (hp : InEo p ∨ InIo p) : 0 < p.r := by
  simp only [InEo, InIo] at hp; grind

/-! #### Item 1: bijection -/

/-- Item 1: the swap sends `E°` into `I°`. -/
theorem swap_maps_Eo_to_Io (p : Pt α Θ) (hp : InEo p) : InIo (swap p) := by
  simp only [InEo, InIo, swap] at *; grind

/-- Item 1: the swap sends `I°` into `E°`. -/
theorem swap_maps_Io_to_Eo (p : Pt α Θ) (hp : InIo p) : InEo (swap p) := by
  simp only [InEo, InIo, swap] at *; grind

/-- Item 1: `Φ(E°) = I°`. Every point of `I°` is the image of a point of `E°`. -/
theorem swap_Eo_onto_Io (q : Pt α Θ) (hq : InIo q) : ∃ p : Pt α Θ, InEo p ∧ swap p = q :=
  ⟨swap q, swap_maps_Io_to_Eo q hq, swap_swap q⟩

/-- Item 1: `Φ(I°) = E°`. Every point of `E°` is the image of a point of `I°`. -/
theorem swap_Io_onto_Eo (q : Pt α Θ) (hq : InEo q) : ∃ p : Pt α Θ, InIo p ∧ swap p = q :=
  ⟨swap q, swap_maps_Eo_to_Io q hq, swap_swap q⟩

/-- Item 1, as one statement: a point is in `E°` exactly when its image is in `I°`, and in
`I°` exactly when its image is in `E°`. -/
theorem swap_exchanges_domains (p : Pt α Θ) :
    (InEo p ↔ InIo (swap p)) ∧ (InIo p ↔ InEo (swap p)) := by
  simp only [InEo, InIo, swap]; grind

/-! #### Item 2: fixed interface -/

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Item 2: the swap fixes every point of `Γ₀`. -/
theorem swap_fixes_Gamma0 (p : Pt α Θ) (hp : InGamma0 p) : swap p = p := by
  cases p; simp only [InGamma0, swap, Pt.mk.injEq] at *; grind

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Item 2: the swap sends `Γ₀` to `Γ₀`. -/
theorem swap_maps_Gamma0 (p : Pt α Θ) (hp : InGamma0 p) : InGamma0 (swap p) := by
  rw [swap_fixes_Gamma0 p hp]; exact hp

/-! #### Outside the three domains -/

/-- Item 4: at a centerline point below the apex, `r = 0, h < 1`, the formula gives radius
`1 - h > 0` at height exactly `1`. That is neither a cell nor an interior point. -/
theorem swap_centerline_leaves_domains (p : Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
    0 < (swap p).r ∧ (swap p).h = 1 ∧ ¬ InCellDomain (swap p) ∧ ¬ InInterior (swap p) := by
  simp only [swap, InCellDomain, InInterior]; grind

/-- A centerline point below the apex is in none of `E°`, `I°`, `Γ₀`. -/
theorem centerline_in_no_domain (p : Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
    ¬ InEo p ∧ ¬ InIo p ∧ ¬ InGamma0 p := by
  simp only [InEo, InIo, InGamma0]; grind

/-- A site with `r > 1` is in neither `E°` nor `I°`, is not in `Γ₀` when `0 ≤ h`, and the
formula would send it to a negative height. -/
theorem swap_beyond_unit_radius (p : Pt α Θ) (hr : 1 < p.r) :
    ¬ InEo p ∧ ¬ InIo p ∧ (0 ≤ p.h → ¬ InGamma0 p) ∧ (swap p).h < 0 := by
  simp only [InEo, InIo, InGamma0, swap]; grind

/-! #### Item 6: the volume factor, without division -/

/-- Item 6: on `E°`, `0 < 1 - h < r`. This is the statement that the volume factor
`(1 - h)/r` is strictly between `0` and `1`, written without division. -/
theorem volume_factor_bounds_on_Eo (p : Pt α Θ) (hp : InEo p) :
    0 < 1 - p.h ∧ 1 - p.h < p.r := by
  simp only [InEo] at hp; grind

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Item 6: on `I°` the inequality reverses: `0 < r < 1 - h`. -/
theorem volume_factor_bounds_on_Io (p : Pt α Θ) (hp : InIo p) :
    0 < p.r ∧ p.r < 1 - p.h := by
  simp only [InIo] at hp; grind

/-- Item 6: the angular coefficients `r` and `1 - h` agree exactly on `r = 1 - h`. Within
the three domains that is `Γ₀`. -/
theorem angular_coefficients_agree_iff (p : Pt α Θ) (hp : InEo p ∨ InIo p ∨ InGamma0 p) :
    (swap p).r = p.r ↔ InGamma0 p := by
  simp only [InEo, InIo, InGamma0, swap] at *; grind

end Order

end ObeliskV3
