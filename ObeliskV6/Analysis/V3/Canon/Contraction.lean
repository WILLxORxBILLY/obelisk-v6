/-
Obelisk Stage 3, Slice 2: the contraction `T_c` of `canon/reference.md` 3.5 and 3.6, and
`canon/fields.md` 2.6, order and algebra only.

Lean 4.34.0 core, no dependencies. Representation as in `Obelisk/Geometry.lean`.

What is proved here:

* reference 3.5: `T_c` scales squared Euclidean distances in a half-plane of constant `θ` by
  `c²`, and fixes the apex point.
* reference 3.6, item 1: `T_c` maps `C` into the points of `C` with `h ≥ 1 - c`, and onto
  them when `c` has an inverse `c'` with `c·c' = 1`. In a field every `c > 0` has one.
* reference 3.6, item 2: `D(h') = c·D(h)` and `h' < 1`. The statement about `s` uses the
  logarithm and is not proved here.
* reference 3.6, item 3: `T_c ∘ T_c' = T_(c·c')`. The statement about `-log` is not proved
  here.
* reference 3.6, item 5: in full.
* fields 2.6: in full, with `r ≤ 1/c` written as `c·r ≤ 1`.

Not covered: reference 3.4, 3.6 item 4 and 3.7, which are about the logarithmic scale `s`.
-/

import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Canon.Fields

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Contraction.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3

open Lean.Grind

/-! ### Definition -/

section Definitions

variable {α : Type} {Θ : Type} [CommRing α]

/-- The contraction `T_c(r, θ, h) = (c·r, θ, 1 - c·(1 - h))` (reference 3.5). -/
def contract (c : α) (p : Pt α Θ) : Pt α Θ := ⟨c * p.r, p.θ, 1 - c * (1 - p.h)⟩

end Definitions

/-! ### Identities that use no order -/

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- `T_c` keeps `θ`. -/
theorem contract_keeps_θ (c : α) (p : Pt α Θ) : (contract c p).θ = p.θ := rfl

/-- reference 3.6, item 1: `T_c` fixes the apex point, at every `θ`. -/
theorem contract_apex (c : α) (θ : Θ) : contract c (⟨0, θ, 1⟩ : Pt α Θ) = ⟨0, θ, 1⟩ := by
  simp only [contract, Pt.mk.injEq]; grind

/-- reference 3.6, item 2: `D(h') = c·D(h)`. -/
theorem contract_D (c : α) (p : Pt α Θ) : D (contract c p).h = c * D p.h := by
  simp only [contract, D]; grind

/-- reference 3.6, item 3: `T_c ∘ T_c' = T_(c·c')`. -/
theorem contract_comp (c c' : α) (p : Pt α Θ) :
    contract c (contract c' p) = contract (c * c') p := by
  cases p; simp only [contract, Pt.mk.injEq]; grind

/-- `T_1` is the identity. -/
theorem contract_one (p : Pt α Θ) : contract 1 p = p := by
  cases p; simp only [contract, Pt.mk.injEq]; grind

/-- reference 3.6, item 5: `d' = c·d`. -/
theorem contract_departure (c : α) (p : Pt α Θ) :
    departure (contract c p) = c * departure p := by
  simp only [contract, departure]; grind

/-- reference 3.5: `T_c` multiplies squared Euclidean distance in a half-plane of constant
`θ` by `c²`. It is the scaling by `c`. -/
theorem contract_scales_sq_dist (c : α) (p q : Pt α Θ) :
    ((contract c p).r - (contract c q).r) ^ 2 + ((contract c p).h - (contract c q).h) ^ 2 =
      c ^ 2 * ((p.r - q.r) ^ 2 + (p.h - q.h) ^ 2) := by
  simp only [contract]; grind

/-- reference 3.5: the scaling is about the apex point. The squared distance to the apex
point is multiplied by `c²`. -/
theorem contract_scales_sq_dist_to_apex (c : α) (p : Pt α Θ) :
    (contract c p).r ^ 2 + (1 - (contract c p).h) ^ 2 = c ^ 2 * (p.r ^ 2 + (1 - p.h) ^ 2) := by
  simp only [contract]; grind

/-- reference 3.6, item 1: when `c·c' = 1`, `T_c` undoes `T_c'`. -/
theorem contract_inverse (c c' : α) (hc : c * c' = 1) (q : Pt α Θ) :
    contract c (contract c' q) = q := by
  rw [contract_comp, hc, contract_one]

end Algebra

/-! ### Statements that use the order -/

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-! #### Multiplying an inequality by the factor `c` -/

/-- `a ≤ b` gives `c·a ≤ c·b` for `c ≥ 0`. -/
theorem scale_le (c a b : α) (c0 : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left hab c0

omit [Std.LawfulOrderLT α] in
/-- `a < b` gives `c·a < c·b` for `c > 0`. -/
theorem scale_lt (c a b : α) (c0 : 0 < c) (hab : a < b) : c * a < c * b :=
  OrderedRing.mul_lt_mul_of_pos_left hab c0

/-- If `c > 0` and `c·c' = 1` then `c' > 0`. -/
theorem inverse_pos (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) : 0 < c' := by
  apply Classical.byContradiction
  intro hneg
  have h1 : c * c' ≤ c * 0 := scale_le c c' 0 (Std.le_of_lt c0) (by grind)
  grind

/-! #### reference 3.6, items 1 and 2 -/

/-- reference 3.6, item 1: `T_c` maps `C` into the points of `C` with `h ≥ 1 - c`. -/
theorem contract_maps_cone (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ) (hp : InCone p) :
    InCone (contract c p) ∧ 1 - c ≤ (contract c p).h := by
  simp only [InCone, contract] at *
  have e1 := scale_le c p.r (1 - p.h) (Std.le_of_lt c0) (by grind)
  have e2 := scale_le c 0 p.r (Std.le_of_lt c0) (by grind)
  have e3 := scale_le c 0 (1 - p.h) (Std.le_of_lt c0) (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

/-- reference 3.6, item 1: every point of `C` with `h ≥ 1 - c` is the image of a point of
`C`, namely of `T_c'` applied to it, where `c·c' = 1`. -/
theorem contract_cone_onto (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) (q : Pt α Θ)
    (hq : InCone q) (hh : 1 - c ≤ q.h) :
    InCone (contract c' q) ∧ contract c (contract c' q) = q := by
  refine ⟨?_, contract_inverse c c' hc q⟩
  have c'0 := inverse_pos c c' c0 hc
  simp only [InCone, contract] at *
  have e1 := scale_le c' q.r (1 - q.h) (Std.le_of_lt c'0) (by grind)
  have e2 := scale_le c' 0 q.r (Std.le_of_lt c'0) (by grind)
  have e3 := scale_le c' 0 (1 - q.h) (Std.le_of_lt c'0) (by grind)
  have e4 := scale_le c' (1 - q.h) c (Std.le_of_lt c'0) (by grind)
  grind

/-- reference 3.6, item 2: a point at height `h < 1` goes to height `h' < 1`. -/
theorem contract_height_lt_one (c : α) (c0 : 0 < c) (p : Pt α Θ) (hp : p.h < 1) :
    (contract c p).h < 1 := by
  simp only [contract]
  have e := scale_lt c 0 (1 - p.h) c0 (by grind)
  grind

/-! #### fields 2.6, item 1 -/

/-- fields 2.6, item 1: `T_c` carries `Γ` into `Γ`. -/
theorem contract_maps_gamma (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ) (hp : InGamma p) :
    InGamma (contract c p) := by
  simp only [InGamma, contract] at *
  have e3 := scale_le c 0 (1 - p.h) (Std.le_of_lt c0) (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

/-- fields 2.6, item 1: `T_c` carries the interior domain into the interior domain. -/
theorem contract_maps_interior (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ)
    (hp : InInterior p) : InInterior (contract c p) := by
  simp only [InInterior, contract] at *
  have e1 := scale_lt c p.r (1 - p.h) c0 (by grind)
  have e2 := scale_le c 0 p.r (Std.le_of_lt c0) (by grind)
  have e3 := scale_lt c 0 (1 - p.h) c0 (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

/-! #### reference 3.6, item 5 -/

/-- reference 3.6, item 5 and fields 2.6, item 1: `T_c` sends cells to cells, and the image
satisfies `1 - c ≤ h' < 1` and `1 - h' ≤ r' ≤ c`. -/
theorem contract_maps_cells (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ)
    (hp : InCellDomain p) :
    InCellDomain (contract c p) ∧ 1 - c ≤ (contract c p).h ∧ (contract c p).r ≤ c := by
  simp only [InCellDomain, contract] at *
  have e1 := scale_le c (1 - p.h) p.r (Std.le_of_lt c0) (by grind)
  have e2 := scale_le c p.r 1 (Std.le_of_lt c0) (by grind)
  have e3 := scale_lt c 0 (1 - p.h) c0 (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

/-- reference 3.6, item 5 and fields 2.6: for `c < 1` no cell with `r > c` is the image of a
cell. In particular no cell with `r = 1` is. So `T_c` maps the cell domain into a proper
subregion of itself. -/
theorem contract_misses_cells_beyond_c (c : α) (c0 : 0 < c) (p q : Pt α Θ)
    (hp : InCellDomain p) (hq : c < q.r) : contract c p ≠ q := by
  intro h
  have hr : (contract c p).r = q.r := by rw [h]
  simp only [InCellDomain, contract] at *
  have e2 := scale_le c p.r 1 (Std.le_of_lt c0) (by grind)
  grind

/-- reference 3.6, item 5: the outer cells `(1, θ, h)` exist, so for `c < 1` the image is a
proper subregion. -/
theorem contract_proper_subregion (c : α) (c0 : 0 < c) (c1 : c < 1) (θ : Θ) :
    InCellDomain (⟨1, θ, 0⟩ : Pt α Θ) ∧
    ∀ p : Pt α Θ, InCellDomain p → contract c p ≠ (⟨1, θ, 0⟩ : Pt α Θ) := by
  refine ⟨by simp only [InCellDomain]; grind, ?_⟩
  intro p hp
  exact contract_misses_cells_beyond_c c c0 p _ hp c1

/-! #### fields 2.6, item 2 -/

/-- fields 2.6, item 2: the image of an exterior site is a cell exactly when `c·r ≤ 1`, that
is `r ≤ 1/c`. -/
theorem contract_exteriorSite_cell_iff (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ)
    (hp : IsExteriorSite p) : InCellDomain (contract c p) ↔ c * p.r ≤ 1 := by
  simp only [IsExteriorSite, InCellDomain, contract] at *
  have e1 := scale_le c (1 - p.h) p.r (Std.le_of_lt c0) (by grind)
  have e3 := scale_lt c 0 (1 - p.h) c0 (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

/-- fields 2.6, item 2: an exterior site with `1 < r` and `c·r ≤ 1` is not a cell and has a
cell as its image. -/
theorem contract_noncell_to_cell (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ)
    (hp : IsExteriorSite p) (hr : 1 < p.r) (hcr : c * p.r ≤ 1) :
    ¬ IsCell p ∧ InCellDomain (contract c p) :=
  ⟨no_cell_beyond_unit_radius p hr, (contract_exteriorSite_cell_iff c c0 c1 p hp).mpr hcr⟩

/-- fields 2.6, item 2: the image of an exterior site is always an exterior site. Only the
bound `r' ≤ 1` can fail. -/
theorem contract_maps_exteriorSites (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Pt α Θ)
    (hp : IsExteriorSite p) : IsExteriorSite (contract c p) := by
  simp only [IsExteriorSite, contract] at *
  have e1 := scale_le c (1 - p.h) p.r (Std.le_of_lt c0) (by grind)
  have e3 := scale_lt c 0 (1 - p.h) c0 (by grind)
  have e4 := scale_le c (1 - p.h) 1 (Std.le_of_lt c0) (by grind)
  grind

end Order

end ObeliskV3
