import Obelisk.Contraction
import Obelisk.Readings.PermanentCone

/-!
# Reading: the block `[[1 − h, r], [r, 1 − h]]` of a point

Lean core only.

**This is a reading.** The primitives give a point `(r, θ, h)` and no table. This file *selects*
one table for a point, the block `[[1 − h, r], [r, 1 − h]]`: the depth `1 − h` on the diagonal,
the radius `r` off it. Nothing in the primitives forces that choice. Every statement below is
about the selected table.

**The Bethe value is defined, not derived.** For a 2 × 2 table `[[a, b], [c, d]]` this file
*defines* `bethe = max(a·d, b·c)` (`bethe2`). That this is the Bethe permanent of a 2 × 2 table
is proved on Mathlib in `analysis/bethe`, theorem `bethe_two`. This file does not import it
(`Obelisk` is core-only); it only uses the definition.

The order statements hold in any ordered commutative ring with a linear order (the hypotheses
of `Obelisk.Readings.PermanentCone`), so in every ordered field, the rationals included.

**Proved.**
1. `two_det_eq_permAt`: `2 · det(block) = permAt − 2`, with `permAt` of
   `Obelisk.Readings.PermanentCone`. So `det(block) = (permAt − 2) / 2` wherever 2 is invertible.
2. `block_swap`: the swap `Φ` (`Obelisk.swap`) acts on the block as the column swap `colSwap`.
   `perm_swap`, `bethe_swap`: it keeps the permanent and the Bethe value. `det_swap`: it negates
   the determinant.
3. `bethe_interior`: in the interior (`0 ≤ r < 1 − h`) the Bethe value is `(1 − h)²`.
   `bethe_cell`: on a cell (`Obelisk.IsCell`) it is `r²`.
   `tie_iff_boundary`: on the half-space `0 ≤ r`, `h ≤ 1`, `perm = 2 · bethe` exactly on the
   boundary `r = 1 − h`.
4. `perm_cell`: on a cell, `perm = bethe + (1 − h)²`.
   `perm_contract`, `bethe_contract`: under `Obelisk.contract c`, both scale by `c²`.
   `pair_contract`: so the pair `(perm, bethe)` is fixed up to that factor (cross-product form).
5. Algebra of 2 × 2 tables, any commutative ring:
   * `det2_split`, `perm2_split`: in the coordinates `a = t + x`, `d = t − x`, `b = y + z`,
     `c = y − z`, both the determinant and the permanent are forms of signature (2, 2):
     `det = t² − x² − y² + z²`, `perm = t² − x² + y² − z²`.
   * `perm_table2` (in `PermanentCone`) is the unit-square identity
     `perm(J + t) = 2 + 2(s² − p² − q²)`. Its determinant rival, `det_table2`:
     `det(J + t) = 4(s − p·q)`. The determinant is linear in the square `s`: no cone.
   * On the alternating form `ω(u, v) = u₁v₂ − u₂v₁`: the plain swap `(x, y) ↦ (y, x)` negates
     `ω` (`omega_plainSwap`) and is an involution; the signed swap `(x, y) ↦ (−y, x)` keeps `ω`
     (`omega_signedSwap`) and squares to `−1` (`signedSwap_sq`).
   * The two-generator Clifford cone: `e₁ = [[1, 0], [0, −1]]`, `e₂ = [[0, 1], [1, 0]]` satisfy
     `e₁² = e₂² = 1` (`e1_sq`, `e2_sq`), `e₁e₂ = −e₂e₁` (`e1e2_anti`). For `M = t·1 + x·e₁ + y·e₂`,
     `det M = t² − x² − y²` (`det_clifford`), and `(x·e₁ + y·e₂)² = (x² + y²)·1`
     (`clifford_square`). The block is `(1 − h)·1 + r·e₂` (`block_clifford`), so the boundary
     `r = 1 − h` is where it meets the null cone `det = 0`.

**Not proved here.** That `bethe2` is the Bethe permanent (see `analysis/bethe`, `bethe_two`).
Any statement for tables larger than 2 × 2. Any reason, from the primitives, to select this block.

**Provenance of item 5.** The source file `Candidates.lean` named in the task was not available
to this change. Item 5 is written from the task's description of it; compare it with that file
before relying on the names.
-/
namespace Obelisk.Readings.Block

open Obelisk Obelisk.Readings.PermanentCone Lean.Grind

/-! ## Tables and the block -/

section Algebra
variable {α Θ : Type} [CommRing α]

/-- Determinant of a 2 × 2 table `[[a, b], [c, d]]`. -/
def det2 (a b c d : α) : α := a * d - b * c

/-- The selected table of a point: `[[1 − h, r], [r, 1 − h]]`, as `(a, b, c, d)`. -/
def block (pt : Pt α Θ) : α × α × α × α := (1 - pt.h, pt.r, pt.r, 1 - pt.h)

/-- The column swap `[[a, b], [c, d]] ↦ [[b, a], [d, c]]`. -/
def colSwap (m : α × α × α × α) : α × α × α × α := (m.2.1, m.1, m.2.2.2, m.2.2.1)

/-- Permanent of the block. -/
def perm (pt : Pt α Θ) : α := perm2 (block pt).1 (block pt).2.1 (block pt).2.2.1 (block pt).2.2.2

/-- Determinant of the block. -/
def det (pt : Pt α Θ) : α := det2 (block pt).1 (block pt).2.1 (block pt).2.2.1 (block pt).2.2.2

theorem perm_eq (pt : Pt α Θ) : perm pt = (1 - pt.h) ^ 2 + pt.r ^ 2 := by
  simp only [perm, perm2, block]; grind

theorem det_eq (pt : Pt α Θ) : det pt = (1 - pt.h) ^ 2 - pt.r ^ 2 := by
  simp only [det, det2, block]; grind

/-- **1. `2 · det(block) = permAt − 2`.** -/
theorem two_det_eq_permAt (pt : Pt α Θ) : 2 * det pt = permAt pt - 2 := by
  rw [det_eq]; simp only [permAt]; grind

/-- **2. The swap acts on the block as the column swap.** -/
theorem block_swap (pt : Pt α Θ) : block (swap pt) = colSwap (block pt) := by
  simp only [block, swap, colSwap, Prod.mk.injEq]; grind

theorem perm2_colSwap (a b c d : α) : perm2 b a d c = perm2 a b c d := by
  simp only [perm2]; grind

theorem det2_colSwap (a b c d : α) : det2 b a d c = -det2 a b c d := by
  simp only [det2]; grind

/-- **2. The swap keeps the permanent of the block.** -/
theorem perm_swap (pt : Pt α Θ) : perm (swap pt) = perm pt := by
  simp only [perm, block_swap, colSwap]; exact perm2_colSwap _ _ _ _

/-- **2. The swap negates the determinant of the block.** -/
theorem det_swap (pt : Pt α Θ) : det (swap pt) = -det pt := by
  simp only [det, block_swap, colSwap]; exact det2_colSwap _ _ _ _

/-- **4. Under `contract c` the permanent scales by `c²`.** -/
theorem perm_contract (c : α) (pt : Pt α Θ) : perm (contract c pt) = c ^ 2 * perm pt := by
  rw [perm_eq, perm_eq, contract_D]; simp only [contract]; grind

end Algebra

/-! ## The Bethe value, defined as `max(a·d, b·c)` -/

section Order
variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

open Classical

/-- **Definition**, not a derivation: `bethe = max(a·d, b·c)`. That this is the Bethe permanent
of a 2 × 2 table is `bethe_two` in `analysis/bethe` (Mathlib); not imported here. -/
noncomputable def bethe2 (a b c d : α) : α := if a * d ≤ b * c then b * c else a * d

/-- The Bethe value of the block. -/
noncomputable def bethe (pt : Pt α Θ) : α :=
  bethe2 (block pt).1 (block pt).2.1 (block pt).2.2.1 (block pt).2.2.2

theorem bethe2_comm (a b c d : α) : bethe2 b a d c = bethe2 a b c d := by
  unfold bethe2
  by_cases h1 : a * d ≤ b * c <;> by_cases h2 : b * c ≤ a * d <;> simp only [h1, h2, ↓reduceIte] <;> grind

/-- **2. The swap keeps the Bethe value of the block.** -/
theorem bethe_swap (pt : Pt α Θ) : bethe (swap pt) = bethe pt := by
  simp only [bethe, block_swap, colSwap]; exact bethe2_comm _ _ _ _

theorem bethe_eq (pt : Pt α Θ) :
    bethe pt = if (1 - pt.h) ^ 2 ≤ pt.r ^ 2 then pt.r ^ 2 else (1 - pt.h) ^ 2 := by
  simp only [bethe, bethe2, block]
  by_cases h : (1 - pt.h) ^ 2 ≤ pt.r ^ 2
  · have h' : (1 - pt.h) * (1 - pt.h) ≤ pt.r * pt.r := by grind
    simp only [h', h, ↓reduceIte]; grind
  · have h' : ¬ (1 - pt.h) * (1 - pt.h) ≤ pt.r * pt.r := by grind
    simp only [h', h, ↓reduceIte]; grind

/-- For `0 ≤ u, 0 ≤ v`: `v² < u² ↔ v < u`. (Same as the private lemma of `PermanentCone`.) -/
theorem sq_lt_sq_iff (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 < u ^ 2 ↔ v < u := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have huv : u ≤ v := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left huv hu
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right huv hv
    grind
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt h) hv
    by_cases hv0 : v = 0
    · subst hv0
      have := OrderedRing.mul_pos (by grind : 0 < u) (by grind : 0 < u)
      grind
    · have h2 := OrderedRing.mul_lt_mul_of_pos_right h (by grind : 0 < u)
      grind

theorem sq_eq_sq_iff (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 = u ^ 2 ↔ v = u := by
  constructor
  · intro h
    rcases Std.lt_trichotomy v u with l | q | g
    · have := (sq_lt_sq_iff u v hu hv).2 l; grind
    · exact q
    · have := (sq_lt_sq_iff v u hv hu).2 g; grind
  · intro h; rw [h]

/-- **3. Interior: `bethe = (1 − h)²`.** -/
theorem bethe_interior (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r < 1 - pt.h) :
    bethe pt = (1 - pt.h) ^ 2 := by
  have := (sq_lt_sq_iff (1 - pt.h) pt.r (by grind) hr).2 hi
  rw [bethe_eq]; simp only [show ¬ (1 - pt.h) ^ 2 ≤ pt.r ^ 2 by grind, ↓reduceIte]

/-- On a cell, `(1 − h)² ≤ r²`. -/
theorem sq_le_sq_cell (pt : Pt α Θ) (hc : IsCell pt) : (1 - pt.h) ^ 2 ≤ pt.r ^ 2 := by
  rw [isCell_iff_inCellDomain] at hc
  simp only [InCellDomain] at hc
  have h0 : (0 : α) ≤ 1 - pt.h := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hc.2.2.1 h0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hc.2.2.1 (by grind : (0 : α) ≤ pt.r)
  grind

/-- **3. Cell: `bethe = r²`.** -/
theorem bethe_cell (pt : Pt α Θ) (hc : IsCell pt) : bethe pt = pt.r ^ 2 := by
  rw [bethe_eq]; simp only [sq_le_sq_cell pt hc, ↓reduceIte]

/-- **3. The tie `perm = 2 · bethe` holds exactly on the boundary.** -/
theorem tie_iff_boundary (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    perm pt = 2 * bethe pt ↔ pt.r = 1 - pt.h := by
  rw [← sq_eq_sq_iff (1 - pt.h) pt.r (by grind) hr, perm_eq, bethe_eq]
  by_cases h : (1 - pt.h) ^ 2 ≤ pt.r ^ 2 <;> simp only [h, ↓reduceIte] <;> grind

/-- **4. On a cell, `perm = bethe + (1 − h)²`.** -/
theorem perm_cell (pt : Pt α Θ) (hc : IsCell pt) : perm pt = bethe pt + (1 - pt.h) ^ 2 := by
  rw [bethe_cell pt hc, perm_eq]; grind

/-- `c² ≥ 0` keeps the order of two values. -/
theorem sq_mul_le_iff (c u v : α) (hc : c ≠ 0) : c ^ 2 * u ≤ c ^ 2 * v ↔ u ≤ v := by
  have hp : 0 < c ^ 2 := OrderedRing.sq_pos hc
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (by grind : v < u) hp
    grind
  · intro h; exact OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hp)

/-- **4. Under `contract c` the Bethe value scales by `c²`.** -/
theorem bethe_contract (c : α) (pt : Pt α Θ) : bethe (contract c pt) = c ^ 2 * bethe pt := by
  rw [bethe_eq, bethe_eq, contract_D]
  have er : (contract c pt).r = c * pt.r := rfl
  rw [er]
  have e1 : (c * (1 - pt.h)) ^ 2 = c ^ 2 * (1 - pt.h) ^ 2 := by grind
  have e2 : (c * pt.r) ^ 2 = c ^ 2 * pt.r ^ 2 := by grind
  rw [e1, e2]
  by_cases hc : c = 0
  · subst hc; grind
  · rw [sq_mul_le_iff c _ _ hc]
    by_cases h : (1 - pt.h) ^ 2 ≤ pt.r ^ 2 <;> simp only [h, ↓reduceIte]

/-- **4. The pair `(perm, bethe)` is fixed by `contract c` up to the factor `c²`:**
the two ratios agree, in cross-product form. -/
theorem pair_contract (c : α) (pt : Pt α Θ) :
    perm (contract c pt) * bethe pt = perm pt * bethe (contract c pt) := by
  rw [perm_contract, bethe_contract]; grind

end Order

/-! ## 5. Candidates: forms on 2 × 2 tables -/

section Candidates
variable {α Θ : Type} [CommRing α]

/-- **The determinant is a (2, 2) form**: `a = t + x`, `d = t − x`, `b = y + z`, `c = y − z`. -/
theorem det2_split (t x y z : α) :
    det2 (t + x) (y + z) (y - z) (t - x) = t ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 := by
  simp only [det2]; grind

/-- **The permanent is a (2, 2) form** in the same coordinates. -/
theorem perm2_split (t x y z : α) :
    perm2 (t + x) (y + z) (y - z) (t - x) = t ^ 2 - x ^ 2 + y ^ 2 - z ^ 2 := by
  simp only [perm2]; grind

/-- **The determinant rival of the unit-square identity**: `det(J + t) = 4(s − p·q)`. -/
theorem det_table2 (s p q : α) :
    det2 (1 + (table2 s p q).1) (1 + (table2 s p q).2.1)
      (1 + (table2 s p q).2.2.1) (1 + (table2 s p q).2.2.2) = 4 * (s - p * q) := by
  simp only [det2, table2]; grind

/-- The alternating form `ω(u, v) = u₁v₂ − u₂v₁`. -/
def omega (u v : α × α) : α := u.1 * v.2 - u.2 * v.1

/-- The plain swap `(x, y) ↦ (y, x)`. -/
def plainSwap (u : α × α) : α × α := (u.2, u.1)

/-- The signed swap `(x, y) ↦ (−y, x)`. -/
def signedSwap (u : α × α) : α × α := (-u.2, u.1)

theorem omega_alternating (u : α × α) : omega u u = 0 := by
  simp only [omega]; grind

/-- **The plain swap negates `ω`.** -/
theorem omega_plainSwap (u v : α × α) : omega (plainSwap u) (plainSwap v) = -omega u v := by
  simp only [omega, plainSwap]; grind

/-- **The signed swap keeps `ω`.** -/
theorem omega_signedSwap (u v : α × α) : omega (signedSwap u) (signedSwap v) = omega u v := by
  simp only [omega, signedSwap]; grind

omit [CommRing α] in
theorem plainSwap_sq (u : α × α) : plainSwap (plainSwap u) = u := rfl

theorem signedSwap_sq (u : α × α) : signedSwap (signedSwap u) = (-u.1, -u.2) := by
  simp only [signedSwap]

/-- Product of 2 × 2 tables `(a, b, c, d)`. -/
def mul2 (m n : α × α × α × α) : α × α × α × α :=
  (m.1 * n.1 + m.2.1 * n.2.2.1, m.1 * n.2.1 + m.2.1 * n.2.2.2,
   m.2.2.1 * n.1 + m.2.2.2 * n.2.2.1, m.2.2.1 * n.2.1 + m.2.2.2 * n.2.2.2)

/-- `t·1 + x·e₁ + y·e₂`, with `e₁ = [[1, 0], [0, −1]]`, `e₂ = [[0, 1], [1, 0]]`. -/
def cliff (t x y : α) : α × α × α × α := (t + x, y, y, t - x)

/-- **Clifford relation** `e₁² = 1`. -/
theorem e1_sq : mul2 (cliff (0 : α) 1 0) (cliff 0 1 0) = cliff 1 0 0 := by
  simp only [mul2, cliff, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Clifford relation** `e₂² = 1`. -/
theorem e2_sq : mul2 (cliff (0 : α) 0 1) (cliff 0 0 1) = cliff 1 0 0 := by
  simp only [mul2, cliff, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Clifford relation** `e₁e₂ = −e₂e₁`: both products are named entry by entry. -/
theorem e1e2_anti :
    mul2 (cliff (0 : α) 1 0) (cliff 0 0 1) = (0, 1, -1, 0) ∧
    mul2 (cliff (0 : α) 0 1) (cliff 0 1 0) = (0, -1, 1, 0) := by
  simp only [mul2, cliff, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- **The Clifford cone**: `det(t·1 + x·e₁ + y·e₂) = t² − x² − y²`. -/
theorem det_clifford (t x y : α) :
    det2 (cliff t x y).1 (cliff t x y).2.1 (cliff t x y).2.2.1 (cliff t x y).2.2.2 =
      t ^ 2 - x ^ 2 - y ^ 2 := by
  simp only [det2, cliff]; grind

/-- **`(x·e₁ + y·e₂)² = (x² + y²)·1`.** -/
theorem clifford_square (x y : α) :
    mul2 (cliff 0 x y) (cliff 0 x y) = cliff (x ^ 2 + y ^ 2) 0 0 := by
  simp only [mul2, cliff, Prod.mk.injEq]; grind

/-- **The block is `(1 − h)·1 + r·e₂`.** -/
theorem block_clifford (pt : Pt α Θ) : block pt = cliff (1 - pt.h) 0 pt.r := by
  simp only [block, cliff, Prod.mk.injEq]; grind

end Candidates

end Obelisk.Readings.Block
