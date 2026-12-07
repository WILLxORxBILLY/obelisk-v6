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
   `det_contract`: the determinant scales by `c²` too.
   From `BetheSwap.lean`, for any table: `bethe2_le_perm2` (when `0 ≤ ad`, `0 ≤ bc`),
   `perm2_le_two_bethe2`, `tie_iff_det_zero` (`perm = 2 · bethe ↔ det = 0`). On the meridian:
   `bethe_interior_le` (`0 ≤ r ≤ 1 − h`: `bethe = (1 − h)²`), `bethe_swapSide` and `perm_gap`
   (`0 ≤ 1 − h ≤ r`: `bethe = r²`, `perm = bethe + (1 − h)²`), with no cell hypothesis.
5. From `Candidates.lean` (referee chat of 6 Dec 2026), restated over the ordered ring and
   joined to the block:
   * The (2, 2) form. For the table `α·1 + β·swap + γ·σ_z + δ·ε`, `ε = [[0, −1], [1, 0]]`:
     `perm_form`: `perm = α² + β² − γ² − δ²`; `det_form`: `det = α² − β² − γ² + δ²`;
     `det_is_perm_flipped`: `det(a, b, c, d) = perm(a, −b, c, d)`. `block_form`: the block is
     this table with `α = 1 − h`, `β = r`, `γ = δ = 0`.
   * The unit-square identity, with mean `m`, square `s`, profiles `p`, `q`:
     `unit_square_perm`: `perm = 2(m² + s² − p² − q²)`. Its determinant rival,
     `unit_square_det`: `det = 4ms − 4pq`: the determinant pairs the square with the mean, not
     with the profiles. `det_table2`: at `m = 1`, the table of `PermanentCone.perm_table2`,
     `det(J + t) = 4(s − pq)`.
   * The alternating form `om (a, a') (b, b') = a·b' − a'·b`. `signed_swap_keeps`: the signed swap
     `(a, a') ↦ (a', −a)` keeps it. `plain_swap_negates`: the plain swap `(a, a') ↦ (a', a)`
     negates it. `plain_swap_keeps_iff` (integers): the plain swap keeps it modulo `n` exactly
     when `n ∣ 2`.
   * The two-generator Clifford cone. `clifford_square`: `X = a·σ_z + b·σ_x` squares to
     `(a² + b²)·1`. `clifford_cone`: `t·1 + X` is positive semidefinite (`Psd2`) exactly when
     `0 ≤ t` and `a² + b² ≤ t²`. `block_clifford`: the block is `(1 − h)·1 + r·σ_x`.
     `block_psd_iff`: for `0 ≤ r`, the block is positive semidefinite exactly when `r ≤ 1 − h`:
     the interior and the boundary of the cone.

**Not proved here.** That `bethe2` is the Bethe permanent (see `analysis/bethe`, `bethe_two`).
Any statement for tables larger than 2 × 2. Any reason, from the primitives, to select this block.

**Provenance of item 5.** `Candidates.lean` states its items over `Int`. Here they hold in
any commutative ring (the Clifford cone: any ordered one), except `plain_swap_keeps_iff`, which is
about integer moduli and stays over `Int`. Its items 4 (qubit chart), 5 (flat fields) and 7
(size 3) are not part of this file.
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

/-- Under `contract c` the determinant scales by `c²` too (`BetheSwap.det_scale`). -/
theorem det_contract (c : α) (pt : Pt α Θ) : det (contract c pt) = c ^ 2 * det pt := by
  rw [det_eq, det_eq, contract_D]; simp only [contract]; grind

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


/-! ### From `BetheSwap.lean`: any 2 × 2 table, and the meridian with `D ≤ r` -/

/-- `bethe ≤ perm` when both products are non-negative. -/
theorem bethe2_le_perm2 (a b c d : α) (h1 : 0 ≤ a * d) (h2 : 0 ≤ b * c) :
    bethe2 a b c d ≤ perm2 a b c d := by
  unfold bethe2 perm2
  by_cases h : a * d ≤ b * c <;> simp only [h, ↓reduceIte] <;> grind

/-- `perm ≤ 2 · bethe`, for every table. -/
theorem perm2_le_two_bethe2 (a b c d : α) : perm2 a b c d ≤ 2 * bethe2 a b c d := by
  unfold bethe2 perm2
  by_cases h : a * d ≤ b * c <;> simp only [h, ↓reduceIte] <;> grind

omit [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- **The tie `perm = 2 · bethe` holds exactly when `det = 0`**, for every table. -/
theorem tie_iff_det_zero (a b c d : α) : perm2 a b c d = 2 * bethe2 a b c d ↔ det2 a b c d = 0 := by
  unfold bethe2 perm2 det2
  by_cases h : a * d ≤ b * c <;> simp only [h, ↓reduceIte] <;> grind

/-- `0 ≤ x ≤ y → x² ≤ y²`. -/
theorem sq_le_sq_of_le (x y : α) (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_trans hx h)
  grind

/-- **Interior and boundary (`0 ≤ r ≤ 1 − h`): `bethe = (1 − h)²`.** -/
theorem bethe_interior_le (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r ≤ 1 - pt.h) :
    bethe pt = (1 - pt.h) ^ 2 := by
  have := sq_le_sq_of_le pt.r (1 - pt.h) hr hi
  rw [bethe_eq]
  by_cases h : (1 - pt.h) ^ 2 ≤ pt.r ^ 2
  · simp only [h, ↓reduceIte]; exact Std.le_antisymm this h
  · simp only [h, ↓reduceIte]

/-- **Swap side (`0 ≤ 1 − h ≤ r`): `bethe = r²`.** Holds on every cell (`bethe_cell`). -/
theorem bethe_swapSide (pt : Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
    bethe pt = pt.r ^ 2 := by
  rw [bethe_eq]; simp only [sq_le_sq_of_le _ _ hD h, ↓reduceIte]

/-- **Swap side: the gap `perm − bethe` is `(1 − h)²`.** `perm_cell` is the case of a cell. -/
theorem perm_gap (pt : Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
    perm pt = bethe pt + (1 - pt.h) ^ 2 := by
  rw [bethe_swapSide pt hD h, perm_eq]; grind

end Order

/-! ## 5. Candidates (`Candidates.lean`), over the ring -/

section Candidates
variable {α Θ : Type} [CommRing α]

/-- **The permanent is a (2, 2) form**: table `al·1 + be·swap + ga·σ_z + de·ε`. -/
theorem perm_form (al be ga de : α) :
    perm2 (al + ga) (be - de) (be + de) (al - ga) = al * al + be * be - ga * ga - de * de := by
  simp only [perm2]; grind

/-- **The determinant is a (2, 2) form** in the same coordinates. -/
theorem det_form (al be ga de : α) :
    det2 (al + ga) (be - de) (be + de) (al - ga) = al * al - be * be - ga * ga + de * de := by
  simp only [det2]; grind

/-- The determinant is the permanent with one off-diagonal sign reversed. -/
theorem det_is_perm_flipped (a b c d : α) : det2 a b c d = perm2 a (-b) c d := by
  simp only [det2, perm2]; grind

/-- The block in the (2, 2) coordinates: `al = 1 − h`, `be = r`, `ga = de = 0`. -/
theorem block_form (pt : Pt α Θ) :
    block pt = ((1 - pt.h) + 0, pt.r - 0, pt.r + 0, (1 - pt.h) - 0) := by
  simp only [block, Prod.mk.injEq]; grind

/-- **The unit-square identity**, mean `m`, square `s`, profiles `p`, `q`. -/
theorem unit_square_perm (m s p q : α) :
    perm2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q)
      = 2 * (m * m + s * s - p * p - q * q) := by
  simp only [perm2]; grind

/-- **The rival**: the determinant pairs the square with the mean, not with the profiles. -/
theorem unit_square_det (m s p q : α) :
    det2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q)
      = 4 * m * s - 4 * p * q := by
  simp only [det2]; grind

/-- The rival at `m = 1`, on the table of `PermanentCone.perm_table2`: `det(J + t) = 4(s − pq)`. -/
theorem det_table2 (s p q : α) :
    det2 (1 + (table2 s p q).1) (1 + (table2 s p q).2.1)
      (1 + (table2 s p q).2.2.1) (1 + (table2 s p q).2.2.2) = 4 * (s - p * q) := by
  simp only [det2, table2]; grind

/-- The alternating form `om (a, al) (b, be) = a·be − al·b`. -/
def om (a al b be : α) : α := a * be - al * b

/-- **The signed swap `(a, al) ↦ (al, −a)` keeps the form.** -/
theorem signed_swap_keeps (a al b be : α) : om al (-a) be (-b) = om a al b be := by
  simp only [om]; grind

/-- **The plain swap `(a, al) ↦ (al, a)` negates the form.** -/
theorem plain_swap_negates (a al b be : α) : om al a be b = -om a al b be := by
  simp only [om]; grind

/-- Product of 2 × 2 tables `(a, b, c, d)`. -/
def mul2 (m n : α × α × α × α) : α × α × α × α :=
  (m.1 * n.1 + m.2.1 * n.2.2.1, m.1 * n.2.1 + m.2.1 * n.2.2.2,
   m.2.2.1 * n.1 + m.2.2.2 * n.2.2.1, m.2.2.1 * n.2.1 + m.2.2.2 * n.2.2.2)

/-- **`X = a·σ_z + b·σ_x = [[a, b], [b, −a]]` squares to `(a² + b²)·1`.** -/
theorem clifford_square (a b : α) :
    mul2 (a, b, b, -a) (a, b, b, -a) = (a * a + b * b, 0, 0, a * a + b * b) := by
  simp only [mul2, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The block is `(1 − h)·1 + r·σ_x`.** -/
theorem block_clifford (pt : Pt α Θ) :
    block pt = ((1 - pt.h) + 0, pt.r, pt.r, (1 - pt.h) - 0) := by
  simp only [block, Prod.mk.injEq]; grind

end Candidates

/-- **The plain swap keeps `om` modulo `n` exactly when `n ∣ 2`** (integers; as in
`Candidates.lean`). -/
theorem plain_swap_keeps_iff (n : Int) :
    (∀ a al b be : Int, n ∣ (om al a be b - om a al b be)) ↔ n ∣ 2 := by
  constructor
  · intro h
    have h1 := h 1 0 0 1
    have e : om (0 : Int) 1 1 0 - om 1 0 0 1 = -2 := by decide
    rw [e] at h1
    exact (Int.dvd_neg).mp h1
  · intro ⟨k, hk⟩ a al b be
    refine ⟨-(k * om a al b be), ?_⟩
    rw [plain_swap_negates]
    have h2 : (2 : Int) * om a al b be = n * (k * om a al b be) := by rw [← Int.mul_assoc, ← hk]
    rw [Int.mul_neg]
    omega

section CliffordCone
variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Positive semidefinite symmetric table `[[p, q], [q, s]]`: `0 ≤ p`, `0 ≤ s`, `0 ≤ ps − q²`. -/
def Psd2 (p q s : α) : Prop := 0 ≤ p ∧ 0 ≤ s ∧ 0 ≤ p * s - q * q

/-- **The two-generator Clifford cone**: `t·1 + a·σ_z + b·σ_x` is positive semidefinite exactly
when `0 ≤ t` and `a² + b² ≤ t²`. -/
theorem clifford_cone (t a b : α) :
    Psd2 (t + a) b (t - a) ↔ (0 ≤ t ∧ a * a + b * b ≤ t * t) := by
  simp only [Psd2]
  have hb : 0 ≤ b * b := by have := OrderedRing.sq_nonneg (a := b); grind
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by grind, by grind⟩
  · rintro ⟨ht, h⟩
    refine ⟨?_, ?_, by grind⟩
    · apply Classical.byContradiction; intro hn
      have := (sq_lt_sq_iff (-a) t (by grind) ht).2 (by grind)
      grind
    · apply Classical.byContradiction; intro hn
      have := (sq_lt_sq_iff a t (by grind) ht).2 (by grind)
      grind

/-- **The block is positive semidefinite exactly on the interior and the boundary** (`0 ≤ r`):
`r ≤ 1 − h`. -/
theorem block_psd_iff (pt : Pt α Θ) (hr : 0 ≤ pt.r) :
    Psd2 (block pt).1 (block pt).2.1 (block pt).2.2.2 ↔ pt.r ≤ 1 - pt.h := by
  simp only [block]
  have e := clifford_cone (1 - pt.h) 0 pt.r
  simp only [Psd2] at e ⊢
  have e1 : (1 - pt.h) + 0 = 1 - pt.h := by grind
  have e2 : (1 - pt.h) - 0 = 1 - pt.h := by grind
  rw [e1, e2] at e
  rw [e]
  constructor
  · rintro ⟨ht, h⟩
    apply Classical.byContradiction; intro hn
    have := (sq_lt_sq_iff pt.r (1 - pt.h) hr ht).2 (by grind)
    grind
  · intro h
    have h0 : (0 : α) ≤ 1 - pt.h := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hr
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h h0
    exact ⟨h0, by grind⟩

end CliffordCone

end Obelisk.Readings.Block
