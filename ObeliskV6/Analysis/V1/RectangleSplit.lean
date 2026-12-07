import Mathlib
import ObeliskV6.Analysis.V1.DriftDiffusion
import ObeliskV6.Analysis.V1.BalancedOrDriven
import ObeliskV6.Analysis.V1.LandingKernel

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RectangleSplit.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Sums on the surface, products in the bulk: the rectangle (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #186**. Brief and results: `records/runs/20261112-rectangle-split/brief.md`,
`records/runs/20261112-rectangle-split/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.RectangleSplit`; axioms in
`check/RectangleSplitAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding of the
brief's statements. The stepping laws are encodings: nothing here chooses a law of motion for the
theory. Nothing here is read as, or measures, activation. No meaning is proposed for any held
item. No definition is motivated by Canonicle or any other application.

Setting. Places are the pairs `(i, j)` of a full rectangle `I × J` (finite index sets). A pattern
is `u : I × J → ℝ`. Its row totals are `rowTot u i = Σ_j u (i, j)`, its column totals
`colTot u j = Σ_i u (i, j)`, its total `grand u`. A table `A` on `I` (`A i i'` is the share sent
from `i'` to `i`) is conserving when each of its columns adds to one.

Sections.
1. The tick that is a step along each direction (`tick`); its readings obey laws of their own.
2. A product stays a product.
3. A pattern with zero readings keeps zero readings.
4. The split into a product part and a remainder; the run; uniqueness.
5. A product's unit-square difference.
6. The records' own stepping law (`DriftDiffusion.flowStep`) on the rectangle: readings, the
   remainder, and the exact second-order defect on products; the sequential sweep is a tick.
7. Under the records' convergence hypotheses along each direction, every run of the sequential
   tick tends to a product, and every pattern of total zero (the remainder among them) dies.
8. On the cone's region with three cells (six places) the readings do not obey a law of their own.
-/

namespace ObeliskV1.RectangleSplit

open Finset Filter Topology ObeliskV1.DriftDiffusion

noncomputable section

/-! ## 0. Readings, products, tables -/

section Basic

variable {I J : Type*} [Fintype I] [Fintype J]

/-- ADDED candidate encoding, adopts nothing. The row totals (the reading along `I`). -/
def rowTot (u : I × J → ℝ) (i : I) : ℝ := ∑ j, u (i, j)

/-- ADDED candidate encoding, adopts nothing. The column totals (the reading along `J`). -/
def colTot (u : I × J → ℝ) (j : J) : ℝ := ∑ i, u (i, j)

/-- A tool only: the total over all places. -/
def grand (u : I × J → ℝ) : ℝ := ∑ p, u p

/-- ADDED candidate encoding, adopts nothing. The product pattern `a ⊗ b`. -/
def prod (a : I → ℝ) (b : J → ℝ) : I × J → ℝ := fun p => a p.1 * b p.2

/-- A tool only: a table applied to a profile, `(A a) i = Σ_{i'} A i i' · a i'`. -/
def act {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (a : ι → ℝ) : ι → ℝ :=
  fun i => ∑ i', A i i' * a i'

/-- ADDED candidate encoding, adopts nothing. A table is conserving when each of its columns adds
to one: what leaves `i'` is redistributed without loss. -/
def Conserving {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop := ∀ i', ∑ i, A i i' = 1

/-- ADDED candidate encoding, adopts nothing. **The tick that is a step along each direction**:
`(M u) (i, j) = Σ_{i', j'} A i i' · B j j' · u (i', j')`. -/
def tick (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) : I × J → ℝ :=
  fun p => ∑ q : I × J, A p.1 q.1 * B p.2 q.2 * u q

/-- A tool only: the run of the tick. -/
def tickRun (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) : ℕ → I × J → ℝ
  | 0 => u
  | t + 1 => tick A B (tickRun A B u t)

/-- A tool only: the run of a table on one index set. -/
def actRun {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (a : ι → ℝ) : ℕ → ι → ℝ
  | 0 => a
  | t + 1 => act A (actRun A a t)

/-- ADDED candidate encoding, adopts nothing. Every row total and every column total is zero. -/
def ZeroTotals (u : I × J → ℝ) : Prop := (∀ i, rowTot u i = 0) ∧ ∀ j, colTot u j = 0

theorem sum_rowTot (u : I × J → ℝ) : ∑ i, rowTot u i = grand u := by
  rw [grand, Fintype.sum_prod_type]; rfl

theorem sum_colTot (u : I × J → ℝ) : ∑ j, colTot u j = grand u := by
  rw [grand, Fintype.sum_prod_type, Finset.sum_comm]; rfl

omit [Fintype I] in
theorem rowTot_add (u v : I × J → ℝ) (i : I) : rowTot (u + v) i = rowTot u i + rowTot v i := by
  simp only [rowTot, Pi.add_apply, Finset.sum_add_distrib]

omit [Fintype J] in
theorem colTot_add (u v : I × J → ℝ) (j : J) : colTot (u + v) j = colTot u j + colTot v j := by
  simp only [colTot, Pi.add_apply, Finset.sum_add_distrib]

omit [Fintype I] in
theorem rowTot_prod (a : I → ℝ) (b : J → ℝ) (i : I) : rowTot (prod a b) i = a i * ∑ j, b j := by
  simp only [rowTot, prod, Finset.mul_sum]

omit [Fintype J] in
theorem colTot_prod (a : I → ℝ) (b : J → ℝ) (j : J) : colTot (prod a b) j = (∑ i, a i) * b j := by
  simp only [colTot, prod, Finset.sum_mul]

theorem grand_prod (a : I → ℝ) (b : J → ℝ) : grand (prod a b) = (∑ i, a i) * ∑ j, b j := by
  rw [← sum_rowTot]; simp only [rowTot_prod, Finset.sum_mul]

/-! ## 1. The readings obey laws of their own -/

/-- **Statement 1, rows.** The row totals of the tick are `A` applied to the row totals. Needs
only that `B` is conserving (no condition on `A`). -/
theorem rowTot_tick (A : I → I → ℝ) {B : J → J → ℝ} (hB : Conserving B) (u : I × J → ℝ) :
    rowTot (tick A B u) = act A (rowTot u) := by
  funext i
  simp only [rowTot, tick, act]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hB j', mul_one]

/-- **Statement 1, columns.** The column totals of the tick are `B` applied to the column totals.
Needs only that `A` is conserving. -/
theorem colTot_tick {A : I → I → ℝ} (hA : Conserving A) (B : J → J → ℝ) (u : I × J → ℝ) :
    colTot (tick A B u) = act B (colTot u) := by
  funext j
  simp only [colTot, tick, act]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hA i', one_mul]

theorem rowTot_tickRun (A : I → I → ℝ) {B : J → J → ℝ} (hB : Conserving B) (u : I × J → ℝ)
    (t : ℕ) : rowTot (tickRun A B u t) = actRun A (rowTot u) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tickRun, actRun, rowTot_tick A hB, ih]

theorem colTot_tickRun {A : I → I → ℝ} (hA : Conserving A) (B : J → J → ℝ) (u : I × J → ℝ)
    (t : ℕ) : colTot (tickRun A B u t) = actRun B (colTot u) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tickRun, actRun, colTot_tick hA B, ih]

/-! ## 2. A product stays a product -/

/-- **Statement 2.** The tick applied to `a ⊗ b` is `(A a) ⊗ (B b)`. No hypothesis on the
tables. -/
theorem tick_prod (A : I → I → ℝ) (B : J → J → ℝ) (a : I → ℝ) (b : J → ℝ) :
    tick A B (prod a b) = prod (act A a) (act B b) := by
  funext p
  simp only [tick, prod, act, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring

theorem tickRun_prod (A : I → I → ℝ) (B : J → J → ℝ) (a : I → ℝ) (b : J → ℝ) (t : ℕ) :
    tickRun A B (prod a b) t = prod (actRun A a t) (actRun B b t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tickRun, ih, tick_prod]; rfl

/-! ## 3. Zero readings stay zero -/

theorem act_zero {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : act A (fun _ => 0) = fun _ => 0 := by
  funext i; simp [act]

/-- **Statement 3.** With both tables conserving, a pattern with every row total and every column
total zero keeps them zero. -/
theorem tick_zeroTotals {A : I → I → ℝ} {B : J → J → ℝ} (hA : Conserving A) (hB : Conserving B)
    {u : I × J → ℝ} (hu : ZeroTotals u) : ZeroTotals (tick A B u) := by
  have hr : rowTot u = fun _ => 0 := funext hu.1
  have hc : colTot u = fun _ => 0 := funext hu.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [rowTot_tick A hB, hr, act_zero]
  · rw [colTot_tick hA B, hc, act_zero]

theorem tickRun_zeroTotals {A : I → I → ℝ} {B : J → J → ℝ} (hA : Conserving A)
    (hB : Conserving B) {u : I × J → ℝ} (hu : ZeroTotals u) (t : ℕ) :
    ZeroTotals (tickRun A B u t) := by
  induction t with
  | zero => exact hu
  | succ t ih => exact tick_zeroTotals hA hB ih

/-! ## 4. The split -/

theorem tick_add (A : I → I → ℝ) (B : J → J → ℝ) (u v : I × J → ℝ) :
    tick A B (u + v) = tick A B u + tick A B v := by
  funext p; simp only [tick, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tick_smul (A : I → I → ℝ) (B : J → J → ℝ) (c : ℝ) (u : I × J → ℝ) :
    tick A B (c • u) = c • tick A B u := by
  funext p
  simp only [tick, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem tickRun_add (A : I → I → ℝ) (B : J → J → ℝ) (u v : I × J → ℝ) (t : ℕ) :
    tickRun A B (u + v) t = tickRun A B u t + tickRun A B v t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tickRun, ih, tick_add]; rfl

theorem tickRun_smul (A : I → I → ℝ) (B : J → J → ℝ) (c : ℝ) (u : I × J → ℝ) (t : ℕ) :
    tickRun A B (c • u) t = c • tickRun A B u t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tickRun, ih, tick_smul]; rfl

/-- ADDED candidate encoding, adopts nothing. The product part: the product of the two readings
over the total, `m ⊗ n / T`. (When `T = 0` this is `0`, by Lean's convention for division.) -/
def productPart (u : I × J → ℝ) : I × J → ℝ := (grand u)⁻¹ • prod (rowTot u) (colTot u)

/-- ADDED candidate encoding, adopts nothing. The remainder `r = u − m ⊗ n / T`. -/
def remainder (u : I × J → ℝ) : I × J → ℝ := u - productPart u

theorem split_eq (u : I × J → ℝ) : u = productPart u + remainder u := by
  rw [remainder, add_sub_cancel]

theorem productPart_apply (u : I × J → ℝ) (p : I × J) :
    productPart u p = rowTot u p.1 * colTot u p.2 / grand u := by
  simp only [productPart, Pi.smul_apply, prod, smul_eq_mul]; ring

/-- **Statement 4, first half.** For `T ≠ 0` the remainder has every row total and every column
total zero. -/
theorem remainder_zeroTotals {u : I × J → ℝ} (hT : grand u ≠ 0) : ZeroTotals (remainder u) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have : rowTot (productPart u) i = rowTot u i := by
      have e : rowTot (productPart u) i = rowTot u i * (∑ j, colTot u j) / grand u := by
        simp only [rowTot, productPart_apply, Finset.sum_div, Finset.mul_sum]
      rw [e, sum_colTot]; field_simp
    have h2 : rowTot (remainder u) i = rowTot u i - rowTot (productPart u) i := by
      simp only [remainder, rowTot, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [h2, this, sub_self]
  · have : colTot (productPart u) j = colTot u j := by
      have e : colTot (productPart u) j = (∑ i, rowTot u i) * colTot u j / grand u := by
        simp only [colTot, productPart_apply, Finset.sum_div, Finset.sum_mul]
      rw [e, sum_rowTot]; field_simp
    have h2 : colTot (remainder u) j = colTot u j - colTot (productPart u) j := by
      simp only [remainder, colTot, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [h2, this, sub_self]

/-- The remainder always has total zero (for `T = 0` it is `u` itself). -/
theorem grand_remainder (u : I × J → ℝ) : grand (remainder u) = 0 := by
  by_cases hT : grand u = 0
  · have : remainder u = u := by
      rw [remainder, productPart, hT, inv_zero, zero_smul, sub_zero]
    rw [this, hT]
  · rw [← sum_rowTot]; exact Finset.sum_eq_zero fun i _ => (remainder_zeroTotals hT).1 i

/-- **Statement 4, the run.** For any tables, `u_t = (Aᵗ m) ⊗ (Bᵗ n) / T + Mᵗ r`. No hypothesis
(for `T = 0` both sides read `u_t = 0 + Mᵗ u`). -/
theorem tickRun_split (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) (t : ℕ) :
    tickRun A B u t =
      (grand u)⁻¹ • prod (actRun A (rowTot u) t) (actRun B (colTot u) t)
        + tickRun A B (remainder u) t := by
  conv_lhs => rw [split_eq u]
  rw [tickRun_add, productPart, tickRun_smul, tickRun_prod]

/-- **Statement 4, uniqueness.** If `u` is a product plus a pattern with zero row and column totals,
and `T ≠ 0`, then the product is `m ⊗ n / T` and the other pattern is the remainder. -/
theorem split_unique {u : I × J → ℝ} (hT : grand u ≠ 0) {a : I → ℝ} {b : J → ℝ}
    {s : I × J → ℝ} (hu : u = prod a b + s) (hs : ZeroTotals s) :
    prod a b = productPart u ∧ s = remainder u := by
  have hr : ∀ i, rowTot u i = a i * ∑ j, b j := fun i => by
    rw [hu, rowTot_add, rowTot_prod, hs.1 i, add_zero]
  have hc : ∀ j, colTot u j = (∑ i, a i) * b j := fun j => by
    rw [hu, colTot_add, colTot_prod, hs.2 j, add_zero]
  have hg : grand u = (∑ i, a i) * ∑ j, b j := by
    rw [← sum_rowTot]; simp only [hr, Finset.sum_mul]
  have hab : prod a b = productPart u := by
    funext p
    rw [productPart_apply, hr, hc, hg]
    have h1 : (∑ i, a i) ≠ 0 := fun h => hT (by rw [hg, h, zero_mul])
    have h2 : (∑ j, b j) ≠ 0 := fun h => hT (by rw [hg, h, mul_zero])
    simp only [prod]; field_simp
  refine ⟨hab, ?_⟩
  rw [remainder, ← hab, hu, add_sub_cancel_left]

/-- **Statement 4, the condition `T ≠ 0` is needed for uniqueness.** On a two-by-two rectangle
the product `(1, −1) ⊗ (1, −1)` is not zero but has every row and column total zero. So the
pattern zero (total zero) is a product plus a pattern with zero totals in two ways:
`0 ⊗ 0 + 0` and `a ⊗ b + (−a ⊗ b)`. -/
theorem split_not_unique_total_zero :
    ∃ (a : Fin 2 → ℝ) (b : Fin 2 → ℝ), prod a b ≠ 0 ∧ ZeroTotals (prod a b) := by
  refine ⟨![1, -1], ![1, -1], ?_, ?_, ?_⟩
  · intro h
    have := congrFun h (0, 0)
    simp [prod] at this
  · intro i; fin_cases i <;> simp [rowTot, prod, Fin.sum_univ_two]
  · intro j; fin_cases j <;> simp [colTot, prod, Fin.sum_univ_two]

/-- A product with nonzero total is its own product part (its remainder is zero). -/
theorem productPart_prod {a : I → ℝ} {b : J → ℝ} (hT : grand (prod a b) ≠ 0) :
    productPart (prod a b) = prod a b := by
  have hz : ZeroTotals (0 : I × J → ℝ) :=
    ⟨fun i => by simp [rowTot], fun j => by simp [colTot]⟩
  exact ((split_unique hT (add_zero (prod a b)).symm hz).1).symm

/-! ## 5. A product's unit-square difference -/

/-- A tool only: the difference round the four corners `(i, j), (i', j), (i, j'), (i', j')`. On
neighbouring indices this is the unit-square difference. -/
def sqDiff (u : I × J → ℝ) (i i' : I) (j j' : J) : ℝ :=
  u (i', j') - u (i', j) - u (i, j') + u (i, j)

omit [Fintype I] [Fintype J] in
/-- **Statement 5.** A product's square difference is the product of the two steps. -/
theorem sqDiff_prod (a : I → ℝ) (b : J → ℝ) (i i' : I) (j j' : J) :
    sqDiff (prod a b) i i' j j' = (a i' - a i) * (b j' - b j) := by
  simp only [sqDiff, prod]; ring

omit [Fintype I] [Fintype J] in
/-- A positive product has no squares in its logarithm. -/
theorem sqDiff_log_prod {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (i i' : I) (j j' : J) : sqDiff (fun p => Real.log (prod a b p)) i i' j j' = 0 := by
  simp only [sqDiff, prod]
  rw [Real.log_mul (ha i').ne' (hb j').ne', Real.log_mul (ha i').ne' (hb j).ne',
    Real.log_mul (ha i).ne' (hb j').ne', Real.log_mul (ha i).ne' (hb j).ne']
  ring

omit [Fintype I] [Fintype J] in
/-- A product has no squares in its amounts exactly when one factor is level. -/
theorem sqDiff_prod_eq_zero_iff (a : I → ℝ) (b : J → ℝ) :
    (∀ i i' j j', sqDiff (prod a b) i i' j j' = 0) ↔
      (∀ i i', a i = a i') ∨ ∀ j j', b j = b j' := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or, not_forall] at hne
    obtain ⟨⟨i, i', hi⟩, ⟨j, j', hj⟩⟩ := hne
    have := h i i' j j'
    rw [sqDiff_prod] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hi (sub_eq_zero.mp h1).symm
    · exact hj (sub_eq_zero.mp h1).symm
  · rintro (h | h) i i' j j'
    · rw [sqDiff_prod, h i' i, sub_self, zero_mul]
    · rw [sqDiff_prod, h j' j, sub_self, mul_zero]

/-- The product part's squares are the two readings' steps over the total. -/
theorem sqDiff_productPart (u : I × J → ℝ) (i i' : I) (j j' : J) :
    sqDiff (productPart u) i i' j j' =
      (rowTot u i' - rowTot u i) * (colTot u j' - colTot u j) / grand u := by
  simp only [sqDiff, productPart_apply]; ring

end Basic

/-! ## 6. The records' own stepping law on the rectangle -/

section RecordLaw

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- ADDED candidate encoding, adopts nothing. Link rates on the rectangle: between two places in
the same column (same `j`) the rate is `kI` of the two row indices; between two places in the same
row (same `i`) it is `kJ` of the two column indices; otherwise zero. (On a place and itself both
terms appear; a place's link to itself carries nothing in `netFlow`.) -/
def rectRate (kI : I → I → ℝ) (kJ : J → J → ℝ) : I × J → I × J → ℝ :=
  fun p q => (if p.2 = q.2 then kI p.1 q.1 else 0) + (if p.1 = q.1 then kJ p.2 q.2 else 0)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- A tool only: `netFlow` is linear in the pattern. -/
theorem netFlow_lin {ι : Type*} [Fintype ι] (k : ι → ι → ℝ) (c : ℝ) (f g : ι → ℝ) (i : ι) :
    netFlow k (fun l => c * f l + g l) i = c * netFlow k f i + netFlow k g i := by
  simp only [netFlow, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem netFlow_smul' {ι : Type*} [Fintype ι] (k : ι → ι → ℝ) (c : ℝ) (f : ι → ℝ) (i : ι) :
    netFlow k (fun l => f l * c) i = netFlow k f i * c := by
  simp only [netFlow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem sum_netFlow_lin {ι κ : Type*} [Fintype ι] [Fintype κ] (k : ι → ι → ℝ) (v : κ → ι → ℝ)
    (i : ι) : ∑ c, netFlow k (v c) i = netFlow k (fun l => ∑ c, v c l) i := by
  simp only [netFlow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

/-- The gain at a place of the rectangle is the gain along its column plus the gain along its
row. -/
theorem netFlow_rect (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) (i : I) (j : J) :
    netFlow (rectRate kI kJ) u (i, j) =
      netFlow kI (fun i' => u (i', j)) i + netFlow kJ (fun j' => u (i, j')) j := by
  simp only [netFlow, rectRate, Fintype.sum_prod_type, add_mul, ite_mul, zero_mul]
  have e : ∀ i' : I, ∀ j' : J,
      ((if j' = j then kI i' i * u (i', j') else 0) + (if i' = i then kJ j' j * u (i', j') else 0)
        - ((if j = j' then kI i i' * u (i, j) else 0) + (if i = i' then kJ j j' * u (i, j) else 0)))
      = (if j' = j then kI i' i * u (i', j) - kI i i' * u (i, j) else 0)
        + (if i' = i then kJ j' j * u (i, j') - kJ j j' * u (i, j) else 0) := by
    intro i' j'
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i' = i
      · subst h2; simp
      · simp only [h2, Ne.symm h2, ite_true, ite_false, add_zero]
    · by_cases h2 : i' = i
      · subst h2; simp only [h1, Ne.symm h1, ite_true, ite_false, zero_add]
      · simp only [h1, h2, Ne.symm h1, Ne.symm h2, ite_false, add_zero, sub_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i' j' => if i' = i then _ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Statement 6(a), rows.** Under the records' step on the rectangle, the row totals take the
records' step along `I` with the rates `kI`. No hypothesis on the rates or the step. -/
theorem rowTot_flowStep_rect (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    rowTot (flowStep τ (rectRate kI kJ) u) = flowStep τ kI (rowTot u) := by
  funext i
  simp only [rowTot, flowStep, netFlow_rect, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_netFlow_lin, sum_netFlow kJ, mul_zero, add_zero]
  rfl

/-- **Statement 6(a), columns.** -/
theorem colTot_flowStep_rect (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    colTot (flowStep τ (rectRate kI kJ) u) = flowStep τ kJ (colTot u) := by
  funext j
  simp only [colTot, flowStep, netFlow_rect, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_netFlow_lin, sum_netFlow kI, mul_zero, zero_add]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem flowStep_zero {ι : Type*} [Fintype ι] (τ : ℝ) (k : ι → ι → ℝ) :
    flowStep τ k (fun _ => 0) = fun _ => 0 := by
  funext i; simp [flowStep, netFlow]

/-- **Statement 6(b).** Under the records' step on the rectangle a pattern with zero readings keeps
zero readings. No hypothesis on the rates or the step. -/
theorem flowStep_rect_zeroTotals (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) {u : I × J → ℝ}
    (hu : ZeroTotals u) : ZeroTotals (flowStep τ (rectRate kI kJ) u) := by
  have hr : rowTot u = fun _ => 0 := funext hu.1
  have hc : colTot u = fun _ => 0 := funext hu.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [rowTot_flowStep_rect, hr, flowStep_zero]
  · rw [colTot_flowStep_rect, hc, flowStep_zero]

/-- **Statement 6(c), the exact second-order defect.** The records' step (all links moved at once)
applied to `a ⊗ b` is `(step of a) ⊗ (step of b) − τ² · (rate of change of a) ⊗ (rate of change
of b)`. No hypothesis. -/
theorem flowStep_rect_prod (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (a : I → ℝ) (b : J → ℝ) :
    flowStep τ (rectRate kI kJ) (prod a b) =
      prod (flowStep τ kI a) (flowStep τ kJ b) - τ ^ 2 • prod (netFlow kI a) (netFlow kJ b) := by
  funext p
  obtain ⟨i, j⟩ := p
  have h1 : netFlow kI (fun i' => prod a b (i', j)) i = netFlow kI a i * b j :=
    netFlow_smul' kI (b j) a i
  have h2 : netFlow kJ (fun j' => prod a b (i, j')) j = a i * netFlow kJ b j := by
    simp only [netFlow, prod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [flowStep, netFlow_rect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  simp only [prod, flowStep]
  ring

/-- ADDED candidate encoding, adopts nothing. A sweep along `I`: the records' step along `I` in
every column at once (rates `kI`), the columns not talking to each other. -/
def sweepI (τ : ℝ) (kI : I → I → ℝ) (u : I × J → ℝ) : I × J → ℝ :=
  fun p => flowStep τ kI (fun i' => u (i', p.2)) p.1

/-- ADDED candidate encoding, adopts nothing. A sweep along `J`. -/
def sweepJ (τ : ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) : I × J → ℝ :=
  fun p => flowStep τ kJ (fun j' => u (p.1, j')) p.2

/-- A tool only: the mixed second rate, the rate along `J` of the rate along `I`. -/
def mixed (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) : I × J → ℝ :=
  fun p => netFlow kJ (fun j' => netFlow kI (fun i' => u (i', j')) p.1) p.2

/-- **Statement 6, moving along one direction and then the other.** The records' step with all
links at once differs from the sweep along `I` followed by the sweep along `J` by exactly
`τ²` times the mixed rate, for every pattern. No hypothesis. -/
theorem flowStep_rect_eq_sweeps (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    flowStep τ (rectRate kI kJ) u = sweepJ τ kJ (sweepI τ kI u) - τ ^ 2 • mixed kI kJ u := by
  funext p
  obtain ⟨i, j⟩ := p
  have h : netFlow kJ (fun j' => sweepI τ kI u (i, j')) j
      = τ * netFlow kJ (fun j' => netFlow kI (fun i' => u (i', j')) i) j
        + netFlow kJ (fun j' => u (i, j')) j := by
    rw [← netFlow_lin]
    congr 1
    funext j'
    simp only [sweepI, flowStep]; ring
  simp only [sweepJ, flowStep, h, netFlow_rect, mixed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [sweepI, flowStep]
  ring

/-- ADDED candidate encoding, adopts nothing. The table of the records' step on one index set:
`stepMat τ k i i'` is the share of `i'` found at `i` after one step. -/
def stepMat {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (k : ι → ι → ℝ) (i i' : ι) : ℝ :=
  (if i = i' then 1 - τ * ∑ l, k i l else 0) + τ * k i' i

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem flowStep_eq_act {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (k : ι → ι → ℝ)
    (a : ι → ℝ) : flowStep τ k a = act (stepMat τ k) a := by
  funext i
  rw [flowStep_eq]
  simp only [act, stepMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The records' step is conserving as a table, for any rates and any step size. -/
theorem stepMat_conserving {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (k : ι → ι → ℝ) :
    Conserving (stepMat τ k) := by
  intro i'
  simp only [stepMat, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  ring

/-- A tool only: a table applied along `I` in every column. -/
def alongI (A : I → I → ℝ) (u : I × J → ℝ) : I × J → ℝ := fun p => ∑ i', A p.1 i' * u (i', p.2)

/-- A tool only: a table applied along `J` in every row. -/
def alongJ (B : J → J → ℝ) (u : I × J → ℝ) : I × J → ℝ := fun p => ∑ j', B p.2 j' * u (p.1, j')

omit [DecidableEq I] [DecidableEq J] in
theorem alongJ_alongI (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) :
    alongJ B (alongI A u) = tick A B u := by
  funext p
  simp only [alongJ, alongI, tick, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [DecidableEq J] in
theorem alongI_alongJ (A : I → I → ℝ) (B : J → J → ℝ) (u : I × J → ℝ) :
    alongI A (alongJ B u) = tick A B u := by
  funext p
  simp only [alongJ, alongI, tick, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype J] [DecidableEq J] in
theorem sweepI_eq (τ : ℝ) (kI : I → I → ℝ) (u : I × J → ℝ) :
    sweepI τ kI u = alongI (stepMat τ kI) u := by
  funext p; simp only [sweepI, flowStep_eq_act, act, alongI]

omit [Fintype I] [DecidableEq I] in
theorem sweepJ_eq (τ : ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    sweepJ τ kJ u = alongJ (stepMat τ kJ) u := by
  funext p; simp only [sweepJ, flowStep_eq_act, act, alongJ]

/-- **Statement 6, the sweeps make a tick of statement 1's kind.** The sweep along `I` followed by
the sweep along `J` is the tick with the two conserving tables of the records' step
(`stepMat_conserving`). The two sweeps commute. No hypothesis. -/
theorem sweeps_eq_tick (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    sweepJ τ kJ (sweepI τ kI u) = tick (stepMat τ kI) (stepMat τ kJ) u := by
  rw [sweepI_eq, sweepJ_eq, alongJ_alongI]

theorem sweeps_comm (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    sweepI τ kI (sweepJ τ kJ u) = sweepJ τ kJ (sweepI τ kI u) := by
  rw [sweepI_eq, sweepJ_eq, sweepI_eq, sweepJ_eq, alongJ_alongI, alongI_alongJ]

/-- The remainder under the records' step, all links at once: for `T ≠ 0`, write
`r = u − m ⊗ n / T` and `r' = u' − m' ⊗ n' / T` for the pattern after one step. Then
`r' = step r − τ² · (rate of m) ⊗ (rate of n) / T`: the product part feeds the remainder at second
order in the step, and (6(b)) the remainder never reaches the readings. No hypothesis beyond
`T ≠ 0` (for `T = 0` it holds too, both product terms reading zero). -/
theorem remainder_flowStep_rect (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) :
    remainder (flowStep τ (rectRate kI kJ) u) =
      flowStep τ (rectRate kI kJ) (remainder u)
        - ((grand u)⁻¹ * τ ^ 2) • prod (netFlow kI (rowTot u)) (netFlow kJ (colTot u)) := by
  have hg : grand (flowStep τ (rectRate kI kJ) u) = grand u := total_flowStep τ _ u
  have hlin : ∀ (c : ℝ) (v w : I × J → ℝ),
      flowStep τ (rectRate kI kJ) (c • v + w)
        = c • flowStep τ (rectRate kI kJ) v + flowStep τ (rectRate kI kJ) w := by
    intro c v w; funext p
    have := netFlow_lin (rectRate kI kJ) c v w p
    have e : c • v + w = fun l => c * v l + w l := by funext l; simp
    simp only [flowStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, this]; ring
  have hu : flowStep τ (rectRate kI kJ) u
      = (grand u)⁻¹ • flowStep τ (rectRate kI kJ) (prod (rowTot u) (colTot u))
        + flowStep τ (rectRate kI kJ) (remainder u) := by
    rw [← hlin]; congr 1; exact split_eq u
  funext p
  rw [remainder, Pi.sub_apply, productPart_apply, hg, rowTot_flowStep_rect, colTot_flowStep_rect, hu,
    flowStep_rect_prod]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prod, flowStep]
  ring

end RecordLaw

/-! ## 7. The remainder dies, under the records' convergence hypotheses along each direction -/

section Converge

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A tool only: the run of the sweep along `I` alone. -/
def sweepIRun (τ : ℝ) (kI : I → I → ℝ) (u : I × J → ℝ) (t : ℕ) : I × J → ℝ :=
  fun p => flowRun τ kI (fun i' => u (i', p.2)) t p.1

/-- A tool only: the run of the sweep along `J` alone. -/
def sweepJRun (τ : ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) (t : ℕ) : I × J → ℝ :=
  fun p => flowRun τ kJ (fun j' => u (p.1, j')) t p.2

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem sweepIRun_succ (τ : ℝ) (kI : I → I → ℝ) (u : I × J → ℝ) (t : ℕ) :
    sweepIRun τ kI u (t + 1) = sweepI τ kI (sweepIRun τ kI u t) := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem sweepJRun_succ (τ : ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) (t : ℕ) :
    sweepJRun τ kJ u (t + 1) = sweepJ τ kJ (sweepJRun τ kJ u t) := rfl

theorem sweepI_sweepJRun (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (v : I × J → ℝ) (t : ℕ) :
    sweepI τ kI (sweepJRun τ kJ v t) = sweepJRun τ kJ (sweepI τ kI v) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sweepJRun_succ, sweeps_comm, ih, ← sweepJRun_succ]

/-- The run of the tick with the records' two step tables is the run along `I` followed by the run
along `J`, each for the same number of steps. -/
theorem tickRun_stepMat (τ : ℝ) (kI : I → I → ℝ) (kJ : J → J → ℝ) (u : I × J → ℝ) (t : ℕ) :
    tickRun (stepMat τ kI) (stepMat τ kJ) u t = sweepJRun τ kJ (sweepIRun τ kI u t) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tickRun, ih, ← sweeps_eq_tick, sweepI_sweepJRun, ← sweepIRun_succ, ← sweepJRun_succ]

open ObeliskV1.DriftDiffusion.BalancedOrDriven in
/-- **Statement 7.** Under the hypotheses of the records' convergence theorem
(`BalancedOrDriven.flowRun_tendsto_any`) for each direction (positive step; non-negative rates;
every place reachable from every other along links; a step small enough that every place keeps a
positive share of what it holds), with both index sets non-empty, there are profiles `cI`, `cJ`,
settled along their directions and each of total one, such that every run of the tick of the
sweeps tends, place by place, to `T · cI ⊗ cJ`: a product. -/
theorem tickRun_tendsto [Nonempty I] [Nonempty J] {τ : ℝ} {kI : I → I → ℝ} {kJ : J → J → ℝ}
    (hτ : 0 < τ) (hkI : ∀ i i', 0 ≤ kI i i') (hcI : Connected kI)
    (hsI : ∀ i, τ * ∑ l, kI i l < 1) (hkJ : ∀ j j', 0 ≤ kJ j j') (hcJ : Connected kJ)
    (hsJ : ∀ j, τ * ∑ l, kJ j l < 1) :
    ∃ cI : I → ℝ, ∃ cJ : J → ℝ, Settled kI cI ∧ Settled kJ cJ ∧ total cI = 1 ∧ total cJ = 1 ∧
      (∀ i, 0 < cI i) ∧ (∀ j, 0 < cJ j) ∧
      ∀ (u : I × J → ℝ) (i : I) (j : J),
        Tendsto (fun t => tickRun (stepMat τ kI) (stepMat τ kJ) u t (i, j)) atTop
          (𝓝 (grand u * (cI i * cJ j))) := by
  obtain ⟨cI, hsetI, htotI, hposI, hconvI, -⟩ := flowRun_tendsto_any hτ hkI hcI hsI
  obtain ⟨cJ, hsetJ, htotJ, hposJ, hconvJ, -⟩ := flowRun_tendsto_any hτ hkJ hcJ hsJ
  refine ⟨cI, cJ, hsetI, hsetJ, htotI, htotJ, hposI, hposJ, fun u i j => ?_⟩
  have hker : ∀ j', Tendsto (fun t => kern τ kJ t j j') atTop (𝓝 (cJ j)) := by
    intro j'
    have h := hconvJ (fun l => if l = j' then 1 else 0) j
    have htot : total (fun l : J => if l = j' then (1 : ℝ) else 0) = 1 := by simp [total]
    rw [htot, one_mul] at h
    refine h.congr fun t => ?_
    rw [flowRun_eq_kern]; simp
  have hin : ∀ j', Tendsto (fun t => flowRun τ kI (fun i' => u (i', j')) t i) atTop
      (𝓝 (colTot u j' * cI i)) := fun j' => hconvI _ i
  have h : Tendsto (fun t => ∑ j', kern τ kJ t j j' * flowRun τ kI (fun i' => u (i', j')) t i)
      atTop (𝓝 (∑ j', cJ j * (colTot u j' * cI i))) :=
    tendsto_finsetSum _ fun j' _ => (hker j').mul (hin j')
  have e1 : (∑ j', cJ j * (colTot u j' * cI i)) = grand u * (cI i * cJ j) := by
    rw [← sum_colTot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1] at h
  refine h.congr fun t => ?_
  rw [tickRun_stepMat]
  simp only [sweepJRun, sweepIRun]
  rw [flowRun_eq_kern]

open ObeliskV1.DriftDiffusion.BalancedOrDriven in
/-- **Statement 7, the remainder dies.** Under the same hypotheses, the run of any pattern of total
zero tends to zero at every place; in particular the remainder's run does, and the product part's
run tends to `T · cI ⊗ cJ`. -/
theorem tickRun_remainder_tendsto [Nonempty I] [Nonempty J] {τ : ℝ} {kI : I → I → ℝ}
    {kJ : J → J → ℝ} (hτ : 0 < τ) (hkI : ∀ i i', 0 ≤ kI i i') (hcI : Connected kI)
    (hsI : ∀ i, τ * ∑ l, kI i l < 1) (hkJ : ∀ j j', 0 ≤ kJ j j') (hcJ : Connected kJ)
    (hsJ : ∀ j, τ * ∑ l, kJ j l < 1) (u : I × J → ℝ) (i : I) (j : J) :
    Tendsto (fun t => tickRun (stepMat τ kI) (stepMat τ kJ) (remainder u) t (i, j)) atTop
      (𝓝 0) := by
  obtain ⟨cI, cJ, -, -, -, -, -, -, h⟩ := tickRun_tendsto hτ hkI hcI hsI hkJ hcJ hsJ
  have := h (remainder u) i j
  rwa [grand_remainder, zero_mul] at this

end Converge

/-! ## 8. On the cone's region with three cells the readings do not obey a law of their own -/

section Triangle

open ObeliskV1.ConeSwitch ObeliskV1.LandingKernel

/-- ADDED candidate encoding, adopts nothing. Link rates on the cone's region (`ConeSwitch.Place n`, pairs
`(down cell, across cell)` with across ≤ down): the rectangle's rates restricted to the places of
the triangle, `kD` of the two down cells between places with the same across cell, `kA` of the two
across cells between places with the same down cell. -/
def coneRate {n : ℕ} (kD kA : Fin n → Fin n → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  fun x y => rectRate kD kA x.1 y.1

/-- ADDED candidate encoding, adopts nothing. Neighbouring cells of a line of three, rate one each
way. -/
def nb3 : Fin 3 → Fin 3 → ℝ := fun i i' => if (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i then 1 else 0

/-- ADDED candidate encoding, adopts nothing. The step used for the small case: links that change
the down cell only, between neighbouring down cells, rate one each way. -/
def triStep (τ : ℝ) (e : ConeSwitch.Place 3 → ℝ) : ConeSwitch.Place 3 → ℝ :=
  flowStep τ (coneRate nb3 (fun _ _ => 0)) e

/-- The place `(0, 0)` (the down cell and the across cell both the first). -/
def p00 : ConeSwitch.Place 3 := ⟨(0, 0), le_refl _⟩

/-- The place `(1, 0)`. -/
def p10 : ConeSwitch.Place 3 := ⟨(1, 0), by decide⟩

/-- The one unit square of the three-cell triangle. -/
def w0 : ConeSwitch.Place (3 - 2) := ⟨(0, 0), le_refl _⟩

theorem sq_w0_p00 : LandingKernel.sq (n := 3) w0 p00 = 0 := by
  simp [LandingKernel.sq, p00, w0, LandingKernel.c0, LandingKernel.c1, LandingKernel.c2, LandingKernel.c3, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

theorem sq_w0_p10 : LandingKernel.sq (n := 3) w0 p10 = -1 := by
  simp [LandingKernel.sq, p10, w0, LandingKernel.c0, LandingKernel.c1, LandingKernel.c2, LandingKernel.c3, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

/-- The step conserves the total (the records' step does, for any rates). -/
theorem triStep_total (τ : ℝ) (e : ConeSwitch.Place 3 → ℝ) : total (triStep τ e) = total e :=
  total_flowStep τ _ e

/-- The unit square of the triangle has zero readings: every down reading and every across reading
is zero (`LandingKernel.sq_dn`, `LandingKernel.sq_ac`). -/
theorem tri_sq_readings (k : Fin 3) : dnL k (LandingKernel.sq (n := 3) w0) = 0 ∧ acL k (LandingKernel.sq (n := 3) w0) = 0 :=
  ⟨sq_dn w0 k, sq_ac w0 k⟩

/-- **Statement 8.** After one step the unit square's down reading at the first cell is `−τ`. -/
theorem tri_step_dn0 (τ : ℝ) : dnL 0 (triStep τ (LandingKernel.sq (n := 3) w0)) = -τ := by
  rw [dnL_apply, Finset.sum_eq_single p00]
  · have hnet : netFlow (coneRate nb3 (fun _ _ => 0)) (LandingKernel.sq (n := 3) w0) p00 = -1 := by
      rw [netFlow, Finset.sum_eq_single p10]
      · rw [sq_w0_p00, sq_w0_p10]
        simp [coneRate, rectRate, nb3, p00, p10]
      · intro y _ hy
        rw [sq_w0_p00, mul_zero, sub_zero]
        obtain ⟨⟨a, b⟩, hab⟩ := y
        have : ¬ ((a : ℕ) = 1 ∧ (b : ℕ) = 0) := by
          rintro ⟨h1, h2⟩
          apply hy
          simp only [p10, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
          exact ⟨h1, h2⟩
        simp only [coneRate, rectRate, nb3, p00]
        fin_cases a <;> fin_cases b <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    have h : ((p00 : Fin 3 × Fin 3).1 = 0) := rfl
    simp only [h, ite_true]
    rw [triStep, flowStep, hnet, sq_w0_p00]; ring
  · intro z _ hz
    rw [ite_eq_right_iff]
    intro h0
    exfalso
    apply hz
    obtain ⟨⟨a, b⟩, hab⟩ := z
    simp only at h0
    subst h0
    have : b = 0 := le_antisymm hab (Fin.zero_le _)
    subst this
    rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Statement 8, consequence.** For any nonzero step `τ`, on the cone's region with three cells
the down readings after a step are not a function of the down readings before it: no law of their
own exists. (The pattern zero and the unit square have the same readings, zero, but their down
readings after one step differ.) -/
theorem tri_no_dn_law {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ ∃ F : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      ∀ e : ConeSwitch.Place 3 → ℝ, (fun k => dnL k (triStep τ e)) = F (fun k => dnL k e) := by
  rintro ⟨F, hF⟩
  have h0 := hF 0
  have h1 := hF (LandingKernel.sq (n := 3) w0)
  have hz : (fun k : Fin 3 => dnL k (LandingKernel.sq (n := 3) w0)) = fun k => dnL k (0 : ConeSwitch.Place 3 → ℝ) := by
    funext k; rw [sq_dn, map_zero]
  rw [hz, ← h0] at h1
  have := congrFun h1 0
  have hstep0 : triStep τ (0 : ConeSwitch.Place 3 → ℝ) = 0 := flowStep_zero τ _
  simp only [hstep0, map_zero, tri_step_dn0] at this
  exact hτ (neg_eq_zero.mp this)

end Triangle

end

end ObeliskV1.RectangleSplit
