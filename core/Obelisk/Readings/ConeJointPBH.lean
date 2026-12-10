import Obelisk.Readings.ConePBHClosure

/-!
# Reading: joint two-sheet PBH from single-sheet closure

Lean core only (`Obelisk.*` + Lean core; zero Mathlib/Physlib). No new distance,
Hamiltonian, or transport law. The only added structure is the logical reduction
from a shared eigenvalue of the two sheets to a blind eigenvector of one sheet.

`sheetLE_pbh_all` and `sheetLIT_pbh_all` already kill every `triP`-blind eigenvector,
including at `λ = 0`. Therefore a joint state `L_0 v = λ v` with `finePooled v = 0`
can survive only by putting nonzero mass on both sheets at the same `λ`, so that the
pooled sensor cancels. Spectral disjointness — the two sheets do not both admit a
nonzero eigenvector at `λ` — rules that out, with no simplicity assumption. The
stationary case `λ = 0` is the existing two-sheet boundary determinant.
`triP` on one sheet is exactly half the sum of that sheet's raw row and column
masses, so those `n` bins do not cut a density-level `(S, C, δ)` balance.
-/

namespace Obelisk.Readings.ConeJointPBH

open Obelisk.Readings.ProductChannel
open Obelisk.Readings.ConeReductions
open Obelisk.Readings.ConeSpectralPBH
open Obelisk.Readings.ConePBHClosure

/-- A nonzero eigenvector of one sheet operator, in density-ready `triOp` form. -/
def HasSheetEig {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) (n : Nat) (lam : α)
    (K : Nat → Nat → Nat → Nat → Rat) : Prop :=
  ∃ u : Nat → Nat → α,
    (∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun K) u p q = lam * u p q) ∧
    (∃ p q, inTri n p q ∧ u p q ≠ 0)

private theorem mul_zero_r {α : Type} [Lean.Grind.CommRing α] (a : α) : a * (0 : α) = 0 := by
  grind

private theorem one_mul_l {α : Type} [Lean.Grind.CommRing α] (a : α) : (1 : α) * a = a := by
  grind

private theorem zero_mul_l {α : Type} [Lean.Grind.CommRing α] (a : α) : (0 : α) * a = 0 := by
  grind

private theorem zero_add_l {α : Type} [Lean.Grind.CommRing α] (a : α) : (0 : α) + a = a := by
  grind

/-- On one sheet, bin `k` of `triP` is half the sum of the raw row mass and the raw
column mass. The corner is counted twice by the sensor and twice by that sum, so no
diagonal correction appears. Density masses `S`, `C` weight the same cells by
`1/vol`, which varies along a column, so these `n` equations do not close on
`(S, C, δ)`. -/
theorem triP_eq_raw_masses {α : Type} [Lean.Grind.CommRing α] (half : α) (n k : Nat)
    (hk : k < n) (u : Nat → Nat → α) :
    triP half n u k =
      half * (sumToG (k + 1) (fun q => u k q) +
        sumRangeG k (n - k) (fun p => u p k)) := by
  unfold triP
  rw [ite_eq_left hk]
  have hsplit : sumTri n (fun p q =>
        ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * u p q) =
      sumTri n (fun p q => (if p = k then (1 : α) else 0) * u p q) +
      sumTri n (fun p q => (if q = k then (1 : α) else 0) * u p q) := by
    rw [← sumTri_add]
    apply sumTri_congr
    intro p q _
    grind
  have hrow : sumTri n (fun p q => (if p = k then (1 : α) else 0) * u p q) =
      sumToG (k + 1) (fun q => u k q) := by
    unfold sumTri
    have hzero : ∀ p, p < n → p ≠ k →
        sumToG (p + 1) (fun q => (if p = k then (1 : α) else 0) * u p q) = 0 := by
      intro p hp hne
      apply sumToG_zero
      intro q _
      change (if p = k then (1 : α) else 0) * u p q = 0
      rw [ite_eq_right hne, zero_mul_l]
    rw [sumToG_single n k _ hk hzero]
    apply sumToG_congr
    intro q _
    change (if k = k then (1 : α) else 0) * u k q = u k q
    rw [ite_eq_left rfl, one_mul_l]
  have hcol : sumTri n (fun p q => (if q = k then (1 : α) else 0) * u p q) =
      sumRangeG k (n - k) (fun p => u p k) := by
    unfold sumTri
    have hinner : ∀ p, p < n →
        sumToG (p + 1) (fun q => (if q = k then (1 : α) else 0) * u p q) =
          (if k ≤ p then u p k else 0) := by
      intro p hp
      by_cases hpk : k ≤ p
      · have hsing : sumToG (p + 1) (fun q => (if q = k then (1 : α) else 0) * u p q) =
            (if k = k then (1 : α) else 0) * u p k := by
          rw [sumToG_single (p + 1) k _ (by omega) (fun q _ hne => by
            change (if q = k then (1 : α) else 0) * u p q = 0
            rw [ite_eq_right hne, zero_mul_l])]
        rw [hsing, ite_eq_left rfl, one_mul_l, ite_eq_left hpk]
      · have hnone : sumToG (p + 1) (fun q => (if q = k then (1 : α) else 0) * u p q) = 0 := by
          apply sumToG_zero
          intro q hq
          change (if q = k then (1 : α) else 0) * u p q = 0
          have hne : q ≠ k := by omega
          rw [ite_eq_right hne, zero_mul_l]
        rw [hnone, ite_eq_right hpk]
    rw [sumToG_congr n _ _ hinner]
    have hnsum : n = k + (n - k) := by omega
    rw [hnsum, sumToG_split_add k (n - k)]
    have hpre : sumToG k (fun p => if k ≤ p then u p k else 0) = 0 := by
      apply sumToG_zero
      intro p hp
      change (if k ≤ p then u p k else 0) = 0
      rw [ite_eq_right (show ¬ k ≤ p from by omega)]
    rw [hpre, zero_add_l]
    unfold sumRangeG
    rw [show k + (n - k) - k = n - k from by omega]
    apply sumToG_congr
    intro i _
    change (if k ≤ k + i then u (k + i) k else 0) = u (k + i) k
    rw [ite_eq_left (show k ≤ k + i from by omega)]
  rw [hsplit, hrow, hcol]

private theorem add_right_of_left_zero {α : Type} [Lean.Grind.CommRing α] (a b : α)
    (h : a + b = 0) (ha : a = 0) : b = 0 := by
  grind

private theorem add_left_of_right_zero {α : Type} [Lean.Grind.CommRing α] (a b : α)
    (h : a + b = 0) (hb : b = 0) : a = 0 := by
  grind

private theorem triP_of_onTri_zero {α : Type} [Lean.Grind.CommRing α] (half : α) (n : Nat)
    (u : Nat → Nat → α) (hu : ∀ p q, inTri n p q → u p q = 0)
    (k : Nat) (hk : k < n) : triP half n u k = 0 := by
  unfold triP
  rw [ite_eq_left hk]
  have hs : sumTri n (fun p q =>
      ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * u p q) = 0 := by
    apply sumTri_zero
    intro p q hpq
    rw [hu p q hpq, mul_zero_r]
  rw [hs, mul_zero_r]

/-- If the pooled sensor vanishes and one sheet is identically zero, single-sheet PBH
kills the other sheet. No simplicity, and `λ = 0` is included. -/
theorem sheets_pbh_of_one_zero {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heigI : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLITKernel n)) uI p q = lam * uI p q)
    (hsum : ∀ k, k < n →
      triP (φ.toFun (1 / 2 : Rat)) n uE k + triP (φ.toFun (1 / 2 : Rat)) n uI k = 0)
    (hE0 : ∀ p q, inTri n p q → uE p q = 0) :
    ∀ p q, inTri n p q → uI p q = 0 := by
  have hblindI : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n uI k = 0 := by
    intro k hk
    exact add_right_of_left_zero _ _ (hsum k hk) (triP_of_onTri_zero _ n uE hE0 k hk)
  exact sheetLIT_pbh_all φ n hn lam uI hdom heigI hblindI

theorem sheets_pbh_of_one_zero_E {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heigE : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) uE p q = lam * uE p q)
    (hsum : ∀ k, k < n →
      triP (φ.toFun (1 / 2 : Rat)) n uE k + triP (φ.toFun (1 / 2 : Rat)) n uI k = 0)
    (hI0 : ∀ p q, inTri n p q → uI p q = 0) :
    ∀ p q, inTri n p q → uE p q = 0 := by
  have hblindE : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n uE k = 0 := by
    intro k hk
    exact add_left_of_right_zero _ _ (hsum k hk)
      (triP_of_onTri_zero _ n uI hI0 k hk)
  exact sheetLE_pbh_all φ n hn lam uE hdom heigE hblindE

/-- Spectral disjointness at `lam` plus a cancelling pooled sensor forces both sheets
to vanish. A shared eigenvalue is the only remaining joint-blind route. -/
theorem sheets_pbh_of_disjoint {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 2 ≤ n) (lam : α) (uE uI : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heigE : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) uE p q = lam * uE p q)
    (heigI : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLITKernel n)) uI p q = lam * uI p q)
    (hsum : ∀ k, k < n →
      triP (φ.toFun (1 / 2 : Rat)) n uE k + triP (φ.toFun (1 / 2 : Rat)) n uI k = 0)
    (hdisj : ¬ (HasSheetEig φ n lam (sheetLEKernel n) ∧
        HasSheetEig φ n lam (sheetLITKernel n))) :
    (∀ p q, inTri n p q → uE p q = 0) ∧ (∀ p q, inTri n p q → uI p q = 0) := by
  rcases Classical.em (∀ p q, inTri n p q → uE p q = 0) with hE0 | hE0
  · exact ⟨hE0, sheets_pbh_of_one_zero φ n hn lam uE uI hdom heigI hsum hE0⟩
  · have hex : ∃ p q, inTri n p q ∧ uE p q ≠ 0 :=
      Classical.byContradiction fun hnex =>
        hE0 (fun p q hpq => Classical.byContradiction fun hnz => hnex ⟨p, q, hpq, hnz⟩)
    have hI0 : ∀ p q, inTri n p q → uI p q = 0 := by
      intro p q hpq
      exact Classical.byContradiction fun hnz =>
        hdisj ⟨⟨uE, heigE, hex⟩, ⟨uI, heigI, ⟨p, q, hpq, hnz⟩⟩⟩
    exact ⟨sheets_pbh_of_one_zero_E φ n hn lam uE uI hdom heigE hsum hI0, hI0⟩

private theorem sheetLE_to_triOp (n : Nat) (hn : 1 ≤ n) (lam : Rat) (u : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLE n u p q = lam * u p q) :
    ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLEKernel n)) u p q = lam * u p q := by
  intro p q hpq
  rw [← heig p q hpq]
  have h := sheetLE_eq_triOp n hn u p q hpq
  rw [h]
  apply triOp_congr
  intro r s _
  rfl

private theorem sheetLIT_to_triOp (n : Nat) (hn : 1 ≤ n) (lam : Rat) (u : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLIT n u p q = lam * u p q) :
    ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLITKernel n)) u p q = lam * u p q := by
  intro p q hpq
  rw [← heig p q hpq]
  have h := sheetLIT_eq_triOp n hn u p q hpq
  rw [h]
  apply triOp_congr
  intro r s _
  rfl

/-- On `Cone3D(n)`, a pooled-blind `L_0`-eigenvector vanishes as soon as `λ = 0` or the
two sheets do not both have a nonzero eigenvector at `λ`. Simplicity is not used. -/
theorem cone_pbh_of_sheet_disjoint (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Vec)
    (heig : ∀ s i j, validSite n s i j → L0 true n v s i j = lam * v s i j)
    (hblind : ∀ k, k < n → finePooled n v k = 0)
    (hmode : lam = 0 ∨
      ¬ ((∃ u : Nat → Nat → Rat,
            (∀ p q, inTri n p q → sheetLE n u p q = lam * u p q) ∧
            (∃ p q, inTri n p q ∧ u p q ≠ 0)) ∧
         (∃ w : Nat → Nat → Rat,
            (∀ p q, inTri n p q → sheetLIT n w p q = lam * w p q) ∧
            (∃ p q, inTri n p q ∧ w p q ≠ 0)))) :
    ∀ s i j, validSite n s i j → v s i j = 0 := by
  rcases hmode with h0 | hdisj
  · subst h0
    have hker : ∀ s i j, validSite n s i j → L0 true n v s i j = 0 := by
      intro s i j hs
      rw [heig s i j hs]
      grind
    exact cone_L0_ker_cap_finePooled_eq_zero n hn v hker hblind
  · let uE : Nat → Nat → Rat := fun p q => v Side.E p q
    let uI : Nat → Nat → Rat := fun p q => v Side.I q p
    have hn1 : 1 ≤ n := by omega
    have heigE : ∀ p q, inTri n p q → sheetLE n uE p q = lam * uE p q := by
      intro p q hpq
      rw [← L0_E_eq_sheetLE n hn1 v p q hpq]
      exact heig Side.E p q ⟨hpq.1, hpq.2⟩
    have heigI : ∀ p q, inTri n p q → sheetLIT n uI p q = lam * uI p q := by
      intro p q hpq
      rw [← L0_I_eq_sheetLIT n hn1 v p q hpq]
      exact heig Side.I q p ⟨hpq.1, hpq.2⟩
    have hsum : ∀ k, k < n →
        triP (1 / 2 : Rat) n uE k + triP (1 / 2 : Rat) n uI k = 0 := by
      intro k hk
      have hb := hblind k hk
      rw [finePooled_eq_triP] at hb
      exact hb
    have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun _ _ h => Rat.mul_eq_zero.mp h
    have hdisj' : ¬ (HasSheetEig RatHom.id n lam (sheetLEKernel n) ∧
        HasSheetEig RatHom.id n lam (sheetLITKernel n)) := by
      intro hboth
      rcases hboth with ⟨⟨u, heu, hnu⟩, ⟨w, hew, hnw⟩⟩
      apply hdisj
      refine ⟨⟨u, ?_, hnu⟩, ⟨w, ?_, hnw⟩⟩
      · intro p q hpq
        have hsheet := sheetLE_eq_triOp n hn1 u p q hpq
        have hback : triOp n (sheetLEKernel n) u p q =
            triOp n (liftKernel RatHom.id.toFun (sheetLEKernel n)) u p q := by
          apply triOp_congr
          intro r s _
          rfl
        rw [hsheet, hback]
        exact heu p q hpq
      · intro p q hpq
        have hsheet := sheetLIT_eq_triOp n hn1 w p q hpq
        have hback : triOp n (sheetLITKernel n) w p q =
            triOp n (liftKernel RatHom.id.toFun (sheetLITKernel n)) w p q := by
          apply triOp_congr
          intro r s _
          rfl
        rw [hsheet, hback]
        exact hew p q hpq
    have hzero := sheets_pbh_of_disjoint RatHom.id n hn lam uE uI hdom
      (sheetLE_to_triOp n hn1 lam uE heigE)
      (sheetLIT_to_triOp n hn1 lam uI heigI)
      (by simpa [RatHom.id] using hsum) hdisj'
    intro s i j hs
    cases s with
    | E => exact hzero.1 i j ⟨hs.1, hs.2⟩
    | I => exact hzero.2 j i ⟨hs.1, hs.2⟩

end Obelisk.Readings.ConeJointPBH
