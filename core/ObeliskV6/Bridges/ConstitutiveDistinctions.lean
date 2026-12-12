import Obelisk.Primitives
import Obelisk.Distinctions
import ObeliskV6.Forms.HarmonicQuadruple
import ObeliskV6.Bridges.FormBoundary
import ObeliskV6.Bridges.ChartForced
import ObeliskV6.Bridges.RefinementTable
import ObeliskV6.Bridges.EmergentTriality

/-!
# Constitutive derivation from arbitrary linear dualities

Lean core only. **Forced (no new choice beyond a 2D linear span of the binary
distinction `is, isNot` and two invertible linear swaps `S₁` (`is ↔ isNot`, fixing
`both, neither`) and `S₂` (`both ↔ neither`, fixing `is, isNot`), plus the stated
positivity/comparison and `NoPreferred` symmetry):**

1. **Harmonic fourth (`neither_harmonic_forced`):** For any four rays
   `(vIs, vIsNot, vBoth, vNeither)` in an arbitrary coordinate frame with `S₁`
   exchanging `vIs ↔ vIsNot` and fixing `vBoth, vNeither` and `S₂` fixing
   `vIs, vIsNot` and exchanging `vBoth ↔ vNeither`, `vNeither` is forced to be
   the unique harmonic conjugate of `vBoth` with respect to `(vIs, vIsNot)`.
2. **Coordinate-free anticommutation (`conj_S₁_eq_smul_X`, `conj_S₂_eq_smul_Z`,
   `arbitrary_lifts_anticommute`, `arbitrary_lifts_traceless`, `arbitrary_lifts_sq_scalar`):**
   Conjugation by the frame change `frameMat F` maps `(S₁, S₂)` to nonzero scalar
   multiples `(k₁ X, k₂ Z)`. Hence `S₁ S₂ = -S₂ S₁`, `tr S₁ = tr S₂ = 0`, and
   `Sᵢ² = (-det Sᵢ) I` in every frame. Normalizing by `k₁, k₂` yields involutions
   `invS₁, invS₂` with `(invS₁ · invS₂)² = -I`.
3. **Unique invariant form & round remainder (`invariant_form_unique`,
   `constitutive_round_sq`, `constitutive_four_det`):** A symmetric bilinear form
   invariant under `invS₁` and `invS₂` is a unique scalar multiple of the frame
   metric, `(x invS₁ + z invS₂)² = (x² + z²) I`, and `4 det D(h, x, z) = (1 - h)² - (x² + z²)`.
4. **Core declarations emerge (`constitutive_primitives_emerge`):** Joins
   `constitutiveRemainder` to `FormBoundary` and `ChartForced.chart_forced`,
   recovering all six signature predicates of `Obelisk/Primitives.lean` without
   assuming `r = 1 - h`.
5. **Otherness, unique `Q₈` selection, order-4 signed turns, & triality:**
   `chiB` equals otherness on distinct non-neutral charges (`otherness_eq_chiB`),
   recovers `zero` and fusion (`chiB_recovers_neutral`, `chiB_recovers_fusion`),
   `NoPreferred` uniquely forces `qCone` / `Q₈` (`noPreferred_forces_q8`), signed
   turns fixing `X` and moving `Z` have order 4 (`signed_turn_classified`), and
   `EmergentTriality` delivers the 3-cocycle, Magic Square frustration (`8 / 9`),
   and two-cell triality `J2² + J2 + I = 0`.
6. **Matched control & tilted-frame witness:** Commuting swaps give a square
   pyramid rather than the round region (`commuting_countermodel_is_square_pyramid`),
   and `constitutive_distinctions_witness` verifies the entire chain on a
   non-standard tilted frame (`vIs = (1, 2)`, `vIsNot = (3, 1)`, `vBoth = (4, 3)`,
   `vNeither = (-2, 1)`).
-/

namespace ObeliskV6.Bridges.ConstitutiveDistinctions

open Obelisk
open ObeliskV6.Forms.HarmonicQuadruple
open ObeliskV6.Bridges.FormBoundary
open ObeliskV6.Bridges.ChartForced
open ObeliskV6.Bridges.RefinementTable
open ObeliskV6.Bridges.EmergentTriality

/-! ## Core `Rat` & `M2` extensionality helpers -/

private theorem m2_ext {α : Type} (A B : M2 α)
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp_all

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha
  rw [h] at h1
  have h0 : a * 0 = 0 := by grind
  rw [h0] at h1
  revert h1; decide

private theorem rat_div_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [Rat.div_def]
  exact rat_mul_ne_zero ha (rat_inv_ne_zero hb)

private theorem rat_neg_ne_zero {a : Rat} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h; apply ha; grind

/-! ## Coordinate-free 2×2 rational matrix helpers -/

def smulM (k : Rat) (M : M2 Rat) : M2 Rat :=
  ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

def addM (M N : M2 Rat) : M2 Rat :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

def adjM (M : M2 Rat) : M2 Rat :=
  ⟨M.d, -M.b, -M.c, M.a⟩

def invM (M : M2 Rat) : M2 Rat :=
  smulM (det M)⁻¹ (adjM M)

def traceM (M : M2 Rat) : Rat := M.a + M.d

def vecAdd (u v : Rat × Rat) : Rat × Rat := (u.1 + v.1, u.2 + v.2)

def vecSmul (k : Rat) (u : Rat × Rat) : Rat × Rat := (k * u.1, k * u.2)

def matApply (M : M2 Rat) (p : Rat × Rat) : Rat × Rat :=
  (M.a * p.1 + M.b * p.2, M.c * p.1 + M.d * p.2)

theorem mul_adjM (M : M2 Rat) : M.mul (adjM M) = smulM (det M) M2.one := by
  apply m2_ext <;> simp only [M2.mul, adjM, smulM, det, M2.one] <;> grind

theorem adjM_mul (M : M2 Rat) : (adjM M).mul M = smulM (det M) M2.one := by
  apply m2_ext <;> simp only [M2.mul, adjM, smulM, det, M2.one] <;> grind

theorem mul_smulM (k : Rat) (M N : M2 Rat) :
    M.mul (smulM k N) = smulM k (M.mul N) := by
  apply m2_ext <;> simp only [M2.mul, smulM] <;> grind

theorem smulM_mul (k : Rat) (M N : M2 Rat) :
    (smulM k M).mul N = smulM k (M.mul N) := by
  apply m2_ext <;> simp only [M2.mul, smulM] <;> grind

theorem smulM_smulM (k l : Rat) (M : M2 Rat) :
    smulM k (smulM l M) = smulM (k * l) M := by
  apply m2_ext <;> simp only [smulM] <;> grind

theorem smulM_one_mul (k : Rat) (M : M2 Rat) :
    (smulM k M2.one).mul M = smulM k M := by
  apply m2_ext <;> simp only [M2.mul, smulM, M2.one] <;> grind

theorem mul_smulM_one (k : Rat) (M : M2 Rat) :
    M.mul (smulM k M2.one) = smulM k M := by
  apply m2_ext <;> simp only [M2.mul, smulM, M2.one] <;> grind

theorem mul_invM {M : M2 Rat} (hM : det M ≠ 0) : M.mul (invM M) = M2.one := by
  rw [invM, mul_smulM, mul_adjM, smulM_smulM, Rat.inv_mul_cancel _ hM]
  apply m2_ext <;> simp only [smulM, M2.one] <;> grind

theorem invM_mul {M : M2 Rat} (hM : det M ≠ 0) : (invM M).mul M = M2.one := by
  rw [invM, smulM_mul, adjM_mul, smulM_smulM, Rat.inv_mul_cancel _ hM]
  apply m2_ext <;> simp only [smulM, M2.one] <;> grind

theorem det_mul (M N : M2 Rat) : det (M.mul N) = det M * det N := by
  simp only [det, M2.mul]; grind

theorem mul_assocM (A B C : M2 Rat) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply m2_ext <;> simp only [M2.mul] <;> grind

theorem det_conj {P M : M2 Rat} (hP : det P ≠ 0) :
    det (((invM P).mul M).mul P) = det M := by
  rw [det_mul, det_mul]
  have h1 : det (invM P) * det P = 1 := by
    rw [← det_mul, invM_mul hP, det, M2.one]; grind
  calc
    det (invM P) * det M * det P = (det (invM P) * det P) * det M := by grind
    _ = 1 * det M := by rw [h1]
    _ = det M := by grind

theorem matApply_mul (M N : M2 Rat) (p : Rat × Rat) :
    matApply (M.mul N) p = matApply M (matApply N p) := by
  apply Prod.ext <;> simp only [matApply, M2.mul] <;> grind

theorem matApply_invM {P : M2 Rat} (hP : det P ≠ 0) (p : Rat × Rat) :
    matApply (invM P) (matApply P p) = p := by
  rw [← matApply_mul, invM_mul hP]
  apply Prod.ext <;> simp only [matApply, M2.one] <;> grind

theorem sends_iff_bracket (M : M2 Rat) (p q : Rat × Rat) :
    Sends M p q ↔ bracket (matApply M p) q = 0 := by
  simp [Sends, bracket, matApply]

theorem bracket_matApply (P : M2 Rat) (u v : Rat × Rat) :
    bracket (matApply P u) (matApply P v) = det P * bracket u v := by
  simp only [bracket, matApply, det]; grind

theorem sends_conj {P M : M2 Rat} (hP : det P ≠ 0) (u v : Rat × Rat) :
    Sends (((invM P).mul M).mul P) u v ↔ Sends M (matApply P u) (matApply P v) := by
  rw [sends_iff_bracket, sends_iff_bracket, matApply_mul, matApply_mul]
  have h1 : bracket (matApply (invM P) (matApply M (matApply P u))) v =
      (det P)⁻¹ * bracket (matApply M (matApply P u)) (matApply P v) := by
    have hinv : det (invM P) = (det P)⁻¹ := by
      simp only [invM, det, smulM, adjM]; grind
    calc
      bracket (matApply (invM P) (matApply M (matApply P u))) v
          = bracket (matApply (invM P) (matApply M (matApply P u)))
              (matApply (invM P) (matApply P v)) := by rw [matApply_invM hP]
      _ = det (invM P) * bracket (matApply M (matApply P u)) (matApply P v) := by
            rw [bracket_matApply]
      _ = (det P)⁻¹ * bracket (matApply M (matApply P u)) (matApply P v) := by rw [hinv]
  rw [h1]
  have hinv0 : (det P)⁻¹ ≠ 0 := rat_inv_ne_zero hP
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with hz | hz
    · exact absurd hz hinv0
    · exact hz
  · intro h; rw [h]; grind

/-! ## Coordinate-free distinction frame -/

/-- Four distinct rays on a 2D linear span equipped with two invertible linear swaps:
`S₁` exchanging `vIs ↔ vIsNot` (fixing `vBoth, vNeither`), and `S₂` fixing `vIs, vIsNot`
(exchanging `vBoth ↔ vNeither`). No canonical basis or matrix `(X, Z)` is assumed. -/
structure DistinctionFrame where
  vIs : Rat × Rat
  vIsNot : Rat × Rat
  vBoth : Rat × Rat
  vNeither : Rat × Rat
  S₁ : M2 Rat
  S₂ : M2 Rat
  indep : bracket vIs vIsNot ≠ 0
  both_ne_is : bracket vBoth vIs ≠ 0
  both_ne_isNot : bracket vBoth vIsNot ≠ 0
  neither_ne_both : bracket vNeither vBoth ≠ 0
  det_S₁ : det S₁ ≠ 0
  det_S₂ : det S₂ ≠ 0
  S₁_swaps_is : Sends S₁ vIs vIsNot
  S₁_swaps_isNot : Sends S₁ vIsNot vIs
  S₁_fixes_both : Sends S₁ vBoth vBoth
  S₁_fixes_neither : Sends S₁ vNeither vNeither
  S₂_fixes_is : Sends S₂ vIs vIs
  S₂_fixes_isNot : Sends S₂ vIsNot vIsNot
  S₂_swaps_both : Sends S₂ vBoth vNeither
  S₂_swaps_neither : Sends S₂ vNeither vBoth

namespace DistinctionFrame

def alpha (F : DistinctionFrame) : Rat :=
  bracket F.vBoth F.vIsNot / bracket F.vIs F.vIsNot

def betaCoeff (F : DistinctionFrame) : Rat :=
  bracket F.vIs F.vBoth / bracket F.vIs F.vIsNot

def u₁ (F : DistinctionFrame) : Rat × Rat := vecSmul F.alpha F.vIs
def u₂ (F : DistinctionFrame) : Rat × Rat := vecSmul F.betaCoeff F.vIsNot

/-- The canonical frame change sending `zero ↦ u₁`, `infty ↦ u₂`, and `one ↦ vBoth`. -/
def frameMat (F : DistinctionFrame) : M2 Rat :=
  ⟨F.u₂.1, F.u₁.1, F.u₂.2, F.u₁.2⟩

theorem alpha_ne_zero (F : DistinctionFrame) : F.alpha ≠ 0 := by
  unfold alpha
  exact rat_div_ne_zero F.both_ne_isNot F.indep

theorem betaCoeff_ne_zero (F : DistinctionFrame) : F.betaCoeff ≠ 0 := by
  unfold betaCoeff
  have h : bracket F.vIs F.vBoth ≠ 0 := by
    intro e
    apply F.both_ne_is
    simp only [bracket] at e ⊢; grind
  exact rat_div_ne_zero h F.indep

theorem frame_sum_eq_both (F : DistinctionFrame) :
    vecAdd F.u₁ F.u₂ = F.vBoth := by
  unfold vecAdd u₁ u₂ vecSmul alpha betaCoeff
  have h := F.indep
  simp only [bracket] at *
  have hdinv : (F.vIs.1 * F.vIsNot.2 - F.vIs.2 * F.vIsNot.1) *
      (F.vIs.1 * F.vIsNot.2 - F.vIs.2 * F.vIsNot.1)⁻¹ = 1 := Rat.mul_inv_cancel _ h
  rw [Rat.div_def, Rat.div_def]
  apply Prod.ext <;> grind

theorem det_frameMat (F : DistinctionFrame) : det F.frameMat ≠ 0 := by
  unfold frameMat det u₁ u₂ vecSmul
  have h1 : (F.betaCoeff * F.vIsNot.1) * (F.alpha * F.vIs.2) -
      (F.alpha * F.vIs.1) * (F.betaCoeff * F.vIsNot.2) =
      -(F.alpha * F.betaCoeff * bracket F.vIs F.vIsNot) := by
    simp only [bracket]; grind
  rw [h1]
  exact rat_neg_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero F.alpha_ne_zero F.betaCoeff_ne_zero) F.indep)

theorem frameMat_zero (F : DistinctionFrame) : matApply F.frameMat zero = F.u₁ := by
  apply Prod.ext <;> simp only [matApply, frameMat, zero] <;> grind

theorem frameMat_infty (F : DistinctionFrame) : matApply F.frameMat infty = F.u₂ := by
  apply Prod.ext <;> simp only [matApply, frameMat, infty] <;> grind

theorem frameMat_one (F : DistinctionFrame) : matApply F.frameMat one = F.vBoth := by
  have hs := F.frame_sum_eq_both
  apply Prod.ext <;> simp only [matApply, frameMat, one, vecAdd] at hs ⊢ <;> grind

theorem sends_smul_left (M : M2 Rat) (k : Rat) (p q : Rat × Rat) (h : Sends M p q) :
    Sends M (vecSmul k p) q := by
  simp only [Sends, vecSmul] at h ⊢
  have : (M.a * (k * p.1) + M.b * (k * p.2)) * q.2 -
      (M.c * (k * p.1) + M.d * (k * p.2)) * q.1 =
      k * ((M.a * p.1 + M.b * p.2) * q.2 - (M.c * p.1 + M.d * p.2) * q.1) := by grind
  rw [this, h]; grind

theorem sends_smul_right (M : M2 Rat) (k : Rat) (p q : Rat × Rat) (h : Sends M p q) :
    Sends M p (vecSmul k q) := by
  simp only [Sends, vecSmul] at h ⊢
  have : (M.a * p.1 + M.b * p.2) * (k * q.2) -
      (M.c * p.1 + M.d * p.2) * (k * q.1) =
      k * ((M.a * p.1 + M.b * p.2) * q.2 - (M.c * p.1 + M.d * p.2) * q.1) := by grind
  rw [this, h]; grind

/-- Pullback of `F.vNeither` into the canonical frame `(zero, infty, one)`. -/
def nCoord (F : DistinctionFrame) : Rat × Rat :=
  matApply (invM F.frameMat) F.vNeither

theorem frameMat_nCoord (F : DistinctionFrame) :
    matApply F.frameMat F.nCoord = F.vNeither := by
  unfold nCoord
  rw [← matApply_mul, mul_invM F.det_frameMat]
  apply Prod.ext <;> simp only [matApply, M2.one] <;> grind

theorem conj_S₂_fixes_zero (F : DistinctionFrame) :
    Sends (((invM F.frameMat).mul F.S₂).mul F.frameMat) zero zero := by
  rw [sends_conj F.det_frameMat, frameMat_zero]
  exact sends_smul_right _ _ _ _ (sends_smul_left _ _ _ _ F.S₂_fixes_is)

theorem conj_S₂_fixes_infty (F : DistinctionFrame) :
    Sends (((invM F.frameMat).mul F.S₂).mul F.frameMat) infty infty := by
  rw [sends_conj F.det_frameMat, frameMat_infty]
  exact sends_smul_right _ _ _ _ (sends_smul_left _ _ _ _ F.S₂_fixes_isNot)

theorem conj_S₂_swaps_one_nCoord (F : DistinctionFrame) :
    Sends (((invM F.frameMat).mul F.S₂).mul F.frameMat) one F.nCoord ∧
    Sends (((invM F.frameMat).mul F.S₂).mul F.frameMat) F.nCoord one := by
  rw [sends_conj F.det_frameMat, sends_conj F.det_frameMat, frameMat_one, frameMat_nCoord]
  exact ⟨F.S₂_swaps_both, F.S₂_swaps_neither⟩

/-- **1. Harmonic fourth forced in any frame:** `vNeither` is uniquely forced to be the
harmonic conjugate of `vBoth` relative to `(vIs, vIsNot)`. -/
theorem neither_harmonic_forced (F : DistinctionFrame) :
    bracket F.vIs F.vBoth * bracket F.vIsNot F.vNeither +
      bracket F.vIs F.vNeither * bracket F.vIsNot F.vBoth = 0 := by
  let M₂ := ((invM F.frameMat).mul F.S₂).mul F.frameMat
  have hM₂ : det M₂ ≠ 0 := by
    rw [det_conj F.det_frameMat]; exact F.det_S₂
  have h0 : Sends M₂ zero zero := F.conj_S₂_fixes_zero
  have hi : Sends M₂ infty infty := F.conj_S₂_fixes_infty
  have hsw := F.conj_S₂_swaps_one_nCoord
  have hb : M₂.b = 0 := by
    simp only [Sends, zero] at h0; grind
  have hc : M₂.c = 0 := by
    simp only [Sends, infty] at hi; grind
  have hd : M₂.d ≠ 0 := by
    intro hd0; apply hM₂; simp only [det, hb, hc, hd0]; grind
  have ha : M₂.a ≠ 0 := by
    intro ha0; apply hM₂; simp only [det, ha0, hb, hc]; grind
  have hn1 : F.nCoord.1 * M₂.d = M₂.a * F.nCoord.2 := by
    have := hsw.1; simp only [Sends, one] at this; grind
  have hn2 : M₂.a * F.nCoord.1 = F.nCoord.2 * M₂.d := by
    have := hsw.2; simp only [Sends, one] at this; grind
  have hsum : F.nCoord.1 + F.nCoord.2 = 0 := by
    have hdiff : F.nCoord.1 ≠ F.nCoord.2 := by
      intro heq
      apply F.neither_ne_both
      rw [← F.frameMat_nCoord, ← F.frameMat_one, bracket_matApply]
      have hb0 : bracket F.nCoord one = 0 := by simp only [bracket, one, heq]; grind
      rw [hb0]; grind
    have hprod : (M₂.a + M₂.d) * (F.nCoord.1 - F.nCoord.2) = 0 := by grind
    have had : M₂.d = -M₂.a := by
      rcases Rat.mul_eq_zero.mp hprod with h | h
      · grind
      · exact absurd (by grind) hdiff
    have hsq : M₂.a * (F.nCoord.1 + F.nCoord.2) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hsq with h | h
    · exact absurd h ha
    · exact h
  have hharm : bracket F.u₁ F.vBoth * bracket F.u₂ F.vNeither +
      bracket F.u₁ F.vNeither * bracket F.u₂ F.vBoth = 0 := by
    rw [← F.frameMat_zero, ← F.frameMat_infty, ← F.frameMat_one, ← F.frameMat_nCoord,
      bracket_matApply, bracket_matApply, bracket_matApply, bracket_matApply]
    have h01 : bracket zero one = -1 := by simp only [bracket, zero, one]; grind
    have hi1 : bracket infty one = 1 := by simp only [bracket, infty, one]; grind
    have h0n : bracket zero F.nCoord = -F.nCoord.1 := by simp only [bracket, zero]; grind
    have hin : bracket infty F.nCoord = F.nCoord.2 := by simp only [bracket, infty]; grind
    rw [h01, hi1, h0n, hin]
    have hsum' : F.nCoord.2 = -F.nCoord.1 := by grind
    rw [hsum']; grind
  have hscale : bracket F.u₁ F.vBoth * bracket F.u₂ F.vNeither +
      bracket F.u₁ F.vNeither * bracket F.u₂ F.vBoth =
      F.alpha * F.betaCoeff * (bracket F.vIs F.vBoth * bracket F.vIsNot F.vNeither +
        bracket F.vIs F.vNeither * bracket F.vIsNot F.vBoth) := by
    simp only [u₁, u₂, vecSmul, bracket]; grind
  rw [hscale] at hharm
  rcases Rat.mul_eq_zero.mp hharm with hab | hres
  · exact absurd hab (rat_mul_ne_zero F.alpha_ne_zero F.betaCoeff_ne_zero)
  · exact hres

theorem conj_S₁_eq_smul_X (F : DistinctionFrame) :
    ∃ k₁ : Rat, k₁ ≠ 0 ∧ ((invM F.frameMat).mul F.S₁).mul F.frameMat = smulM k₁ (toRat X) := by
  let M₁ := ((invM F.frameMat).mul F.S₁).mul F.frameMat
  have hM₁ : det M₁ ≠ 0 := by
    rw [det_conj F.det_frameMat]; exact F.det_S₁
  have h0i : Sends M₁ zero infty := by
    rw [sends_conj F.det_frameMat, frameMat_zero, frameMat_infty]
    exact sends_smul_right _ _ _ _ (sends_smul_left _ _ _ _ F.S₁_swaps_is)
  have hi0 : Sends M₁ infty zero := by
    rw [sends_conj F.det_frameMat, frameMat_infty, frameMat_zero]
    exact sends_smul_right _ _ _ _ (sends_smul_left _ _ _ _ F.S₁_swaps_isNot)
  have h11 : Sends M₁ one one := by
    rw [sends_conj F.det_frameMat, frameMat_one]
    exact F.S₁_fixes_both
  have ha : M₁.a = 0 := by simp only [Sends, infty, zero] at hi0; grind
  have hd : M₁.d = 0 := by simp only [Sends, zero, infty] at h0i; grind
  have hbc : M₁.b = M₁.c := by simp only [Sends, one, ha, hd] at h11; grind
  have hb0 : M₁.b ≠ 0 := by
    intro hb; apply hM₁; simp only [det, ha, hd, hb]; grind
  refine ⟨M₁.b, hb0, ?_⟩
  apply m2_ext <;> simp only [smulM, toRat, X] <;> grind

theorem conj_S₂_eq_smul_Z (F : DistinctionFrame) :
    ∃ k₂ : Rat, k₂ ≠ 0 ∧ ((invM F.frameMat).mul F.S₂).mul F.frameMat = smulM k₂ (toRat Z) := by
  let M₂ := ((invM F.frameMat).mul F.S₂).mul F.frameMat
  have hM₂ : det M₂ ≠ 0 := by
    rw [det_conj F.det_frameMat]; exact F.det_S₂
  have h0 : Sends M₂ zero zero := F.conj_S₂_fixes_zero
  have hi : Sends M₂ infty infty := F.conj_S₂_fixes_infty
  have hsw := F.conj_S₂_swaps_one_nCoord
  have hb : M₂.b = 0 := by simp only [Sends, zero] at h0; grind
  have hc : M₂.c = 0 := by simp only [Sends, infty] at hi; grind
  have ha0 : M₂.a ≠ 0 := by
    intro ha; apply hM₂; simp only [det, ha, hb, hc]; grind
  have hd0 : M₂.d ≠ 0 := by
    intro hd; apply hM₂; simp only [det, hb, hc, hd]; grind
  have hn1 : F.nCoord.1 * M₂.d = M₂.a * F.nCoord.2 := by
    have := hsw.1; simp only [Sends, one] at this; grind
  have hn2 : M₂.a * F.nCoord.1 = F.nCoord.2 * M₂.d := by
    have := hsw.2; simp only [Sends, one] at this; grind
  have hdiff : F.nCoord.1 ≠ F.nCoord.2 := by
    intro heq
    apply F.neither_ne_both
    rw [← F.frameMat_nCoord, ← F.frameMat_one, bracket_matApply]
    have hb0 : bracket F.nCoord one = 0 := by simp only [bracket, one, heq]; grind
    rw [hb0]; grind
  have had : M₂.d = -M₂.a := by
    have hprod : (M₂.a + M₂.d) * (F.nCoord.1 - F.nCoord.2) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hprod with h | h
    · grind
    · exact absurd (by grind) hdiff
  refine ⟨M₂.a, ha0, ?_⟩
  apply m2_ext <;> simp only [smulM, toRat, Z] <;> grind

private theorem toRat_XZ_anticomm : (toRat X).mul (toRat Z) = ((toRat Z).mul (toRat X)).neg := by
  apply m2_ext <;> simp only [M2.mul, M2.neg, toRat, X, Z] <;> grind

private theorem toRat_X_sq : (toRat X).mul (toRat X) = M2.one := by
  apply m2_ext <;> simp only [M2.mul, M2.one, toRat, X] <;> grind

private theorem toRat_Z_sq : (toRat Z).mul (toRat Z) = M2.one := by
  apply m2_ext <;> simp only [M2.mul, M2.one, toRat, Z] <;> grind

private theorem toRat_XZ_sq :
    ((toRat X).mul (toRat Z)).mul ((toRat X).mul (toRat Z)) = (M2.one : M2 Rat).neg := by
  apply m2_ext <;> simp only [M2.mul, M2.neg, M2.one, toRat, X, Z] <;> grind

private theorem one_mulM (A : M2 Rat) : (M2.one : M2 Rat).mul A = A := by
  apply m2_ext <;> simp only [M2.mul, M2.one] <;> grind

private theorem mul_oneM (A : M2 Rat) : A.mul (M2.one : M2 Rat) = A := by
  apply m2_ext <;> simp only [M2.mul, M2.one] <;> grind

/-- **2. Coordinate-free anticommutation:** `S₁ S₂ = -S₂ S₁` for any frame's linear lifts. -/
theorem arbitrary_lifts_anticommute (F : DistinctionFrame) :
    F.S₁.mul F.S₂ = (F.S₂.mul F.S₁).neg := by
  obtain ⟨k₁, _, h₁⟩ := F.conj_S₁_eq_smul_X
  obtain ⟨k₂, _, h₂⟩ := F.conj_S₂_eq_smul_Z
  have hP := F.det_frameMat
  have recon₁ : F.S₁ = ((F.frameMat.mul (smulM k₁ (toRat X))).mul (invM F.frameMat)) := by
    calc
      F.S₁ = (M2.one.mul F.S₁).mul M2.one := by rw [one_mulM, mul_oneM]
      _ = ((F.frameMat.mul (invM F.frameMat)).mul F.S₁).mul (F.frameMat.mul (invM F.frameMat)) := by
        rw [mul_invM hP]
      _ = (F.frameMat.mul (((invM F.frameMat).mul F.S₁).mul F.frameMat)).mul (invM F.frameMat) := by
        simp only [mul_assocM]
      _ = (F.frameMat.mul (smulM k₁ (toRat X))).mul (invM F.frameMat) := by rw [h₁]
  have recon₂ : F.S₂ = ((F.frameMat.mul (smulM k₂ (toRat Z))).mul (invM F.frameMat)) := by
    calc
      F.S₂ = (M2.one.mul F.S₂).mul M2.one := by rw [one_mulM, mul_oneM]
      _ = ((F.frameMat.mul (invM F.frameMat)).mul F.S₂).mul (F.frameMat.mul (invM F.frameMat)) := by
        rw [mul_invM hP]
      _ = (F.frameMat.mul (((invM F.frameMat).mul F.S₂).mul F.frameMat)).mul (invM F.frameMat) := by
        simp only [mul_assocM]
      _ = (F.frameMat.mul (smulM k₂ (toRat Z))).mul (invM F.frameMat) := by rw [h₂]
  have hnegM (A B C : M2 Rat) : (A.mul B.neg).mul C = ((A.mul B).mul C).neg := by
    apply m2_ext <;> simp only [M2.mul, M2.neg] <;> grind
  have conj_mul (A B : M2 Rat) :
      ((F.frameMat.mul A).mul (invM F.frameMat)).mul ((F.frameMat.mul B).mul (invM F.frameMat)) =
      (F.frameMat.mul (A.mul B)).mul (invM F.frameMat) := by
    calc
      ((F.frameMat.mul A).mul (invM F.frameMat)).mul ((F.frameMat.mul B).mul (invM F.frameMat))
          = (F.frameMat.mul ((A.mul ((invM F.frameMat).mul F.frameMat)).mul B)).mul (invM F.frameMat) := by
            simp only [mul_assocM]
      _ = (F.frameMat.mul (A.mul B)).mul (invM F.frameMat) := by
            rw [invM_mul hP, mul_oneM]
  rw [recon₁, recon₂, conj_mul, conj_mul]
  have hsmul1 : (smulM k₁ (toRat X)).mul (smulM k₂ (toRat Z)) =
      smulM (k₁ * k₂) ((toRat X).mul (toRat Z)) := by
    rw [smulM_mul, mul_smulM, smulM_smulM]
  have hsmul2 : (smulM k₂ (toRat Z)).mul (smulM k₁ (toRat X)) =
      smulM (k₁ * k₂) ((toRat Z).mul (toRat X)) := by
    rw [smulM_mul, mul_smulM, smulM_smulM, Rat.mul_comm k₂ k₁]
  rw [hsmul1, hsmul2, toRat_XZ_anticomm]
  have hns (k : Rat) (M : M2 Rat) : smulM k M.neg = (smulM k M).neg := by
    apply m2_ext <;> simp only [smulM, M2.neg] <;> grind
  rw [hns, hnegM]

theorem arbitrary_lifts_traceless (F : DistinctionFrame) :
    traceM F.S₁ = 0 ∧ traceM F.S₂ = 0 := by
  obtain ⟨k₁, _, h₁⟩ := F.conj_S₁_eq_smul_X
  obtain ⟨k₂, _, h₂⟩ := F.conj_S₂_eq_smul_Z
  have tr_conj (M : M2 Rat) : traceM (((invM F.frameMat).mul M).mul F.frameMat) = traceM M := by
    have hd := F.det_frameMat
    unfold det at hd
    have hdinv : (F.frameMat.a * F.frameMat.d - F.frameMat.b * F.frameMat.c) *
        (F.frameMat.a * F.frameMat.d - F.frameMat.b * F.frameMat.c)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ hd
    simp only [traceM, M2.mul, invM, smulM, adjM, det]
    grind
  constructor
  · rw [← tr_conj F.S₁, h₁]; simp only [traceM, smulM, toRat, X]; grind
  · rw [← tr_conj F.S₂, h₂]; simp only [traceM, smulM, toRat, Z]; grind

theorem arbitrary_lifts_sq_scalar (F : DistinctionFrame) :
    F.S₁.mul F.S₁ = smulM (-det F.S₁) M2.one ∧
    F.S₂.mul F.S₂ = smulM (-det F.S₂) M2.one := by
  obtain ⟨ht1, ht2⟩ := F.arbitrary_lifts_traceless
  have cayley (M : M2 Rat) (ht : traceM M = 0) : M.mul M = smulM (-det M) M2.one := by
    simp only [traceM] at ht
    apply m2_ext <;> simp only [M2.mul, smulM, det, M2.one] <;> grind
  exact ⟨cayley F.S₁ ht1, cayley F.S₂ ht2⟩

/-! ## Normalized involution lifts & unique invariant bilinear form -/

def invS₁ (F : DistinctionFrame) : M2 Rat :=
  (F.frameMat.mul (toRat X)).mul (invM F.frameMat)

def invS₂ (F : DistinctionFrame) : M2 Rat :=
  (F.frameMat.mul (toRat Z)).mul (invM F.frameMat)

theorem invS₁_eq_smul_S₁ (F : DistinctionFrame) :
    ∃ c₁ : Rat, c₁ ≠ 0 ∧ F.invS₁ = smulM c₁ F.S₁ := by
  obtain ⟨k₁, hk₁, h₁⟩ := F.conj_S₁_eq_smul_X
  have hP := F.det_frameMat
  refine ⟨k₁⁻¹, rat_inv_ne_zero hk₁, ?_⟩
  have hX : toRat X = smulM k₁⁻¹ (((invM F.frameMat).mul F.S₁).mul F.frameMat) := by
    rw [h₁, smulM_smulM, Rat.inv_mul_cancel _ hk₁]
    apply m2_ext <;> simp only [smulM, toRat, X] <;> grind
  unfold invS₁
  rw [hX, mul_smulM, smulM_mul]
  congr 1
  calc
    (F.frameMat.mul (((invM F.frameMat).mul F.S₁).mul F.frameMat)).mul (invM F.frameMat)
        = ((F.frameMat.mul (invM F.frameMat)).mul F.S₁).mul (F.frameMat.mul (invM F.frameMat)) := by
          simp only [mul_assocM]
    _ = F.S₁ := by rw [mul_invM hP, one_mulM, mul_oneM]

theorem invS₂_eq_smul_S₂ (F : DistinctionFrame) :
    ∃ c₂ : Rat, c₂ ≠ 0 ∧ F.invS₂ = smulM c₂ F.S₂ := by
  obtain ⟨k₂, hk₂, h₂⟩ := F.conj_S₂_eq_smul_Z
  have hP := F.det_frameMat
  refine ⟨k₂⁻¹, rat_inv_ne_zero hk₂, ?_⟩
  have hZ : toRat Z = smulM k₂⁻¹ (((invM F.frameMat).mul F.S₂).mul F.frameMat) := by
    rw [h₂, smulM_smulM, Rat.inv_mul_cancel _ hk₂]
    apply m2_ext <;> simp only [smulM, toRat, Z] <;> grind
  unfold invS₂
  rw [hZ, mul_smulM, smulM_mul]
  congr 1
  calc
    (F.frameMat.mul (((invM F.frameMat).mul F.S₂).mul F.frameMat)).mul (invM F.frameMat)
        = ((F.frameMat.mul (invM F.frameMat)).mul F.S₂).mul (F.frameMat.mul (invM F.frameMat)) := by
          simp only [mul_assocM]
    _ = F.S₂ := by rw [mul_invM hP, one_mulM, mul_oneM]

private theorem conj_norm_mul (F : DistinctionFrame) (A B : M2 Rat) :
    ((F.frameMat.mul A).mul (invM F.frameMat)).mul ((F.frameMat.mul B).mul (invM F.frameMat)) =
    (F.frameMat.mul (A.mul B)).mul (invM F.frameMat) := by
  calc
    ((F.frameMat.mul A).mul (invM F.frameMat)).mul ((F.frameMat.mul B).mul (invM F.frameMat))
        = (F.frameMat.mul ((A.mul ((invM F.frameMat).mul F.frameMat)).mul B)).mul (invM F.frameMat) := by
          simp only [mul_assocM]
    _ = (F.frameMat.mul (A.mul B)).mul (invM F.frameMat) := by
          rw [invM_mul F.det_frameMat, mul_oneM]

theorem invS₁_sq (F : DistinctionFrame) : F.invS₁.mul F.invS₁ = M2.one := by
  unfold invS₁
  rw [conj_norm_mul, toRat_X_sq, mul_oneM, mul_invM F.det_frameMat]

theorem invS₂_sq (F : DistinctionFrame) : F.invS₂.mul F.invS₂ = M2.one := by
  unfold invS₂
  rw [conj_norm_mul, toRat_Z_sq, mul_oneM, mul_invM F.det_frameMat]

theorem invS_anticommute (F : DistinctionFrame) :
    F.invS₁.mul F.invS₂ = (F.invS₂.mul F.invS₁).neg := by
  unfold invS₁ invS₂
  rw [conj_norm_mul, conj_norm_mul, toRat_XZ_anticomm]
  apply m2_ext <;> simp only [M2.mul, M2.neg] <;> grind

theorem invS_prod_sq (F : DistinctionFrame) :
    (F.invS₁.mul F.invS₂).mul (F.invS₁.mul F.invS₂) = M2.one.neg := by
  unfold invS₁ invS₂
  rw [conj_norm_mul, conj_norm_mul, toRat_XZ_sq]
  have hneg : (F.frameMat.mul M2.one.neg).mul (invM F.frameMat) =
      ((F.frameMat.mul M2.one).mul (invM F.frameMat)).neg := by
    apply m2_ext <;> simp only [M2.mul, M2.neg] <;> grind
  rw [hneg, mul_oneM, mul_invM F.det_frameMat]

/-- **3. Unique invariant bilinear form:** any symmetric form preserved by both
normalized duality lifts is a scalar multiple of the frame metric `(P⁻¹)ᵀ P⁻¹`. -/
theorem invariant_form_unique (F : DistinctionFrame) (G : M2 Rat)
    (hsym : G.b = G.c)
    (h₁ : (F.invS₁.tr.mul G).mul F.invS₁ = G)
    (h₂ : (F.invS₂.tr.mul G).mul F.invS₂ = G) :
    ∃ lam : Rat, G = smulM lam ((invM F.frameMat).tr.mul (invM F.frameMat)) := by
  let P := F.frameMat
  have hP := F.det_frameMat
  let H := (P.tr.mul G).mul P
  have tr_mul_rev (A B : M2 Rat) : (A.mul B).tr = B.tr.mul A.tr := by
    apply m2_ext <;> simp only [M2.tr, M2.mul] <;> grind
  have tr_one : (M2.one : M2 Rat).tr = M2.one := by
    apply m2_ext <;> simp only [M2.tr, M2.one] <;> grind
  have tr_invM : (invM P).tr.mul P.tr = M2.one := by
    rw [← tr_mul_rev, mul_invM hP, tr_one]
  have P_tr_invM : P.tr.mul (invM P).tr = M2.one := by
    rw [← tr_mul_rev, invM_mul hP, tr_one]
  have trX : (toRat X).tr = toRat X := by
    apply m2_ext <;> simp only [M2.tr, toRat, X] <;> grind
  have trZ : (toRat Z).tr = toRat Z := by
    apply m2_ext <;> simp only [M2.tr, toRat, Z] <;> grind
  have invS₁_tr : F.invS₁.tr = ((invM P).tr.mul (toRat X)).mul P.tr := by
    unfold invS₁; rw [tr_mul_rev, tr_mul_rev, trX, mul_assocM]
  have invS₂_tr : F.invS₂.tr = ((invM P).tr.mul (toRat Z)).mul P.tr := by
    unfold invS₂; rw [tr_mul_rev, tr_mul_rev, trZ, mul_assocM]
  have hH₁ : ((toRat X).mul H).mul (toRat X) = H := by
    have hstep : (P.tr.mul ((F.invS₁.tr.mul G).mul F.invS₁)).mul P =
        ((toRat X).mul H).mul (toRat X) := by
      calc
        (P.tr.mul ((F.invS₁.tr.mul G).mul F.invS₁)).mul P
            = (P.tr.mul (((((invM P).tr.mul (toRat X)).mul P.tr).mul G).mul
                ((P.mul (toRat X)).mul (invM P)))).mul P := by rw [invS₁_tr]; rfl
        _ = ((((P.tr.mul (invM P).tr).mul (toRat X)).mul H).mul (toRat X)).mul ((invM P).mul P) := by
              simp only [H, mul_assocM]
        _ = ((toRat X).mul H).mul (toRat X) := by
              rw [P_tr_invM, one_mulM, invM_mul hP, mul_oneM]
    rw [← hstep, h₁]
  have hH₂ : ((toRat Z).mul H).mul (toRat Z) = H := by
    have hstep : (P.tr.mul ((F.invS₂.tr.mul G).mul F.invS₂)).mul P =
        ((toRat Z).mul H).mul (toRat Z) := by
      calc
        (P.tr.mul ((F.invS₂.tr.mul G).mul F.invS₂)).mul P
            = (P.tr.mul (((((invM P).tr.mul (toRat Z)).mul P.tr).mul G).mul
                ((P.mul (toRat Z)).mul (invM P)))).mul P := by rw [invS₂_tr]; rfl
        _ = ((((P.tr.mul (invM P).tr).mul (toRat Z)).mul H).mul (toRat Z)).mul ((invM P).mul P) := by
              simp only [H, mul_assocM]
        _ = ((toRat Z).mul H).mul (toRat Z) := by
              rw [P_tr_invM, one_mulM, invM_mul hP, mul_oneM]
    rw [← hstep, h₂]
  have hHsym : H.b = H.c := by
    simp only [H, M2.mul, M2.tr]; grind
  have hHad : H.a = H.d := by
    have e := congrArg M2.a hH₁
    simp only [M2.mul, toRat, X] at e; grind
  have hHb0 : H.b = 0 := by
    have e := congrArg M2.b hH₂
    simp only [M2.mul, toRat, Z] at e; grind
  have hHdiag : H = smulM H.a M2.one := by
    apply m2_ext <;> simp only [smulM, M2.one] <;> grind
  refine ⟨H.a, ?_⟩
  calc
    G = (M2.one.mul G).mul M2.one := by rw [one_mulM, mul_oneM]
    _ = (((invM P).tr.mul P.tr).mul G).mul (P.mul (invM P)) := by rw [tr_invM, mul_invM hP]
    _ = ((invM P).tr.mul H).mul (invM P) := by simp only [H, mul_assocM]
    _ = ((invM P).tr.mul (smulM H.a M2.one)).mul (invM P) := by rw [← hHdiag]
    _ = smulM H.a ((invM P).tr.mul (invM P)) := by
      rw [mul_smulM_one, smulM_mul]

/-! ## Round quadratic form and emergence of `Obelisk/Primitives.lean` -/

/-- **4. Round quadratic form in any frame:** `(x invS₁ + z invS₂)² = (x² + z²) I`. -/
theorem constitutive_round_sq (F : DistinctionFrame) (x z : Rat) :
    let comb := addM (smulM x F.invS₁) (smulM z F.invS₂)
    comb.mul comb = smulM (x * x + z * z) M2.one := by
  intro comb
  have h1 := F.invS₁_sq
  have h2 := F.invS₂_sq
  have ha := F.invS_anticommute
  have add_mul_distrib (A B C D : M2 Rat) :
      (addM A B).mul (addM C D) =
      addM (addM (A.mul C) (A.mul D)) (addM (B.mul C) (B.mul D)) := by
    apply m2_ext <;> simp only [addM, M2.mul] <;> grind
  dsimp [comb]
  rw [add_mul_distrib, smulM_mul, mul_smulM, smulM_smulM, h1,
    smulM_mul, mul_smulM, smulM_smulM,
    smulM_mul, mul_smulM, smulM_smulM,
    smulM_mul, mul_smulM, smulM_smulM, h2, ha]
  apply m2_ext <;> simp only [addM, smulM, M2.neg, M2.one] <;> grind

/-- The remainder matrix `D = ρ − hω = ½((1 − h)I + x invS₁ + z invS₂)` in frame `F`. -/
def constitutiveRemainder (F : DistinctionFrame) (h x z : Rat) : M2 Rat :=
  smulM (1 / 2) (addM (smulM (1 - h) M2.one) (addM (smulM x F.invS₁) (smulM z F.invS₂)))

/-- **5. Frame-invariant remainder determinant:** `4 det D(h, x, z) = (1 - h)² - (x² + z²)`. -/
theorem constitutive_four_det (F : DistinctionFrame) (h x z : Rat) :
    4 * det (constitutiveRemainder F h x z) = (1 - h) * (1 - h) - (x * x + z * z) := by
  have hP := F.det_frameMat
  have conj_comb :
      ((invM F.frameMat).mul (constitutiveRemainder F h x z)).mul F.frameMat =
      smulM (1 / 2) (addM (smulM (1 - h) M2.one) (addM (smulM x (toRat X)) (smulM z (toRat Z)))) := by
    have hadd (A B : M2 Rat) :
        ((invM F.frameMat).mul (addM A B)).mul F.frameMat =
        addM (((invM F.frameMat).mul A).mul F.frameMat) (((invM F.frameMat).mul B).mul F.frameMat) := by
      apply m2_ext <;> simp only [addM, M2.mul] <;> grind
    have hsm (k : Rat) (A : M2 Rat) :
        ((invM F.frameMat).mul (smulM k A)).mul F.frameMat =
        smulM k (((invM F.frameMat).mul A).mul F.frameMat) := by
      rw [mul_smulM, smulM_mul]
    have hone : ((invM F.frameMat).mul M2.one).mul F.frameMat = M2.one := by
      rw [mul_oneM, invM_mul hP]
    have hX : ((invM F.frameMat).mul F.invS₁).mul F.frameMat = toRat X := by
      unfold invS₁
      calc
        ((invM F.frameMat).mul ((F.frameMat.mul (toRat X)).mul (invM F.frameMat))).mul F.frameMat
            = (((invM F.frameMat).mul F.frameMat).mul (toRat X)).mul ((invM F.frameMat).mul F.frameMat) := by
              simp only [mul_assocM]
        _ = toRat X := by rw [invM_mul hP, one_mulM, mul_oneM]
    have hZ : ((invM F.frameMat).mul F.invS₂).mul F.frameMat = toRat Z := by
      unfold invS₂
      calc
        ((invM F.frameMat).mul ((F.frameMat.mul (toRat Z)).mul (invM F.frameMat))).mul F.frameMat
            = (((invM F.frameMat).mul F.frameMat).mul (toRat Z)).mul ((invM F.frameMat).mul F.frameMat) := by
              simp only [mul_assocM]
        _ = toRat Z := by rw [invM_mul hP, one_mulM, mul_oneM]
    unfold constitutiveRemainder
    rw [hsm, hadd, hsm, hone, hadd, hsm, hX, hsm, hZ]
  rw [← det_conj hP, conj_comb]
  simp only [det, smulM, addM, M2.one, toRat, X, Z]
  grind

/-- **6. All six `Obelisk/Primitives.lean` invariants emerge from `constitutiveRemainder`.** -/
theorem constitutive_primitives_emerge (F : DistinctionFrame) {Θ : Type}
    (p : Pt Rat Θ) (x z : Rat) (hv : Reads p x z) :
    4 * det (constitutiveRemainder F p.h x z) = (1 - p.h) * (1 - p.h) - p.r * p.r ∧
    (p.r = 0 → (p = apex p.θ ↔ p.h = 1)) ∧
    (InInterior p ↔ 0 ≤ p.h ∧ (remainderAt p x z).PosDef) ∧
    (OnLateralInterface p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ (remainderAt p x z).det = 0 ∧
      ¬ (remainderAt p x z).IsZero) ∧
    (IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (remainderAt p x z).det ≤ 0) ∧
    (InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ (remainderAt p x z).PSD) ∧
    (IsCell p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (remainderAt p x z).det ≤ 0 ∧ StateOK x z) := by
  refine ⟨?_, ?_, interior_iff p x z hv, interface_iff p x z hv, exterior_iff p x z hv,
    inCone_iff p x z hv, isCell_iff p x z hv⟩
  · rw [constitutive_four_det, hv.2]
  · intro r0
    constructor
    · intro hp; rw [hp]; rfl
    · intro hh
      cases p; simp only [apex, Pt.mk.injEq] at r0 hh ⊢
      exact ⟨r0, trivial, hh⟩

end DistinctionFrame

/-! ## Otherness, unique `Q₈` selection, order-4 signed turns, & triality -/

section QuantumAndSandwich

open ObeliskV6.Cocycles.Z2xZ2

theorem otherness_eq_chiB (a b : G) :
    chiB a b = true ↔ a ≠ Cocycles.Z2xZ2.zero ∧ b ≠ Cocycles.Z2xZ2.zero ∧ a ≠ b := by
  obtain ⟨_|_, _|_⟩ := a <;> obtain ⟨_|_, _|_⟩ := b <;> decide

theorem chiB_recovers_neutral (a : G) :
    a = Cocycles.Z2xZ2.zero ↔ ∀ b, chiB a b = false := by
  constructor
  · rintro rfl b; rfl
  · intro h
    have hx := h gX
    have hz := h gZ
    obtain ⟨_|_, _|_⟩ := a <;> first | rfl | exact False.elim (by contradiction)

theorem chiB_recovers_fusion (a b c : G) :
    c = add a b ↔ ∀ d, chiB c d = (chiB a d ^^ chiB b d) := by
  constructor
  · rintro rfl d
    obtain ⟨_|_, _|_⟩ := a <;> obtain ⟨_|_, _|_⟩ := b <;> obtain ⟨_|_, _|_⟩ := d <;> decide
  · intro h
    have hx := h gX
    have hz := h gZ
    obtain ⟨_|_, _|_⟩ := a <;> obtain ⟨_|_, _|_⟩ := b <;> obtain ⟨_|_, _|_⟩ := c <;>
      first | rfl | contradiction

/-- No nonzero charge is fixed by every refinement-preserving automorphism. -/
def NoPreferred (q : G → Bool) : Prop :=
  ∀ a, a ≠ Cocycles.Z2xZ2.zero → ∃ g ∈ auts, autApply g a ≠ a ∧ ∀ b, q (autApply g b) = q b

private theorem row_alternative (r : Bool × Bool) :
    r = (true, true) ∨ ∃ a : G, a ≠ Cocycles.Z2xZ2.zero ∧ ∀ b, refine r b = true ↔ b = a := by
  obtain ⟨x, z⟩ := r
  cases x <;> cases z
  · refine Or.inr ⟨gXZ, by decide, ?_⟩; rintro ⟨(_|_), (_|_)⟩ <;> decide
  · refine Or.inr ⟨gZ, by decide, ?_⟩; rintro ⟨(_|_), (_|_)⟩ <;> decide
  · refine Or.inr ⟨gX, by decide, ?_⟩; rintro ⟨(_|_), (_|_)⟩ <;> decide
  · exact Or.inl rfl

/-- **7. `NoPreferred` uniquely forces the `Q₈` row (`qCone`).** -/
theorem noPreferred_forces_q8 (q : G → Bool) :
    (isRefinement q = true ∧ NoPreferred q) ↔ q = qCone := by
  constructor
  · rintro ⟨hq, move⟩
    have h0 : q Cocycles.Z2xZ2.zero = false := by
      simp only [isRefinement, allG, List.all_cons, List.all_nil, Bool.and_eq_true,
        beq_iff_eq] at hq
      have h : q Cocycles.Z2xZ2.zero =
          (q Cocycles.Z2xZ2.zero ^^ q Cocycles.Z2xZ2.zero ^^ false) := hq.1.1
      simpa using h
    have h := refinements_all q hq h0
    rcases row_alternative (q gX, q gZ) with e | ⟨a, ha, unique⟩
    · funext b
      rw [h b, e]
      rfl
    · obtain ⟨g, _, ne, keep⟩ := move a ha
      apply False.elim
      apply ne
      apply (unique _).mp
      rw [← h, keep a, h a]
      exact (unique a).mpr rfl
  · rintro rfl
    refine ⟨by decide, ?_⟩
    intro a ha
    refine ⟨(gZ, gXZ), by decide, ?_, ?_⟩
    · obtain ⟨x, z⟩ := a
      cases x <;> cases z <;> first | exact False.elim (ha rfl) | decide
    · rintro ⟨(_|_), (_|_)⟩ <;> rfl

abbrev Q8Signed := Bool × G
def q8Mul : Q8Signed → Q8Signed → Q8Signed := emul (beta (true, true))
def q8X : Q8Signed := (false, gX)
def q8Z : Q8Signed := (false, gZ)
def q8Neg (u : Q8Signed) : Q8Signed := (!u.1, u.2)

def PreservesQ8 (F : Q8Signed → Q8Signed) : Prop :=
  ∀ u v, F (q8Mul u v) = q8Mul (F u) (F v)

def q8Turn (b : Bool) (u : Q8Signed) : Q8Signed :=
  (u.1 ^^ (u.2.1 && (b ^^ u.2.2)), u.2.1, u.2.2 ^^ u.2.1)

theorem q8Turn_mul (b : Bool) : PreservesQ8 (q8Turn b) := by
  rintro ⟨s, z, x⟩ ⟨t, w, y⟩
  cases b <;> cases s <;> cases z <;> cases x <;> cases t <;> cases w <;> cases y <;> rfl

private theorem q8_ext_generators {F H : Q8Signed → Q8Signed}
    (hf : PreservesQ8 F) (hh : PreservesQ8 H) (hx : F q8X = H q8X) (hz : F q8Z = H q8Z) :
    F = H := by
  have pair {u v : Q8Signed} (hu : F u = H u) (hv : F v = H v) :
      F (q8Mul u v) = H (q8Mul u v) := by rw [hf, hh, hu, hv]
  have n := pair hx hx
  have y := pair hx hz
  funext u
  obtain ⟨s, z, x⟩ := u
  cases s <;> cases z <;> cases x
  · exact pair n n
  · exact hx
  · exact hz
  · exact y
  · exact n
  · exact pair n hx
  · exact pair n hz
  · exact pair n y

/-- **8. Signed exchange fixing `q8X` and moving `q8Z` forces order-4 quarter turns.** -/
theorem signed_turn_classified (F : Q8Signed → Q8Signed)
    (h : PreservesQ8 F) (hx : F q8X = q8X) (moves : (F q8Z).2 ≠ gZ) :
    (F q8Z = q8Mul q8X q8Z ∨ F q8Z = q8Neg (q8Mul q8X q8Z)) ∧
    F (F q8Z) = q8Neg q8Z ∧
    ∀ u, F (F (F (F u))) = u := by
  have himg : (F q8Z).2 = gXZ := by
    have e : q8Mul q8Z q8X = q8Mul (q8Mul q8X (q8Mul q8X q8X)) q8Z := rfl
    have k := congrArg F e
    rw [h, h, h, h, hx] at k
    generalize F q8Z = v at k moves ⊢
    obtain ⟨s, z, x⟩ := v
    cases s <;> cases z <;> cases x <;> first | rfl | exact False.elim (moves rfl) | cases k
  have eq : F = q8Turn (F q8Z).1 := by
    apply q8_ext_generators h (q8Turn_mul _)
    · rw [hx]; cases (F q8Z).1 <;> rfl
    · have htz : q8Turn (F q8Z).1 q8Z = ((F q8Z).1, gXZ) := by cases (F q8Z).1 <;> rfl
      rw [htz]
      exact Prod.ext rfl himg
  have horder4 : ∀ b u, q8Turn b (q8Turn b (q8Turn b (q8Turn b u))) = u := by
    intro b u; obtain ⟨s, z, x⟩ := u; cases b <;> cases s <;> cases z <;> cases x <;> rfl
  cases hb : (F q8Z).1 <;> rw [hb] at eq <;> rw [eq]
  · exact ⟨Or.inl rfl, rfl, horder4 false⟩
  · exact ⟨Or.inr rfl, rfl, horder4 true⟩

def q8Mirror (u : Q8Signed) : Q8Signed :=
  q8Turn false (u.1 ^^ u.2.2, u.2)

/-- Fixing only unsigned `q8X` allows an order-2 involution `q8Mirror`. -/
theorem unsigned_fix_counterexample :
    PreservesQ8 q8Mirror ∧ q8Mirror q8X = q8Neg q8X ∧ q8Mirror q8Z = q8Mul q8X q8Z ∧
    ∀ u, q8Mirror (q8Mirror u) = u := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · rintro ⟨s, z, x⟩ ⟨t, w, y⟩
    cases s <;> cases z <;> cases x <;> cases t <;> cases w <;> cases y <;> rfl
  · rintro ⟨s, z, x⟩
    cases s <;> cases z <;> cases x <;> rfl

/-- **9. Sandwich 3-cocycle, Magic Square frustration (`8 / 9`), and two-cell triality.** -/
theorem constitutive_triality_and_magic_square :
    (∀ a b c d : G1, xor (xor (xor (xor (omega1 b c d) (omega1 (add1 a b) c d))
      (omega1 a (add1 b c) d)) (omega1 a b (add1 c d))) (omega1 a b c) = false) ∧
    (xor (xor (sQuad1 nappe1 (false, gX)) (sQuad1 nappe1 (false, gZ)))
      (sQuad1 nappe1 (false, gXZ)) = true) ∧
    (∀ w : W2, addW2 (addW2 (J2 (J2 w)) (J2 w)) w = zeroW2) ∧
    (∀ w : W2, J2 (J2 (J2 w)) = w) :=
  ⟨omega1_cocycle, magic_square_parity_frustration.1, J2_triality, J2_cube⟩

end QuantumAndSandwich

/-! ## Matched control & tilted-frame ground witness -/

/-- **10. Matched negative control:** commuting swaps give a square pyramid rather than
the round region (`cone_not_pyramid` + `corner_not_state`). -/
theorem commuting_countermodel_is_square_pyramid :
    ∃ x z t : Rat, x * x + z * z = t * t ∧ x < t ∧ z < t :=
  ⟨3 / 5, 4 / 5, 1, by grind, by grind, by grind⟩

/-- Concrete non-standard tilted frame (`vIs = (1, 2)`, `vIsNot = (3, 1)`, `vBoth = (4, 3)`,
`vNeither = (-2, 1)`) avoiding all coordinate axes. -/
def tiltedFrame : DistinctionFrame where
  vIs := (1, 2)
  vIsNot := (3, 1)
  vBoth := (4, 3)
  vNeither := (-2, 1)
  S₁ := ⟨-1 / 5, 8 / 5, 3 / 5, 1 / 5⟩
  S₂ := ⟨7 / 5, -6 / 5, 4 / 5, -7 / 5⟩
  indep := by simp only [bracket]; grind
  both_ne_is := by simp only [bracket]; grind
  both_ne_isNot := by simp only [bracket]; grind
  neither_ne_both := by simp only [bracket]; grind
  det_S₁ := by simp only [det]; grind
  det_S₂ := by simp only [det]; grind
  S₁_swaps_is := by simp only [Sends]; grind
  S₁_swaps_isNot := by simp only [Sends]; grind
  S₁_fixes_both := by simp only [Sends]; grind
  S₁_fixes_neither := by simp only [Sends]; grind
  S₂_fixes_is := by simp only [Sends]; grind
  S₂_fixes_isNot := by simp only [Sends]; grind
  S₂_swaps_both := by simp only [Sends]; grind
  S₂_swaps_neither := by simp only [Sends]; grind

/-- **Kernel-checked ground witness on the tilted frame** (discharging `sat --bridges --check`). -/
theorem constitutive_distinctions_witness :
    (bracket tiltedFrame.vIs tiltedFrame.vBoth * bracket tiltedFrame.vIsNot tiltedFrame.vNeither +
      bracket tiltedFrame.vIs tiltedFrame.vNeither * bracket tiltedFrame.vIsNot tiltedFrame.vBoth = 0) ∧
    (tiltedFrame.S₁.mul tiltedFrame.S₂ = (tiltedFrame.S₂.mul tiltedFrame.S₁).neg) ∧
    (4 * det (tiltedFrame.constitutiveRemainder (1 / 2) (3 / 10) (4 / 10)) = 0) ∧
    ((isRefinement qCone = true ∧ NoPreferred qCone)) :=
  ⟨tiltedFrame.neither_harmonic_forced,
   tiltedFrame.arbitrary_lifts_anticommute,
   by have h := tiltedFrame.constitutive_four_det (1 / 2) (3 / 10) (4 / 10); grind,
   (noPreferred_forces_q8 qCone).mpr rfl⟩

end ObeliskV6.Bridges.ConstitutiveDistinctions
