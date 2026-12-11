import Mathlib

/-!
# Exact finite sign laws for Clifford retention

CLASSICAL / JOIN. The sign cube carries the Walsh transform of the doubled
Clifford observables. This file is independent of matrix dimensions and entropy
conventions. It proves both directions of finite moment realizability, the
first-degree forgetting bound (including signed anisotropic coefficients),
convolution, the collision/Parseval identity, and elementary parity constraints.

Compiled in Lean 4.36.0. No new axiom or proof placeholder.
-/

namespace Obelisk.Substrate.CliffordSign

open scoped BigOperators

noncomputable section

abbrev Mask (d : Nat) := Fin d → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1
def zeroMask (d : Nat) : Mask d := fun _ => false
def fullMask (d : Nat) : Mask d := fun _ => true
def singletonMask {d : Nat} (i : Fin d) : Mask d := fun j => decide (j = i)
def xorMask {d : Nat} (a b : Mask d) : Mask d := fun i => xor (a i) (b i)
def chi {d : Nat} (a s : Mask d) : ℝ :=
  ∏ i, if a i then sign (s i) else 1

def scale (d : Nat) : ℝ := 2 ^ d

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem scale_pos (d : Nat) : 0 < scale d := by
  unfold scale
  positivity

theorem sign_mul (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem sign_le_one (a : Bool) : sign a ≤ 1 := by
  cases a <;> norm_num [sign]

theorem neg_one_le_sign (a : Bool) : -1 ≤ sign a := by
  cases a <;> norm_num [sign]

theorem xor_self {d : Nat} (s : Mask d) : xorMask s s = zeroMask d := by
  funext i
  change xor (s i) (s i) = false
  cases s i <;> rfl

theorem xor_cancel {d : Nat} (a b : Mask d) :
    xorMask a (xorMask a b) = b := by
  funext i
  change xor (a i) (xor (a i) (b i)) = b i
  cases a i <;> cases b i <;> rfl

theorem xor_eq_zero_iff {d : Nat} (a b : Mask d) :
    xorMask a b = zeroMask d ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change xor (a i) (b i) = false at hi
    cases ha : a i <;> cases hb : b i <;> simp_all
  · rintro rfl
    exact xor_self a

def xorEquiv {d : Nat} (s : Mask d) : Mask d ≃ Mask d where
  toFun := xorMask s
  invFun := xorMask s
  left_inv := xor_cancel s
  right_inv := xor_cancel s

@[simp] theorem singleton_self {d : Nat} (i : Fin d) :
    singletonMask i i = true := by simp [singletonMask]

theorem singleton_ne_zero {d : Nat} (i : Fin d) :
    singletonMask i ≠ zeroMask d := by
  intro h
  have hh := congrFun h i
  simp [singletonMask, zeroMask] at hh

theorem singleton_injective (d : Nat) :
    Function.Injective (singletonMask (d := d)) := by
  intro i j h
  have hh := congrFun h i
  simpa [singletonMask] using hh.symm

@[simp] theorem chi_zero {d : Nat} (s : Mask d) :
    chi (zeroMask d) s = 1 := by simp [chi, zeroMask]

@[simp] theorem chi_at_zero {d : Nat} (a : Mask d) :
    chi a (zeroMask d) = 1 := by
  unfold chi
  apply Finset.prod_eq_one
  intro i _
  cases a i <;> simp [zeroMask]

theorem chi_symm {d : Nat} (a s : Mask d) : chi a s = chi s a := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases s i <;> simp [sign]

theorem chi_xor {d : Nat} (a s t : Mask d) :
    chi a (xorMask s t) = chi a s * chi a t := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : a i <;> simp [xorMask, sign_mul]

@[simp] theorem chi_single {d : Nat} (i : Fin d) (s : Mask d) :
    chi (singletonMask i) s = sign (s i) := by
  classical
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp [singletonMask]
  · intro j _ hj
    simp [singletonMask, hj]
  · simp

theorem chi_square {d : Nat} (a s : Mask d) : chi a s * chi a s = 1 := by
  rw [← chi_xor, xor_self, chi_at_zero]

theorem chi_bounds {d : Nat} (a s : Mask d) : -1 ≤ chi a s ∧ chi a s ≤ 1 := by
  have h := chi_square a s
  constructor <;> nlinarith

theorem chi_cons_right {d : Nat} (a : Mask (d + 1)) (b : Bool) (s : Mask d) :
    chi a (Fin.cons b s) =
      (if a 0 then sign b else 1) * chi (Fin.tail a) s := by
  unfold chi
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
  rfl

/-- Sum over a finite sign cube by its leading bit. Works for matrix sums too. -/
theorem sum_masks_succ {A : Type*} [AddCommMonoid A] {d : Nat}
    (f : Mask (d + 1) → A) :
    (∑ s, f s) = (∑ s : Mask d, f (Fin.cons false s)) +
      ∑ s : Mask d, f (Fin.cons true s) := by
  classical
  calc
    _ = ∑ p : Bool × Mask d, f (Fin.cons p.1 p.2) := by
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).symm
      intro s
      exact congrArg f (Fin.cons_self_tail s).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Walsh cancellation is the involution toggling a selected bit. -/
theorem sum_chi {d : Nat} (a : Mask d) :
    (∑ s, chi a s) = if a = zeroMask d then scale d else 0 := by
  classical
  by_cases h : a = zeroMask d
  · subst a
    simp [scale]
  · have hi : ∃ i, a i = true := by
      by_contra hn
      push Not at hn
      apply h
      funext i
      cases hh : a i
      · rfl
      · exact False.elim (hn i hh)
    obtain ⟨i, hi⟩ := hi
    have hsign : chi a (singletonMask i) = -1 := by
      rw [chi_symm, chi_single, hi, sign_true]
    have he :
        (∑ s : Mask d, chi a (xorMask (singletonMask i) s)) = ∑ s, chi a s :=
      Fintype.sum_equiv (xorEquiv (singletonMask i)) _ _ (fun _ => rfl)
    simp_rw [chi_xor, hsign, neg_one_mul, Finset.sum_neg_distrib] at he
    simp [h]
    linarith

theorem orthogonal {d : Nat} (s t : Mask d) :
    (∑ a, chi a s * chi a t) = if s = t then scale d else 0 := by
  classical
  calc
    _ = ∑ a, chi (xorMask s t) a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← chi_xor, chi_symm a]
    _ = _ := by rw [sum_chi]; simp [xor_eq_zero_iff]

/-- Module-valued Walsh inversion. This will be applied to actual matrix
projections, not just to scalar probability tables. -/
theorem walsh_inversion {d : Nat} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Mask d → E) (s : Mask d) :
    (scale d)⁻¹ • (∑ a, chi a s • (∑ t, chi a t • f t)) = f s := by
  classical
  have hsum :
      (∑ a, chi a s • (∑ t, chi a t • f t)) =
        ∑ t, (∑ a, chi a t * chi a s) • f t := by
    calc
      _ = ∑ a, ∑ t, (chi a t * chi a s) • f t := by
        simp_rw [Finset.smul_sum, smul_smul, mul_comm]
      _ = ∑ t, ∑ a, (chi a t * chi a s) • f t := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_smul]
  rw [hsum]
  simp_rw [orthogonal]
  have hs :
      (∑ t, (if t = s then scale d else 0) • f t) = scale d • f s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  rw [hs, smul_smul, inv_mul_cancel₀ (ne_of_gt (scale_pos d)), one_smul]

def moment {d : Nat} (mass : Mask d → ℝ) (a : Mask d) : ℝ :=
  ∑ s, chi a s * mass s

def inverse {d : Nat} (c : Mask d → ℝ) (s : Mask d) : ℝ :=
  (scale d)⁻¹ * ∑ a, chi a s * c a

theorem inverse_moment {d : Nat} (mass : Mask d → ℝ) (s : Mask d) :
    inverse (moment mass) s = mass s := by
  simpa only [inverse, moment, smul_eq_mul] using walsh_inversion mass s

theorem moment_inverse {d : Nat} (c : Mask d → ℝ) (a : Mask d) :
    moment (inverse c) a = c a := by
  calc
    _ = (scale d)⁻¹ * ∑ s, chi s a * (∑ b, chi s b * c b) := by
      unfold moment inverse
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [chi_symm a s]
      have h : (∑ b, chi b s * c b) = ∑ b, chi s b * c b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [chi_symm b s]
      rw [h]
      ring
    _ = _ := by
      simpa only [smul_eq_mul] using walsh_inversion c a

structure Law (d : Nat) where
  mass : Mask d → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

namespace Law

variable {d : Nat} (μ : Law d)

@[simp] theorem moment_zero : moment μ.mass (zeroMask d) = 1 := by
  simp [moment, μ.total]

theorem moment_bounds (a : Mask d) : -1 ≤ moment μ.mass a ∧ moment μ.mass a ≤ 1 := by
  have hlo : (∑ s, -1 * μ.mass s) ≤ moment μ.mass a :=
    Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_right (chi_bounds a s).1 (μ.nonneg s))
  have hhi : moment μ.mass a ≤ ∑ s, 1 * μ.mass s :=
    Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_right (chi_bounds a s).2 (μ.nonneg s))
  simpa [Finset.sum_neg_distrib, μ.total] using And.intro hlo hhi

end Law

/-- Necessary AND sufficient positivity of the full moment table. -/
theorem exists_law_iff {d : Nat} (c : Mask d → ℝ) :
    (∃ μ : Law d, ∀ a, moment μ.mass a = c a) ↔
      c (zeroMask d) = 1 ∧ ∀ s, 0 ≤ inverse c s := by
  constructor
  · rintro ⟨μ,hμ⟩
    have he : moment μ.mass = c := funext hμ
    refine ⟨?_, ?_⟩
    · rw [← he, μ.moment_zero]
    · intro s
      rw [← he, inverse_moment]
      exact μ.nonneg s
  · rintro ⟨h0,hpos⟩
    have htot : ∑ s, inverse c s = 1 := by
      have h := moment_inverse c (zeroMask d)
      simpa [moment, h0] using h
    exact ⟨⟨inverse c,hpos,htot⟩, moment_inverse c⟩

/-- The table for a channel which retains only the neutral and singleton words. -/
def firstTable {d : Nat} (v : Fin d → ℝ) (a : Mask d) : ℝ :=
  (if a = zeroMask d then 1 else 0) +
    ∑ i, if a = singletonMask i then v i else 0

@[simp] theorem firstTable_zero {d : Nat} (v : Fin d → ℝ) :
    firstTable v (zeroMask d) = 1 := by
  classical
  unfold firstTable
  simp [Ne.symm (singleton_ne_zero _)]

theorem firstTable_single {d : Nat} (v : Fin d → ℝ) (i : Fin d) :
    firstTable v (singletonMask i) = v i := by
  classical
  unfold firstTable
  simp only [singleton_ne_zero i, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hn : singletonMask i ≠ singletonMask j := by
      intro h
      exact hji ((singleton_injective d h).symm)
    simp [hn]
  · simp

def Higher {d : Nat} (a : Mask d) : Prop :=
  a ≠ zeroMask d ∧ ∀ i, a ≠ singletonMask i

theorem firstTable_higher {d : Nat} (v : Fin d → ℝ) (a : Mask d) (h : Higher a) :
    firstTable v a = 0 := by
  simp [firstTable,h.1,h.2]

theorem inverse_firstTable {d : Nat} (v : Fin d → ℝ) (s : Mask d) :
    inverse (firstTable v) s =
      (scale d)⁻¹ * (1 + ∑ i, sign (s i) * v i) := by
  classical
  unfold inverse firstTable
  congr 1
  simp_rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have h0 : (∑ a : Mask d, chi a s * (if a = zeroMask d then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (zeroMask d)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [h0]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (singletonMask i)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem linear_density_nonneg_iff {d : Nat} (v : Fin d → ℝ) :
    (∀ s : Mask d, 0 ≤ 1 + ∑ i, sign (s i) * v i) ↔
      (∑ i, |v i|) ≤ 1 := by
  classical
  constructor
  · intro h
    let s : Mask d := fun i => decide (0 ≤ v i)
    have hs : ∀ i, sign (s i) * v i = -|v i| := by
      intro i
      by_cases hi : 0 ≤ v i
      · simp [s,sign,hi,abs_of_nonneg hi]
      · simp [s,sign,hi,abs_of_neg (lt_of_not_ge hi)]
    have hh := h s
    simp_rw [hs, Finset.sum_neg_distrib] at hh
    linarith
  · intro h s
    have hh : (∑ i, -|v i|) ≤ ∑ i, sign (s i) * v i := by
      apply Finset.sum_le_sum
      intro i _
      cases hs : s i
      · simpa [hs] using neg_abs_le (v i)
      · simp only [sign_true, neg_one_mul]
        linarith [le_abs_self (v i)]
    rw [Finset.sum_neg_distrib] at hh
    linarith

/-- Exact signed first-order forgetting threshold; no dimension-dependent
approximation or assumption that the coefficients have the same sign. -/
theorem exists_first_order_law_iff {d : Nat} (v : Fin d → ℝ) :
    (∃ μ : Law d, ∀ a, moment μ.mass a = firstTable v a) ↔
      (∑ i, |v i|) ≤ 1 := by
  rw [exists_law_iff, firstTable_zero]
  simp only [true_and]
  simp_rw [inverse_firstTable]
  have hp : 0 < (scale d)⁻¹ := inv_pos.mpr (scale_pos d)
  simp_rw [mul_nonneg_iff_of_pos_left hp]
  exact linear_density_nonneg_iff v

/-- Equivalent statement using exactly the data actually tested in a retention
problem, rather than prescribing the full table in advance. -/
theorem first_order_forgetting_iff {d : Nat} (v : Fin d → ℝ) :
    (∃ μ : Law d,
      (∀ i, moment μ.mass (singletonMask i) = v i) ∧
      (∀ a, Higher a → moment μ.mass a = 0)) ↔
      (∑ i, |v i|) ≤ 1 := by
  rw [← exists_first_order_law_iff v]
  constructor
  · rintro ⟨μ,hs,hh⟩
    refine ⟨μ, fun a => ?_⟩
    by_cases h0 : a = zeroMask d
    · subst a
      rw [μ.moment_zero, firstTable_zero]
    · by_cases hi : ∃ i, a = singletonMask i
      · obtain ⟨i,rfl⟩ := hi
        rw [hs, firstTable_single]
      · have hH : Higher a := ⟨h0, fun i h => hi ⟨i,h⟩⟩
        rw [hh a hH, firstTable_higher v a hH]
  · rintro ⟨μ,hμ⟩
    exact ⟨μ, fun i => (hμ _).trans (firstTable_single v i),
      fun a h => (hμ a).trans (firstTable_higher v a h)⟩

/-- The exact obstruction to erasing everything above degree one while fixing
every contrast direction, expressed at the probability-table level. -/
theorem no_lossless_first_order {d : Nat} (hd : 2 ≤ d)
    (μ : Law d) (hfix : ∀ i, moment μ.mass (singletonMask i) = 1)
    (herase : ∀ a, Higher a → moment μ.mass a = 0) : False := by
  have h := (first_order_forgetting_iff (fun _ : Fin d => 1)).mp ⟨μ,hfix,herase⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp at h
  linarith

/-- The distribution of the XOR of two independent masks. -/
def convolutionMass {d : Nat} (μ ν : Mask d → ℝ) (s : Mask d) : ℝ :=
  ∑ a, ∑ b, if xorMask a b = s then μ a * ν b else 0

theorem convolution_expect {d : Nat} (μ ν f : Mask d → ℝ) :
    (∑ s, f s * convolutionMass μ ν s) =
      ∑ a, ∑ b, f (xorMask a b) * (μ a * ν b) := by
  classical
  unfold convolutionMass
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ a, ∑ s, ∑ b, f s *
        (if xorMask a b = s then μ a * ν b else 0) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ s, f s *
        (if xorMask a b = s then μ a * ν b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single (xorMask a b)]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp

def convolution {d : Nat} (μ ν : Law d) : Law d where
  mass := convolutionMass μ.mass ν.mass
  nonneg s := by
    unfold convolutionMass
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact mul_nonneg (μ.nonneg a) (ν.nonneg b)
      · exact le_rfl
  total := by
    have h := convolution_expect μ.mass ν.mass (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    simp [← Finset.mul_sum, μ.total, ν.total]

theorem moment_convolution {d : Nat} (μ ν : Law d) (a : Mask d) :
    moment (convolution μ ν).mass a = moment μ.mass a * moment ν.mass a := by
  unfold moment
  change (∑ s, chi a s * convolutionMass μ.mass ν.mass s) = _
  rw [convolution_expect]
  simp_rw [chi_xor]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Parseval, with the exact factor needed for the collision-information bound. -/
theorem parseval {d : Nat} (mass : Mask d → ℝ) :
    (∑ a, (moment mass a)^2) = scale d * ∑ s, (mass s)^2 := by
  classical
  have hsum (s : Mask d) : (∑ a, chi a s * moment mass a) = scale d * mass s := by
    have h := inverse_moment mass s
    unfold inverse at h
    calc
      _ = scale d * ((scale d)⁻¹ * ∑ a, chi a s * moment mass a) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (scale_pos d)), one_mul]
      _ = _ := by rw [h]
  calc
    _ = ∑ a, ∑ s, (chi a s * moment mass a) * mass s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two]
      conv_lhs => arg 1; unfold moment
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ s, ∑ a, (chi a s * moment mass a) * mass s := Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, hsum, mul_assoc, ← pow_two, ← Finset.mul_sum]

/-- A second-order moment is forced by two retained first-order moments. -/
theorem pair_moment_lower {d : Nat} (μ : Law d) (i j : Fin d) :
    moment μ.mass (singletonMask i) + moment μ.mass (singletonMask j) - 1 ≤
      moment μ.mass (xorMask (singletonMask i) (singletonMask j)) := by
  have hpoint (s : Mask d) :
      chi (singletonMask i) s + chi (singletonMask j) s - 1 ≤
        chi (xorMask (singletonMask i) (singletonMask j)) s := by
    rw [chi_symm (xorMask _ _) s, chi_xor, chi_symm s (singletonMask i),
      chi_symm s (singletonMask j), chi_single, chi_single]
    cases s i <;> cases s j <;> norm_num [sign]
  have h := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Mask d))) =>
    mul_le_mul_of_nonneg_right (hpoint s) (μ.nonneg s))
  simp only [add_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, μ.total] at h
  exact h

/-- A finite LP formulation of the complete feasible coefficient region.
It is exactly a sign law, with erased coefficients and common first moment.
The polynomial / root-set specialization is a separate finite-LP step. -/
def degree {d : Nat} (a : Mask d) : Nat :=
  (Finset.univ.filter fun i => a i = true).card

def RetentionFeasible (d k : Nat) (p : ℝ) : Prop :=
  ∃ μ : Law d,
    (∀ i, moment μ.mass (singletonMask i) = p) ∧
    (∀ a, k < degree a → moment μ.mass a = 0)

end
end Obelisk.Substrate.CliffordSign
