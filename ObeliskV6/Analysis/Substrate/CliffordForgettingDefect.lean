import ObeliskV6.Analysis.Substrate.CliffordMultiplierChannel
import ObeliskV6.Analysis.Substrate.CliffordMemoryBound

/-!
# The forgetting defect of `E₁`, and the quantum memory bound

Mathlib (`ObeliskV6.Analysis.Substrate`). On the cube frame (`D = 2^d`), continuing
`CliffordMultiplierChannel` (the Choi spectrum of the first-order forgetting map `E₁`) and
`CliffordMemoryBound` (entropy of sign laws).

`E₁`'s normalized Choi matrix has eigenvalue `(1 + T(s)) / 4^d` on the doubled sign projection
`P_s` (`tr P_s = 2^d`, `T(s) = Σ_i sign s_i`). The distance used is the measured gap
`sup_Π tr (Π (A − B))` over orthogonal projections `Π` (`measuredGap`); for Hermitian `A`, `B` of
equal trace it is half their trace distance.

**Proved.**
* `negMass_closed`: the Choi negative spectral mass `E[(−1 − T)_+]` of `E₁` equals
  `((2m + 1) C(2m, m) / 4^m − 1) / 2` with `m = ⌊d/2⌋`, for even and odd `d`; through
  `absSum_closed` (`Σ_s |T(s)| = 2m C(2m, m)`, resp. `2(2m + 1) C(2m, m)`).
* `forgetting_defect`: over all CPTP maps `L` on the cube carrier, the least measured Choi gap
  from `E₁` is exactly `E[(−1 − T)_+]`. Lower bound: the negative-sector projection of `E₁`
  (`defect_lower`). Upper bound and attainment: the multiplier channel of the normalized
  positive-part law `μ*(s) ∝ (1 + T(s))_+` (`posChannel`, `defect_upper`).
* `memory_le`: a positive `C` on `α × β` with partial trace `1` over `β` satisfies
  `C ≤ |β| · 1` (the Lagrange identity `Σ_{b,b'} q(u_b − u_b') = 2m Σ q(u_b) − 2 q(Σ u_b)`).
* `quantum_memory_bound`: if `Λ = Dec ∘ Enc` passes through `Mat (Fin m)` (both CPTP) and
  `(1/D) tr (Γ_i Λ(Γ_i)) ≥ 1 − ε` for every generator (`0 ≤ ε ≤ 1`), then
  `log₂ m ≥ (d/2)(1 − h₂(ε/2))`. Each sign mass is at most `m²/2^d` (`memory_mass_le`), so the
  sign entropy is at least `d log 2 − 2 log m`, while retention caps it at `d h(ε/2)`.
* `quantum_memory_bound_opNorm`: the same from `‖Λ*(Γ_i) − Γ_i‖_op ≤ ε`, `Λ*` the Heisenberg dual
  (`transfer_ge_of_dual`).
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Obelisk.Substrate.CliffordCarrier.Cube
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

/-! ## The negative mass of the sign sum -/

/-- Flip every bit. -/
def flipAll (d : Nat) : Mask d ≃ Mask d where
  toFun s i := !s i
  invFun s i := !s i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem signSum_flipAll {d : Nat} (s : Mask d) : signSum (flipAll d s) = -signSum s := by
  unfold signSum flipAll
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [sign, h]

theorem signSum_int {d : Nat} (s : Mask d) :
    signSum s = (((d : ℤ) - 2 * degree s : ℤ) : ℝ) := by
  rw [signSum_eq]
  push_cast
  ring

theorem card_masks (d : Nat) : (Fintype.card (Mask d) : ℝ) = scale d := by
  simp [scale]

theorem sum_signSum (d : Nat) : (∑ s : Mask d, signSum s) = 0 := by
  have h : (∑ s : Mask d, signSum s) = ∑ s : Mask d, signSum (flipAll d s) :=
    ((flipAll d).sum_comp signSum).symm
  simp_rw [signSum_flipAll, Finset.sum_neg_distrib] at h
  linarith

/-- `E[(−1 − T)_+]` for the uniform sign sum `T`: the negative mass of `1 + T`. -/
def negMass (d : Nat) : ℝ := ∑ s : Mask d, (scale d)⁻¹ * max 0 (-1 - signSum s)

theorem negMass_nonneg (d : Nat) : 0 ≤ negMass d :=
  Finset.sum_nonneg fun s _ =>
    mul_nonneg (inv_nonneg.mpr (scale_pos d).le) (le_max_left _ _)

/-- `Σ_s |T(s)|`. -/
def absSum (d : Nat) : ℝ := ∑ s : Mask d, |signSum s|

/-- `#{s | T(s) = 0}`. -/
def zeroCount (d : Nat) : ℝ := ∑ s : Mask d, if signSum s = 0 then 1 else 0

private theorem abs_pair (k : ℤ) :
    |(1 : ℝ) + k| + |(-1 : ℝ) + k| = 2 * |(k : ℝ)| + 2 * (if (k : ℝ) = 0 then 1 else 0) := by
  rcases lt_trichotomy k 0 with h | h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith),
      ite_eq_right hk]
    ring
  · subst h
    norm_num
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_pos (by linarith),
      ite_eq_right hk]
    ring

theorem absSum_succ (d : Nat) : absSum (d + 1) = 2 * absSum d + 2 * zeroCount d := by
  unfold absSum zeroCount
  rw [sum_masks_succ]
  simp_rw [signSum_cons, sign_false, sign_true]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [signSum_int]
  exact abs_pair _

theorem zeroCount_even (m : Nat) : zeroCount (2 * m) = (Nat.centralBinom m : ℝ) := by
  classical
  unfold zeroCount
  have h : ∀ s : Mask (2 * m), (signSum s = 0) ↔ degree s = m := by
    intro s
    rw [signSum_eq]
    constructor
    · intro h
      have : ((2 * m : Nat) : ℝ) = 2 * degree s := by linarith
      have : 2 * m = 2 * degree s := by exact_mod_cast this
      omega
    · intro h
      rw [h]
      push_cast
      ring
  simp_rw [h]
  rw [Finset.sum_boole, card_degree_eq, Nat.centralBinom_eq_two_mul_choose]

theorem zeroCount_odd (m : Nat) : zeroCount (2 * m + 1) = 0 := by
  unfold zeroCount
  apply Finset.sum_eq_zero
  intro s _
  rw [ite_eq_right]
  rw [signSum_eq]
  intro h
  have : ((2 * m + 1 : Nat) : ℝ) = 2 * degree s := by linarith
  have : 2 * m + 1 = 2 * degree s := by exact_mod_cast this
  omega

theorem absSum_zero : absSum 0 = 0 := by
  simp [absSum, signSum]

/-- **Mean absolute sign sum.** `Σ_s |T(s)| = 2m · C(2m, m)` on `2m` bits and
`2 (2m + 1) · C(2m, m)` on `2m + 1` bits. -/
theorem absSum_closed (m : Nat) :
    absSum (2 * m) = 2 * m * (Nat.centralBinom m : ℝ) ∧
      absSum (2 * m + 1) = 2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by
  induction m with
  | zero =>
    refine ⟨by simpa using absSum_zero, ?_⟩
    rw [absSum_succ, zeroCount_even 0]
    simp [absSum_zero]
  | succ m ih =>
    have h2 : absSum (2 * (m + 1)) = 2 * ((m + 1 : Nat) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, absSum_succ, ih.2, zeroCount_odd]
      have hc := Nat.succ_mul_centralBinom_succ m
      have hc' : ((m + 1 : Nat) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
          2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by exact_mod_cast hc
      push_cast at hc' ⊢
      linarith
    refine ⟨h2, ?_⟩
    rw [absSum_succ, h2, zeroCount_even]
    push_cast
    ring

private theorem neg_part_pair (k : ℤ) :
    max 0 (-1 - (k : ℝ)) + max 0 ((k : ℝ) - 1) =
      |(k : ℝ)| - 1 + (if (k : ℝ) = 0 then 1 else 0) := by
  rcases lt_trichotomy k 0 with h | h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne
    rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith),
      ite_eq_right hk]
    ring
  · subst h
    norm_num
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_pos (by linarith),
      ite_eq_right hk]
    ring

theorem negMass_eq (d : Nat) :
    negMass d = (absSum d - scale d + zeroCount d) / (2 * scale d) := by
  have hflip : (∑ s : Mask d, max 0 (-1 - signSum s)) =
      ∑ s : Mask d, max 0 (signSum s - 1) := by
    rw [← (flipAll d).sum_comp]
    apply Finset.sum_congr rfl
    intro s _
    rw [signSum_flipAll]
    ring_nf
  have hpair : (∑ s : Mask d, max 0 (-1 - signSum s)) + ∑ s : Mask d, max 0 (signSum s - 1) =
      absSum d - scale d + zeroCount d := by
    rw [← Finset.sum_add_distrib]
    unfold absSum zeroCount
    have hone : scale d = ∑ _s : Mask d, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_masks]
    rw [hone, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [signSum_int]
    exact neg_part_pair _
  unfold negMass
  rw [← Finset.mul_sum]
  have hs := scale_pos d
  field_simp
  linarith

/-- **The negative mass in closed form.** With `m = ⌊d/2⌋`,
`E[(−1 − T)_+] = ((2m + 1) · C(2m, m) / 4^m − 1) / 2`, for even and odd `d` alike. -/
theorem negMass_closed (d : Nat) :
    negMass d =
      (((2 * (d / 2) + 1 : Nat) : ℝ) * (Nat.centralBinom (d / 2) : ℝ) / 4 ^ (d / 2) - 1) / 2 := by
  rw [negMass_eq]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' d
  · have hm : 2 * m / 2 = m := by omega
    rw [hm, (absSum_closed m).1, zeroCount_even, scale]
    have h4 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    rw [h4]
    have : (0 : ℝ) < 4 ^ m := by positivity
    field_simp
    push_cast
    ring
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm, (absSum_closed m).2, zeroCount_odd, scale]
    have h4 : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4]
    have : (0 : ℝ) < 4 ^ m := by positivity
    field_simp
    push_cast
    ring

/-! ## Projections and their traces against positive matrices -/

section Proj

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An orthogonal projection. -/
def IsProj (E : Mat κ) : Prop := Eᴴ = E ∧ E * E = E

theorem IsProj.compl {E : Mat κ} (h : IsProj E) : IsProj (1 - E) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, h.1], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, h.2, one_mul, mul_one, one_mul]
  abel

theorem IsProj.zero : IsProj (0 : Mat κ) := ⟨by simp, by simp⟩

theorem tr_proj_mul_nonneg {E A : Mat κ} (hE : IsProj E) (hA : A.PosSemidef) :
    0 ≤ tr (E * A) := by
  have h := hA.conjTranspose_mul_mul_same E
  rw [hE.1] at h
  have h' := tr_nonneg_of_psd h
  rwa [tr_mul_cycle, hE.2] at h'

theorem tr_proj_mul_le {E A : Mat κ} (hE : IsProj E) (hA : A.PosSemidef) :
    tr (E * A) ≤ tr A := by
  have h := tr_proj_mul_nonneg hE.compl hA
  rw [sub_mul, one_mul, tr_sub] at h
  linarith

/-- The measured (Helstrom) gap `sup_Π tr (Π (A − B))` over orthogonal projections `Π`. For
Hermitian `A`, `B` of equal trace this is half the trace distance; it is the largest bias a
single two-outcome measurement has between them. -/
def measuredGap (A B : Mat κ) : ℝ := sSup ((fun E => tr (E * (A - B))) '' {E | IsProj E})

theorem le_measuredGap {A B E : Mat κ} (hE : IsProj E) {c : ℝ}
    (hc : ∀ Q : Mat κ, IsProj Q → tr (Q * (A - B)) ≤ c) :
    tr (E * (A - B)) ≤ measuredGap A B :=
  le_csSup ⟨c, by rintro _ ⟨Q, hQ, rfl⟩; exact hc Q hQ⟩ ⟨E, hE, rfl⟩

theorem measuredGap_le {A B : Mat κ} {c : ℝ}
    (hc : ∀ Q : Mat κ, IsProj Q → tr (Q * (A - B)) ≤ c) : measuredGap A B ≤ c :=
  csSup_le ⟨_, ⟨0, IsProj.zero, rfl⟩⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact hc Q hQ)

end Proj

/-! ## The doubled cube sign projections -/

section Cube

variable (d : Nat)

/-- The doubled cube sign projection `P_s`. -/
abbrev Pc (s : Mask d) : Mat (Index d × Index d) :=
  joint (doubled (balancedCube d) (balancedCube d)) s

theorem Pc_mul (s t : Mask d) : Pc d s * Pc d t = if s = t then Pc d s else 0 :=
  joint_mul _ s t (doubled_commute _ _) (doubled_square _ _)

theorem Pc_proj (s : Mask d) : IsProj (Pc d s) :=
  ⟨joint_hermitian _ s (doubled_commute _ _) (doubled_hermitian _ _), by
    rw [Pc_mul, ite_eq_left rfl]⟩

theorem Pc_psd (s : Mask d) : (Pc d s).PosSemidef :=
  joint_psd _ s (doubled_commute _ _) (doubled_square _ _) (doubled_hermitian _ _)

theorem card_index_real : (Fintype.card (Index d) : ℝ) = scale d := by
  rw [index_card]
  simp [scale]

theorem tr_Pc (s : Mask d) : tr (Pc d s) = scale d := by
  rw [tr_joint_doubled _ _ (cube_wordTraceless d), card_index_real]
  have := scale_pos d
  field_simp

/-- A real spectral combination `Σ_s a_s P_s`. -/
def spec (a : Mask d → ℝ) : Mat (Index d × Index d) := ∑ s, a s • Pc d s

theorem spec_mul_Pc (a : Mask d → ℝ) (t : Mask d) : spec d a * Pc d t = a t • Pc d t := by
  classical
  unfold spec
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, Pc_mul]
  rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
  simp

theorem spec_mul (a b : Mask d → ℝ) : spec d a * spec d b = spec d (fun s => a s * b s) := by
  have h : spec d a * spec d b = ∑ t, spec d a * (b t • Pc d t) := Finset.mul_sum _ _ _
  rw [h]
  unfold spec
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_smul_comm, ← spec, spec_mul_Pc, smul_smul, mul_comm]

theorem spec_hermitian (a : Mask d → ℝ) : (spec d a)ᴴ = spec d a := by
  unfold spec
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [conjTranspose_smul, star_trivial, (Pc_proj d s).1]

theorem tr_mul_spec (Q : Mat (Index d × Index d)) (a : Mask d → ℝ) :
    tr (Q * spec d a) = ∑ s, a s * tr (Q * Pc d s) := by
  unfold spec
  rw [Finset.mul_sum, tr_sum]
  simp_rw [mul_smul_comm, tr_smul]

theorem eq_spec_of_mul (X : Mat (Index d × Index d)) (a : Mask d → ℝ)
    (h : ∀ s, X * Pc d s = a s • Pc d s) : X = spec d a := by
  rw [← mul_one X, ← joint_total (doubled (balancedCube d) (balancedCube d)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => h s

/-! ## The Choi matrix of `E₁` and of the multiplier channels on the cube -/

/-- The normalized Choi matrix of the first-order forgetting map `E₁` on the cube. -/
abbrev J₁ : Mat (Index d × Index d) := normalizedChoi (firstMap (balancedCube d) (balancedCube d))

/-- The Choi eigenvalue of `E₁` on `P_s`: `(1 + T(s)) / 4^d`. -/
def lam (s : Mask d) : ℝ := (scale d)⁻¹ * ((scale d)⁻¹ * (1 + signSum s))

theorem J₁_eq : J₁ d = spec d (lam d) := by
  apply eq_spec_of_mul
  intro s
  rw [firstMap_eigen, card_index_real]
  congr 1
  unfold lam signSum
  have := scale_pos d
  field_simp

theorem multiplier_choi_eq (μ : Law d) :
    normalizedChoi (multiplier (balancedCube d) (balancedCube d) μ) =
      spec d (fun s => (scale d)⁻¹ * μ.mass s) := by
  rw [normalizedChoi, multiplier, rawChoi_fromChoi, multiplierChoi, card_index_real,
    div_self (scale_pos d).ne', one_smul, spec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_smul]

/-- **The Choi negative spectral mass of `E₁` is `E[(−1 − T)_+]`.** Summing the negative parts of
the eigenvalues with their multiplicities `tr P_s = 2^d`. -/
theorem negMass_spectral : negMass d = ∑ s, max 0 (-lam d s) * tr (Pc d s) := by
  unfold negMass
  apply Finset.sum_congr rfl
  intro s _
  rw [tr_Pc, lam]
  have hs := scale_pos d
  rw [show -((scale d)⁻¹ * ((scale d)⁻¹ * (1 + signSum s))) =
      ((scale d)⁻¹ * (scale d)⁻¹) * (-1 - signSum s) by ring]
  have hS : 0 < (scale d)⁻¹ * (scale d)⁻¹ := by positivity
  rcases le_total 0 (-1 - signSum s) with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonneg hS.le h)]
    field_simp
  · rw [max_eq_left h, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hS.le h)]
    simp

/-! ## The lower bound: every CPTP channel is at least `E[(−1 − T)_+]` from `E₁` -/

/-- The projection onto the negative sectors of `E₁`'s Choi matrix. -/
def negIndicator (s : Mask d) : ℝ := if 1 + signSum s < 0 then 1 else 0

theorem negProj_proj : IsProj (spec d (negIndicator d)) := by
  refine ⟨spec_hermitian d _, ?_⟩
  rw [spec_mul]
  congr 1
  funext s
  unfold negIndicator
  split_ifs <;> norm_num

theorem tr_negProj_J₁ : tr (spec d (negIndicator d) * J₁ d) = -negMass d := by
  rw [J₁_eq, spec_mul, negMass_spectral, ← Finset.sum_neg_distrib]
  unfold spec
  rw [tr_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [tr_smul]
  unfold negIndicator lam
  dsimp only
  have hs := scale_pos d
  split_ifs with h
  · rw [max_eq_right]
    · ring
    · have : (scale d)⁻¹ * ((scale d)⁻¹ * (1 + signSum s)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) h)
      linarith
  · rw [max_eq_left]
    · ring
    · push Not at h
      have : 0 ≤ (scale d)⁻¹ * ((scale d)⁻¹ * (1 + signSum s)) := by positivity
      linarith

/-- **Lower bound.** For every CPTP map `L` on the cube carrier, the negative-sector projection
of `E₁`'s Choi matrix detects `L`'s Choi matrix with bias at least `E[(−1 − T)_+]`. -/
theorem defect_lower (L : ChannelMap (Index d)) (hL : CPTP L) :
    negMass d ≤ tr (spec d (negIndicator d) * (normalizedChoi L - J₁ d)) := by
  rw [mul_sub, tr_sub, tr_negProj_J₁]
  have := tr_proj_mul_nonneg (negProj_proj d) (normalizedChoi_psd L hL.1)
  linarith

/-- Every projection's bias against `E₁` is bounded, by `1 + Σ_s |λ_s| tr P_s`. -/
theorem gap_bounded (L : ChannelMap (Index d)) (hL : CPTP L) (Q : Mat (Index d × Index d))
    (hQ : IsProj Q) :
    tr (Q * (normalizedChoi L - J₁ d)) ≤ 1 + ∑ s, |lam d s| * tr (Pc d s) := by
  rw [mul_sub, tr_sub, J₁_eq, tr_mul_spec]
  have h1 : tr (Q * normalizedChoi L) ≤ 1 := by
    have := tr_proj_mul_le hQ (normalizedChoi_psd L hL.1)
    rwa [normalizedChoi_trace L hL.2] at this
  have h2 : -(∑ s, lam d s * tr (Q * Pc d s)) ≤ ∑ s, |lam d s| * tr (Pc d s) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro s _
    have h0 := tr_proj_mul_nonneg hQ (Pc_psd d s)
    have hle := tr_proj_mul_le hQ (Pc_psd d s)
    have habs := neg_abs_le (lam d s)
    nlinarith [abs_nonneg (lam d s)]
  linarith

theorem defect_lower_gap (L : ChannelMap (Index d)) (hL : CPTP L) :
    negMass d ≤ measuredGap (normalizedChoi L) (J₁ d) :=
  (defect_lower d L hL).trans (le_measuredGap (negProj_proj d) (gap_bounded d L hL))

/-! ## The upper bound: the normalized positive-part sign law -/

theorem sum_pos_part : (∑ s : Mask d, (scale d)⁻¹ * max 0 (1 + signSum s)) = 1 + negMass d := by
  unfold negMass
  have hpt : ∀ s : Mask d, (scale d)⁻¹ * max 0 (1 + signSum s) =
      (scale d)⁻¹ * (1 + signSum s) + (scale d)⁻¹ * max 0 (-1 - signSum s) := by
    intro s
    rw [← mul_add]
    congr 1
    rcases le_total 0 (1 + signSum s) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, sum_signSum, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_masks,
    inv_mul_cancel₀ (scale_pos d).ne']

/-- The positive part of `E₁`'s quasi-law, normalized: `μ*(s) ∝ (1 + T(s))_+`. -/
def posLaw : Law d where
  mass s := (scale d)⁻¹ * max 0 (1 + signSum s) / (1 + negMass d)
  nonneg s := by
    have := scale_pos d
    have := negMass_nonneg d
    positivity
  total := by
    rw [← Finset.sum_div, sum_pos_part]
    have := negMass_nonneg d
    field_simp

/-- The normalized positive-part sign-mask channel `L* = Λ_{μ*}`. -/
abbrev posChannel : ChannelMap (Index d) := multiplier (balancedCube d) (balancedCube d) (posLaw d)

theorem posChannel_cptp : CPTP (posChannel d) :=
  multiplier_cptp _ _ (cube_wordTraceless d) _

/-- **Upper bound.** No projection distinguishes `L*` from `E₁` with bias above
`E[(−1 − T)_+]`. -/
theorem defect_upper (Q : Mat (Index d × Index d)) (hQ : IsProj Q) :
    tr (Q * (normalizedChoi (posChannel d) - J₁ d)) ≤ negMass d := by
  rw [multiplier_choi_eq, J₁_eq, mul_sub, tr_sub, tr_mul_spec, tr_mul_spec,
    ← Finset.sum_sub_distrib]
  unfold negMass
  apply Finset.sum_le_sum
  intro s _
  have h0 := tr_proj_mul_nonneg hQ (Pc_psd d s)
  have hle := tr_proj_mul_le hQ (Pc_psd d s)
  rw [tr_Pc] at hle
  have hs := scale_pos d
  have hn := negMass_nonneg d
  rw [← sub_mul]
  simp only [posLaw, lam]
  set x := tr (Q * Pc d s)
  set S := scale d
  rcases le_total 0 (1 + signSum s) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    have hc : S⁻¹ * (S⁻¹ * (1 + signSum s) / (1 + negMass d)) - S⁻¹ * (S⁻¹ * (1 + signSum s)) ≤ 0 := by
      have h1 : S⁻¹ * (1 + signSum s) / (1 + negMass d) ≤ S⁻¹ * (1 + signSum s) :=
        div_le_self (by positivity) (by linarith)
      have : 0 < S⁻¹ := by positivity
      nlinarith
    nlinarith
  · rw [max_eq_left h, max_eq_right (by linarith)]
    have hx : S⁻¹ * x ≤ 1 := by
      rw [inv_mul_le_iff₀ hs]
      linarith
    have hneg : 0 ≤ -1 - signSum s := by linarith
    have : (S⁻¹ * (S⁻¹ * 0 / (1 + negMass d)) - S⁻¹ * (S⁻¹ * (1 + signSum s))) * x =
        (S⁻¹ * (-1 - signSum s)) * (S⁻¹ * x) := by ring
    rw [this]
    have : 0 ≤ S⁻¹ * (-1 - signSum s) := by positivity
    nlinarith

theorem defect_upper_gap : measuredGap (normalizedChoi (posChannel d)) (J₁ d) ≤ negMass d :=
  measuredGap_le (defect_upper d)

/-- **The forgetting defect of `E₁`, attained.** Over all CPTP maps `L` on the cube carrier, the
least measured Choi gap `sup_Π tr (Π (J_L − J_{E₁}))` is exactly the Choi negative spectral mass
`E[(−1 − T)_+] = ((2m + 1) C(2m, m) / 4^m − 1) / 2`, `m = ⌊d/2⌋`; it is attained by the
normalized positive-part sign-mask channel `L*`, and the negative-sector projection of `E₁`
witnesses the lower bound for every `L`. -/
theorem forgetting_defect :
    IsLeast {δ | ∃ L : ChannelMap (Index d), CPTP L ∧
        measuredGap (normalizedChoi L) (J₁ d) = δ} (negMass d) ∧
      negMass d = ∑ s, max 0 (-lam d s) * tr (Pc d s) ∧
      negMass d =
        (((2 * (d / 2) + 1 : Nat) : ℝ) * (Nat.centralBinom (d / 2) : ℝ) / 4 ^ (d / 2) - 1) / 2 := by
  refine ⟨⟨⟨posChannel d, posChannel_cptp d, ?_⟩, ?_⟩, negMass_spectral d, negMass_closed d⟩
  · exact le_antisymm (defect_upper_gap d) (defect_lower_gap d _ (posChannel_cptp d))
  · rintro δ ⟨L, hL, rfl⟩
    exact defect_lower_gap d L hL

end Cube

/-! ## Channels through an `m`-dimensional quantum memory -/

section Memory

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Apply `L : Mat α → Mat β` to every reference block. -/
def hAmplify {κ : Type} (L : Mat α →ₗ[ℂ] Mat β) (A : Mat (κ × α)) : Mat (κ × β) :=
  Matrix.of fun p q => L (Matrix.of fun i j => A (p.1, i) (q.1, j)) p.2 q.2

/-- A channel `Mat α → Mat β`: completely positive (on every finite reference) and trace
preserving. -/
structure HCPTP (L : Mat α →ₗ[ℂ] Mat β) : Prop where
  cp : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Mat (κ × α)),
    A.PosSemidef → (hAmplify L A).PosSemidef
  tp : ∀ A, (L A).trace = A.trace

theorem hAmplify_sub {κ : Type} (L : Mat α →ₗ[ℂ] Mat β) (A B : Mat (κ × α)) :
    hAmplify L (A - B) = hAmplify L A - hAmplify L B := by
  ext p q
  have : (Matrix.of fun i j => (A - B) (p.1, i) (q.1, j)) =
      (Matrix.of fun i j => A (p.1, i) (q.1, j)) - Matrix.of fun i j => B (p.1, i) (q.1, j) := by
    ext i j
    simp
  simp only [hAmplify, Matrix.of_apply]
  rw [this, map_sub, Matrix.sub_apply]
  rfl

theorem hAmplify_smul {κ : Type} (L : Mat α →ₗ[ℂ] Mat β) (c : ℂ) (A : Mat (κ × α)) :
    hAmplify L (c • A) = c • hAmplify L A := by
  ext p q
  have : (Matrix.of fun i j => (c • A) (p.1, i) (q.1, j)) =
      c • Matrix.of fun i j => A (p.1, i) (q.1, j) := by
    ext i j
    simp
  simp only [hAmplify, Matrix.of_apply]
  rw [this, map_smul, Matrix.smul_apply]
  rfl

theorem hAmplify_one {κ : Type} [Fintype κ] [DecidableEq κ] (L : Mat α →ₗ[ℂ] Mat β) :
    hAmplify L (1 : Mat (κ × α)) = (1 : Mat κ) ⊗ₖ L 1 := by
  ext p q
  simp only [hAmplify, Matrix.of_apply, Matrix.kroneckerMap_apply]
  by_cases h : p.1 = q.1
  · have : (Matrix.of fun i j => (1 : Mat (κ × α)) (p.1, i) (q.1, j)) = 1 := by
      ext i j
      simp [Matrix.one_apply, h]
    rw [this, h, Matrix.one_apply_eq, one_mul]
  · have : (Matrix.of fun i j => (1 : Mat (κ × α)) (p.1, i) (q.1, j)) = 0 := by
      ext i j
      simp [Matrix.one_apply, h]
    rw [this, map_zero, Matrix.one_apply_ne h, zero_mul]
    rfl

/-- The (unnormalized) Choi matrix of `L : Mat α → Mat β`. -/
def hChoi (L : Mat α →ₗ[ℂ] Mat β) : Mat (α × β) := hAmplify L (omegaMatrix (ι := α))

theorem hChoi_apply (L : Mat α →ₗ[ℂ] Mat β) (p q : α × β) :
    hChoi L p q = L (Matrix.single p.1 q.1 1) p.2 q.2 := by
  have hX : Matrix.single p.1 q.1 (1 : ℂ) =
      Matrix.of fun i j => omegaMatrix (ι := α) (p.1, i) (q.1, j) := by
    ext i j
    by_cases hi : i = p.1 <;> by_cases hj : j = q.1 <;>
      simp [omegaMatrix, omegaVector, Matrix.vecMulVec, Matrix.single, hi, hj, eq_comm]
  rw [hX]
  rfl

theorem hChoi_psd {L : Mat α →ₗ[ℂ] Mat β} (hL : HCPTP L) : (hChoi L).PosSemidef :=
  hL.cp α _ omegaMatrix_psd

theorem hChoi_ptr {L : Mat α →ₗ[ℂ] Mat β} (hL : HCPTP L) (i j : α) :
    (∑ b, hChoi L (i, b) (j, b)) = if i = j then 1 else 0 := by
  simp_rw [hChoi_apply]
  have := hL.tp (Matrix.single i j 1)
  unfold Matrix.trace Matrix.diag at this
  rw [this]
  by_cases h : i = j
  · subst h
    simp [Matrix.single_apply]
  · simp [Matrix.single_apply, h, Ne.symm h]

/-- Composition through the memory amplifies blockwise. -/
theorem amplify_comp (Enc : Mat α →ₗ[ℂ] Mat β) (Dec : Mat β →ₗ[ℂ] Mat α) (A : Mat (α × α)) :
    amplify (Dec ∘ₗ Enc) A = hAmplify Dec (hAmplify Enc A) := by
  ext p q
  rfl

theorem comp_cptp {Enc : Mat α →ₗ[ℂ] Mat β} {Dec : Mat β →ₗ[ℂ] Mat α} (hE : HCPTP Enc)
    (hD : HCPTP Dec) : CPTP (Dec ∘ₗ Enc) := by
  refine ⟨fun κ _ _ A hA => ?_, fun A => ?_⟩
  · have : amplify (Dec ∘ₗ Enc) A = hAmplify Dec (hAmplify Enc A) := by ext p q; rfl
    rw [this]
    exact hD.cp κ _ (hE.cp κ A hA)
  · rw [LinearMap.comp_apply, hD.tp, hE.tp]

theorem rawChoi_comp (Enc : Mat α →ₗ[ℂ] Mat β) (Dec : Mat β →ₗ[ℂ] Mat α) :
    rawChoi (Dec ∘ₗ Enc) = hAmplify Dec (hChoi Enc) := by
  rw [rawChoi_eq_amplify, amplify_comp]
  rfl

/-! ### The memory inequality `C ≤ m · 1` for the Choi matrix of an encoder -/

/-- `x` restricted to output block `b` and moved to block `b'`. -/
def blockMove (x : α × β → ℂ) (b b' : β) : α × β → ℂ :=
  fun p => if p.2 = b' then x (p.1, b) else 0

private theorem quad_blockMove (C : Mat (α × β)) (x : α × β → ℂ) (b b' : β) :
    star (blockMove x b b') ⬝ᵥ (C *ᵥ blockMove x b b') =
      ∑ i, ∑ i', star (x (i, b)) * C (i, b') (i', b') * x (i', b) := by
  simp only [dotProduct, mulVec, blockMove, Fintype.sum_prod_type, Pi.star_apply]
  simp [apply_ite star, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mul_sum, mul_assoc]

private theorem sum_blockMove (x : α × β → ℂ) : (∑ b, blockMove x b b) = x := by
  funext p
  simp only [Finset.sum_apply, blockMove]
  rw [Finset.sum_ite_eq]
  simp

private theorem quad_sub (C : Mat (α × β)) (x y : α × β → ℂ) :
    star (x - y) ⬝ᵥ (C *ᵥ (x - y)) =
      star x ⬝ᵥ (C *ᵥ x) - star x ⬝ᵥ (C *ᵥ y) - star y ⬝ᵥ (C *ᵥ x) + star y ⬝ᵥ (C *ᵥ y) := by
  rw [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  ring

/-- **The Lagrange identity** `Σ_{b,b'} q(u_b − u_b') = 2 m Σ_b q(u_b) − 2 q(Σ_b u_b)`. -/
private theorem lagrange (C : Mat (α × β)) (u : β → α × β → ℂ) :
    (∑ b, ∑ b', star (u b - u b') ⬝ᵥ (C *ᵥ (u b - u b'))) =
      2 * (Fintype.card β : ℂ) * (∑ b, star (u b) ⬝ᵥ (C *ᵥ u b)) -
        2 * (star (∑ b, u b) ⬝ᵥ (C *ᵥ ∑ b, u b)) := by
  simp_rw [quad_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, star_sum, mulVec_sum, dotProduct_sum, sum_dotProduct]
  rw [Finset.sum_comm (f := fun b b' => star (u b') ⬝ᵥ (C *ᵥ u b)), ← Finset.mul_sum]
  ring

/-- **The memory inequality.** If `C ≥ 0` on `α × β` has partial trace over `β` equal to the
identity, then `C ≤ |β| · 1`. -/
theorem memory_le {C : Mat (α × β)} (hC : C.PosSemidef)
    (hptr : ∀ i j, (∑ b, C (i, b) (j, b)) = if i = j then 1 else 0) :
    ((Fintype.card β : ℂ) • (1 : Mat (α × β)) - C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hC.1.eq]
    simp
  set q : (α × β → ℂ) → ℂ := fun y => star y ⬝ᵥ (C *ᵥ y)
  have hq : ∀ y, 0 ≤ q y := hC.dotProduct_mulVec_nonneg
  -- the diagonal blocks are dominated by `‖x‖²`
  have hdiag : (∑ b, q (blockMove x b b)) ≤ star x ⬝ᵥ x := by
    have hrow : ∀ b, (∑ b', q (blockMove x b b')) = ∑ i, star (x (i, b)) * x (i, b) := by
      intro b
      simp only [q, quad_blockMove]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · rw [hptr i i, ite_eq_left rfl, one_mul]
      · intro i' _ hi'
        rw [hptr i i', ite_eq_right (Ne.symm hi')]
        simp
      · simp
    have hx : star x ⬝ᵥ x = ∑ b, ∑ i, star (x (i, b)) * x (i, b) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.sum_comm]
    rw [hx]
    apply Finset.sum_le_sum
    intro b _
    rw [← hrow b]
    exact Finset.single_le_sum (fun b' _ => hq _) (Finset.mem_univ b)
  have hlag := lagrange C (fun b => blockMove x b b)
  rw [sum_blockMove] at hlag
  have hpairs : 0 ≤ ∑ b, ∑ b', star (blockMove x b b - blockMove x b' b') ⬝ᵥ
      (C *ᵥ (blockMove x b b - blockMove x b' b')) :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun b' _ => hq _
  rw [hlag] at hpairs
  change 0 ≤ 2 * (Fintype.card β : ℂ) * (∑ b, q (blockMove x b b)) - 2 * q x at hpairs
  have hgoal : star x ⬝ᵥ (((Fintype.card β : ℂ) • (1 : Mat (α × β)) - C) *ᵥ x) =
      (Fintype.card β : ℂ) * (star x ⬝ᵥ x) - q x := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hgoal]
  have hm : (0 : ℂ) ≤ Fintype.card β := by exact_mod_cast Nat.zero_le _
  have := mul_le_mul_of_nonneg_left hdiag hm
  have e : (Fintype.card β : ℂ) * (star x ⬝ᵥ x) - q x =
      ((Fintype.card β : ℂ) * (star x ⬝ᵥ x) - (Fintype.card β : ℂ) * (∑ b, q (blockMove x b b))) +
        (1 / 2 : ℂ) * (2 * (Fintype.card β : ℂ) * (∑ b, q (blockMove x b b)) - 2 * q x) := by ring
  rw [e]
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [Complex.nonneg_iff]
    constructor <;> norm_num
  exact add_nonneg (sub_nonneg.mpr this) (mul_nonneg hhalf hpairs)

end Memory

/-! ### The memory bound -/

section MemoryBound

open Real

variable (d : Nat)

theorem tr_natCast_smul {κ : Type*} [Fintype κ] (n : Nat) (A : Mat κ) :
    tr ((n : ℂ) • A) = n * tr A := by
  simp [tr, Matrix.trace_smul]

/-- On the cube, `tr (P_s (1 ⊗ X)) = tr X`: the partial trace of `P_s` over the input is `1`. -/
theorem tr_Pc_kron (s : Mask d) (X : Mat (Index d)) :
    tr (Pc d s * ((1 : Mat (Index d)) ⊗ₖ X)) = tr X := by
  classical
  change tr (joint (doubled (balancedCube d) (balancedCube d)) s * _) = _
  rw [joint_from_word, smul_mul_assoc, tr_smul, Finset.sum_mul, tr_sum]
  simp_rw [smul_mul_assoc, tr_smul, doubled_word, ← Matrix.mul_kronecker_mul, mul_one]
  rw [Finset.sum_eq_single (zeroMask d)]
  · simp only [chi_zero, word_zero, conjTranspose_one, transpose_one, one_mul, one_mul]
    rw [show tr ((1 : Mat (Index d)) ⊗ₖ X) = scale d * tr X by
      unfold tr
      rw [Matrix.trace_kronecker, Matrix.trace_one, index_card]
      simp only [scale, Nat.cast_pow, Nat.cast_ofNat, Complex.mul_re]
      norm_cast
      simp]
    have := scale_pos d
    field_simp
  · intro a _ ha
    unfold tr
    rw [Matrix.trace_kronecker, Matrix.trace_transpose, Matrix.trace_conjTranspose,
      cube_wordTraceless d a ha]
    simp
  · simp

theorem trace_one_fin (m : Nat) : tr (1 : Mat (Fin m)) = m := by
  simp [tr]

/-- **The sign mass through an `m`-dimensional memory.** For `Λ = Dec ∘ Enc` through
`Mat (Fin m)`, `tr (P_s C_Λ) ≤ m²`. -/
theorem memory_mass_le {m : Nat} (Enc : Mat (Index d) →ₗ[ℂ] Mat (Fin m))
    (Dec : Mat (Fin m) →ₗ[ℂ] Mat (Index d)) (hE : HCPTP Enc) (hD : HCPTP Dec) (s : Mask d) :
    tr (Pc d s * rawChoi (Dec ∘ₗ Enc)) ≤ m * m := by
  have hpsd := memory_le (hChoi_psd hE) (hChoi_ptr hE)
  rw [Fintype.card_fin] at hpsd
  have h2 := hD.cp (Index d) _ hpsd
  rw [hAmplify_sub, hAmplify_smul, hAmplify_one, ← rawChoi_comp] at h2
  have h3 := tr_proj_mul_nonneg (Pc_proj d s) h2
  rw [mul_sub, tr_sub, mul_smul_comm, tr_natCast_smul, tr_Pc_kron] at h3
  have h4 : tr (Dec 1) = m := by
    unfold tr
    rw [hD.tp, Matrix.trace_one, Fintype.card_fin]
    simp
  rw [h4] at h3
  linarith

theorem channelSignLaw_mass {L : ChannelMap (Index d)} (hL : CPTP L) (s : Mask d) :
    (channelSignLaw (balancedCube d) (balancedCube d) L hL).mass s =
      (scale d)⁻¹ * tr (Pc d s * rawChoi L) := by
  change tr (Pc d s * normalizedChoi L) = _
  rw [normalizedChoi, mul_smul_comm, tr_smul, card_index_real]

/-- A law whose every mass is at most `M` has entropy at least `−log M`. -/
theorem entropy_ge_of_mass_le {μ : Law d} {M : ℝ} (hM : 0 < M) (h : ∀ s, μ.mass s ≤ M) :
    -log M ≤ entropy μ := by
  unfold entropy
  have hsum : -log M = ∑ s, μ.mass s * (-log M) := by
    rw [← Finset.sum_mul, μ.total, one_mul]
  rw [hsum]
  apply Finset.sum_le_sum
  intro s _
  rw [negMulLog]
  rcases (μ.nonneg s).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have := Real.log_le_log hpos (h s)
    nlinarith

/-- **The quantum `m`-dimensional memory bound.** Let `Λ = Dec ∘ Enc` pass through an
`m`-dimensional quantum memory (`Enc`, `Dec` CPTP), and let it retain every generator to
within `ε` in transfer: `(1/D) tr (Γ_i Λ(Γ_i)) ≥ 1 − ε` (`0 ≤ ε ≤ 1`). Then
`log₂ m ≥ (d/2) (1 − h₂(ε/2))`. -/
theorem quantum_memory_bound {m : Nat} (Enc : Mat (Index d) →ₗ[ℂ] Mat (Fin m))
    (Dec : Mat (Fin m) →ₗ[ℂ] Mat (Index d)) (hE : HCPTP Enc) (hD : HCPTP Dec)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hret : ∀ i, 1 - ε ≤ transfer (balancedCube d) (balancedCube d) (Dec ∘ₗ Enc) (singletonMask i)) :
    (d / 2 : ℝ) * (1 - binEntropy (ε / 2) / log 2) ≤ logb 2 m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have := hE.tp 1
      rw [Matrix.trace_one, index_card] at this
      have h0 : (Enc 1).trace = 0 := by simp [Matrix.trace]
      rw [h0] at this
      have : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
      norm_cast at *
      simp_all
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set hΛ := comp_cptp hE hD
  set μ := channelSignLaw (balancedCube d) (balancedCube d) (Dec ∘ₗ Enc) hΛ
  have hS := scale_pos d
  -- every sign mass is at most `m² / 2^d`
  have hmass : ∀ s, μ.mass s ≤ (scale d)⁻¹ * (m * m) := by
    intro s
    rw [channelSignLaw_mass]
    exact mul_le_mul_of_nonneg_left (memory_mass_le d Enc Dec hE hD s) (by positivity)
  have hlow := entropy_ge_of_mass_le d (by positivity) hmass
  -- the retention bounds the entropy above
  have hup := entropy_le_sum μ
  have hterm : ∀ i, binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2) ≤
      binEntropy (ε / 2) := by
    intro i
    have hv := hret i
    rw [← channelSignLaw_transfer _ _ _ hΛ] at hv
    have hb := μ.moment_bounds (singletonMask i)
    have habs : |moment μ.mass (singletonMask i)| ≤ 1 := abs_le.mpr hb
    have hge : 1 - ε ≤ |moment μ.mass (singletonMask i)| := hv.trans (le_abs_self _)
    rw [← binEntropy_one_sub (ε / 2)]
    apply binEntropy_strictAntiOn.antitoneOn
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  have hsum : (∑ i : Fin d, binEntropy ((1 + |moment μ.mass (singletonMask i)|) / 2)) ≤
      d * binEntropy (ε / 2) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simpa using this
  have hlog : -log ((scale d)⁻¹ * (m * m)) = d * log 2 - 2 * log m := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_mul hm'.ne' hm'.ne',
      scale, Real.log_pow]
    ring
  have hkey : d * log 2 - 2 * log m ≤ d * binEntropy (ε / 2) := by
    linarith
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  rw [Real.logb, le_div_iff₀ hl2]
  have : (d / 2 : ℝ) * (1 - binEntropy (ε / 2) / log 2) * log 2 =
      (d * log 2 - d * binEntropy (ε / 2)) / 2 := by
    field_simp
  rw [this]
  linarith

end MemoryBound

/-! ### The operator-norm form of the retention hypothesis -/

section OpNorm

open Real
open scoped Matrix.Norms.L2Operator

theorem entry_norm_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (j : n) :
    ‖A j j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le ((EuclideanSpace.equiv n ℂ).symm (A *ᵥ (EuclideanSpace.single j 1))) j
  convert this using 2
  simp

theorem norm_le_one_of_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h1
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  rw [conjTranspose_one, one_mul] at h2
  have h3 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  nlinarith [norm_nonneg U]

theorem re_trace_mul_ge {n : Type} [Fintype n] [DecidableEq n] (E U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) : -((Fintype.card n : ℝ) * ‖E‖) ≤ (E * U).trace.re := by
  have hEU : ‖E * U‖ ≤ ‖E‖ := by
    calc ‖E * U‖ ≤ ‖E‖ * ‖U‖ := Matrix.l2_opNorm_mul E U
      _ ≤ ‖E‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_of_unitary U hU) (norm_nonneg _)
      _ = ‖E‖ := mul_one _
  have htr : ‖(E * U).trace‖ ≤ (Fintype.card n : ℝ) * ‖E‖ := by
    unfold Matrix.trace Matrix.diag
    calc ‖∑ j, (E * U) j j‖ ≤ ∑ j, ‖(E * U) j j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : n, ‖E‖ := Finset.sum_le_sum fun j _ => (entry_norm_le _ j).trans hEU
      _ = _ := by simp
  have := Complex.abs_re_le_norm (E * U).trace
  have := neg_abs_le (E * U).trace.re
  linarith

variable (d : Nat)

/-- **From the operator norm to the transfer.** If `Λ*` is the Heisenberg dual of `Λ`
(`Tr (X Λ(Y)) = Tr (Λ*(X) Y)`) and `‖Λ*(Γ_i) − Γ_i‖_op ≤ ε`, then the transfer of `Γ_i` is at
least `1 − ε`. -/
theorem transfer_ge_of_dual (Λ Λstar : ChannelMap (Index d))
    (hadj : ∀ X Y, (X * Λ Y).trace = (Λstar X * Y).trace) (i : Fin d) {ε : ℝ}
    (h : ‖Λstar (gen (balancedCube d) i) - gen (balancedCube d) i‖ ≤ ε) :
    1 - ε ≤ transfer (balancedCube d) (balancedCube d) Λ (singletonMask i) := by
  set Γ := gen (balancedCube d) i
  have hU : Γᴴ * Γ = 1 := by rw [gen_hermitian, gen_square]
  rw [transfer_single]
  change 1 - ε ≤ (Fintype.card (Index d) : ℝ)⁻¹ * (Γ * Λ Γ).trace.re
  rw [hadj, show Λstar Γ = (Λstar Γ - Γ) + Γ by abel, add_mul, Matrix.trace_add,
    Complex.add_re, gen_square, Matrix.trace_one]
  have hge := re_trace_mul_ge (Λstar Γ - Γ) Γ hU
  have hc : (0 : ℝ) < Fintype.card (Index d) := by exact_mod_cast Fintype.card_pos
  rw [Complex.natCast_re, mul_add, inv_mul_cancel₀ hc.ne']
  have : (Fintype.card (Index d) : ℝ)⁻¹ * (-((Fintype.card (Index d) : ℝ) * ε)) ≤
      (Fintype.card (Index d) : ℝ)⁻¹ * ((Λstar Γ - Γ) * Γ).trace.re := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  rw [show (Fintype.card (Index d) : ℝ)⁻¹ * (-((Fintype.card (Index d) : ℝ) * ε)) = -ε by
    field_simp] at this
  linarith

/-- **The quantum memory bound, operator-norm form.** If a channel `Λ = Dec ∘ Enc` through an
`m`-dimensional quantum memory has Heisenberg dual `Λ*` with `‖Λ*(Γ_i) − Γ_i‖_op ≤ ε` for every
generator (`0 ≤ ε ≤ 1`), then `log₂ m ≥ (d/2) (1 − h₂(ε/2))`. -/
theorem quantum_memory_bound_opNorm {m : Nat} (Enc : Mat (Index d) →ₗ[ℂ] Mat (Fin m))
    (Dec : Mat (Fin m) →ₗ[ℂ] Mat (Index d)) (hE : HCPTP Enc) (hD : HCPTP Dec)
    (Λstar : ChannelMap (Index d))
    (hadj : ∀ X Y, (X * (Dec ∘ₗ Enc) Y).trace = (Λstar X * Y).trace)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hret : ∀ i, ‖Λstar (gen (balancedCube d) i) - gen (balancedCube d) i‖ ≤ ε) :
    (d / 2 : ℝ) * (1 - binEntropy (ε / 2) / log 2) ≤ logb 2 m :=
  quantum_memory_bound d Enc Dec hE hD hε0 hε1 fun i =>
    transfer_ge_of_dual d _ Λstar hadj i (hret i)

end OpNorm

end
end Obelisk.Substrate.CliffordSign
