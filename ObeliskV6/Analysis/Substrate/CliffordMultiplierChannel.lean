import ObeliskV6.Analysis.Substrate.CliffordChoiSignLaw
import ObeliskV6.Analysis.Substrate.CliffordCubeMatrix

/-!
# The Clifford multiplier channel of a sign law

Mathlib (`ObeliskV6.Analysis.Substrate`). JOIN, on the finite matrices of
`CliffordChoiSignLaw`.

For a balanced Clifford output frame `F` whose nonempty words are traceless (`WordTraceless F`,
proved for every cube frame `Cube.balancedCube n` in `cube_wordTraceless`), a table
`c : Mask d → ℝ` defines the Choi matrix `tableChoi c = (card ι)⁻¹ • Σ_a c a • W_a`, `W_a` the
doubled words, and the map `tableMap c = fromChoi (tableChoi c)`.

**Proved.**
* `tr_word_mul_word`: `tr (W_a W_b) = card² · [a = b]` for the doubled words.
* `tableChoi_eq_joint`: `tableChoi c = (2^d / card) • Σ_s (inverse c s) • P_s`, `P_s` the joint
  sign projections; so the Choi eigenvalue on `P_s` is `2^d · inverse c s / card`
  (`tableChoi_mul_joint`).
* `transfer_tableMap`: the diagonal transfer of `tableMap c` is `c` itself.
* `tableMap_cp_iff`: `tableMap c` is completely positive iff `inverse c ≥ 0`;
  `tableMap_cptp_iff`: it is CPTP iff `c` is the moment table of a sign law.
* `multiplier μ = fromChoi ((2^d / card ι) • Σ_s μ.mass s • P_s)` (`multiplier_eq`):
  `multiplier_cptp`, `transfer_multiplier : transfer D F (multiplier D F μ) a = moment μ.mass a`.
* `word_orthogonal`: `trace (W_b (W_c)ᴴ) = card · [b = c]` for the single-copy words of `F`.
* `multiplier_apply`: `Λ_μ(A) = card⁻¹ Σ_b m_μ(b) trace (A (W^D_b)ᴴ) W^F_b`.
* `multiplier_comp`: `Λ^{F,G}_μ ∘ Λ^{D,F}_ν = Λ^{D,G}_{μ ⋆ ν}` (`convolution`).
* `firstMap_not_cp`: for `d ≥ 2` the first-order forgetting map `E₁ = tableMap (firstTable 1)` is
  trace preserving but not completely positive, with the explicit negative Choi eigenvector
  `P_{all true}`, eigenvalue `(1 - d) / card²` for the normalized Choi matrix
  (`(1 - d) / 4^d` on the cube, `firstMap_cube_eigen`).
* `diagonal_nuclear_iff`: in a fixed pair of frames, a first-order forgetting profile `v` is the
  transfer of some CPTP channel erasing every higher word iff `Σ_i |v_i| ≤ 1`; the bound is
  attained by the multiplier channel of a sign law.

The scalar in front of `Σ_s μ.mass s • P_s` is `2^d / card ι`, the value for which `ptrOut` of
the Choi matrix is `1`; on the cube frame (`card = 2^d`) it is `1`.
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem tr_sum {α : Type*} (s : Finset α) (f : α → Mat ι) :
    tr (∑ x ∈ s, f x) = ∑ x ∈ s, tr (f x) := by
  unfold tr
  rw [Matrix.trace_sum, Complex.re_sum]

theorem tr_neg (A : Mat ι) : tr (-A) = -tr A := by
  simp [tr]

/-! ## Words of Hermitian involutions -/

theorem word_mul_conjTranspose {d : Nat} (K : Fin d → Mat ι)
    (hh : ∀ i, (K i)ᴴ = K i) (hsq : ∀ i, K i * K i = 1) (a : Mask d) :
    word K a * (word K a)ᴴ = 1 := by
  induction d with
  | zero => simp [word]
  | succ d ih =>
    have ht := ih (Fin.tail K) (fun i => hh i.succ) (fun i => hsq i.succ) (Fin.tail a)
    change (if a 0 = true then K 0 else 1) * word (Fin.tail K) (Fin.tail a) *
      ((if a 0 = true then K 0 else 1) * word (Fin.tail K) (Fin.tail a))ᴴ = 1
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (word _ _), ht, one_mul]
    split_ifs
    · rw [hh 0, hsq 0]
    · simp

/-- All nonempty words of the frame are traceless. -/
def WordTraceless {d : Nat} (F : BalancedData d ι) : Prop :=
  ∀ a : Mask d, a ≠ zeroMask d → (word (gen F) a).trace = 0

section Frames

variable {d : Nat} (D F : BalancedData d ι)

theorem word_doubled_zero : word (doubled D F) (zeroMask d) = 1 := word_zero _

theorem trace_word_doubled (hF : WordTraceless F) (a : Mask d) :
    (word (doubled D F) a).trace =
      if a = zeroMask d then ((Fintype.card ι : ℂ) * Fintype.card ι) else 0 := by
  by_cases h : a = zeroMask d
  · subst h
    rw [word_doubled_zero, ite_eq_left rfl, Matrix.trace_one, Fintype.card_prod]
    push_cast
    ring
  · rw [ite_eq_right h, doubled_word, Matrix.trace_kronecker, hF a h, mul_zero]

theorem tr_word_doubled (hF : WordTraceless F) (a : Mask d) :
    tr (word (doubled D F) a) =
      if a = zeroMask d then ((Fintype.card ι : ℝ) * Fintype.card ι) else 0 := by
  unfold tr
  rw [trace_word_doubled D F hF]
  split_ifs <;> simp

theorem tr_joint_doubled (hF : WordTraceless F) (s : Mask d) :
    tr (joint (doubled D F) s) =
      (scale d)⁻¹ * ((Fintype.card ι : ℝ) * Fintype.card ι) := by
  classical
  rw [joint_from_word, tr_smul, tr_sum]
  congr 1
  simp_rw [tr_smul, tr_word_doubled D F hF]
  rw [Finset.sum_eq_single (zeroMask d)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem word_mul_joint (s : Mask d) (a : Mask d) :
    word (doubled D F) a * joint (doubled D F) s =
      chi a s • joint (doubled D F) s := by
  classical
  rw [← word_from_joint, Finset.sum_mul]
  simp_rw [smul_mul_assoc, joint_mul (doubled D F) _ s (doubled_commute D F)
    (doubled_square D F)]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem tr_word_mul_word (hF : WordTraceless F) (a b : Mask d) :
    tr (word (doubled D F) a * word (doubled D F) b) =
      if a = b then (Fintype.card ι : ℝ) * Fintype.card ι else 0 := by
  classical
  rw [← word_from_joint (doubled D F) b, Finset.mul_sum, tr_sum]
  simp_rw [mul_smul_comm, word_mul_joint, smul_smul, tr_smul, tr_joint_doubled D F hF]
  have h := orthogonal a b
  calc
    _ = (∑ t, chi t a * chi t b) * ((scale d)⁻¹ *
        ((Fintype.card ι : ℝ) * Fintype.card ι)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [chi_symm b t, chi_symm a t]
      ring
    _ = _ := by
      rw [h]
      split_ifs
      · rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (scale_pos d)), one_mul]
      · simp

/-! ## The Choi matrix of a transfer table -/

/-- The Choi matrix with diagonal transfer table `c`. -/
def tableChoi (c : Mask d → ℝ) : Mat (ι × ι) :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ a, c a • word (doubled D F) a

def tableMap (c : Mask d → ℝ) : ChannelMap ι := fromChoi (tableChoi D F c)

theorem tableChoi_eq_joint (c : Mask d → ℝ) :
    tableChoi D F c = (scale d / Fintype.card ι) •
      ∑ s, inverse c s • joint (doubled D F) s := by
  classical
  unfold tableChoi inverse
  simp_rw [← word_from_joint (doubled D F), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_smul]
  congr 1
  have hs : ∀ i, (Fintype.card ι : ℝ)⁻¹ * (c i * chi i s) =
      scale d / Fintype.card ι * ((scale d)⁻¹ * (chi i s * c i)) := by
    intro i
    field_simp [ne_of_gt (scale_pos d)] <;> ring
  simp_rw [hs, ← Finset.mul_sum]

theorem tableChoi_mul_joint (c : Mask d → ℝ) (s : Mask d) :
    tableChoi D F c * joint (doubled D F) s =
      (scale d / Fintype.card ι * inverse c s) • joint (doubled D F) s := by
  classical
  rw [tableChoi_eq_joint, smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, joint_mul (doubled D F) _ s (doubled_commute D F)
    (doubled_square D F)]
  rw [Finset.sum_eq_single s]
  · simp [smul_smul]
  · intro t _ ht
    simp [ht]
  · simp

theorem tableChoi_psd_of_nonneg (c : Mask d → ℝ) (hc : ∀ s, 0 ≤ inverse c s) :
    (tableChoi D F c).PosSemidef := by
  rw [tableChoi_eq_joint]
  apply Matrix.PosSemidef.smul _ (div_nonneg (scale_pos d).le (Nat.cast_nonneg _))
  apply Matrix.posSemidef_sum
  intro s _
  exact (joint_psd (doubled D F) s (doubled_commute D F) (doubled_square D F)
    (doubled_hermitian D F)).smul (hc s)

variable [Nonempty ι]

theorem card_ne_zero' : (Fintype.card ι : ℝ) ≠ 0 :=
  ne_of_gt (BalancedData.card_pos (ι := ι))

theorem tr_joint_pos (hF : WordTraceless F) (s : Mask d) :
    0 < tr (joint (doubled D F) s) := by
  rw [tr_joint_doubled D F hF]
  have := BalancedData.card_pos (ι := ι)
  have := scale_pos d
  positivity

theorem inverse_nonneg_of_psd (hF : WordTraceless F) (c : Mask d → ℝ)
    (h : (tableChoi D F c).PosSemidef) (s : Mask d) : 0 ≤ inverse c s := by
  have hP := h.conjTranspose_mul_mul_same (joint (doubled D F) s)
  rw [joint_hermitian _ s (doubled_commute D F) (doubled_hermitian D F)] at hP
  have htr := tr_nonneg_of_psd hP
  rw [tr_mul_cycle, joint_mul _ s s (doubled_commute D F) (doubled_square D F), ite_eq_left rfl,
    tr_mul_comm, tableChoi_mul_joint, tr_smul] at htr
  have hpos := tr_joint_pos D F hF s
  have hk : 0 < scale d / Fintype.card ι :=
    div_pos (scale_pos d) (BalancedData.card_pos (ι := ι))
  by_contra hneg
  push Not at hneg
  have : scale d / Fintype.card ι * inverse c s * tr (joint (doubled D F) s) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hneg) hpos
  linarith

/-- **Choi criterion for a transfer table.** -/
theorem tableMap_cp_iff (hF : WordTraceless F) (c : Mask d → ℝ) :
    CompletelyPositive (tableMap D F c) ↔ ∀ s, 0 ≤ inverse c s := by
  rw [tableMap, cp_iff_rawChoi_psd, rawChoi_fromChoi]
  exact ⟨fun h => inverse_nonneg_of_psd D F hF c h, tableChoi_psd_of_nonneg D F c⟩

theorem ptrOut_one : ptrOut (1 : Mat (ι × ι)) = (Fintype.card ι : ℝ) • (1 : Mat ι) := by
  classical
  ext i j
  change (∑ k, (1 : Mat (ι × ι)) (i, k) (j, k)) = _
  by_cases h : i = j
  · subst h
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

theorem ptrOut_word (hF : WordTraceless F) (a : Mask d) :
    ptrOut (word (doubled D F) a) =
      if a = zeroMask d then (Fintype.card ι : ℝ) • (1 : Mat ι) else 0 := by
  by_cases h : a = zeroMask d
  · subst h
    rw [word_doubled_zero, ite_eq_left rfl, ptrOut_one]
  · rw [ite_eq_right h, doubled_word, ptrOut_kron, hF a h, zero_smul]

theorem ptrOut_tableChoi (hF : WordTraceless F) (c : Mask d → ℝ) :
    ptrOut (tableChoi D F c) = c (zeroMask d) • (1 : Mat ι) := by
  classical
  unfold tableChoi
  rw [map_smul, map_sum]
  simp_rw [map_smul, ptrOut_word D F hF]
  rw [Finset.sum_eq_single (zeroMask d)]
  · rw [ite_eq_left rfl, smul_smul, smul_smul]
    congr 1
    field_simp [card_ne_zero' (ι := ι)]
  · intro b _ hb
    simp [hb]
  · simp

theorem tableMap_tp (hF : WordTraceless F) (c : Mask d → ℝ) (h0 : c (zeroMask d) = 1) :
    TracePreserving (tableMap D F c) := by
  apply tp_fromChoi_of_ptrOut
  rw [ptrOut_tableChoi D F hF, h0, one_smul]

/-- **The diagonal transfer of the table map is the table.** -/
theorem transfer_tableMap (hF : WordTraceless F) (c : Mask d → ℝ) (a : Mask d) :
    transfer D F (tableMap D F c) a = c a := by
  classical
  have hp := choi_pairing_fromChoi (tableChoi D F c) ((word (gen D) a)ᴴ) (word (gen F) a)
  unfold transfer tableMap
  have ht : tr (word (gen F) a * fromChoi (tableChoi D F c) (word (gen D) a)ᴴ) =
      tr (word (doubled D F) a * tableChoi D F c) := by
    unfold tr
    rw [← hp, doubled_word]
  rw [ht]
  unfold tableChoi
  rw [mul_smul_comm, tr_smul, Finset.mul_sum, tr_sum]
  simp_rw [mul_smul_comm, tr_smul, tr_word_mul_word D F hF]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
    field_simp [card_ne_zero' (ι := ι)]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **The table map is CPTP iff the table is the moment table of a sign law.** -/
theorem tableMap_cptp_iff (hF : WordTraceless F) (c : Mask d → ℝ) :
    CPTP (tableMap D F c) ↔ ∃ μ : Law d, ∀ a, moment μ.mass a = c a := by
  rw [exists_law_iff]
  constructor
  · intro h
    refine ⟨?_, (tableMap_cp_iff D F hF c).mp h.1⟩
    have := (transfer_positive_inverse D F (tableMap D F c) h).1
    rwa [transfer_tableMap D F hF] at this
  · rintro ⟨h0, hpos⟩
    exact ⟨(tableMap_cp_iff D F hF c).mpr hpos, tableMap_tp D F hF c h0⟩

/-! ## The multiplier channel of a sign law -/

/-- `Λ_μ`: the doubled joint projections weighted by the law. -/
def multiplierChoi (μ : Law d) : Mat (ι × ι) :=
  (scale d / Fintype.card ι) • ∑ s, μ.mass s • joint (doubled D F) s

def multiplier (μ : Law d) : ChannelMap ι := fromChoi (multiplierChoi D F μ)

theorem multiplierChoi_eq (μ : Law d) :
    multiplierChoi D F μ = tableChoi D F (moment μ.mass) := by
  rw [tableChoi_eq_joint]
  unfold multiplierChoi
  simp_rw [inverse_moment]

theorem multiplier_eq (μ : Law d) :
    multiplier D F μ = tableMap D F (moment μ.mass) := by
  rw [multiplier, tableMap, multiplierChoi_eq]

theorem multiplierChoi_psd (μ : Law d) : (multiplierChoi D F μ).PosSemidef := by
  rw [multiplierChoi_eq]
  apply tableChoi_psd_of_nonneg
  intro s
  rw [inverse_moment]
  exact μ.nonneg s

theorem multiplier_cp (μ : Law d) : CompletelyPositive (multiplier D F μ) :=
  cp_fromChoi_of_psd _ (multiplierChoi_psd D F μ)

theorem ptrOut_multiplierChoi (hF : WordTraceless F) (μ : Law d) :
    ptrOut (multiplierChoi D F μ) = 1 := by
  rw [multiplierChoi_eq, ptrOut_tableChoi D F hF, μ.moment_zero, one_smul]

theorem multiplier_tp (hF : WordTraceless F) (μ : Law d) :
    TracePreserving (multiplier D F μ) :=
  tp_fromChoi_of_ptrOut _ (ptrOut_multiplierChoi D F hF μ)

/-- **`Λ_μ` is a channel.** -/
theorem multiplier_cptp (hF : WordTraceless F) (μ : Law d) : CPTP (multiplier D F μ) :=
  ⟨multiplier_cp D F μ, multiplier_tp D F hF μ⟩

/-- **The transfer of `Λ_μ` is the moment table of `μ`.** -/
theorem transfer_multiplier (hF : WordTraceless F) (μ : Law d) (a : Mask d) :
    transfer D F (multiplier D F μ) a = moment μ.mass a := by
  rw [multiplier_eq, transfer_tableMap D F hF]

end Frames

/-! ## Orthogonality of the single-copy words -/

section Orthogonal

variable {d : Nat} (D F G : BalancedData d ι)

theorem word_doubled_hermitian (a : Mask d) :
    (word (doubled D F) a)ᴴ = word (doubled D F) a := by
  rw [← word_from_joint, conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [conjTranspose_smul, joint_hermitian _ s (doubled_commute D F) (doubled_hermitian D F)]
  simp

theorem trace_doubled_pairing (X Y : Mat ι) :
    (((Xᴴ)ᵀ ⊗ₖ X) * ((Yᴴ)ᵀ ⊗ₖ Y)ᴴ).trace = star (X * Yᴴ).trace * (X * Yᴴ).trace := by
  rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  congr 1
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, star_star, star_sum, star_mul']

variable [Nonempty ι]

/-- **The single-copy words of a word-traceless frame are orthogonal.** -/
theorem word_orthogonal (hF : WordTraceless F) (b c : Mask d) :
    (word (gen F) b * (word (gen F) c)ᴴ).trace =
      if b = c then (Fintype.card ι : ℂ) else 0 := by
  by_cases h : b = c
  · subst h
    rw [ite_eq_left rfl, word_mul_conjTranspose _ (gen_hermitian F) (gen_square F), Matrix.trace_one]
  · rw [ite_eq_right h]
    have hw := tr_word_mul_word F F hF b c
    rw [ite_eq_right h, ← word_doubled_hermitian F F c, doubled_word, doubled_word] at hw
    unfold tr at hw
    rw [trace_doubled_pairing] at hw
    have hn : Complex.normSq (word (gen F) b * (word (gen F) c)ᴴ).trace = 0 := by
      rw [← hw, show star (word (gen F) b * (word (gen F) c)ᴴ).trace *
          (word (gen F) b * (word (gen F) c)ᴴ).trace =
          ((Complex.normSq (word (gen F) b * (word (gen F) c)ᴴ).trace : ℝ) : ℂ) from
          Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re]
    exact Complex.normSq_eq_zero.mp hn

/-! ## The action of a table map, and composition -/

theorem tableMap_apply (c : Mask d → ℝ) (A : Mat ι) :
    tableMap D F c A = ∑ b, (((Fintype.card ι : ℂ)⁻¹ * (c b : ℂ)) *
      (A * (word (gen D) b)ᴴ).trace) • word (gen F) b := by
  classical
  ext k l
  simp only [tableMap, fromChoi, tableChoi, doubled_word, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem tableMap_comp (hF : WordTraceless F) (c₁ c₂ : Mask d → ℝ) :
    (tableMap F G c₁).comp (tableMap D F c₂) = tableMap D G (fun a => c₁ a * c₂ a) := by
  classical
  apply LinearMap.ext
  intro A
  rw [LinearMap.comp_apply, tableMap_apply F G, tableMap_apply D F, tableMap_apply D G]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp_rw [smul_mul_assoc, Matrix.trace_smul, word_orthogonal F hF, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
    have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero' (ι := ι)
    push_cast
    field_simp
  · intro e _ he
    simp [he]
  · simp

theorem multiplier_apply (μ : Law d) (A : Mat ι) :
    multiplier D F μ A = ∑ b, (((Fintype.card ι : ℂ)⁻¹ * (moment μ.mass b : ℂ)) *
      (A * (word (gen D) b)ᴴ).trace) • word (gen F) b := by
  rw [multiplier_eq, tableMap_apply]

/-- **Composition of multiplier channels is convolution of sign laws**, when the output frame of
the first is the input frame of the second. -/
theorem multiplier_comp (hF : WordTraceless F) (μ ν : Law d) :
    (multiplier F G μ).comp (multiplier D F ν) = multiplier D G (convolution μ ν) := by
  rw [multiplier_eq, multiplier_eq, multiplier_eq, tableMap_comp D F G hF]
  congr 1
  funext a
  rw [moment_convolution]

end Orthogonal

/-! ## The first-order forgetting map -/

section First

variable {d : Nat} (D F : BalancedData d ι)

/-- `E₁`: keep the neutral and singleton words, erase every higher word. -/
def firstMap : ChannelMap ι := tableMap D F (firstTable (fun _ => (1 : ℝ)))

variable [Nonempty ι]

theorem firstMap_tp (hF : WordTraceless F) : TracePreserving (firstMap D F) :=
  tableMap_tp D F hF _ (firstTable_zero _)

theorem transfer_firstMap (hF : WordTraceless F) (a : Mask d) :
    transfer D F (firstMap D F) a = firstTable (fun _ => (1 : ℝ)) a :=
  transfer_tableMap D F hF _ a

/-- **`E₁` is not completely positive for `d ≥ 2`.** -/
theorem firstMap_not_cp (hF : WordTraceless F) (hd : 2 ≤ d) :
    ¬ CompletelyPositive (firstMap D F) := by
  intro hcp
  apply channel_no_lossless_forgetting D F (firstMap D F) ⟨hcp, firstMap_tp D F hF⟩ hd
  · intro i
    rw [transfer_firstMap D F hF, firstTable_single]
  · intro a ha
    rw [transfer_firstMap D F hF, firstTable_higher _ a ha]

theorem sum_sign_full : (∑ i : Fin d, sign (fullMask d i)) = -(d : ℝ) := by
  simp [fullMask]

/-- **The Choi spectrum of `E₁`.** The joint sign projection `P_s` is an eigenvector of the
normalized Choi matrix with eigenvalue `(1 + Σ_i sign s_i) / card²`. -/
theorem firstMap_eigen (s : Mask d) :
    normalizedChoi (firstMap D F) * joint (doubled D F) s =
      ((1 + ∑ i, sign (s i)) / ((Fintype.card ι : ℝ) * Fintype.card ι)) •
        joint (doubled D F) s := by
  rw [normalizedChoi, firstMap, tableMap, rawChoi_fromChoi, smul_mul_assoc,
    tableChoi_mul_joint, inverse_firstTable, smul_smul]
  congr 1
  simp only [mul_one]
  field_simp [ne_of_gt (scale_pos d), card_ne_zero' (ι := ι)]

/-- **The explicit negative Choi eigenvalue of `E₁`:** on the all-negative sign projection,
`(1 - d) / card² < 0` for `d ≥ 2`, and that projection is nonzero. -/
theorem firstMap_negative_eigen (hF : WordTraceless F) (hd : 2 ≤ d) :
    normalizedChoi (firstMap D F) * joint (doubled D F) (fullMask d) =
        ((1 - (d : ℝ)) / ((Fintype.card ι : ℝ) * Fintype.card ι)) •
          joint (doubled D F) (fullMask d) ∧
      (1 - (d : ℝ)) / ((Fintype.card ι : ℝ) * Fintype.card ι) < 0 ∧
      0 < tr (joint (doubled D F) (fullMask d)) := by
  refine ⟨?_, ?_, tr_joint_pos D F hF _⟩
  · rw [firstMap_eigen, sum_sign_full, sub_eq_add_neg]
  · have hc := BalancedData.card_pos (ι := ι)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)

/-! ## The first-order nuclear bound in a fixed pair of frames -/

/-- **Both directions.** A first-order profile `v` is the diagonal transfer of a CPTP channel
erasing every higher word iff `Σ_i |v_i| ≤ 1`; the channel can be taken to be a multiplier
channel of a sign law. -/
theorem diagonal_nuclear_iff (hF : WordTraceless F) (v : Fin d → ℝ) :
    (∃ L : ChannelMap ι, CPTP L ∧ (∀ i, transfer D F L (singletonMask i) = v i) ∧
        ∀ a, Higher a → transfer D F L a = 0) ↔ (∑ i, |v i|) ≤ 1 := by
  constructor
  · rintro ⟨L, hL, h1, hh⟩
    exact channel_first_order_bound D F L hL v h1 hh
  · intro h
    obtain ⟨μ, hμ⟩ := (exists_first_order_law_iff v).mpr h
    refine ⟨multiplier D F μ, multiplier_cptp D F hF μ, fun i => ?_, fun a ha => ?_⟩
    · rw [transfer_multiplier D F hF, hμ, firstTable_single]
    · rw [transfer_multiplier D F hF, hμ, firstTable_higher v a ha]

end First

/-! ## The cube frame has traceless words -/

section Cube

open Obelisk.Substrate.CliffordCarrier.Cube

theorem block_word {κ : Type*} [Fintype κ] [DecidableEq κ] {m : Nat} (C : Fin m → Mat κ)
    (b : Mask m) : ∃ z : ℂ,
      word (fun j => Matrix.fromBlocks (C j) 0 0 (-C j)) b =
        Matrix.fromBlocks (word C b) 0 0 (z • word C b) := by
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    simp [word, Matrix.fromBlocks_one]
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih (Fin.tail C) (Fin.tail b)
    have ht : word (Fin.tail fun j => Matrix.fromBlocks (C j) 0 0 (-C j)) (Fin.tail b) =
        Matrix.fromBlocks (word (Fin.tail C) (Fin.tail b)) 0 0
          (z • word (Fin.tail C) (Fin.tail b)) := hz
    by_cases h0 : b 0 = true
    · refine ⟨-z, ?_⟩
      simp only [word, h0, ↓reduceIte, ht, Matrix.fromBlocks_multiply]
      simp
    · refine ⟨z, ?_⟩
      simp only [word, h0, ↓reduceIte, ht, one_mul, Bool.false_eq_true]

theorem cube_zero_arg (n : Nat) : cube n (0 : Fin n → ℂ) = 0 := by
  have h := cube_smul n (0 : ℂ) (0 : Fin n → ℂ)
  rwa [zero_smul, zero_smul] at h

theorem gen_cube_zero (n : Nat) :
    gen (balancedCube (n + 1)) 0 = Matrix.fromBlocks 0 1 1 0 := by
  change complexMatrix (n + 1) (axis 0) = _
  rw [complexMatrix_eq_cube]
  have ht : Fin.tail (fun i => ((axis (0 : Fin (n + 1)) i : ℝ) : ℂ)) = 0 := by
    funext j
    simp [Fin.tail, axis, Pi.single_apply, Fin.succ_ne_zero]
  change Matrix.fromBlocks (cube n (Fin.tail fun i => ((axis (0 : Fin (n + 1)) i : ℝ) : ℂ)))
      (((axis (0 : Fin (n + 1)) 0 : ℝ) : ℂ) • 1) (((axis (0 : Fin (n + 1)) 0 : ℝ) : ℂ) • 1)
      (-cube n (Fin.tail fun i => ((axis (0 : Fin (n + 1)) i : ℝ) : ℂ))) = _
  rw [ht, cube_zero_arg]
  simp [axis]

theorem gen_cube_succ (n : Nat) (j : Fin n) :
    gen (balancedCube (n + 1)) j.succ =
      Matrix.fromBlocks (gen (balancedCube n) j) 0 0 (-gen (balancedCube n) j) := by
  change complexMatrix (n + 1) (axis j.succ) = Matrix.fromBlocks (complexMatrix n (axis j)) 0 0
    (-complexMatrix n (axis j))
  rw [complexMatrix_eq_cube, complexMatrix_eq_cube]
  have ht : Fin.tail (fun i => ((axis j.succ i : ℝ) : ℂ)) = fun i => ((axis j i : ℝ) : ℂ) := by
    funext k
    simp [Fin.tail, axis, Pi.single_apply]
  change Matrix.fromBlocks (cube n (Fin.tail fun i => ((axis j.succ i : ℝ) : ℂ)))
      (((axis j.succ 0 : ℝ) : ℂ) • 1) (((axis j.succ 0 : ℝ) : ℂ) • 1)
      (-cube n (Fin.tail fun i => ((axis j.succ i : ℝ) : ℂ))) = _
  rw [ht]
  have h0 : (axis j.succ 0 : ℝ) = 0 := by
    simp [axis, Pi.single_apply, (Fin.succ_ne_zero j).symm]
  simp [h0]

theorem trace_fromBlocks_index {n : Nat} (A B C E : Mat (Index n)) :
    (Matrix.fromBlocks A B C E : Mat (Index (n + 1))).trace = A.trace + E.trace := by
  change (∑ i : Index n ⊕ Index n, Matrix.fromBlocks A B C E i i) = _
  simp [Fintype.sum_sum_type, Matrix.trace]

/-- **Every nonempty word of the cube frame is traceless.** -/
theorem cube_wordTraceless (n : Nat) : WordTraceless (balancedCube n) := by
  induction n with
  | zero =>
    intro a ha
    exact absurd (funext fun i => Fin.elim0 i) ha
  | succ n ih =>
    intro a ha
    have htail : Fin.tail (gen (balancedCube (n + 1))) =
        fun j => Matrix.fromBlocks (gen (balancedCube n) j) 0 0 (-gen (balancedCube n) j) := by
      funext j
      exact gen_cube_succ n j
    obtain ⟨z, hz⟩ := block_word (gen (balancedCube n)) (Fin.tail a)
    change ((if a 0 = true then gen (balancedCube (n + 1)) 0 else 1) *
      word (Fin.tail (gen (balancedCube (n + 1)))) (Fin.tail a)).trace = 0
    rw [htail, hz]
    by_cases h0 : a 0 = true
    · rw [ite_eq_left h0, gen_cube_zero, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero]
      rw [trace_fromBlocks_index]
      simp
    · rw [ite_eq_right h0, Matrix.one_mul, trace_fromBlocks_index, Matrix.trace_smul]
      have hta : Fin.tail a ≠ zeroMask n := by
        intro hz0
        apply ha
        funext i
        cases i using Fin.cases with
        | zero => simpa [zeroMask] using h0
        | succ j => exact congrFun hz0 j
      rw [ih _ hta, smul_zero, add_zero]

/-- On the cube frame (`card = 2^d`) the negative Choi eigenvalue of `E₁` is `(1 - d) / 4^d`. -/
theorem firstMap_cube_eigen (d : Nat) (hd : 2 ≤ d) :
    normalizedChoi (firstMap (balancedCube d) (balancedCube d)) *
        joint (doubled (balancedCube d) (balancedCube d)) (fullMask d) =
      ((1 - (d : ℝ)) / 4 ^ d) • joint (doubled (balancedCube d) (balancedCube d)) (fullMask d) ∧
      (1 - (d : ℝ)) / 4 ^ d < 0 := by
  have hc : ((Fintype.card (Index d) : ℝ) * Fintype.card (Index d)) = 4 ^ d := by
    rw [index_card]
    push_cast
    rw [← mul_pow]
    norm_num
  obtain ⟨h1, h2, -⟩ := firstMap_negative_eigen (balancedCube d) (balancedCube d)
    (cube_wordTraceless d) hd
  rw [hc] at h1 h2
  exact ⟨h1, h2⟩

/-- `E₁` on the cube frame is not completely positive for `d ≥ 2`. -/
theorem firstMap_cube_not_cp (d : Nat) (hd : 2 ≤ d) :
    ¬ CompletelyPositive (firstMap (balancedCube d) (balancedCube d)) :=
  firstMap_not_cp _ _ (cube_wordTraceless d) hd

end Cube

end
end Obelisk.Substrate.CliffordSign
