import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/CoherentMixture.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The Gaussian coherent-mixture field state: Joseph update, vacuum floor, passive-port silence,
# coherent writes, beam-splitter tap

Not canon. This machine-checks the finite-dimensional algebra behind
`theory/dynamics/coherent-mixture-field-architecture.md` §§1–3 and the `ObeliskSystem` state of
commit `4a020be`: mean amplitude `m`, complex covariance `C ⪰ 0`, `R = m m† + C`, and the real
quadrature covariance `P_cl ⪰ 0` with `V_phys = ½ I + P_cl`.

## How the objects are represented

* Real quadrature covariances are real matrices `P : Matrix n n ℝ` over a finite index type. A
  single scalar reading has a real observation vector `h` and gain vector `K`; the Joseph update is
  `(I − K hᵀ) P (I − K hᵀ)ᵀ + ν K Kᵀ`. The general form with an observation matrix `H`, gain matrix
  `K` and noise covariance `N ⪰ 0` is proved as well.
* Field amplitudes are complex vectors `m, f, b : k → ℂ`; `m m†` is `vecMulVec m (star m)`, and
  `⟨b, v⟩ = star b ⬝ᵥ v`. The port projector is `b b†`; the tap is `T_e = I + c • b b†`, with
  `c = √ζ − 1` for the beam splitter.

## What is proved

1. **Joseph form and the vacuum floor.** `joseph_posSemidef` and `joseph_rankOne_posSemidef`: the
   posterior covariance is `⪰ 0` for every gain whenever the prior is `⪰ 0` and the noise is
   `≥ 0` (`⪰ 0`). `conj_posSemidef`: `T P Tᵀ ⪰ 0`. `vphys_sub_half` (`(½ I + P) − ½ I = P`, so
   `V_phys ≥ ½ I` in the Loewner order exactly when `P ⪰ 0`), `vphys_posDef`, and
   `vphys_quadratic_floor` (`½ xᵀx ≤ xᵀ V_phys x`).
2. **Passive-port silence (R-026).** `state_posSemidef`: `R = m m† + C ⪰ 0`.
   `port_intensity_eq`: `⟨b, R b⟩ = |⟨b, m⟩|² + ⟨b, C b⟩`. `port_silence`: if `⟨b, R b⟩ = 0` then
   `⟨b, m⟩ = 0` and `C b = 0`. Consequences, for every coefficient `c` (no cutoff):
   `tap_fixes_mean` (`T_e m = m`), `tap_fixes_cov` (`T_e C T_e† = C`), and `silent_gain`
   (`C b = 0` and `⟨b, m⟩ = 0`, so the port's gain direction and prediction vanish).
3. **Coherent write.** `write_trace` (`Tr R' − Tr R = ⟨m, f⟩ + ⟨f, m⟩ + ⟨f, f⟩`) and
   `write_identity` (`= 2 Re⟨m, f⟩ + ∑ |f_i|²`, a real number of either sign).
   `write_along_mean`: for `f = a • m`, `a : ℝ`, the change is `(2a + a²) ∑ |m_i|²`, negative for
   `−2 < a < 0` (destructive interference).
4. **Beam-splitter tap.** For `⟨b, b⟩ = 1` and `0 ≤ ζ ≤ 1`: `tap_gram`
   (`T_e† T_e = I − (1 − ζ) b b†`) and `tap_contraction` (`I − T_e† T_e ⪰ 0`, i.e. `T_e† T_e ≤ I`).

## What is not covered

* Gaussian conditioning itself: that the Kalman mean and the Joseph covariance are the exact
  posterior of a Gaussian prior under a linear-Gaussian likelihood is standard probability, used
  but not formalized. Only the positivity of the resulting covariance is proved.
* The link between the real covariance `P_cl` and `(C, Z)`
  (`C = ½(P_uu + P_ww) + (i/2)(P_wu − P_uw)`), the real representation of complex-linear maps, and
  the real-quadrature form of the silence theorem used by the engine (`P` kills the real span of
  `b` and `i b`). These are hand proofs, checked numerically in
  `engine/coherent_bridge/test_obelisk_system.py`.
* Coherent states, Fock space and the beam-splitter dilation themselves.
-/

namespace ObeliskV3M.CoherentMixture

open Matrix
open scoped ComplexOrder

/-! ## 1. Joseph form and the vacuum floor (real quadrature covariances) -/

section Real

variable {n p : Type*}

/-- Over `ℝ` the conjugate transpose is the transpose. -/
theorem conjTranspose_real {a b : Type*} (A : Matrix a b ℝ) : Aᴴ = Aᵀ :=
  conjTranspose_eq_transpose_of_trivial A

/-- `T P Tᵀ ⪰ 0` whenever `P ⪰ 0`. -/
theorem conj_posSemidef [Fintype n] {P : Matrix n n ℝ} (hP : P.PosSemidef) {m : Type*} [Fintype m]
    (T : Matrix m n ℝ) : (T * P * Tᵀ).PosSemidef := by
  simpa [conjTranspose_real] using hP.mul_mul_conjTranspose_same T

/-- **Joseph form, general.** For `P ⪰ 0` and noise covariance `N ⪰ 0`, the posterior
`(I − K H) P (I − K H)ᵀ + K N Kᵀ` is `⪰ 0` for every gain `K` and observation matrix `H`. -/
theorem joseph_posSemidef [Fintype n] [DecidableEq n] [Fintype p] {P : Matrix n n ℝ} (hP : P.PosSemidef) (K : Matrix n p ℝ)
    (H : Matrix p n ℝ) {N : Matrix p p ℝ} (hN : N.PosSemidef) :
    ((1 - K * H) * P * (1 - K * H)ᵀ + K * N * Kᵀ).PosSemidef :=
  (conj_posSemidef hP _).add (conj_posSemidef hN K)

/-- **Joseph form, one scalar reading.** For `P ⪰ 0` and `ν ≥ 0`,
`(I − K hᵀ) P (I − K hᵀ)ᵀ + ν K Kᵀ ⪰ 0` for every gain vector `K` and observation vector `h`. -/
theorem joseph_rankOne_posSemidef [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosSemidef) (K h : n → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) :
    ((1 - vecMulVec K h) * P * (1 - vecMulVec K h)ᵀ + ν • vecMulVec K K).PosSemidef := by
  refine (conj_posSemidef hP _).add ?_
  have hK : (vecMulVec K K).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star K
  exact hK.smul hν

/-- The retained field after the tap: `T P_post Tᵀ ⪰ 0`. -/
theorem joseph_then_tap [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosSemidef) (K h : n → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) (T : Matrix n n ℝ) :
    (T * ((1 - vecMulVec K h) * P * (1 - vecMulVec K h)ᵀ + ν • vecMulVec K K) * Tᵀ).PosSemidef :=
  conj_posSemidef (joseph_rankOne_posSemidef hP K h hν) T

/-- `V_phys − ½ I = P`: `V_phys = ½ I + P ≥ ½ I` in the Loewner order exactly when `P ⪰ 0`. -/
theorem vphys_sub_half [DecidableEq n] (P : Matrix n n ℝ) : ((1 / 2 : ℝ) • (1 : Matrix n n ℝ) + P)
    - (1 / 2 : ℝ) • (1 : Matrix n n ℝ) = P := by
  abel

/-- `V_phys = ½ I + P` is positive definite whenever `P ⪰ 0`. -/
theorem vphys_posDef [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ((1 / 2 : ℝ) • (1 : Matrix n n ℝ) + P).PosDef := by
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)).PosDef :=
    PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  exact hhalf.add_posSemidef hP

/-- **Vacuum floor.** `½ xᵀx ≤ xᵀ (½ I + P) x` for every real `x`, whenever `P ⪰ 0`. -/
theorem vphys_quadratic_floor [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : n → ℝ) :
    (1 / 2 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix n n ℝ) + P) *ᵥ x) := by
  have h := hP.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at h
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

end Real

/-! ## 2. Passive-port silence (complex field amplitudes) -/

section Port

variable {k : Type*} [Fintype k]

/-- `R = m m† + C ⪰ 0` whenever `C ⪰ 0`. -/
theorem state_posSemidef (m : k → ℂ) {C : Matrix k k ℂ} (hC : C.PosSemidef) :
    (vecMulVec m (star m) + C).PosSemidef :=
  (posSemidef_vecMulVec_self_star m).add hC

/-- `⟨b, (m m†) b⟩ = ⟨b, m⟩ · conj ⟨b, m⟩`. -/
theorem mean_part (m b : k → ℂ) :
    star b ⬝ᵥ (vecMulVec m (star m) *ᵥ b) = (star b ⬝ᵥ m) * star (star b ⬝ᵥ m) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Port intensity.** `⟨b, R b⟩ = |⟨b, m⟩|² + ⟨b, C b⟩` for `R = m m† + C`. -/
theorem port_intensity_eq (m b : k → ℂ) (C : Matrix k k ℂ) :
    star b ⬝ᵥ ((vecMulVec m (star m) + C) *ᵥ b)
      = ((Complex.normSq (star b ⬝ᵥ m) : ℝ) : ℂ) + star b ⬝ᵥ (C *ᵥ b) := by
  rw [add_mulVec, dotProduct_add, mean_part, Complex.star_def, Complex.mul_conj]

/-- **Passive-port silence (R-026).** If `⟨b, R b⟩ = 0` for `R = m m† + C` with `C ⪰ 0`, then
`⟨b, m⟩ = 0` and `C b = 0`. -/
theorem port_silence (m b : k → ℂ) {C : Matrix k k ℂ} (hC : C.PosSemidef)
    (h0 : star b ⬝ᵥ ((vecMulVec m (star m) + C) *ᵥ b) = 0) :
    star b ⬝ᵥ m = 0 ∧ C *ᵥ b = 0 := by
  rw [port_intensity_eq] at h0
  have hq : 0 ≤ star b ⬝ᵥ (C *ᵥ b) := hC.dotProduct_mulVec_nonneg b
  have hn : (0 : ℂ) ≤ ((Complex.normSq (star b ⬝ᵥ m) : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  have hn0 : ((Complex.normSq (star b ⬝ᵥ m) : ℝ) : ℂ) = 0 :=
    le_antisymm (by rw [← h0]; exact le_add_of_nonneg_right hq) hn
  have hq0 : star b ⬝ᵥ (C *ᵥ b) = 0 := by rw [hn0, zero_add] at h0; exact h0
  refine ⟨?_, (hC.dotProduct_mulVec_zero_iff).mp hq0⟩
  exact Complex.normSq_eq_zero.mp (by exact_mod_cast hn0)

/-- The tap `T_e = I + c • b b†`. For the beam splitter `c = √ζ − 1`. -/
noncomputable def tap [DecidableEq k] (c : ℂ) (b : k → ℂ) : Matrix k k ℂ := 1 + c • vecMulVec b (star b)

/-- **A silent port leaves the mean alone**, for every coefficient `c`: `T_e m = m`. -/
theorem tap_fixes_mean [DecidableEq k] (c : ℂ) (m b : k → ℂ) (hbm : star b ⬝ᵥ m = 0) : tap c b *ᵥ m = m := by
  rw [tap, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hbm]
  simp

/-- **A silent port leaves the covariance alone**, for every coefficient `c`:
`T_e C T_e† = C` when `C` is Hermitian and `C b = 0`. -/
theorem tap_fixes_cov [DecidableEq k] (c : ℂ) (b : k → ℂ) {C : Matrix k k ℂ} (hH : C.IsHermitian)
    (hCb : C *ᵥ b = 0) : tap c b * C * (tap c b)ᴴ = C := by
  have hR : C * vecMulVec b (star b) = 0 := by
    rw [mul_vecMulVec, hCb]
    ext i j
    simp [vecMulVec_apply]
  have hL : vecMulVec b (star b) * C = 0 := by
    have h1 : star b ᵥ* C = star (Cᴴ *ᵥ b) := by
      rw [star_mulVec, conjTranspose_conjTranspose]
    rw [vecMulVec_mul, h1, hH.eq, hCb, star_zero]
    ext i j
    simp [vecMulVec_apply]
  have hT : (tap c b)ᴴ = 1 + star c • vecMulVec b (star b) := by
    rw [tap, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec,
      star_star]
  rw [hT, tap, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hL, smul_zero, add_zero,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hR, smul_zero, add_zero]

/-- **Zero gain at a silent port.** With `⟨b, R b⟩ = 0`, the covariance has no component along
the port (`C b = 0`, so any gain `C b / s` vanishes) and the predicted reading `⟨b, m⟩` is zero;
the tap then fixes both the mean and the covariance. No threshold enters. -/
theorem silent_gain [DecidableEq k] (c : ℂ) (m b : k → ℂ) {C : Matrix k k ℂ} (hC : C.PosSemidef)
    (h0 : star b ⬝ᵥ ((vecMulVec m (star m) + C) *ᵥ b) = 0) :
    C *ᵥ b = 0 ∧ star b ⬝ᵥ m = 0 ∧ tap c b *ᵥ m = m ∧ tap c b * C * (tap c b)ᴴ = C := by
  obtain ⟨hbm, hCb⟩ := port_silence m b hC h0
  exact ⟨hCb, hbm, tap_fixes_mean c m b hbm, tap_fixes_cov c b hC.isHermitian hCb⟩

end Port

/-! ## 3. Coherent displacement write -/

section Write

variable {k : Type*} [Fintype k]

/-- `Tr(v v†) = ⟨v, v⟩`. -/
theorem trace_outer (v : k → ℂ) : (vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
  rw [trace_vecMulVec, dotProduct_comm]

/-- `Tr R' − Tr R = ⟨m, f⟩ + ⟨f, m⟩ + ⟨f, f⟩` for `R' = (m + f)(m + f)† + C`, `R = m m† + C`. -/
theorem write_trace (m f : k → ℂ) (C : Matrix k k ℂ) :
    (vecMulVec (m + f) (star (m + f)) + C).trace - (vecMulVec m (star m) + C).trace
      = star m ⬝ᵥ f + star f ⬝ᵥ m + star f ⬝ᵥ f := by
  rw [trace_add, trace_add, trace_outer, trace_outer, star_add, add_dotProduct, dotProduct_add,
    dotProduct_add]
  ring

/-- `⟨v, v⟩ = ∑ |v_i|²` as a complex number. -/
theorem dot_self_normSq (v : k → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- **Coherent write identity.** `Tr R' − Tr R = 2 Re⟨m, f⟩ + ‖f‖²`, a real number of either
sign. -/
theorem write_identity (m f : k → ℂ) (C : Matrix k k ℂ) :
    (vecMulVec (m + f) (star (m + f)) + C).trace - (vecMulVec m (star m) + C).trace
      = ((2 * (star m ⬝ᵥ f).re + ∑ i, Complex.normSq (f i) : ℝ) : ℂ) := by
  have hconj : star f ⬝ᵥ m = star (star m ⬝ᵥ f) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [write_trace, hconj, dot_self_normSq, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- **Destructive interference.** For a drive along the mean, `f = a • m` with real `a`, the
change is `(2a + a²) ‖m‖²`: negative whenever `−2 < a < 0` and `m ≠ 0`. -/
theorem write_along_mean (m : k → ℂ) (a : ℝ) (C : Matrix k k ℂ) :
    (vecMulVec (m + (a : ℂ) • m) (star (m + (a : ℂ) • m)) + C).trace
      - (vecMulVec m (star m) + C).trace
      = (((2 * a + a ^ 2) * ∑ i, Complex.normSq (m i) : ℝ) : ℂ) := by
  rw [write_trace]
  have h1 : star m ⬝ᵥ ((a : ℂ) • m) = (a : ℂ) * (star m ⬝ᵥ m) := by rw [dotProduct_smul, smul_eq_mul]
  have h2 : star ((a : ℂ) • m) = (a : ℂ) • star m := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [h1, h2]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dot_self_normSq]
  push_cast
  ring

end Write

/-! ## 4. The passive beam-splitter tap is a contraction -/

section Tap

variable {k : Type*} [Fintype k]

/-- `(b b†)(b b†) = b b†` for a unit vector `b`. -/
theorem proj_idem (b : k → ℂ) (hb : star b ⬝ᵥ b = 1) :
    vecMulVec b (star b) * vecMulVec b (star b) = vecMulVec b (star b) := by
  rw [vecMulVec_mul_vecMulVec, hb, one_smul]

/-- **Tap Gram matrix.** For `⟨b, b⟩ = 1` and `ζ ≥ 0`, `T_e = I + (√ζ − 1) b b†` satisfies
`T_e† T_e = I − (1 − ζ) b b†`. -/
theorem tap_gram [DecidableEq k] (b : k → ℂ) (hb : star b ⬝ᵥ b = 1) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (tap ((Real.sqrt ζ : ℂ) - 1) b)ᴴ * tap ((Real.sqrt ζ : ℂ) - 1) b
      = 1 - ((1 - ζ : ℝ) : ℂ) • vecMulVec b (star b) := by
  set E := vecMulVec b (star b) with hE
  set c : ℂ := (Real.sqrt ζ : ℂ) - 1 with hc
  have hEH : Eᴴ = E := by rw [hE, conjTranspose_vecMulVec, star_star]
  have hcs : star c = c := by
    rw [hc, star_sub, star_one, Complex.star_def, Complex.conj_ofReal]
  have hsq : c * c + 2 * c = ((ζ - 1 : ℝ) : ℂ) := by
    have h := Real.mul_self_sqrt hζ
    rw [hc]
    have h' : ((Real.sqrt ζ : ℂ)) * (Real.sqrt ζ : ℂ) = (ζ : ℂ) := by exact_mod_cast h
    push_cast
    linear_combination h'
  have hT : (tap c b)ᴴ = tap c b := by
    rw [tap, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hEH, hcs]
  rw [hT, tap, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, proj_idem b hb, smul_smul]
  have : (1 : Matrix k k ℂ) + c • E + (c • E + (c * c) • E)
      = 1 + (c * c + 2 * c) • E := by
    rw [add_smul, two_mul, add_smul]; abel
  have h2 : ((ζ - 1 : ℝ) : ℂ) = -((1 - ζ : ℝ) : ℂ) := by push_cast; ring
  rw [this, hsq, h2, neg_smul]
  abel

/-- **The tap is a contraction.** For `⟨b, b⟩ = 1` and `0 ≤ ζ ≤ 1`, `I − T_e† T_e ⪰ 0`, i.e.
`T_e† T_e ≤ I`. -/
theorem tap_contraction [DecidableEq k] (b : k → ℂ) (hb : star b ⬝ᵥ b = 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (1 - (tap ((Real.sqrt ζ : ℂ) - 1) b)ᴴ * tap ((Real.sqrt ζ : ℂ) - 1) b).PosSemidef := by
  rw [tap_gram b hb hζ0, sub_sub_cancel]
  have h : (0 : ℝ) ≤ 1 - ζ := by linarith
  have hsm : ((1 - ζ : ℝ) : ℂ) • vecMulVec b (star b) = (1 - ζ) • vecMulVec b (star b) := by
    rw [Complex.coe_smul]
  rw [hsm]
  exact (posSemidef_vecMulVec_self_star b).smul h

end Tap

end ObeliskV3M.CoherentMixture
