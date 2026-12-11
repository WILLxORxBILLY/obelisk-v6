import ObeliskV6.Analysis.Junction.Compensator
import ObeliskV6.Bridges.CrossedJunction
import ObeliskV6.Forms.Mu4

/-!
# A closed gate field for the transfer needs two central squares and an eight-dimensional space

Follows `Junction.Compensator`, whose transfer `U` on the four-Majorana space has `U² = P` and
commutes with time reversal. Here the transfer is asked to come from two gates, one electric and
one magnetic, that commute, are exchanged by the electric–magnetic symmetry (realised by time
reversal), and whose product is `U`. That is what an abelian lift of the toric charge group
`𝒲 = ⟨e, m⟩ ≅ 𝔽₂²` with `f = e + m ↦ U` asks for.

## 1. The central kernel has rank at least two

Lift `𝒲` to an abelian group `Ŵ` with central kernel `K` of exponent 2; the square map
`q(x) = 2x̂ : 𝒲 → K` is additive, and the exchange acts on `K` by some `σ` with `σ (q e) = q m`.
* `central_kernel_rank_two`: if `q f = q e + q m ≠ 0` and `σ` is an involution carrying `q e` to
  `q m`, then `q e` and `q m` are linearly independent over `𝔽₂`. In particular
  `one_parity_not_enough`: with `K = ⟨P⟩` and the exchange acting trivially on it, `q f = 0`.
  One central parity cannot carry a fourth-order lift of `f`.
* `two_squares_attain`: `Ŵ = ℤ/4 ⊕ ℤ/4`, `ê = (1,0)`, `m̂ = (0,1)`: `2(ê + m̂) = 2ê + 2m̂`, the
  exchange swaps the two squares and keeps their sum. The bound is attained.

## 2. No commuting factorisation on the four-dimensional Fock space

* `no_factorization_on_fock`: there are no `E`, `M` on `ℂ⁴` with `EM = ME = U` and
  `M = T E T⁻¹`. The `−1` eigenspace of `U` is the line through `v = |00⟩ − i|11⟩`
  (`negEigen_line`); `E` and `M` preserve it, with eigenvalues `λ` and `λ̄` (time reversal sends
  `v` to `iv`), and `λ λ̄ = |λ|² ≠ −1`.

## 3. One auxiliary two-state reference suffices

On `ℂ⁴ ⊗ ℂ²` (`Matrix (Fin 4 × Fin 2) …`, Kronecker products), with `Q_± = (1 ± Y)/2` on the
reference and time reversal `M ⊗ 1` followed by complex conjugation:
* `E₀ = 1 ⊗ Q₊ + U ⊗ Q₋`, `M₀ = U ⊗ Q₊ + 1 ⊗ Q₋`.
* `E0_comm_M0`, `E0_mul_M0`: they commute and `E₀ M₀ = U ⊗ 1`.
* `T_E0`, `T_M0`: time reversal exchanges them.
* `E0_sq`, `M0_sq`: `E₀² = 1 ⊗ Q₊ + P ⊗ Q₋`, `M₀² = P ⊗ Q₊ + 1 ⊗ Q₋`; `squares_mul`:
  `E₀² M₀² = P ⊗ 1`. The total parity is the product of the two central squares.
* `E0_sq_comm_PA`, `M0_sq_comm_PA` (and `PB`): the central squares keep the relative parities,
  so the transfer is done by the product alone.
* `gates_faithful`: `E₀ⁱ M₀ʲ = 1` exactly when `4 ∣ i` and `4 ∣ j`; the sixteen-element group
  `ℤ/4 ⊕ ℤ/4` acts faithfully on eight dimensions.

Proved in the source but not here (next): that eight dimensions are the minimum for any space
carrying both parity sectors with these gate relations; the cochain statement that the closed
gate field `d(m̂ τ̂)` lifts the exported charge field with central compensator `κ`, and the
criterion `Sq¹ν ∈ b ⌣ H³` for a binary response to admit the lift.
-/

namespace Obelisk.Junction

open Matrix Complex Kronecker

noncomputable section

/-! ### 1. Two central squares -/

/-- **The central kernel has rank at least two.** -/
theorem central_kernel_rank_two {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (σ : K →+ K) (qe qm : K) (hσ : σ qe = qm) (hσσ : σ qm = qe) (hf : qe + qm ≠ 0) :
    LinearIndependent (ZMod 2) ![qe, qm] := by
  have he : qe ≠ 0 := fun h => hf (by rw [h, ← hσ, h, map_zero, add_zero])
  have hm : qm ≠ 0 := fun h => hf (by rw [h, ← hσσ, h, map_zero, add_zero])
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hs : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hs s with rfl | rfl <;> rcases hs t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at hst; exact absurd hst hm
  · simp at hst; exact absurd hst he
  · simp at hst; exact absurd hst hf

/-- **One central parity is not enough.** If the exchange acts trivially on the kernel, the
square of `f = e + m` vanishes. -/
theorem one_parity_not_enough {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (qe qm : K) (h : qe = qm) : qe + qm = 0 := by
  rw [h, ← two_smul (ZMod 2) qm]; simp [show (2 : ZMod 2) = 0 from rfl]

/-- **Two central squares attain the bound.** In `ℤ/4 ⊕ ℤ/4` the square of `ê + m̂` is the sum of
the two squares, nonzero, and the exchange swaps the squares and keeps their sum. -/
theorem two_squares_attain :
    let e : ZMod 4 × ZMod 4 := (1, 0)
    let m : ZMod 4 × ZMod 4 := (0, 1)
    2 • (e + m) = 2 • e + 2 • m ∧ 2 • (e + m) ≠ 0 ∧ 2 • e ≠ 2 • m ∧
      (2 • e).swap = 2 • m := by decide

/-! ### 2. No factorisation on `ℂ⁴` -/

/-- The `−1` eigenvector of the transfer in the even sector. -/
def v : Fin 4 → ℂ := ![1, 0, 0, -I]

theorem U_v : U *ᵥ v = -v := by
  rw [U_eq]; ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The `−1` eigenspace of `U` is the line through `v`. -/
theorem negEigen_line (w : Fin 4 → ℂ) (h : U *ᵥ w = -w) : w = w 0 • v := by
  rw [U_eq] at h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 h2 h3
  have e1 : w 1 = 0 := by linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h2
  have e2 : w 2 = 0 := by linear_combination h1 - e1
  have e3 : w 3 = -I * w 0 := by linear_combination h3
  ext i; fin_cases i <;> simp [v, e1, e2, e3, mul_comm]

/-- `v̄`, the complex conjugate of `v`. -/
def vbar : Fin 4 → ℂ := fun i => starRingEnd ℂ (v i)

/-- Time reversal sends `v` to `i v`. -/
theorem T_v : M *ᵥ vbar = I • v := by
  ext i; fin_cases i <;> simp [v, vbar, M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **No commuting factorisation of the transfer on the Fock space.** -/
theorem no_factorization_on_fock (E N : Matrix (Fin 4) (Fin 4) ℂ) (hc : E * N = N * E)
    (hp : E * N = U) (hT : N * M = M * E.map (starRingEnd ℂ)) : False := by
  -- `E` and `N` commute with `U`, so they keep its `−1` eigenspace.
  have hEU : E * U = U * E := by
    rw [← hp]; conv_lhs => rw [hc]
    rw [← Matrix.mul_assoc]
  have hNU : N * U = U * N := by
    rw [← hp, ← Matrix.mul_assoc, ← hc]
  have eig : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, A * U = U * A → A *ᵥ v = (A *ᵥ v) 0 • v := by
    intro A hA
    apply negEigen_line
    rw [Matrix.mulVec_mulVec, ← hA, ← Matrix.mulVec_mulVec, U_v, Matrix.mulVec_neg]
  obtain ⟨l, hl⟩ : ∃ l, (E *ᵥ v) 0 = l := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (N *ᵥ v) 0 = n := ⟨_, rfl⟩
  have hE := eig E hEU
  have hN := eig N hNU
  rw [hl] at hE
  rw [hn] at hN
  have hv0 : v 0 = 1 := by simp [v]
  -- the product acts on `v` by `−1`
  have prod : n * l = -1 := by
    have h : E *ᵥ (N *ᵥ v) = -v := by rw [Matrix.mulVec_mulVec, hp, U_v]
    rw [hN, Matrix.mulVec_smul, hE, smul_smul] at h
    have := congrFun h 0
    rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hv0] at this
    linear_combination this
  -- time reversal: `N (T v) = T (E v)`, so `n = conj l`
  have tr_eq : n = starRingEnd ℂ l := by
    have h := congrArg (· *ᵥ vbar) hT
    simp only [← Matrix.mulVec_mulVec] at h
    have h2 : (E.map (starRingEnd ℂ)) *ᵥ vbar = starRingEnd ℂ l • vbar := by
      have : (E.map (starRingEnd ℂ)) *ᵥ vbar = fun i => starRingEnd ℂ ((E *ᵥ v) i) := by
        ext i; simp [Matrix.mulVec, dotProduct, vbar, map_sum]
      rw [this, hE]; ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul, vbar]
    rw [T_v, Matrix.mulVec_smul, hN, h2, Matrix.mulVec_smul, T_v, smul_smul, smul_smul] at h
    have h0 := congrFun h 0
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hv0] at h0
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h0)
  rw [tr_eq] at prod
  exact single_qtype_obstruction l prod

/-! ### 3. Eight dimensions: the two gates -/

/-- The imaginary Pauli matrix of the reference. -/
def Yaux : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
/-- The two reference projectors `Q_± = (1 ± Y)/2`. -/
def Qp : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 + Yaux)
def Qm : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 - Yaux)

theorem Qp_eq : Qp = !![2⁻¹, -(2⁻¹ * I); 2⁻¹ * I, 2⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qp, Yaux]
theorem Qm_eq : Qm = !![2⁻¹, 2⁻¹ * I; -(2⁻¹ * I), 2⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qm, Yaux]

/-- Entry-by-entry computation on `2 × 2` matrices with entries in `ℚ(i)`. -/
macro "qcalc" : tactic => `(tactic| (
    simp only [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> (try ring_nf) <;> (try simp [Complex.ext_iff]) <;>
      (try norm_num)))

theorem Qp_sq : Qp * Qp = Qp := by rw [Qp_eq]; qcalc
theorem Qm_sq : Qm * Qm = Qm := by rw [Qm_eq]; qcalc
theorem Qp_Qm : Qp * Qm = 0 := by rw [Qp_eq, Qm_eq]; qcalc
theorem Qm_Qp : Qm * Qp = 0 := by rw [Qp_eq, Qm_eq]; qcalc
theorem Qp_add_Qm : Qp + Qm = 1 := by rw [Qp_eq, Qm_eq]; qcalc
/-- Complex conjugation exchanges the two reference projectors. -/
theorem conj_Qp : Qp.map (starRingEnd ℂ) = Qm := by
  rw [Qp_eq, Qm_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat]
theorem conj_Qm : Qm.map (starRingEnd ℂ) = Qp := by
  rw [Qp_eq, Qm_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat]

/-- An operator on the eight-dimensional space `ℂ⁴ ⊗ ℂ²`. -/
abbrev Op8 := Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ

/-- The electric gate `E₀ = 1 ⊗ Q₊ + U ⊗ Q₋`. -/
def E0 : Op8 := (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Qp + U ⊗ₖ Qm
/-- The magnetic gate `M₀ = U ⊗ Q₊ + 1 ⊗ Q₋`. -/
def M0 : Op8 := U ⊗ₖ Qp + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Qm

/-- Time reversal on the eight-dimensional space: `A ↦ (M ⊗ 1) Ā (M⁻¹ ⊗ 1)`. -/
def tr8 (A : Op8) : Op8 :=
  (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A.map (starRingEnd ℂ) *
    (Minv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- A general form for the operators below: `A ⊗ Q₊ + B ⊗ Q₋`. -/
def split (A B : Matrix (Fin 4) (Fin 4) ℂ) : Op8 := A ⊗ₖ Qp + B ⊗ₖ Qm

theorem split_mul (A B C D : Matrix (Fin 4) (Fin 4) ℂ) :
    split A B * split C D = split (A * C) (B * D) := by
  simp only [split, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Qp_sq, Qm_sq,
    Qp_Qm, Qm_Qp, Matrix.kronecker_zero, add_zero, zero_add]

theorem split_one : split 1 1 = 1 := by
  rw [split, ← Matrix.kronecker_add, Qp_add_Qm, Matrix.one_kronecker_one]

theorem split_same (A : Matrix (Fin 4) (Fin 4) ℂ) : split A A = A ⊗ₖ 1 := by
  rw [split, ← Matrix.kronecker_add, Qp_add_Qm]

theorem split_inj {A B C D : Matrix (Fin 4) (Fin 4) ℂ} (h : split A B = split C D) :
    A = C ∧ B = D := by
  have hp : split A B * split 1 0 = split C D * split 1 0 := by rw [h]
  have hm : split A B * split 0 1 = split C D * split 0 1 := by rw [h]
  rw [split_mul, split_mul, mul_one, mul_zero, mul_one, mul_zero] at hp
  rw [split_mul, split_mul, mul_one, mul_zero, mul_one, mul_zero] at hm
  have q1 : Qp 0 0 ≠ 0 := by rw [Qp_eq]; simp
  have q2 : Qm 0 0 ≠ 0 := by rw [Qm_eq]; simp
  constructor
  · ext i j
    have := congrFun (congrFun hp (i, 0)) (j, 0)
    simp only [split, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul,
      add_zero] at this
    exact mul_right_cancel₀ q1 this
  · ext i j
    have := congrFun (congrFun hm (i, 0)) (j, 0)
    simp only [split, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul,
      zero_add] at this
    exact mul_right_cancel₀ q2 this

theorem E0_split : E0 = split 1 U := rfl
theorem M0_split : M0 = split U 1 := rfl

theorem E0_comm_M0 : E0 * M0 = M0 * E0 := by
  rw [E0_split, M0_split, split_mul, split_mul]; simp

/-- **The two gates multiply to the transfer.** -/
theorem E0_mul_M0 : E0 * M0 = U ⊗ₖ 1 := by
  rw [E0_split, M0_split, split_mul, one_mul, mul_one, split_same]

theorem tr8_split (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    tr8 (split A B) = split (tr B) (tr A) := by
  have e : (A ⊗ₖ Qp + B ⊗ₖ Qm).map (starRingEnd ℂ) =
      A.map (starRingEnd ℂ) ⊗ₖ Qp.map (starRingEnd ℂ) +
        B.map (starRingEnd ℂ) ⊗ₖ Qm.map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.kroneckerMap_apply]
  rw [tr8, split, e, conj_Qp, conj_Qm, split, tr, tr]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  abel

theorem tr_one : tr 1 = 1 := by rw [tr]; simp [M_Minv]

/-- **Time reversal exchanges the two gates.** -/
theorem T_E0 : tr8 E0 = M0 := by rw [E0_split, tr8_split, T_U, tr_one]; rfl
theorem T_M0 : tr8 M0 = E0 := by rw [M0_split, tr8_split, T_U, tr_one]; rfl

theorem E0_sq : E0 * E0 = split 1 P := by rw [E0_split, split_mul, U_sq, one_mul]
theorem M0_sq : M0 * M0 = split P 1 := by rw [M0_split, split_mul, U_sq, one_mul]

/-- **The total parity is the product of the two central squares.** -/
theorem squares_mul : (E0 * E0) * (M0 * M0) = P ⊗ₖ 1 := by
  rw [E0_sq, M0_sq, split_mul, one_mul, mul_one, split_same]

theorem PA_comm_P : PA * P = P * PA := by mcalc
theorem PB_comm_P : PB * P = P * PB := by mcalc

/-- The central squares keep the relative parity of `A`. -/
theorem E0_sq_comm_PA : (E0 * E0) * (PA ⊗ₖ 1) = (PA ⊗ₖ 1) * (E0 * E0) := by
  rw [E0_sq, ← split_same, split_mul, split_mul, PA_comm_P]; simp
theorem M0_sq_comm_PA : (M0 * M0) * (PA ⊗ₖ 1) = (PA ⊗ₖ 1) * (M0 * M0) := by
  rw [M0_sq, ← split_same, split_mul, split_mul, PA_comm_P]; simp
/-- The central squares keep the relative parity of `B`. -/
theorem E0_sq_comm_PB : (E0 * E0) * (PB ⊗ₖ 1) = (PB ⊗ₖ 1) * (E0 * E0) := by
  rw [E0_sq, ← split_same, split_mul, split_mul, PB_comm_P]; simp
theorem M0_sq_comm_PB : (M0 * M0) * (PB ⊗ₖ 1) = (PB ⊗ₖ 1) * (M0 * M0) := by
  rw [M0_sq, ← split_same, split_mul, split_mul, PB_comm_P]; simp

theorem split_pow (A B : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    split A B ^ n = split (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [split_one]
  | succ n ih => rw [pow_succ, ih, split_mul, ← pow_succ, ← pow_succ]

theorem U_pow_eq_one_iff (n : ℕ) : U ^ n = 1 ↔ 4 ∣ n := by
  have hP1 : P ≠ 1 := by
    intro h; have := congrFun (congrFun h 1) 1; simp [P] at this; norm_num at this
  have hU1 : U ≠ 1 := by
    intro h; have := congrFun (congrFun h 0) 0; rw [U_eq] at this; simp at this
  have hPU : P * U ≠ 1 := by
    intro h; have := congrFun (congrFun h 3) 0; rw [U_eq] at this
    simp [P, Matrix.diagonal_mul] at this
  have hPpow : ∀ a : ℕ, P ^ a = P ^ (a % 2) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, sq, P_sq, one_pow, one_mul]
  rw [U_pow, hPpow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
    simp [h1, h2, hP1, hU1, hPU] <;> omega

theorem E0_pow_four : E0 ^ 4 = 1 := by
  rw [E0_split, split_pow, one_pow, (U_pow_eq_one_iff 4).mpr (dvd_refl 4), split_one]

/-- **The sixteen-element gate group acts faithfully**: `E₀ⁱ M₀ʲ = 1` exactly when `4 ∣ i` and
`4 ∣ j`. -/
theorem gates_faithful (i j : ℕ) : E0 ^ i * M0 ^ j = 1 ↔ 4 ∣ i ∧ 4 ∣ j := by
  rw [E0_split, M0_split, split_pow, split_pow, split_mul, one_pow, one_pow, one_mul, mul_one,
    ← split_one]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := split_inj h
    exact ⟨(U_pow_eq_one_iff i).mp h2, (U_pow_eq_one_iff j).mp h1⟩
  · rintro ⟨hi, hj⟩
    rw [(U_pow_eq_one_iff i).mpr hi, (U_pow_eq_one_iff j).mpr hj]

/-- **Join to `Bridges.CrossedJunction`:** the `ε = 0` subgroup `(x, y, 0)` of the 32-element
crossed-module junction group `CrossedJunction.G` reproduces the `ℤ/4 ⊕ ℤ/4` gate group `⟨E₀, M₀⟩`
with `eh * mh = fh` and `fh * fh = P`. -/
theorem crossedJunction_gate_subgroup :
    (∀ x1 y1 x2 y2 : Fin 4,
      ObeliskV6.Bridges.CrossedJunction.gmul
        (ObeliskV6.Bridges.CrossedJunction.mk x1.val y1.val 0)
        (ObeliskV6.Bridges.CrossedJunction.mk x2.val y2.val 0) =
      ObeliskV6.Bridges.CrossedJunction.mk (x1.val + x2.val) (y1.val + y2.val) 0) ∧
    ObeliskV6.Bridges.CrossedJunction.gmul
      ObeliskV6.Bridges.CrossedJunction.eh ObeliskV6.Bridges.CrossedJunction.mh =
      ObeliskV6.Bridges.CrossedJunction.fh ∧
    ObeliskV6.Bridges.CrossedJunction.gmul
      ObeliskV6.Bridges.CrossedJunction.fh ObeliskV6.Bridges.CrossedJunction.fh =
      ObeliskV6.Bridges.CrossedJunction.P := by
  decide +kernel

/-- **Join to `Forms.Mu4`:** the toric topological-spin form `(q(e), q(m), q(f)) = (0, 0, 2)` in
`ℤ/4` (`e, m` bosonic, `f = e + m` fermionic with `U² = P`, mutual braiding `Bil(q)(e, m) = 2`) is
one of the four exchange-symmetric nondegenerate quadratic forms on `ℤ/2 ⊕ ℤ/2` in `Mu4.Qsym`. -/
theorem toric_charge_in_mu4_survivors :
    (0, 0, 2) ∈ ObeliskV6.Forms.Mu4.Qsym ∧
    ObeliskV6.Forms.Mu4.ev (0, 0, 2) (1, 1) = 2 ∧
    ObeliskV6.Forms.Mu4.bil (0, 0, 2) (1, 0) (0, 1) = 2 := by
  decide

end

end Obelisk.Junction
