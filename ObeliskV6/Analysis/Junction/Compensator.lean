import Mathlib

/-!
# The junction between the two boundaries: a fourth-order compensator, and `U² = P` from Kramers

The toric code `Z(Vec_{ℤ/2})` has two gapped boundaries, the electric one `M_e = Vec_{ℤ/2}` and
the magnetic one `M_m = Vec`. The simple junction `D` between them is not invertible:
`D̄ D = I_e ⊕ L_e`, `D D̄ = I_m ⊕ L_m`. This module builds, as finite operator algebra, what that
junction carries. It is the operator side of the relative sign that no Wilson charge lifts.

Taken from the literature (used in prose, not as hypotheses here): the module categories of
`Vec_{ℤ/2}` and their hom-categories (Kitaev–Kong, *Models for gapped boundaries and domain walls*,
Commun. Math. Phys. 313 (2012) 351–373, §3); the restrictions `e ↦ (I_e, L_m)`, `m ↦ (L_e, I_m)`,
`f ↦ (L_e, L_m)` of the bulk anyons; the q-type junction with odd endomorphism algebra `Cl₁`
(Aasen–Lake–Walker, *Fermion condensation and super pivotal categories*, J. Math. Phys. 60 (2019)
121901, §2). From these, the endpoint absorptions on a marked junction, and the four-junction
return space `Hom(I_e, D̄ D D̄ D)` of dimension 2 with grade basis, are the matrices below.

## 1. The two endpoint absorptions anticommute

* `absorb_anticomm`: the absorption `A : D L_e ≅ D` swaps the two grades (`X`), the absorption
  `B : L_m D ≅ D` is the sign `Z`; the two orders of absorbing both endpoint charges differ by
  `−1`. `absorb_rephase`: no rescaling of `A` and `B` removes the sign.
* `both_boundaries_blind`: keep both boundary charge groups, `𝒲 ≅ 𝔽₂ ⊕ 𝔽₂` with `f = (1,1)`;
  every element fixed by the electric–magnetic exchange has channel value `p = x + y = 0`. So the
  two boundary charge groups together do not supply the missing generator.

## 2. The compensator is a 45° rotation on the return space

On the return space, `X` changes the intermediate grade and `Z` reads it. `J₀ = XZ`,
`H = (X + Z)/√2` (the recoupling between the two pairings), `Q = (1 + J₀)/√2`.
* `J0_sq`: `J₀² = −1`. `H_sq`, `H_X`: `H² = 1`, `H X = Z H`. `H_J0`: `H J₀ = −J₀ H`.
* `Q_sq`: `Q² = J₀`, so `Q⁴ = −1` and `Q⁸ = 1` (`Q_pow_four`, `Q_pow_eight`).
* `H_Q_H`: `H Q H = −Q J₀`. Projectively, the exchange sends `q ↦ q f` with `f = [J₀]`: the
  compensating law. It holds with `q² = f` (`Q_sq`), not with `q² = 1`.
* `X_Q_X`: `X Q X = Q⁻¹` (`Q_Qinv`), so `[X]` and `[Q]` generate the dihedral group of order 8.
* `X_mul_Q`: `X Q = H`, the recoupling itself.
* `invariant_detector_unique`: a real symmetric involution `U` with `U J₀ = −J₀ U` (channel value 1)
  and `H U = U H` (exchange invariant) is `H` or `−H`.

## 3. One odd endpoint cannot carry `T² = P`; a Kramers pair reverses its own parity

* `single_qtype_obstruction`: if an antiunitary `T` sends the one odd generator `γ` to `zγ`, then
  `T²` sends it to `|z|² γ`, never to `−γ`.
* `kramers_pair_reverses_parity`: for a conjugate-linear ring map `θ` with `θ γ₁ = γ₂`,
  `θ γ₂ = −γ₁` and `γ₁γ₂ = −γ₂γ₁`, the local parity `−iγ₁γ₂` goes to its negative. So the parity
  of one Majorana Kramers pair is a relative distinction, not total parity.

## 4. Two complementary Kramers pairs: the transfer `U` with `U² = P`

Four Majorana operators `γ₁ … γ₄` on the Fock space `ℂ⁴` of two modes (basis `|n_A n_B⟩` in the
order `00, 10, 01, 11`, Jordan–Wigner), local parities `P_A = −iγ₁γ₂`, `P_B = −iγ₃γ₄`, total
parity `P = P_A P_B`. Time reversal is `T = M ∘ (complex conjugation)` with
`T|00⟩ = |11⟩`, `T|11⟩ = |00⟩`, `T|10⟩ = −i|01⟩`, `T|01⟩ = i|10⟩`; it acts on an operator by
`tr A = M Ā M⁻¹`.
* `gamma_sq`, `gamma_anticomm`: the Clifford relations. `PA_eq`, `PB_eq`, `P_eq`: the parities.
* `T_gamma`: `Tγ₁T⁻¹ = γ₂`, `Tγ₂T⁻¹ = −γ₁`, `Tγ₃T⁻¹ = γ₄`, `Tγ₄T⁻¹ = −γ₃`.
* `T_sq`: `T² = M M̄ = P`. `T_PA`, `T_PB`, `T_P`: `T` reverses `P_A` and `P_B` and keeps `P`.
* `U = B₁(P₊ − iP₋)` with `B₁ = iγ₁γ₃`: `U_unitary`, `U_comm_P`, `U_anticomm_PA`,
  `U_anticomm_PB`, `T_U`, and `U_sq : U² = P`. `U_pow`: `Uⁿ = P^(n/2) U^(n mod 2)`, the carry.
* `transfer_sq_forced`: **every** unitary `V` that commutes with `P`, anticommutes with `P_A`
  and commutes with `T` has `V² = P`. In the even sector the transfer is an involution, in the odd
  sector it has order 4, and nothing about the choice of `V` changes that.

Next: the no-go for an abelian compensator on `ℂ² ⊗ K` for any multiplicity space `K` (the
commutant argument, FB 44 §IX); the extended gate cochain with two central squares on eight
dimensions (`Junction.GateCochain`).
-/

namespace Obelisk.Junction

open Matrix Complex

noncomputable section

/-! ### 1. The two endpoint absorptions -/

/-- The grade swap: absorbing the electric endpoint charge. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
/-- The grade sign: absorbing the magnetic endpoint charge. -/
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- **The two orders of absorbing both endpoint charges differ by a sign.** -/
theorem absorb_anticomm : Z * X = -(X * Z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z]

/-- Rescaling the two absorptions does not remove the sign. -/
theorem absorb_rephase (α β : ℝ) : (β • Z) * (α • X) = -((α • X) * (β • Z)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, absorb_anticomm, smul_neg, mul_comm β α]

/-- **Both boundary charge groups together are blind to the channel.** In `𝔽₂ ⊕ 𝔽₂`, with the
exchange swapping the two coordinates, every fixed element has channel value `x + y = 0`. -/
theorem both_boundaries_blind :
    ∀ w : ZMod 2 × ZMod 2, (w.2, w.1) = w → w.1 + w.2 = 0 := by decide

/-! ### 2. The return space and the compensator -/

/-- `J₀ = XZ`, the label of the fermion `f`. -/
def J0 : Matrix (Fin 2) (Fin 2) ℝ := X * Z
/-- The recoupling `H = (X + Z)/√2`. -/
def H : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • (X + Z)
/-- The compensator `Q = (1 + J₀)/√2`, a rotation by 45°. -/
def Q : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • (1 + J0)
/-- Its inverse `(1 − J₀)/√2`. -/
def Qinv : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • (1 - J0)

theorem J0_eq : J0 = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J0, X, Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem H_eq : H = !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H, X, Z]

theorem Q_eq : Q = !![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, J0_eq]

theorem Qinv_eq :
    Qinv = !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qinv, J0_eq]

private theorem r2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private theorem r3 : (Real.sqrt 2)⁻¹ ^ 3 = (Real.sqrt 2)⁻¹ / 2 := by
  rw [pow_succ, r2]; ring

/-- Entry-by-entry computation of a product of explicit `2 × 2` matrices with entries `±1/√2`. -/
macro "rcalc" : tactic => `(tactic| (
    simp only [Matrix.mul_fin_two, Matrix.neg_of, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> (try ring_nf) <;> (try simp only [r2, r3]) <;>
      (try ring_nf)))

theorem J0_sq : J0 * J0 = -1 := by rw [J0_eq]; rcalc

theorem H_sq : H * H = 1 := by rw [H_eq]; rcalc

/-- **The recoupling exchanges the two absorptions.** -/
theorem H_X : H * X = Z * H := by rw [H_eq, X, Z]; rcalc

theorem H_J0 : H * J0 = -(J0 * H) := by rw [H_eq, J0_eq]; rcalc

/-- **`Q² = J₀`: the compensator squares to the fermion label.** -/
theorem Q_sq : Q * Q = J0 := by rw [Q_eq, J0_eq]; rcalc

theorem Q_pow_four : Q ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, Q_sq, J0_sq]

theorem Q_pow_eight : Q ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, Q_pow_four]; simp

theorem Q_Qinv : Q * Qinv = 1 := by rw [Q_eq, Qinv_eq]; rcalc

/-- **The exchange sends `q` to `q f`**: `H Q H = −Q J₀`. -/
theorem H_Q_H : H * Q * H = -(Q * J0) := by rw [H_eq, Q_eq, J0_eq]; rcalc

/-- `X Q X = Q⁻¹`: the group of `[X]` and `[Q]` is dihedral of order 8. -/
theorem X_Q_X : X * Q * X = Qinv := by rw [Q_eq, Qinv_eq, X]; rcalc

/-- `X Q = H`: the absorption followed by the compensator is the recoupling. -/
theorem X_mul_Q : X * Q = H := by rw [Q_eq, H_eq, X]; rcalc

/-- **The invariant detector is unique.** A real symmetric involution on the return space that
anticommutes with `J₀` (channel value 1) and commutes with the recoupling is `±H`. -/
theorem invariant_detector_unique (U : Matrix (Fin 2) (Fin 2) ℝ) (hs : Uᵀ = U)
    (hJ : U * J0 = -(J0 * U)) (hH : H * U = U * H) (hU : U * U = 1) : U = H ∨ U = -H := by
  have e := congrFun (congrFun hs 0) 1
  have f := congrFun (congrFun hJ 0) 1
  have g := congrFun (congrFun hH 0) 1
  have k := congrFun (congrFun hU 0) 0
  simp only [J0_eq, H_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.one_apply] at e f g k
  simp at e f g k
  have h10 : U 1 0 = U 0 1 := e
  have h11 : U 1 1 = - U 0 0 := by linarith
  have hsq : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have h01 : U 0 1 = U 0 0 := by
    have : (Real.sqrt 2)⁻¹ * (U 0 1 + U 1 1) = (Real.sqrt 2)⁻¹ * (U 0 0 - U 0 1) := by
      linear_combination g
    have := mul_left_cancel₀ hsq this
    linarith
  have hn : U 0 0 * U 0 0 + U 0 1 * U 0 1 = 1 := by rw [h10] at k; linarith
  rw [h01] at hn
  have hu : U 0 0 = (Real.sqrt 2)⁻¹ ∨ U 0 0 = -(Real.sqrt 2)⁻¹ := by
    have : (U 0 0 - (Real.sqrt 2)⁻¹) * (U 0 0 + (Real.sqrt 2)⁻¹) = 0 := by
      have := r2; ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hu with hu | hu
  · left; rw [H_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hu, h01, h10, h11]
  · right; rw [H_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hu, h01, h10, h11]

/-! ### 3. One odd endpoint, and one Kramers pair -/

/-- **One q-type endpoint cannot carry `T² = P`.** An antiunitary that scales the single odd
generator by `z` scales it twice by `z̄ z = |z|² ≥ 0`, never by `−1`. -/
theorem single_qtype_obstruction (z : ℂ) : starRingEnd ℂ z * z ≠ -1 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [mul_comm, Complex.mul_conj] at h1
  simp at h1
  linarith [Complex.normSq_nonneg z]

/-- **One Majorana Kramers pair reverses its own parity.** For a ring map `θ` that conjugates
complex scalars and sends `γ₁ ↦ γ₂ ↦ −γ₁`, the local parity `−iγ₁γ₂` goes to its negative. -/
theorem kramers_pair_reverses_parity {A : Type*} [Ring A] [Algebra ℂ A] (θ : A →+* A)
    (hθ : ∀ (c : ℂ) (a : A), θ (c • a) = starRingEnd ℂ c • θ a)
    (γ₁ γ₂ : A) (h1 : θ γ₁ = γ₂) (h2 : θ γ₂ = -γ₁) (hac : γ₁ * γ₂ = -(γ₂ * γ₁)) :
    θ ((-Complex.I) • (γ₁ * γ₂)) = -((-Complex.I) • (γ₁ * γ₂)) := by
  rw [hθ, map_mul, h1, h2]
  simp only [map_neg, Complex.conj_I, neg_neg, mul_neg, smul_neg, neg_smul]
  rw [show γ₂ * γ₁ = -(γ₁ * γ₂) by rw [hac]; simp]
  simp

/-! ### 4. Two complementary Kramers pairs on `ℂ⁴` -/

/-- Majorana operators on the Fock space of two modes, basis `00, 10, 01, 11`. -/
def g1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
def g2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -I, 0, 0; I, 0, 0, 0; 0, 0, 0, -I; 0, 0, I, 0]
def g3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
def g4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -I, 0; 0, 0, 0, I; I, 0, 0, 0; 0, -I, 0, 0]

/-- The local parity of attachment `A`. -/
def PA : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, -1, 1, -1]
/-- The local parity of attachment `B`. -/
def PB : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, -1, -1]
/-- Total fermion parity. -/
def P : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, -1, -1, 1]

/-- The unitary part of time reversal: `T = M ∘ conj`. -/
def M : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, I, 0; 0, -I, 0, 0; 1, 0, 0, 0]
/-- The inverse of `M`. -/
def Minv : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, I, 0; 0, -I, 0, 0; 1, 0, 0, 0]

/-- Conjugation of an operator by `T`: `A ↦ M Ā M⁻¹`. -/
def tr (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  M * A.map (starRingEnd ℂ) * Minv

/-- Entry-by-entry computation of a product of explicit `4 × 4` matrices. -/
macro "mcalc" : tactic => `(tactic| (
    ext i j
    simp only [tr, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [g1, g2, g3, g4, PA, PB, P, M, Minv, Matrix.diagonal, Matrix.one_apply] <;>
      (try ring_nf) <;> (try simp [Complex.ext_iff]) <;> (try norm_num)))

theorem M_Minv : M * Minv = 1 := by mcalc

theorem gamma_sq : g1 * g1 = 1 ∧ g2 * g2 = 1 ∧ g3 * g3 = 1 ∧ g4 * g4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> mcalc

theorem gamma_anticomm :
    g1 * g2 = -(g2 * g1) ∧ g1 * g3 = -(g3 * g1) ∧ g1 * g4 = -(g4 * g1) ∧
    g2 * g3 = -(g3 * g2) ∧ g2 * g4 = -(g4 * g2) ∧ g3 * g4 = -(g4 * g3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mcalc

theorem PA_eq : PA = (-I) • (g1 * g2) := by mcalc
theorem PB_eq : PB = (-I) • (g3 * g4) := by mcalc
theorem P_eq : P = PA * PB := by mcalc

/-- Time reversal exchanges the two Majoranas of each pair. -/
theorem T_gamma : tr g1 = g2 ∧ tr g2 = -g1 ∧ tr g3 = g4 ∧ tr g4 = -g3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> mcalc

/-- **`T² = P`**: applying `T` twice is `M M̄`, total parity. -/
theorem T_sq : M * M.map (starRingEnd ℂ) = P := by mcalc

theorem T_PA : tr PA = -PA := by mcalc
theorem T_PB : tr PB = -PB := by mcalc
/-- Time reversal keeps total parity. -/
theorem T_P : tr P = P := by mcalc

/-- The transfer `U = B₁(P₊ − iP₋)`, `B₁ = iγ₁γ₃`, `P_± = (1 ± P)/2`. -/
def U : Matrix (Fin 4) (Fin 4) ℂ :=
  (I • (g1 * g3)) * ((2 : ℂ)⁻¹ • (1 + P) - I • ((2 : ℂ)⁻¹ • (1 - P)))

theorem U_eq : U = !![0, 0, 0, -I; 0, 0, 1, 0; 0, -1, 0, 0; I, 0, 0, 0] := by
  unfold U; mcalc

theorem U_unitary : Uᴴ * U = 1 := by
  rw [U_eq]; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem U_comm_P : U * P = P * U := by rw [U_eq]; mcalc
/-- The transfer reverses the relative parity of `A`. -/
theorem U_anticomm_PA : U * PA = -(PA * U) := by rw [U_eq]; mcalc
/-- The transfer reverses the relative parity of `B`. -/
theorem U_anticomm_PB : U * PB = -(PB * U) := by rw [U_eq]; mcalc
/-- The transfer commutes with time reversal. -/
theorem T_U : tr U = U := by rw [U_eq]; mcalc

/-- **`U² = P`.** -/
theorem U_sq : U * U = P := by rw [U_eq]; mcalc

theorem P_sq : P * P = 1 := by mcalc

/-- **The carry law** `Uⁿ = P^⌊n/2⌋ U^(n mod 2)`. -/
theorem U_pow (n : ℕ) : U ^ n = P ^ (n / 2) * U ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, U_sq]

/-- **Every symmetric parity transfer squares to total parity.** A unitary `V` that commutes with
`P`, reverses `P_A` and commutes with time reversal has `V² = P`. -/
private theorem zero_of_comm (x a b : ℂ) (h : x * a = b * x) (hab : a ≠ b) : x = 0 := by
  have : x * (a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hab

private theorem zero_of_anti (x a b : ℂ) (h : x * a = -(b * x)) (hab : a ≠ -b) : x = 0 := by
  have : x * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (eq_neg_of_add_eq_zero_left h) hab

/-- **Every symmetric parity transfer squares to total parity.** A unitary `V` that commutes with
`P`, reverses `P_A` and commutes with time reversal has `V² = P`. -/
theorem transfer_sq_forced (V : Matrix (Fin 4) (Fin 4) ℂ) (hP : V * P = P * V)
    (hA : V * PA = -(PA * V)) (hT : M * V.map (starRingEnd ℂ) = V * M) (hV : Vᴴ * V = 1) :
    V * V = P := by
  have p : ∀ i j, V i j * ![1, -1, -1, 1] j = ![1, -1, -1, 1] i * V i j := fun i j => by
    have := congrFun (congrFun hP i) j
    simpa [P, Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have a : ∀ i j, V i j * ![1, -1, 1, -1] j = -(![1, -1, 1, -1] i * V i j) := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa [PA, Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have zp : ∀ i j, ![(1 : ℂ), -1, -1, 1] j ≠ ![1, -1, -1, 1] i → V i j = 0 :=
    fun i j h => zero_of_comm _ _ _ (p i j) h
  have za : ∀ i j, ![(1 : ℂ), -1, 1, -1] j ≠ -![1, -1, 1, -1] i → V i j = 0 :=
    fun i j h => zero_of_anti _ _ _ (a i j) h
  have v00 := za 0 0 (by norm_num)
  have v11 := za 1 1 (by norm_num)
  have v22 := za 2 2 (by norm_num)
  have v33 := za 3 3 (by norm_num)
  have v01 := zp 0 1 (by norm_num)
  have v02 := zp 0 2 (by norm_num)
  have v10 := zp 1 0 (by norm_num)
  have v20 := zp 2 0 (by norm_num)
  have v13 := zp 1 3 (by norm_num)
  have v23 := zp 2 3 (by norm_num)
  have v31 := zp 3 1 (by norm_num)
  have v32 := zp 3 2 (by norm_num)
  have t00 := congrFun (congrFun hT 0) 0
  have t11 := congrFun (congrFun hT 1) 1
  have u00 := congrFun (congrFun hV 0) 0
  have u11 := congrFun (congrFun hV 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
    Matrix.conjTranspose_apply] at t00 t11 u00 u11
  simp [M, v00, v11, v01, v02, v10, v20, v13, v31] at t00 t11 u00 u11
  have h12 : V 1 2 = -(starRingEnd ℂ (V 2 1)) :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination t11)
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [P, v00, v11, v22, v33, v01, v02, v10, v20, v13, v23, v31, v32]
  · rw [← t00]; exact u00
  · rw [h12]; linear_combination (-1 : ℂ) * u11
  · rw [h12]; linear_combination (-1 : ℂ) * u11
  · rw [← t00, mul_comm]; exact u00

end

end Obelisk.Junction
