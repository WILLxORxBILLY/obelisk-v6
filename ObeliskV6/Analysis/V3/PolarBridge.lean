import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/PolarBridge.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The coherent polar bridge: intertwining, the swap `R`, Ising fusion, commutant, gating

Not canon. This machine-checks the operator algebra of
`theory/dynamics/coherent-polar-bridge.md` §1–§3, §7 and Theorem 3, and of the learned generator
in `theory/dynamics/learned-hamiltonian-and-roughness.md` §1. The identities there were previously
checked only numerically, in `engine/coherent_bridge/`.

## How the objects are represented

* Matrices over `ℂ`. The interior has an index type `T`, the exterior cells an index type `m`.
  The joint space is `T ⊕ m`, so a joint operator is a `fromBlocks` matrix.
* `PolarData` packages the polar factorization of a footprint operator `B : T × m`:
  * `B = Q S`;
  * `Q† Q = Π_cell` and `Q Q† = Π_int`;
  * `Π_cell` idempotent;
  * `S` Hermitian and living on the active space (`Π_cell S = S`).

  In the engine, `S = √(B†B)` and `Q = B (G⁺)^{1/2}`, and these are exactly the properties used.
  From them the file derives that `Q` is a partial isometry (`Q Π_cell = Q`).
* `W = (1/√2) [Q; Π_cell]` is the paired embedding. `K = [[0, B], [B†, 0]]` is the bridge
  generator. `R = [[0, Q], [Q†, 0]]` is the full-space swap. `Π = Π_int ⊕ Π_cell`.
  `N = √2 R` and `η = 2Π − I`.
* States are vectors `T → ℂ`, `m → ℂ`. The squared norm is `star v ⬝ᵥ v` and the inner product is
  `star u ⬝ᵥ v`.

## What is proved

1. `K_mul_W`: `K W = W S`. `KH_mul_W`: `K_H W = W H` for `K_H = [[Q J Q†, B], [B†, J]]`,
   `J = H − S`, and any `H` living on the active space.
2. `R_sq`: `R² = Π`. `R_cube`: `R³ = R`. `Pfull_idem`: `Π² = Π`.
3. Ising fusion: `N_sq` (`N² = I + η`), `N_mul_eta` (`N η = N`), `eta_mul_N` (`η N = N`) and
   `eta_sq` (`η² = I`).
4. Commutant: `R_comm_Xu` (`[R, X_u] = 0` for `X_u = Q u Q† ⊕ u`, `u` on the active space),
   `R_comm_KM` (`[R, K_M] = 0` for `B_M = Q M`, `M` Hermitian and commuting with `Π_cell`) and
   `R_comm_KH` (`[R, K_H] = 0`).
5. `pairing_defect`: `‖x − Q a‖² = 1 − 2 Re⟨a, Q† x⟩` for a joint unit state with `a` on the active
   space.
6. `gated_cell_in_ker`: with `B_α = B diag(α)`, a cell with `α_i = 0` writes nothing, its paired
   interior column is zero, and the joint vector `(0, e_i)` lies in `ker R_α`. The hypothesis is
   that `(G_α⁺)^{1/2}` vanishes on `ker G_α`, which is that operator's defining property.

## What is not covered

* Constructing `S = √G` and `(G⁺)^{1/2}` by functional calculus. The properties used are
  hypotheses here.
* The evolution `e^{−isK}`. `K W = W S` gives `e^{−isK} W = W e^{−isS}` by the power series, but
  that step is not formalized.
-/

namespace ObeliskV3M.PolarBridge

open Matrix
open scoped ComplexOrder

/-- Polar data of a footprint operator `B : T × m` (interior `T`, cells `m`). -/
structure PolarData (T m : Type*) [Fintype T] [Fintype m] where
  B : Matrix T m ℂ
  Q : Matrix T m ℂ
  S : Matrix m m ℂ
  Pc : Matrix m m ℂ
  Pi : Matrix T T ℂ
  hB : B = Q * S
  hPc : Qᴴ * Q = Pc
  hPi : Q * Qᴴ = Pi
  hidem : Pc * Pc = Pc
  hS : Sᴴ = S
  hPS : Pc * S = S

namespace PolarData

variable {T m : Type*} [Fintype T] [Fintype m]
variable (d : PolarData T m)

/-! ## Consequences of the polar data -/

theorem Pc_herm : d.Pcᴴ = d.Pc := by
  rw [← d.hPc, conjTranspose_mul, conjTranspose_conjTranspose]

/-- `Q` is a partial isometry: `Q Π_cell = Q` (this follows from `Q† Q` being idempotent). -/
theorem Q_mul_Pc : d.Q * d.Pc = d.Q := by
  have hD : (d.Q * d.Pc - d.Q)ᴴ * (d.Q * d.Pc - d.Q) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, d.Pc_herm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc d.Qᴴ d.Q, d.hPc, d.hidem]
    abel
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hD, trace_zero]))

theorem Pc_mul_QH : d.Pc * d.Qᴴ = d.Qᴴ := by
  have h := congrArg conjTranspose d.Q_mul_Pc
  rwa [conjTranspose_mul, d.Pc_herm] at h

theorem S_mul_Pc : d.S * d.Pc = d.S := by
  have h := congrArg conjTranspose d.hPS
  rwa [conjTranspose_mul, d.Pc_herm, d.hS] at h

theorem BH_eq : d.Bᴴ = d.S * d.Qᴴ := by
  rw [d.hB, conjTranspose_mul, d.hS]

theorem B_mul_Pc : d.B * d.Pc = d.B := by
  rw [d.hB, Matrix.mul_assoc, d.S_mul_Pc]

theorem BH_mul_Q : d.Bᴴ * d.Q = d.S := by
  rw [d.BH_eq, Matrix.mul_assoc, d.hPc, d.S_mul_Pc]

theorem Pi_mul_Q : d.Pi * d.Q = d.Q := by
  rw [← d.hPi, Matrix.mul_assoc, d.hPc, d.Q_mul_Pc]

theorem QH_mul_Pi : d.Qᴴ * d.Pi = d.Qᴴ := by
  rw [← d.hPi, ← Matrix.mul_assoc, d.hPc, d.Pc_mul_QH]

/-! ## The paired embedding and the intertwining identities -/

/-- `W = (1/√2) [Q; Π_cell]`. -/
noncomputable def W : Matrix (T ⊕ m) m ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • fromRows d.Q d.Pc

/-- The bridge generator `K = [[0, B], [B†, 0]]`. -/
def K : Matrix (T ⊕ m) (T ⊕ m) ℂ := fromBlocks 0 d.B d.Bᴴ 0

/-- **Intertwining.** `K W = W S`, so paired states stay paired under the bridge. -/
theorem K_mul_W : d.K * d.W = d.W * d.S := by
  simp only [K, W, Matrix.mul_smul, Matrix.smul_mul, fromBlocks_mul_fromRows, fromRows_mul,
    Matrix.zero_mul, zero_add, add_zero, d.B_mul_Pc, d.BH_mul_Q, d.hPS, ← d.hB]

/-- The learned generator `K_H = [[Q J Q†, B], [B†, J]]` with `J = H − S`. -/
def KH (H : Matrix m m ℂ) : Matrix (T ⊕ m) (T ⊕ m) ℂ :=
  fromBlocks (d.Q * (H - d.S) * d.Qᴴ) d.B d.Bᴴ (H - d.S)

/-- **Learned intertwining.** `K_H W = W H` for every `H` on the active space. -/
theorem KH_mul_W (H : Matrix m m ℂ) (hHP : H * d.Pc = H) (hPH : d.Pc * H = H) :
    d.KH H * d.W = d.W * H := by
  have hJ : (H - d.S) * d.Pc = H - d.S := by rw [Matrix.sub_mul, hHP, d.S_mul_Pc]
  have htop : d.Q * (H - d.S) * d.Qᴴ * d.Q + d.B * d.Pc = d.Q * H := by
    rw [Matrix.mul_assoc _ d.Qᴴ d.Q, d.hPc, Matrix.mul_assoc, hJ, d.B_mul_Pc, d.hB,
      ← Matrix.mul_add, sub_add_cancel]
  have hbot : d.Bᴴ * d.Q + (H - d.S) * d.Pc = d.Pc * H := by
    rw [d.BH_mul_Q, hJ, add_sub_cancel, hPH]
  simp only [KH, W, Matrix.mul_smul, Matrix.smul_mul, fromBlocks_mul_fromRows, fromRows_mul,
    htop, hbot]

/-! ## The full-space swap `R` and the Ising fusion rules -/

/-- `R = [[0, Q], [Q†, 0]]`. -/
def R : Matrix (T ⊕ m) (T ⊕ m) ℂ := fromBlocks 0 d.Q d.Qᴴ 0

/-- `Π = Π_int ⊕ Π_cell`. -/
def Pfull : Matrix (T ⊕ m) (T ⊕ m) ℂ := fromBlocks d.Pi 0 0 d.Pc

theorem R_sq : d.R * d.R = d.Pfull := by
  simp [R, Pfull, fromBlocks_multiply, d.hPc, d.hPi]

theorem R_mul_Pfull : d.R * d.Pfull = d.R := by
  simp [R, Pfull, fromBlocks_multiply, d.Q_mul_Pc, d.QH_mul_Pi]

theorem Pfull_mul_R : d.Pfull * d.R = d.R := by
  simp [R, Pfull, fromBlocks_multiply, d.Pi_mul_Q, d.Pc_mul_QH]

theorem R_cube : d.R * d.R * d.R = d.R := by
  rw [d.R_sq, d.Pfull_mul_R]

theorem Pfull_idem : d.Pfull * d.Pfull = d.Pfull := by
  rw [← d.R_sq, Matrix.mul_assoc, ← Matrix.mul_assoc d.R d.R d.R, d.R_cube]

variable [DecidableEq T] [DecidableEq m]

/-- `N = √2 R`. -/
noncomputable def N : Matrix (T ⊕ m) (T ⊕ m) ℂ := (Real.sqrt 2 : ℂ) • d.R

/-- `η = 2Π − I`. -/
def eta : Matrix (T ⊕ m) (T ⊕ m) ℂ := (2 : ℂ) • d.Pfull - 1

theorem sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Ising fusion.** `N² = I + η`. -/
theorem N_sq : d.N * d.N = 1 + d.eta := by
  simp only [N, eta, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_two_mul_self, d.R_sq]
  abel

/-- **Ising fusion.** `N η = N`. -/
theorem N_mul_eta : d.N * d.eta = d.N := by
  simp only [N, eta, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, two_smul, Matrix.mul_add,
    d.R_mul_Pfull]
  module

/-- **Ising fusion.** `η N = N`. -/
theorem eta_mul_N : d.eta * d.N = d.N := by
  simp only [N, eta, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, two_smul, Matrix.add_mul,
    d.Pfull_mul_R]
  module

/-- **Ising fusion.** `η² = I`. -/
theorem eta_sq : d.eta * d.eta = 1 := by
  simp only [eta, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, d.Pfull_idem]
  module

/-! ## The commutant of `R` -/

/-- Mirrored layer `X_u = Q u Q† ⊕ u`. -/
def Xu (u : Matrix m m ℂ) : Matrix (T ⊕ m) (T ⊕ m) ℂ := fromBlocks (d.Q * u * d.Qᴴ) 0 0 u

/-- **Observation commutant.** `[R, X_u] = 0` for every `u` on the active space. -/
theorem R_comm_Xu (u : Matrix m m ℂ) (hPu : d.Pc * u = u) (huP : u * d.Pc = u) :
    d.R * d.Xu u = d.Xu u * d.R := by
  have h1 : d.Qᴴ * (d.Q * u * d.Qᴴ) = u * d.Qᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d.hPc, hPu]
  have h2 : d.Q * u * d.Qᴴ * d.Q = d.Q * u := by
    rw [Matrix.mul_assoc, d.hPc, Matrix.mul_assoc, huP]
  simp [R, Xu, fromBlocks_multiply, h1, h2]

/-- Coupling `K_M` built from `B_M = Q M`. -/
def KM (M : Matrix m m ℂ) : Matrix (T ⊕ m) (T ⊕ m) ℂ :=
  fromBlocks 0 (d.Q * M) (d.Q * M)ᴴ 0

/-- **Alternative couplings.** `[R, K_M] = 0` for Hermitian `M` commuting with `Π_cell`. -/
theorem R_comm_KM (M : Matrix m m ℂ) (hM : Mᴴ = M) (hPM : d.Pc * M = M * d.Pc) :
    d.R * d.KM M = d.KM M * d.R := by
  have h1 : d.Qᴴ * (d.Q * M) = M * d.Pc := by rw [← Matrix.mul_assoc, d.hPc, hPM]
  simp [R, KM, fromBlocks_multiply, h1, hM, Matrix.mul_assoc, d.hPc]

/-- **Learned generator symmetry.** `[R, K_H] = 0` for every `H` on the active space. -/
theorem R_comm_KH (H : Matrix m m ℂ) (hHP : H * d.Pc = H) (hPH : d.Pc * H = H) :
    d.R * d.KH H = d.KH H * d.R := by
  have hJ1 : (H - d.S) * d.Pc = H - d.S := by rw [Matrix.sub_mul, hHP, d.S_mul_Pc]
  have hJ2 : d.Pc * (H - d.S) = H - d.S := by rw [Matrix.mul_sub, hPH, d.hPS]
  have a1 : d.Q * d.Bᴴ = d.B * d.Qᴴ := by
    rw [d.BH_eq, d.hB, Matrix.mul_assoc]
  have a2 : d.Qᴴ * (d.Q * (H - d.S) * d.Qᴴ) = (H - d.S) * d.Qᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d.hPc, hJ2]
  have a3 : d.Q * (H - d.S) * d.Qᴴ * d.Q = d.Q * (H - d.S) := by
    rw [Matrix.mul_assoc, d.hPc, Matrix.mul_assoc, hJ1]
  have a4 : d.Qᴴ * d.B = d.Bᴴ * d.Q := by
    rw [d.BH_mul_Q, d.hB, ← Matrix.mul_assoc, d.hPc, d.hPS]
  simp [R, KH, fromBlocks_multiply, a1, a2, a3, a4]

/-! ## The pairing defect -/

omit [DecidableEq T] [DecidableEq m] in
/-- **Pairing defect.** For a joint unit state `(x, a)` with `a` on the active space,
`‖x − Q a‖² = 1 − 2 Re⟨a, Q† x⟩`. -/
theorem pairing_defect (x : T → ℂ) (a : m → ℂ) (ha : d.Pc *ᵥ a = a)
    (hunit : star x ⬝ᵥ x + star a ⬝ᵥ a = 1) :
    star (x - d.Q *ᵥ a) ⬝ᵥ (x - d.Q *ᵥ a)
      = 1 - 2 * (((star a ⬝ᵥ (d.Qᴴ *ᵥ x)).re : ℝ) : ℂ) := by
  have hQa : star (d.Q *ᵥ a) ⬝ᵥ (d.Q *ᵥ a) = star a ⬝ᵥ a := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, d.hPc, ha]
  have h1 : star (d.Q *ᵥ a) ⬝ᵥ x = star a ⬝ᵥ (d.Qᴴ *ᵥ x) := by
    rw [star_mulVec, dotProduct_mulVec]
  have h2 : star x ⬝ᵥ (d.Q *ᵥ a) = star (star a ⬝ᵥ (d.Qᴴ *ᵥ x)) := by
    rw [star_dotProduct, h1]
  have hc := Complex.add_conj (star a ⬝ᵥ (d.Qᴴ *ᵥ x))
  rw [← Complex.star_def] at hc
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQa, h1, h2]
  push_cast at hc ⊢
  linear_combination hunit - hc

end PolarData

/-! ## Gating -/

/-- **Gating.** With `B_α = B diag(α)` and `Y = (G_α⁺)^{1/2}` (any `Y` vanishing on `ker G_α`), a
cell with `α_i = 0` writes nothing, its column of `Q_α = B_α Y` is zero, and the joint vector
`(0, e_i)` lies in `ker R_α`. -/
theorem gated_cell_in_ker {T m : Type*} [Fintype T] [Fintype m] [DecidableEq m]
    (B : Matrix T m ℂ) (α : m → ℂ) (Y : Matrix m m ℂ)
    (hY : ∀ v, ((B * diagonal α)ᴴ * (B * diagonal α)) *ᵥ v = 0 → Y *ᵥ v = 0)
    (i : m) (hi : α i = 0) :
    (B * diagonal α) *ᵥ Pi.single i 1 = 0 ∧
      (B * diagonal α * Y) *ᵥ Pi.single i 1 = 0 ∧
      fromBlocks 0 (B * diagonal α * Y) (B * diagonal α * Y)ᴴ 0 *ᵥ
        (Sum.elim (0 : T → ℂ) (Pi.single i 1)) = 0 := by
  have h0 : diagonal α *ᵥ Pi.single i 1 = 0 := by
    ext j
    rw [mulVec_diagonal]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  have h1 : (B * diagonal α) *ᵥ Pi.single i 1 = 0 := by
    rw [← mulVec_mulVec, h0, mulVec_zero]
  have h3 : Y *ᵥ Pi.single i 1 = 0 := hY _ (by rw [← mulVec_mulVec, h1, mulVec_zero])
  have h4 : (B * diagonal α * Y) *ᵥ Pi.single i 1 = 0 := by
    rw [← mulVec_mulVec, h3, mulVec_zero]
  refine ⟨h1, h4, ?_⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h4, mulVec_zero,
    Matrix.zero_mulVec, add_zero, Sum.elim_zero_zero]

end ObeliskV3M.PolarBridge
