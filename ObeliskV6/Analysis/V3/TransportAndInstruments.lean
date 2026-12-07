import Mathlib
import ObeliskV6.Analysis.V3.PolarBridge

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/TransportAndInstruments.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The paired-code interface: moving frame, instrument lifts, the η/2 split, readout, field transfer

Not canon. This machine-checks the operator identities of the paired-code interface from
`chatgpt:6b03190c`: `theory/dynamics/smooth-profiles-and-paired-code-interface.md` §4–§6 (folded in
at `d9706dd`) and the balanced η/2 split of an unnormalized state `R = η ρ` behind
`theory/measurement-candidates.md` §7. The §4–§6 identities were previously hand-proved and checked
numerically in `engine/coherent_bridge/test_code_interface.py`.

## How the objects are represented

* Complex matrices over finite index types, as in `PolarBridge`. The interior has index type `T`,
  the cells index type `m`, and a joint operator is a matrix on `T ⊕ m`.
* `Q` is an isometry (`Q† Q = I`). This is the full-rank case of the polar data, where
  `Π_cell = I`. `pairW Q = (1/√2) [Q; I]` is the paired embedding, and `pairW_eq_W` identifies it
  with `PolarData.W` when `Π_cell = I`.
* The moving frame is pointwise algebra. `Q′` is any matrix with `Q′† Q + Q† Q′ = 0`, the
  derivative of `Q† Q = I` along a path. `W′ = (1/√2) [Q′; 0]`. No path, derivative or evolution
  appears in the statements.
* An instrument branch, or a channel, is any given finite Kraus family `M : ι → Matrix k₂ k₁ ℂ`
  acting by `𝓘(ρ) = ∑_α M_α ρ M_α†` (`kraus`). An encoding `W` is any isometry. The conditional
  joint state divides by `p = Tr 𝓘(ρ)`. A representation-changing channel `E` is any map on
  matrices.
* An effect is `E = v v†` (`effect v`, i.e. `vecMulVec v (star v)`). A Parseval frame is given by
  its analysis operator `V`, whose row `i` is `v_i†`, with `V† V = I`. The classical channel is a
  real matrix `T` with Kraus operators `√T_ij |i⟩⟨j|`, written `Matrix.single i j 1`.
* Field bases are isometries `F_old` and `F_new` into one common space. The engine's
  quadrature-weighted transfer `F_newᵀ diag(w) F_old` is this case after `F ↦ diag(√w) F`.

## What is proved

1. **Moving frame.** For `C_Q = i Q′Q† − i Q Q′† − i Q (Q†Q′) Q†` (`connection`):
   `connection_herm` (`C_Q† = C_Q`) and `connection_mul` (`C_Q Q = i Q′`). For
   `K_move = [[Q J Q† + C_Q, B], [B†, J]]` with `J = H − S`, `B = Q S` and `S† = S`:
   `Kmove_mul_W` (`K_move W = W H + i W′`). `Kmove_mulVec` gives the vector form: if
   `i a′ = H a`, then `i (W′ a + W a′) = K_move (W a)`. `Kmove_herm`: `K_move` is Hermitian when
   `H` and `S` are. `Kmove_zero`: with `Q′ = 0` it is the learned generator `PolarData.KH`.
2. **Instruments and channel lifts.** `kraus_lift`: the lifted operators `W₂ M_α W₁†` send
   `W₁ ρ W₁†` to `W₂ 𝓘(ρ) W₂†`, and `kraus_lift_same` is the case `W₁ = W₂ = W`.
   `trace_conj_isometry`: `Tr(W X W†) = Tr X`. For `p = Tr 𝓘(ρ) ≠ 0` and
   `Ω_post = W (𝓘(ρ)/p) W†`: `post_decode` (`W† Ω_post W = 𝓘(ρ)/p`), `post_in_code`
   (`(W W†) Ω_post (W W†) = Ω_post`, so nothing leaks out of the paired code) and `post_trace`
   (`Tr Ω_post = 1`). `codeProj_idem` and `codeProj_herm`: `W W†` is a Hermitian projector.
   `kraus_posSemidef`: `𝓘(ρ)` is positive semidefinite when `ρ` is. `kraus_lift_complete`: a
   complete family (`∑ M†M = I`) lifts to one complete on the code (`∑ M̂†M̂ = W W†`), and
   `kraus_trace` gives `Tr 𝓘(ρ) = Tr ρ` for it. Channel lift
   `Ê(Ω) = W₂ E(W₁† Ω W₁) W₂†`: `channelLift_decode` (`W₂† Ê(W₁ ρ W₁†) W₂ = E(ρ)`),
   `channelLift_encode` (`Ê(W₁ ρ W₁†) = W₂ E(ρ) W₂†`) and `channelLift_kraus` (for a Kraus channel,
   `Ê` agrees on the code with the lifted operators `W₂ M_α W₁†`).
3. **The balanced η/2 split.** `pairW_isometry`: `W† W = I`. For `Ω = W (η ρ) W†`:
   `interior_trace` and `exterior_trace` give `(η/2) Tr ρ` for each diagonal block, and
   `joint_trace` gives `Tr Ω = η Tr ρ`.
4. **Readout.** `effect_posSemidef` (`v v† ⪰ 0`), `trace_mul_effect` (`Tr(ρ v v†) = ⟨v, ρ v⟩`),
   `effect_prob_nonneg` (nonnegative for `ρ ⪰ 0`), `parseval_effects_sum` (`V† V = I` gives
   `∑ E_i = I`) and `parseval_probs_sum` (`∑ E_i = I` gives `∑ Tr(ρ E_i) = Tr ρ`).
   `cell_effects_sum`: the cell effects `E_i = Π e_i e_i† Π` sum to `Π` for a Hermitian projector
   `Π`, and `cell_probs_sum` gives `∑ Tr(ρ E_i) = Tr ρ` for `ρ` on `Π`. Classical channel:
   `stochKraus_complete` (`∑_{i,j} M_ij† M_ij = I` when every column of `T ≥ 0` sums to one) and
   `stochKraus_diagonal` (`diag(p) ↦ diag(T p)`).
5. **Field transfer.** For `T = F_new† F_old`: `transfer_gram` (`I − T†T = X†X` with
   `X = (I − F_new F_new†) F_old`), `transfer_contraction` (`I − T†T ⪰ 0` when both bases are
   isometries, `F†F = I`). `transfer_contraction_on_support` is the rank-deficient case: partial
   isometries `F†F = Π` give `Π_old − T†T ⪰ 0`, which is the defect the engine checks.
   `retained_add_erasure` (`Tr(T ρ T†) + Tr((I − T†T) ρ) = Tr ρ`, for any `T`),
   `erasure_nonneg` and `retained_le` (for `ρ ⪰ 0` the erasure entry is `≥ 0` and the retained
   trace is at most `Tr ρ`), and `transfer_self` (`F_new = F_old` gives `I − T†T = 0`: nothing is
   erased).

## What is not covered

* Calculus. `Q′† Q + Q† Q′ = 0` is a hypothesis, not derived from a differentiable path, and the
  product rule `Ψ′ = W′ a + W a′` behind `Kmove_mulVec` is not formalized. Solving the Sylvester
  equation `S Ω + Ω S = F − F†` for `Q′`, and the RK4 run, stay numerical.
* Rank-deficient frames (`Π_cell ≠ I`) for the moving frame and the η/2 split.
* Positivity of the conditional state `Ω_post` (only `𝓘(ρ) ⪰ 0` is proved), and the claim that
  two instruments with equal effects can differ in later predictions (a numerical example).
* The quadrature itself and the measured retention numbers (98.9%).
-/

namespace ObeliskV3M.TransportAndInstruments

open Matrix
open scoped ComplexOrder

/-! ## The factor `1/√2` and the paired embedding -/

/-- `r₂ = 1/√2`. -/
noncomputable def r2 : ℂ := ((Real.sqrt 2 : ℂ))⁻¹

theorem star_r2 : star r2 = r2 := by
  simp [r2]

theorem r2_mul_r2 : r2 * r2 = 1 / 2 := by
  rw [r2, ← mul_inv, PolarBridge.PolarData.sqrt_two_mul_self, one_div]

section Rows

variable {m₁ m₂ n : Type*}

theorem fromRows_add' (A₁ B₁ : Matrix m₁ n ℂ) (A₂ B₂ : Matrix m₂ n ℂ) :
    fromRows A₁ A₂ + fromRows B₁ B₂ = fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (i | i) j <;> simp

theorem fromRows_smul' (c : ℂ) (A₁ : Matrix m₁ n ℂ) (A₂ : Matrix m₂ n ℂ) :
    c • fromRows A₁ A₂ = fromRows (c • A₁) (c • A₂) := by
  ext (i | i) j <;> simp

end Rows

variable {T m : Type*} [Fintype T] [Fintype m] [DecidableEq m]

/-- The paired embedding `W = (1/√2) [Q; I]` of an isometry `Q`. -/
noncomputable def pairW (Q : Matrix T m ℂ) : Matrix (T ⊕ m) m ℂ := r2 • fromRows Q 1

omit [Fintype T] [Fintype m] in
theorem pairW_conjTranspose (Q : Matrix T m ℂ) : (pairW Q)ᴴ = r2 • fromCols Qᴴ 1 := by
  rw [pairW, conjTranspose_smul, star_r2, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_one]

/-- `W = (1/√2) [Q; I]` is an isometry: `W† W = I`. -/
theorem pairW_isometry (Q : Matrix T m ℂ) (hQ : Qᴴ * Q = 1) : (pairW Q)ᴴ * pairW Q = 1 := by
  rw [pairW_conjTranspose, pairW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r2_mul_r2,
    fromCols_mul_fromRows, hQ, Matrix.one_mul, ← two_smul ℂ (1 : Matrix m m ℂ), smul_smul]
  norm_num

/-- With `Π_cell = I`, `pairW` is the paired embedding `PolarData.W` of `PolarBridge`. -/
theorem pairW_eq_W (d : PolarBridge.PolarData T m) (h : d.Pc = 1) : pairW d.Q = d.W := by
  rw [pairW, PolarBridge.PolarData.W, h, r2]

/-! ## 1. The moving frame -/

/-- The moving-frame connection `C_Q = i Q′Q† − i Q Q′† − i Q (Q†Q′) Q†`. -/
def connection (Q Q' : Matrix T m ℂ) : Matrix T T ℂ :=
  Complex.I • (Q' * Qᴴ) - Complex.I • (Q * Q'ᴴ) - Complex.I • (Q * (Qᴴ * Q') * Qᴴ)

omit [DecidableEq m] in
/-- `C_Q` is Hermitian. -/
theorem connection_herm (Q Q' : Matrix T m ℂ) (hQ' : Q'ᴴ * Q + Qᴴ * Q' = 0) :
    (connection Q Q')ᴴ = connection Q Q' := by
  have h : Q'ᴴ * Q = -(Qᴴ * Q') := eq_neg_of_add_eq_zero_left hQ'
  simp only [connection, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
  rw [h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  module

/-- `C_Q Q = i Q′`. -/
theorem connection_mul (Q Q' : Matrix T m ℂ) (hQ : Qᴴ * Q = 1) (hQ' : Q'ᴴ * Q + Qᴴ * Q' = 0) :
    connection Q Q' * Q = Complex.I • Q' := by
  have h : Q'ᴴ * Q = -(Qᴴ * Q') := eq_neg_of_add_eq_zero_left hQ'
  simp only [connection, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, h,
    Matrix.mul_neg, smul_neg]
  abel

/-- `W′ = (1/√2) [Q′; 0]`: what the derivative of `W` is when `Q′` is the derivative of `Q` (the
identity block does not move). -/
noncomputable def pairW' (Q' : Matrix T m ℂ) : Matrix (T ⊕ m) m ℂ := r2 • fromRows Q' 0

/-- The moving-frame generator `K_move = [[Q J Q† + C_Q, B], [B†, J]]`, `J = H − S`, `B = Q S`. -/
def Kmove (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) : Matrix (T ⊕ m) (T ⊕ m) ℂ :=
  fromBlocks (Q * (H - S) * Qᴴ + connection Q Q') (Q * S) (Q * S)ᴴ (H - S)

/-- **Moving-frame intertwining.** `K_move W = W H + i W′`. -/
theorem Kmove_mul_W (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ : Qᴴ * Q = 1)
    (hQ' : Q'ᴴ * Q + Qᴴ * Q' = 0) (hS : Sᴴ = S) :
    Kmove Q Q' S H * pairW Q = pairW Q * H + Complex.I • pairW' Q' := by
  have htop : (Q * (H - S) * Qᴴ + connection Q Q') * Q + Q * S * (1 : Matrix m m ℂ)
      = Q * H + Complex.I • Q' := by
    rw [Matrix.add_mul, connection_mul Q Q' hQ hQ', Matrix.mul_assoc _ Qᴴ Q, hQ, Matrix.mul_one,
      Matrix.mul_one, Matrix.mul_sub]
    abel
  have hbot : (Q * S)ᴴ * Q + (H - S) * (1 : Matrix m m ℂ)
      = (1 : Matrix m m ℂ) * H + Complex.I • (0 : Matrix m m ℂ) := by
    rw [conjTranspose_mul, hS, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, smul_zero, add_zero, add_sub_cancel]
  rw [Kmove, pairW, pairW', Matrix.mul_smul, Matrix.smul_mul, fromBlocks_mul_fromRows, htop, hbot,
    fromRows_mul, smul_comm Complex.I r2, ← smul_add, fromRows_smul' Complex.I Q' 0,
    fromRows_add' (Q * H) (Complex.I • Q') (1 * H) (Complex.I • 0)]

/-- **Paired motion, vector form.** For any given `H` (any system under test), if `i a′ = H a`, then
`i (W′ a + W a′) = K_move (W a)`. Read with the product rule `Ψ′ = W′ a + W a′` (not formalized),
this says `i Ψ′ = K_move Ψ` keeps `Ψ = W a` paired. -/
theorem Kmove_mulVec (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ : Qᴴ * Q = 1)
    (hQ' : Q'ᴴ * Q + Qᴴ * Q' = 0) (hS : Sᴴ = S) (a a' : m → ℂ)
    (ha : Complex.I • a' = H *ᵥ a) :
    Complex.I • (pairW' Q' *ᵥ a + pairW Q *ᵥ a') = Kmove Q Q' S H *ᵥ (pairW Q *ᵥ a) := by
  rw [mulVec_mulVec, Kmove_mul_W Q Q' S H hQ hQ' hS, add_mulVec, ← mulVec_mulVec, ← ha,
    mulVec_smul, smul_mulVec, smul_add]
  exact add_comm _ _

omit [DecidableEq m] in
/-- `K_move` is Hermitian when `H` and `S` are. -/
theorem Kmove_herm (Q Q' : Matrix T m ℂ) (S H : Matrix m m ℂ) (hQ' : Q'ᴴ * Q + Qᴴ * Q' = 0)
    (hS : Sᴴ = S) (hH : Hᴴ = H) : (Kmove Q Q' S H)ᴴ = Kmove Q Q' S H := by
  simp only [Kmove, fromBlocks_conjTranspose, conjTranspose_add, connection_herm Q Q' hQ',
    conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_mul, hS, hH, Matrix.mul_assoc]

omit [DecidableEq m] in
/-- With `Q′ = 0` (a frame at rest), `K_move` is the learned generator `PolarData.KH`. -/
theorem Kmove_zero (d : PolarBridge.PolarData T m) (H : Matrix m m ℂ) :
    Kmove d.Q 0 d.S H = d.KH H := by
  have hC : connection d.Q (0 : Matrix T m ℂ) = 0 := by simp [connection]
  rw [Kmove, hC, add_zero, PolarBridge.PolarData.KH, d.hB]

/-! ## 2. Instruments and channel lifts -/

/-- An isometry sandwich: `W† (W X W†) W = X`. -/
theorem isometry_sandwich {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (W : Matrix n k ℂ) (hW : Wᴴ * W = 1) (X : Matrix k k ℂ) : Wᴴ * (W * X * Wᴴ) * W = X := by
  rw [Matrix.mul_assoc W X, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
    Matrix.mul_one]

/-- Partial isometry: `W† (W X W†) W = Π X Π` when `W† W = Π`.
If `X` already lives on `Π` (`Π X Π = X`), this equals `X`. `W Π = W` is not required here. -/
theorem support_sandwich {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (W : Matrix n k ℂ) (P : Matrix k k ℂ) (hW : Wᴴ * W = P)
    (X : Matrix k k ℂ) : Wᴴ * (W * X * Wᴴ) * W = P * X * P := by
  calc
    Wᴴ * (W * X * Wᴴ) * W = (Wᴴ * W) * X * (Wᴴ * W) := by
      simp only [Matrix.mul_assoc]
    _ = P * X * P := by rw [hW]

section Instruments

variable {ι k₁ k₂ n₁ n₂ : Type*} [Fintype ι] [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂]

/-- An instrument branch, or a channel, in Kraus form: `𝓘(ρ) = ∑_α M_α ρ M_α†`. -/
def kraus (M : ι → Matrix k₂ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) : Matrix k₂ k₂ ℂ :=
  ∑ α, M α * ρ * (M α)ᴴ

omit [Fintype n₂] in
/-- **Kraus lift.** For an isometry `W₁`, the lifted operators `W₂ M_α W₁†` send `W₁ ρ W₁†` to
`W₂ 𝓘(ρ) W₂†`. -/
theorem kraus_lift [DecidableEq k₁] (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ)
    (hW₁ : W₁ᴴ * W₁ = 1) (M : ι → Matrix k₂ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    kraus (fun α => W₂ * M α * W₁ᴴ) (W₁ * ρ * W₁ᴴ) = W₂ * kraus M ρ * W₂ᴴ := by
  have h : ∀ X : Matrix k₁ n₂ ℂ, W₁ᴴ * (W₁ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW₁, Matrix.one_mul]
  simp only [kraus, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, h]

/-- **Instrument lift.** The lifted Kraus operators `M̂_α = W M_α W†` send `Ω = W ρ W†` to
`∑_α M̂_α Ω M̂_α† = W 𝓘(ρ) W†`. -/
theorem kraus_lift_same [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    kraus (fun α => W * M α * Wᴴ) (W * ρ * Wᴴ) = W * kraus M ρ * Wᴴ :=
  kraus_lift W W hW M ρ

/-- An isometry keeps the trace: `Tr(W X W†) = Tr X`. -/
theorem trace_conj_isometry [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (X : Matrix k₁ k₁ ℂ) : (W * X * Wᴴ).trace = X.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- A partial isometry keeps the trace on its support: `Tr(W X W†) = Tr(X Π)`. -/
theorem trace_conj_support [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (P : Matrix k₁ k₁ ℂ)
    (hW : Wᴴ * W = P) (X : Matrix k₁ k₁ ℂ) : (W * X * Wᴴ).trace = (X * P).trace := by
  calc
    (W * X * Wᴴ).trace = (Wᴴ * (W * X)).trace := by rw [trace_mul_comm]
    _ = ((Wᴴ * W) * X).trace := by rw [← Matrix.mul_assoc]
    _ = (P * X).trace := by rw [hW]
    _ = (X * P).trace := trace_mul_comm P X

/-- The code projector `W W†`. -/
def codeProj (W : Matrix n₁ k₁ ℂ) : Matrix n₁ n₁ ℂ := W * Wᴴ

omit [Fintype n₁] in
theorem codeProj_herm (W : Matrix n₁ k₁ ℂ) : (codeProj W)ᴴ = codeProj W := by
  rw [codeProj, conjTranspose_mul, conjTranspose_conjTranspose]

theorem codeProj_idem [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1) :
    codeProj W * codeProj W = codeProj W := by
  rw [codeProj, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]

/-- The code projector is still idempotent for a partial isometry `W† W = P`, `W P = W`. -/
theorem codeProj_idem_support [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (P : Matrix k₁ k₁ ℂ)
    (hW : Wᴴ * W = P) (hact : W * P = W) : codeProj W * codeProj W = codeProj W := by
  rw [codeProj, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW]
  have : W * (P * Wᴴ) = W * Wᴴ := by
    rw [← Matrix.mul_assoc, hact]
  rw [this]

/-- The conditional joint state `Ω_post = W (𝓘(ρ)/p) W†`, `p = Tr 𝓘(ρ)`. -/
noncomputable def postState (W : Matrix n₁ k₁ ℂ) (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    Matrix n₁ n₁ ℂ :=
  W * ((kraus M ρ).trace⁻¹ • kraus M ρ) * Wᴴ

/-- **Decoding the conditional state.** `W† Ω_post W = 𝓘(ρ)/p`. -/
theorem post_decode [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    Wᴴ * postState W M ρ * W = (kraus M ρ).trace⁻¹ • kraus M ρ :=
  isometry_sandwich W hW _

/-- **No pairing leakage.** `(W W†) Ω_post (W W†) = Ω_post`: the conditional state lies in the
paired code exactly. -/
theorem post_in_code [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    codeProj W * postState W M ρ * codeProj W = postState W M ρ := by
  have h : ∀ X : Matrix k₁ n₁ ℂ, Wᴴ * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp only [codeProj, postState, Matrix.mul_assoc, h]

/-- **The conditional state is normalized.** For `p = Tr 𝓘(ρ) ≠ 0`, `Tr Ω_post = 1`. -/
theorem post_trace [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (M : ι → Matrix k₁ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) (hp : (kraus M ρ).trace ≠ 0) :
    (postState W M ρ).trace = 1 := by
  rw [postState, trace_conj_isometry W hW, trace_smul, smul_eq_mul, inv_mul_cancel₀ hp]

/-- `𝓘(ρ)` is positive semidefinite whenever `ρ` is. -/
theorem kraus_posSemidef (M : ι → Matrix k₂ k₁ ℂ) {ρ : Matrix k₁ k₁ ℂ} (hρ : ρ.PosSemidef) :
    (kraus M ρ).PosSemidef := by
  unfold kraus
  exact posSemidef_sum _ fun α _ => hρ.mul_mul_conjTranspose_same (M α)

/-- A complete family (`∑ M_α† M_α = I`) lifts to a family complete on the code:
`∑ M̂_α† M̂_α = W W†`. -/
theorem kraus_lift_complete [DecidableEq k₁] (W : Matrix n₁ k₁ ℂ) (hW : Wᴴ * W = 1)
    (M : ι → Matrix k₁ k₁ ℂ) (hM : ∑ α, (M α)ᴴ * M α = 1) :
    ∑ α, (W * M α * Wᴴ)ᴴ * (W * M α * Wᴴ) = codeProj W := by
  have h1 : ∀ X : Matrix k₁ n₁ ℂ, Wᴴ * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have h : ∀ α, (W * M α * Wᴴ)ᴴ * (W * M α * Wᴴ) = W * ((M α)ᴴ * M α) * Wᴴ := fun α => by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h1]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hM, Matrix.mul_one, codeProj]

/-- A complete family preserves the trace: `Tr 𝓘(ρ) = Tr ρ`. -/
theorem kraus_trace [DecidableEq k₁] (M : ι → Matrix k₂ k₁ ℂ) (hM : ∑ α, (M α)ᴴ * M α = 1)
    (ρ : Matrix k₁ k₁ ℂ) : (kraus M ρ).trace = ρ.trace := by
  have h : ∀ α, (M α * ρ * (M α)ᴴ).trace = (ρ * ((M α)ᴴ * M α)).trace := fun α => by
    rw [trace_mul_cycle, trace_mul_comm]
  rw [kraus, trace_sum]
  simp only [h, ← trace_sum, ← Matrix.mul_sum, hM, Matrix.mul_one]

/-- The representation-changing channel lift `Ê(Ω) = W₂ E(W₁† Ω W₁) W₂†`. -/
def channelLift (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ)
    (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (Ω : Matrix n₁ n₁ ℂ) : Matrix n₂ n₂ ℂ :=
  W₂ * E (W₁ᴴ * Ω * W₁) * W₂ᴴ

omit [Fintype n₂] in
/-- On encoded states, `Ê(W₁ ρ W₁†) = W₂ E(ρ) W₂†`. -/
theorem channelLift_encode [DecidableEq k₁] (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ)
    (hW₁ : W₁ᴴ * W₁ = 1) (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    channelLift W₁ W₂ E (W₁ * ρ * W₁ᴴ) = W₂ * E ρ * W₂ᴴ := by
  rw [channelLift, isometry_sandwich W₁ hW₁]

/-- **Channel lift.** `W₂† Ê(W₁ ρ W₁†) W₂ = E(ρ)`: the lift does exactly `E` on the code. -/
theorem channelLift_decode [DecidableEq k₁] [DecidableEq k₂] (W₁ : Matrix n₁ k₁ ℂ)
    (W₂ : Matrix n₂ k₂ ℂ) (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    (E : Matrix k₁ k₁ ℂ → Matrix k₂ k₂ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    W₂ᴴ * channelLift W₁ W₂ E (W₁ * ρ * W₁ᴴ) * W₂ = E ρ := by
  rw [channelLift_encode W₁ W₂ hW₁, isometry_sandwich W₂ hW₂]

omit [Fintype n₂] in
/-- For a Kraus channel, the lift agrees on the code with the lifted operators `W₂ M_α W₁†`. -/
theorem channelLift_kraus [DecidableEq k₁] (W₁ : Matrix n₁ k₁ ℂ) (W₂ : Matrix n₂ k₂ ℂ)
    (hW₁ : W₁ᴴ * W₁ = 1) (M : ι → Matrix k₂ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    channelLift W₁ W₂ (kraus M) (W₁ * ρ * W₁ᴴ)
      = kraus (fun α => W₂ * M α * W₁ᴴ) (W₁ * ρ * W₁ᴴ) := by
  rw [channelLift_encode W₁ W₂ hW₁, kraus_lift W₁ W₂ hW₁]

end Instruments

/-! ## 3. The balanced η/2 split of an unnormalized paired state -/

omit [Fintype T] in
/-- A paired operator in blocks: `W R W† = ½ [[Q R Q†, Q R], [R Q†, R]]`. -/
theorem pairState_blocks (Q : Matrix T m ℂ) (R : Matrix m m ℂ) :
    pairW Q * R * (pairW Q)ᴴ
      = fromBlocks ((1 / 2 : ℂ) • (Q * R * Qᴴ)) ((1 / 2 : ℂ) • (Q * R))
          ((1 / 2 : ℂ) • (R * Qᴴ)) ((1 / 2 : ℂ) • R) := by
  rw [pairW_conjTranspose, pairW, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    r2_mul_r2, fromRows_mul, fromRows_mul_fromCols, fromBlocks_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one]

/-- **Interior half.** The interior block of `Ω = W (η ρ) W†` has trace `(η/2) Tr ρ`. -/
theorem interior_trace (Q : Matrix T m ℂ) (hQ : Qᴴ * Q = 1) (η : ℂ) (ρ : Matrix m m ℂ) :
    (pairW Q * (η • ρ) * (pairW Q)ᴴ).toBlocks₁₁.trace = η / 2 * ρ.trace := by
  rw [pairState_blocks, toBlocks_fromBlocks₁₁, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, hQ,
    Matrix.one_mul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype T] in
/-- **Exterior half.** The exterior block of `Ω = W (η ρ) W†` has trace `(η/2) Tr ρ`. -/
theorem exterior_trace (Q : Matrix T m ℂ) (η : ℂ) (ρ : Matrix m m ℂ) :
    (pairW Q * (η • ρ) * (pairW Q)ᴴ).toBlocks₂₂.trace = η / 2 * ρ.trace := by
  rw [pairState_blocks, toBlocks_fromBlocks₂₂, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq m] in
/-- The trace of a joint operator is the sum of its two diagonal-block traces. -/
theorem trace_eq_blocks (Ω : Matrix (T ⊕ m) (T ⊕ m) ℂ) :
    Ω.trace = Ω.toBlocks₁₁.trace + Ω.toBlocks₂₂.trace := by
  simp [trace, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₂₂]

/-- **Total.** `Tr Ω = η Tr ρ`, split evenly between interior and exterior. -/
theorem joint_trace (Q : Matrix T m ℂ) (hQ : Qᴴ * Q = 1) (η : ℂ) (ρ : Matrix m m ℂ) :
    (pairW Q * (η • ρ) * (pairW Q)ᴴ).trace = η * ρ.trace := by
  rw [trace_eq_blocks, interior_trace Q hQ, exterior_trace]
  ring

/-! ## 4. Readout: Parseval-frame effects and the classical channel -/

section Readout

variable {ι k : Type*} [Fintype ι] [Fintype k]

/-- The effect `E = v v†` of a frame vector `v`. -/
def effect (v : k → ℂ) : Matrix k k ℂ := vecMulVec v (star v)

/-- An effect `E = v v†` is positive semidefinite. -/
theorem effect_posSemidef (v : k → ℂ) : (effect v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

/-- `Tr(ρ v v†) = ⟨v, ρ v⟩`. -/
theorem trace_mul_effect (ρ : Matrix k k ℂ) (v : k → ℂ) :
    (ρ * effect v).trace = star v ⬝ᵥ (ρ *ᵥ v) := by
  simp only [effect, trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [vecMulVec, Matrix.of_apply, Pi.star_apply]
  ring

/-- Outcome probabilities are nonnegative: `0 ≤ Tr(ρ E)` for `ρ ⪰ 0`. -/
theorem effect_prob_nonneg {ρ : Matrix k k ℂ} (hρ : ρ.PosSemidef) (v : k → ℂ) :
    0 ≤ (ρ * effect v).trace := by
  rw [trace_mul_effect]
  exact hρ.dotProduct_mulVec_nonneg v

omit [Fintype k] in
/-- **Parseval frame.** If the analysis operator `V` (row `i` is `v_i†`) is an isometry, the
effects `E_i = v_i v_i†` sum to the identity. -/
theorem parseval_effects_sum [DecidableEq k] (V : Matrix ι k ℂ) (hV : Vᴴ * V = 1) :
    ∑ i, effect (star (V i)) = 1 := by
  rw [← hV]
  ext a b
  simp [effect, vecMulVec_apply, Matrix.sum_apply, mul_apply]
  all_goals simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec, mul_comm]

/-- **Readout completeness.** For effects with `∑ E_i = I`, `∑_i Tr(ρ E_i) = Tr ρ`. -/
theorem parseval_probs_sum [DecidableEq k] (v : ι → k → ℂ) (hv : ∑ i, effect (v i) = 1)
    (ρ : Matrix k k ℂ) : ∑ i, (ρ * effect (v i)).trace = ρ.trace := by
  rw [← trace_sum, ← Matrix.mul_sum, hv, Matrix.mul_one]

/-- **Cell effects.** For a Hermitian projector `Π`, the effects `E_i = Π e_i e_i† Π` sum to `Π`. -/
theorem cell_effects_sum [DecidableEq k] (P : Matrix k k ℂ) (hH : Pᴴ = P) (hI : P * P = P) :
    ∑ i, effect (P *ᵥ Pi.single i 1) = P := by
  have hPP : P * Pᴴ = P := by rw [hH, hI]
  conv_rhs => rw [← hPP]
  ext a b
  simp [effect, vecMulVec_apply, mul_apply, Matrix.sum_apply]
  all_goals simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec, mul_comm]

/-- For `ρ` on `Π` (`ρ Π = ρ`), the cell readout is complete: `∑_i Tr(ρ E_i) = Tr ρ`. -/
theorem cell_probs_sum [DecidableEq k] (P : Matrix k k ℂ) (hH : Pᴴ = P) (hI : P * P = P)
    (ρ : Matrix k k ℂ) (hρ : ρ * P = ρ) :
    ∑ i, (ρ * effect (P *ᵥ Pi.single i 1)).trace = ρ.trace := by
  rw [← trace_sum, ← Matrix.mul_sum, cell_effects_sum P hH hI, hρ]

end Readout

section Classical

variable {o n : Type*} [Fintype o] [Fintype n] [DecidableEq o] [DecidableEq n]

/-- Kraus operators of a classical channel: `M_ij = √T_ij |i⟩⟨j|`. -/
noncomputable def stochKraus (Tm : Matrix o n ℝ) (x : o × n) : Matrix o n ℂ :=
  ((Real.sqrt (Tm x.1 x.2) : ℝ) : ℂ) • single x.1 x.2 1

omit [Fintype o] [Fintype n] in
theorem stochKraus_conjTranspose (Tm : Matrix o n ℝ) (x : o × n) :
    (stochKraus Tm x)ᴴ = ((Real.sqrt (Tm x.1 x.2) : ℝ) : ℂ) • single x.2 x.1 1 := by
  rw [stochKraus, conjTranspose_smul, conjTranspose_single, star_one, Complex.star_def,
    Complex.conj_ofReal]

theorem sqrt_mul_self_complex {t : ℝ} (ht : 0 ≤ t) :
    ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]

/-- **Kraus completeness.** If `T ≥ 0` and every column of `T` sums to one, then
`∑_{i,j} M_ij† M_ij = I`. -/
theorem stochKraus_complete (Tm : Matrix o n ℝ) (hT : ∀ i j, 0 ≤ Tm i j)
    (hcol : ∀ j, ∑ i, Tm i j = 1) : ∑ x, (stochKraus Tm x)ᴴ * stochKraus Tm x = 1 := by
  have h : ∀ x : o × n,
      (stochKraus Tm x)ᴴ * stochKraus Tm x = ((Tm x.1 x.2 : ℝ) : ℂ) • single x.2 x.2 1 := by
    intro x
    rw [stochKraus_conjTranspose, stochKraus, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      single_mul_single_same, mul_one, sqrt_mul_self_complex (hT _ _)]
  simp only [h, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Complex.ofReal_sum, hcol, Complex.ofReal_one, one_smul]
  exact sum_single_one

/-- **Classical channel.** The Kraus operators `√T_ij |i⟩⟨j|` send `diag(p)` to `diag(T p)`. -/
theorem stochKraus_diagonal (Tm : Matrix o n ℝ) (hT : ∀ i j, 0 ≤ Tm i j) (p : n → ℝ) :
    kraus (stochKraus Tm) (diagonal fun j => (p j : ℂ))
      = diagonal fun i => ((Tm *ᵥ p) i : ℂ) := by
  have h : ∀ x : o × n, stochKraus Tm x * diagonal (fun j => (p j : ℂ)) * (stochKraus Tm x)ᴴ
      = single x.1 x.1 ((Tm x.1 x.2 * p x.2 : ℝ) : ℂ) := by
    intro x
    rw [stochKraus_conjTranspose, stochKraus, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, single_mul_mul_single, diagonal_apply_eq, one_mul, mul_one, smul_single,
      sqrt_mul_self_complex (hT _ _), smul_eq_mul, Complex.ofReal_mul]
  simp only [kraus, h, Fintype.sum_prod_type]
  ext a b
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, single_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp [mulVec, dotProduct, Complex.ofReal_sum]
  · have hne : ∀ i : o, ¬(i = a ∧ i = b) := fun i hi => hab (hi.1.symm.trans hi.2)
    simp [hne, hab]

end Classical

/-! ## 5. Field transfer with an erasure record -/

section Transfer

variable {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁]
  [DecidableEq k₂]

omit [Fintype k₁] in
/-- **Erasure as a Gram matrix.** For isometries `F_old`, `F_new` and `T = F_new† F_old`,
`I − T†T = X†X` with `X = (I − F_new F_new†) F_old`. -/
theorem transfer_gram (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ) (ho : Foᴴ * Fo = 1)
    (hn : Fnᴴ * Fn = 1) :
    1 - (Fnᴴ * Fo)ᴴ * (Fnᴴ * Fo) = ((1 - Fn * Fnᴴ) * Fo)ᴴ * ((1 - Fn * Fnᴴ) * Fo) := by
  have hP : (1 - Fn * Fnᴴ)ᴴ * (1 - Fn * Fnᴴ) = 1 - Fn * Fnᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fnᴴ Fn, hn, Matrix.one_mul]
    abel
  have hX : ((1 - Fn * Fnᴴ) * Fo)ᴴ * ((1 - Fn * Fnᴴ) * Fo)
      = Foᴴ * ((1 - Fn * Fnᴴ)ᴴ * (1 - Fn * Fnᴴ)) * Fo := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hX, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ho, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **The transfer is a contraction.** `I − T†T ⪰ 0`, i.e. `T†T ≤ I`. Both bases are isometries. -/
theorem transfer_contraction (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ) (ho : Foᴴ * Fo = 1)
    (hn : Fnᴴ * Fn = 1) : (1 - (Fnᴴ * Fo)ᴴ * (Fnᴴ * Fo)).PosSemidef := by
  rw [transfer_gram Fo Fn ho hn]
  exact posSemidef_conjTranspose_mul_self _

/-- **Rank-deficient transfer.** If `F_old` and `F_new` are partial isometries,
`F†F = Π` and `F Π = F`, then `Π_old − T†T ⪰ 0` for `T = F_new† F_old`.
`transfer_contraction` is the case `Π = I`. -/
theorem transfer_contraction_on_support (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ)
    (Po : Matrix k₁ k₁ ℂ) (Pn : Matrix k₂ k₂ ℂ)
    (ho : Foᴴ * Fo = Po) (hn : Fnᴴ * Fn = Pn) (hactn : Fn * Pn = Fn) :
    (Po - (Fnᴴ * Fo)ᴴ * (Fnᴴ * Fo)).PosSemidef := by
  have hproj : (Fn * Fnᴴ) * (Fn * Fnᴴ) = Fn * Fnᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fnᴴ Fn, hn, ← Matrix.mul_assoc, hactn]
  have hself : (Fn * Fnᴴ)ᴴ = Fn * Fnᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : (1 - Fn * Fnᴴ)ᴴ * (1 - Fn * Fnᴴ) = 1 - Fn * Fnᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, hself, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hproj]
    abel
  have hX : ((1 - Fn * Fnᴴ) * Fo)ᴴ * ((1 - Fn * Fnᴴ) * Fo)
      = Foᴴ * ((1 - Fn * Fnᴴ)ᴴ * (1 - Fn * Fnᴴ)) * Fo := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hgram : ((1 - Fn * Fnᴴ) * Fo)ᴴ * ((1 - Fn * Fnᴴ) * Fo)
      = Po - (Fnᴴ * Fo)ᴴ * (Fnᴴ * Fo) := by
    rw [hX, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ho, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [← hgram]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq k₂] in
/-- **Exact erasure accounting.** `Tr(T ρ T†) + Tr((I − T†T) ρ) = Tr ρ`, for any `T`. -/
theorem retained_add_erasure (Tm : Matrix k₂ k₁ ℂ) (ρ : Matrix k₁ k₁ ℂ) :
    (Tm * ρ * Tmᴴ).trace + ((1 - Tmᴴ * Tm) * ρ).trace = ρ.trace := by
  rw [trace_mul_comm (Tm * ρ) Tmᴴ, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, trace_sub]
  ring

/-- For `ρ ⪰ 0`, the erasure entry `Tr((I − T†T) ρ)` is nonnegative. -/
theorem erasure_nonneg (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ) (ho : Foᴴ * Fo = 1)
    (hn : Fnᴴ * Fn = 1) {ρ : Matrix k₁ k₁ ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ ((1 - (Fnᴴ * Fo)ᴴ * (Fnᴴ * Fo)) * ρ).trace := by
  rw [transfer_gram Fo Fn ho hn, Matrix.mul_assoc ((1 - Fn * Fnᴴ) * Fo)ᴴ, trace_mul_comm]
  exact (hρ.mul_mul_conjTranspose_same ((1 - Fn * Fnᴴ) * Fo)).trace_nonneg

/-- For `ρ ⪰ 0`, the retained trace is at most the original: `Tr(T ρ T†) ≤ Tr ρ`. -/
theorem retained_le (Fo : Matrix n k₁ ℂ) (Fn : Matrix n k₂ ℂ) (ho : Foᴴ * Fo = 1)
    (hn : Fnᴴ * Fn = 1) {ρ : Matrix k₁ k₁ ℂ} (hρ : ρ.PosSemidef) :
    ((Fnᴴ * Fo) * ρ * (Fnᴴ * Fo)ᴴ).trace ≤ ρ.trace := by
  rw [← retained_add_erasure (Fnᴴ * Fo) ρ]
  exact le_add_of_nonneg_right (erasure_nonneg Fo Fn ho hn hρ)

omit [DecidableEq n] in
/-- Transferring a model to itself erases nothing: with `F_new = F_old`, `I − T†T = 0`. -/
theorem transfer_self (Fo : Matrix n k₁ ℂ) (ho : Foᴴ * Fo = 1) :
    (1 : Matrix k₁ k₁ ℂ) - (Foᴴ * Fo)ᴴ * (Foᴴ * Fo) = 0 := by
  rw [ho, conjTranspose_one, Matrix.mul_one, sub_self]

end Transfer

end ObeliskV3M.TransportAndInstruments
