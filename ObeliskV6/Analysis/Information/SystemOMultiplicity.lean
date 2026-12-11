import Mathlib
import ObeliskV6.Analysis.Information.OneBitClifford
import ObeliskV6.Bridges.Information.SeedClifford
import ObeliskV6.Forms.QubitPortBound

/-!
# System O multiplicity decomposition and the irreducibility condition for `d = 2`

Mathlib (`ObeliskV6.Analysis.Information`). Resolves the multiplicity gap in System O (`O1`–`O3`:
two sharp self-adjoint binary observables `U, V` with `U² = V² = 1`, neither `±1`, and
`U V + V U = 0`, i.e. equal reciprocal transition probability `P(b | a) = 1/2`):

1. `trace_eq_zero_of_anticomm` and `sector_traces_eq_half`: for any `d × d` matrices `U, V` over a
   field of characteristic `0` with `V² = 1` and `U V + V U = 0`, `trace U = 0`; when `U² = 1`,
   the `±1` outcome projectors `P₊ = (1 + U)/2` and `P₋ = (1 − U)/2` are idempotent, sum to `1`,
   satisfy `V P₊ V = P₋`, and have equal trace `d / 2`.
2. `block_pauli_satisfies_systemO` and `four_dim_multiplicity_witness`: for every multiplicity
   `m ≥ 1`, `U_m = Z ⊗ I_m` and `V_m = X ⊗ I_m` on `Fin 2 × Fin m` satisfy `O1`–`O3`
   (`U_mᵀ = U_m`, `V_mᵀ = V_m`, `U_m² = V_m² = 1`, `U_m ≠ ±1`, `V_m ≠ ±1`, `U_m V_m + V_m U_m = 0`,
   and `P₊ V_m P₊ = P₋ V_m P₋ = 0` so `OneBitClifford.compress_zero_of_anticomm` gives fair `1/2`
   next-port outcomes on every state in either sector). At `m = 2` (`d = 4`), `O1`–`O3` hold with
   a non-scalar commuting operator `I₂ ⊗ Z` on the multiplicity factor.
3. `commutant_scalar_iff_m_eq_one` and `two_dim_orthogonal_pauli`: the commutant of `(Z ⊗ I_m, X ⊗ I_m)`
   consists solely of scalar multiples of `1` (irreducibility) **if and only if `m = 1`** (`d = 2`);
   and at `d = 2`, every symmetric pair `(U, V)` on `ℝ²` satisfying `U² = V² = 1` and
   `U V + V U = 0` is orthogonally conjugate (`Qᵀ Q = 1`) to `(Z, X)`.

**Reading:** real symmetric operator algebra `Matrix ι ι ℝ` for System O (`O1`–`O3`).
-/

namespace ObeliskV6.Analysis.Information.SystemOMultiplicity

open Matrix
open ObeliskV6.Analysis.Information.OneBitClifford

/-! ## 1. Tracelessness and equal-trace sector exchange -/

/-- Any matrix `U` anticommuting with an involution `V` (`V² = 1`, `U V + V U = 0`) is traceless
over any field of characteristic zero. -/
theorem trace_eq_zero_of_anticomm {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι K) (hV : V * V = 1) (hanti : U * V + V * U = 0) :
    U.trace = 0 := by
  have hUV : U * V = -(V * U) := eq_neg_of_add_eq_zero_left hanti
  have hconj : V * U * V = -U := by
    calc V * U * V = V * (U * V) := by rw [Matrix.mul_assoc]
      _ = V * -(V * U) := by rw [hUV]
      _ = -(V * V * U) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -U := by rw [hV, Matrix.one_mul]
  have htr : (V * U * V).trace = U.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [hconj, Matrix.trace_neg] at htr
  have h2 : (2 : K) * U.trace = 0 := by
    calc (2 : K) * U.trace = U.trace + U.trace := two_mul _
      _ = -U.trace + U.trace := by nth_rw 1 [← htr]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For anticommuting involutions `U² = V² = 1`, `P₊ = (1/2) • (1 + U)` and `P₋ = (1/2) • (1 − U)`
are idempotent, exchanged by conjugation with `V`, and each has trace `(Fintype.card ι : ℝ) / 2`. -/
theorem sector_traces_eq_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (hU : U * U = 1) (hV : V * V = 1) (hanti : U * V + V * U = 0) :
    let Pp : Matrix ι ι ℝ := ((1 : ℝ) / 2) • (1 + U)
    let Pm : Matrix ι ι ℝ := ((1 : ℝ) / 2) • (1 - U)
    Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ V * Pp * V = Pm ∧
      Pp.trace = (Fintype.card ι : ℝ) / 2 ∧ Pm.trace = (Fintype.card ι : ℝ) / 2 := by
  intro Pp Pm
  have hUV : U * V = -(V * U) := eq_neg_of_add_eq_zero_left hanti
  have hVUV : V * U * V = -U := by
    calc V * U * V = V * (U * V) := by rw [Matrix.mul_assoc]
      _ = V * -(V * U) := by rw [hUV]
      _ = -(V * V * U) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -U := by rw [hV, Matrix.one_mul]
  have htrU : U.trace = 0 := trace_eq_zero_of_anticomm U V hV hanti
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Pp]
    rw [smul_mul_smul_comm]
    have h1 : (1 + U) * (1 + U) = (2 : ℝ) • (1 + U) := by
      calc (1 + U) * (1 + U) = 1 + U + U + U * U := by noncomm_ring
        _ = (2 : ℝ) • (1 + U) := by rw [hU, two_smul]; abel
    rw [h1, smul_smul]; norm_num
  · dsimp only [Pm]
    rw [smul_mul_smul_comm]
    have h1 : (1 - U) * (1 - U) = (2 : ℝ) • (1 - U) := by
      calc (1 - U) * (1 - U) = 1 - U - U + U * U := by noncomm_ring
        _ = (2 : ℝ) • (1 - U) := by rw [hU, two_smul]; abel
    rw [h1, smul_smul]; norm_num
  · dsimp only [Pp, Pm]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc V * (1 + U) * V = V * V + V * U * V := by noncomm_ring
      _ = 1 - U := by rw [hV, hVUV]; abel
  · dsimp only [Pp]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrU]
    simp; ring
  · dsimp only [Pm]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrU]
    simp; ring

/-! ## 2. Block-multiplicity representation `(Z ⊗ I_m, X ⊗ I_m)` and the `d = 4` witness -/

/-- Canonical Pauli `Z` and `X` on `Fin 2`. -/
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def pauliX2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Multiplicity-`m` copies `Z ⊗ I_m` and `X ⊗ I_m` on `Fin 2 × Fin m`. -/
def blockZ (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  fun p q => if p.2 = q.2 then pauliZ2 p.1 q.1 else 0

def blockX (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  fun p q => if p.2 = q.2 then pauliX2 p.1 q.1 else 0

/-- Multiplicity operator `I₂ ⊗ D` acting only on the `Fin m` multiplicity space. -/
def multOp {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  fun p q => if p.1 = q.1 then D p.2 q.2 else 0

/-- **Multiplicity satisfaction of `O1`–`O3`:** for every `m ≥ 1`, `(blockZ m, blockX m)` is a
symmetric anticommuting involution pair, neither `±1`, compressing both `±1` outcome sectors of
`blockZ m` to `0` (`Pp * blockX m * Pp = 0` and `Pm * blockX m * Pm = 0`). -/
theorem block_pauli_satisfies_systemO (m : ℕ) [NeZero m] :
    (blockZ m)ᵀ = blockZ m ∧ (blockX m)ᵀ = blockX m ∧
    blockZ m * blockZ m = 1 ∧ blockX m * blockX m = 1 ∧
    blockZ m ≠ 1 ∧ blockZ m ≠ -1 ∧
    blockZ m * blockX m + blockX m * blockZ m = 0 ∧
    (((1 : ℝ) / 2) • (1 + blockZ m)) * blockX m * (((1 : ℝ) / 2) • (1 + blockZ m)) = 0 ∧
    (((1 : ℝ) / 2) • (1 - blockZ m)) * blockX m * (((1 : ℝ) / 2) • (1 - blockZ m)) = 0 := by
  have hZsym : (blockZ m)ᵀ = blockZ m := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> simp [blockZ, pauliZ2, eq_comm]
  have hXsym : (blockX m)ᵀ = blockX m := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> simp [blockX, pauliX2, eq_comm]
  have hZsq : blockZ m * blockZ m = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockZ, Matrix.one_apply, Prod.mk.injEq]
    have hsum : ∀ c : Fin 2, (∑ k : Fin m,
        (if i = k then pauliZ2 a c else 0) * (if k = j then pauliZ2 c b else 0)) =
        if i = j then pauliZ2 a c * pauliZ2 c b else 0 := by
      intro c
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hki.symm]
      · simp
    simp_rw [hsum]
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [hij, Fin.sum_univ_two, pauliZ2]
  have hXsq : blockX m * blockX m = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockX, Matrix.one_apply, Prod.mk.injEq]
    have hsum : ∀ c : Fin 2, (∑ k : Fin m,
        (if i = k then pauliX2 a c else 0) * (if k = j then pauliX2 c b else 0)) =
        if i = j then pauliX2 a c * pauliX2 c b else 0 := by
      intro c
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hki.symm]
      · simp
    simp_rw [hsum]
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [hij, Fin.sum_univ_two, pauliX2]
  have hanti : blockZ m * blockX m + blockX m * blockZ m = 0 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockZ, blockX,
      Matrix.zero_apply]
    have h1 : ∀ c : Fin 2, (∑ k : Fin m,
        (if i = k then pauliZ2 a c else 0) * (if k = j then pauliX2 c b else 0)) =
        if i = j then pauliZ2 a c * pauliX2 c b else 0 := by
      intro c; rw [Finset.sum_eq_single i]; · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hki.symm]
      · simp
    have h2 : ∀ c : Fin 2, (∑ k : Fin m,
        (if i = k then pauliX2 a c else 0) * (if k = j then pauliZ2 c b else 0)) =
        if i = j then pauliX2 a c * pauliZ2 c b else 0 := by
      intro c; rw [Finset.sum_eq_single i]; · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hki.symm]
      · simp
    simp_rw [h1, h2]
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [hij, Fin.sum_univ_two, pauliZ2, pauliX2]
  have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hZne1 : blockZ m ≠ 1 := by
    intro h
    have := congr_fun (congr_fun h (1, i0)) (1, i0)
    simp [blockZ, pauliZ2] at this
    norm_num at this
  have hZne_neg1 : blockZ m ≠ -1 := by
    intro h
    have := congr_fun (congr_fun h (0, i0)) (0, i0)
    simp [blockZ, pauliZ2] at this
    norm_num at this
  have hsec := sector_traces_eq_half (blockZ m) (blockX m) hZsq hXsq hanti
  dsimp only at hsec
  set Pp : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ := ((1 : ℝ) / 2) • (1 + blockZ m)
  set Pm : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ := ((1 : ℝ) / 2) • (1 - blockZ m)
  have hsum : Pp + Pm = 1 := by ext p q; simp [Pp, Pm, Matrix.smul_apply]; ring
  have hdiff : Pp - Pm = blockZ m := by ext p q; simp [Pp, Pm, Matrix.smul_apply]; ring
  have hpm : Pp * Pm = 0 := by
    dsimp only [Pp, Pm]
    rw [smul_mul_smul_comm]
    have : (1 + blockZ m) * (1 - blockZ m) = 0 := by
      calc (1 + blockZ m) * (1 - blockZ m) = 1 - blockZ m * blockZ m := by noncomm_ring
        _ = 0 := by rw [hZsq, sub_self]
    rw [this, smul_zero]
  have hmp : Pm * Pp = 0 := by
    dsimp only [Pp, Pm]
    rw [smul_mul_smul_comm]
    have : (1 - blockZ m) * (1 + blockZ m) = 0 := by
      calc (1 - blockZ m) * (1 + blockZ m) = 1 - blockZ m * blockZ m := by noncomm_ring
        _ = 0 := by rw [hZsq, sub_self]
    rw [this, smul_zero]
  have htwo : ∀ M : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ, M + M = 0 → M = 0 := by
    intro M hM; ext p q
    have hpq := congr_fun (congr_fun hM p) q
    simp only [Matrix.add_apply, Matrix.zero_apply] at hpq ⊢
    linarith
  have hcomp_p : Pp * blockX m * Pp = 0 :=
    compress_zero_of_anticomm hsum hsec.1 hpm hmp (by rw [hdiff]; exact hanti) htwo
  have hcomp_m : Pm * blockX m * Pm = 0 :=
    compress_zero_of_anticomm (by rw [add_comm]; exact hsum) hsec.2.1 hmp hpm
      (by
        have hneg : (Pm - Pp) * blockX m + blockX m * (Pm - Pp) = 0 := by
          have : Pm - Pp = -blockZ m := by rw [← hdiff]; abel
          rw [this, neg_mul, mul_neg, ← neg_add, hanti, neg_zero]
        exact hneg) htwo
  exact ⟨hZsym, hXsym, hZsq, hXsq, hZne1, hZne_neg1, hanti, hcomp_p, hcomp_m⟩

/-- Every multiplicity operator `multOp D = I₂ ⊗ D` commutes with both `blockZ m` and `blockX m`. -/
theorem multOp_commutes {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) :
    multOp D * blockZ m = blockZ m * multOp D ∧
      multOp D * blockX m = blockX m * multOp D := by
  constructor
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, multOp, blockZ]
    have hL : (∑ c : Fin 2, ∑ k : Fin m,
        (if a = c then D i k else 0) * (if k = j then pauliZ2 c b else 0)) =
        D i j * pauliZ2 a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    have hR : (∑ c : Fin 2, ∑ k : Fin m,
        (if i = k then pauliZ2 a c else 0) * (if c = b then D k j else 0)) =
        pauliZ2 a b * D i j := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      · intro c _ hcb; simp [hcb]
      · simp
    rw [hL, hR, mul_comm]
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, multOp, blockX]
    have hL : (∑ c : Fin 2, ∑ k : Fin m,
        (if a = c then D i k else 0) * (if k = j then pauliX2 c b else 0)) =
        D i j * pauliX2 a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    have hR : (∑ c : Fin 2, ∑ k : Fin m,
        (if i = k then pauliX2 a c else 0) * (if c = b then D k j else 0)) =
        pauliX2 a b * D i j := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      · intro c _ hcb; simp [hcb]
      · simp
    rw [hL, hR, mul_comm]

/-- **Explicit `d = 4` (`m = 2`) counterexample without irreducibility:** `(blockZ 2, blockX 2)`
satisfies `O1`–`O3`, yet `multOp pauliZ2 = I₂ ⊗ Z` commutes with both and is not a scalar multiple
of `1`. -/
theorem four_dim_multiplicity_witness :
    (multOp pauliZ2 * blockZ 2 = blockZ 2 * multOp pauliZ2 ∧
     multOp pauliZ2 * blockX 2 = blockX 2 * multOp pauliZ2) ∧
    ∀ c : ℝ, multOp pauliZ2 ≠ c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  refine ⟨multOp_commutes pauliZ2, fun c hc => ?_⟩
  have h00 := congr_fun (congr_fun hc (0, 0)) (0, 0)
  have h01 := congr_fun (congr_fun hc (0, 1)) (0, 1)
  simp [multOp, pauliZ2] at h00 h01
  linarith

/-! ## 3. Irreducibility (scalar commutant) forces `m = 1` (`d = 2`) and orthogonal uniqueness -/

/-- The commutant of `(blockZ m, blockX m)` is scalar (`C = c • 1`) **if and only if `m = 1`**
(given `m ≥ 1`). -/
theorem commutant_scalar_iff_m_eq_one (m : ℕ) (hm : 1 ≤ m) :
    (∀ C : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ,
      C * blockZ m = blockZ m * C → C * blockX m = blockX m * C →
        ∃ c : ℝ, C = c • 1) ↔ m = 1 := by
  constructor
  · intro hsc
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let D : Matrix (Fin m) (Fin m) ℝ := fun i j => if i = i0 ∧ j = i0 then 1 else 0
    obtain ⟨c, hc⟩ := hsc (multOp D) (multOp_commutes D).1 (multOp_commutes D).2
    have e0 := congr_fun (congr_fun hc (0, i0)) (0, i0)
    have e1 := congr_fun (congr_fun hc (0, i1)) (0, i1)
    simp [multOp, D, hi01.symm] at e0 e1
    linarith
  · rintro rfl C hCZ hCX
    let i0 : Fin 1 := 0
    refine ⟨C (0, i0) (0, i0), ?_⟩
    have hz01 := congr_fun (congr_fun hCZ (0, i0)) (1, i0)
    have hz10 := congr_fun (congr_fun hCZ (1, i0)) (0, i0)
    have hx01 := congr_fun (congr_fun hCX (0, i0)) (1, i0)
    simp only [i0, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      blockZ, blockX, pauliZ2, pauliX2] at hz01 hz10 hx01
    have h01 : C (0, 0) (1, 0) = 0 := by simp at hz01; linarith
    have h10 : C (1, 0) (0, 0) = 0 := by simp at hz10; linarith
    have h11 : C (1, 0) (1, 0) = C (0, 0) (0, 0) := by
      simp at hx01
      linarith
    ext ⟨a, ia⟩ ⟨b, ib⟩
    have hia : ia = 0 := Subsingleton.elim ia 0
    have hib : ib = 0 := Subsingleton.elim ib 0
    subst hia; subst hib
    fin_cases a <;> fin_cases b <;> simp [i0, h01, h10, h11]

/-- **Uniqueness on `ℝ²` (`d = 2`, irreducible real System O):** every symmetric pair `(U, V)` on
`Fin 2` with `U² = 1`, `V² = 1`, and `U V + V U = 0` is orthogonally conjugate (`Qᵀ Q = 1`) to
`(pauliZ2, pauliX2)`. -/
theorem two_dim_orthogonal_pauli (U V : Matrix (Fin 2) (Fin 2) ℝ)
    (hUsym : Uᵀ = U) (hVsym : Vᵀ = V)
    (hU : U * U = 1) (hV : V * V = 1) (hanti : U * V + V * U = 0) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 ∧
      Qᵀ * U * Q = pauliZ2 ∧ Qᵀ * V * Q = pauliX2 := by
  have htrU : U.trace = 0 := trace_eq_zero_of_anticomm U V hV hanti
  have htrV : V.trace = 0 := trace_eq_zero_of_anticomm V U hU (by rw [add_comm]; exact hanti)
  have hU10 : U 1 0 = U 0 1 := by
    have := congr_fun (congr_fun hUsym 0) 1; simpa using this
  have hV10 : V 1 0 = V 0 1 := by
    have := congr_fun (congr_fun hVsym 0) 1; simpa using this
  have hU11 : U 1 1 = -U 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at htrU; linarith
  have hV11 : V 1 1 = -V 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at htrV; linarith
  set a := U 0 0
  set b := U 0 1
  set c := V 0 0
  set d := V 0 1
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun hU 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hU10] at h00
    nlinarith
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun hV 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hV10] at h00
    nlinarith
  have hacbd : a * c + b * d = 0 := by
    have h00 := congr_fun (congr_fun hanti 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hU10, hV10] at h00
    linarith
  -- Construct orthonormal eigenbasis of `U`: first pick a unit vector `u` with `U u = u`,
  -- then set `v = V u` (so `U v = -v` and `V v = u`).
  have hex_u : ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧
      a * u0 + b * u1 = u0 ∧ b * u0 - a * u1 = u1 := by
    by_cases ha : a = -1
    · have hb0 : b = 0 := by nlinarith
      refine ⟨0, 1, by norm_num, by simp [hb0], by simp [ha, hb0]⟩
    · have h1a : 0 < 1 + a := by
        have : -1 ≤ a := by nlinarith [sq_nonneg b]
        rcases eq_or_lt_of_le this with h | h
        · exact False.elim (ha h.symm)
        · linarith
      set N := Real.sqrt (2 * (1 + a))
      have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
      have hNne : N ≠ 0 := hNpos.ne'
      have hN2 : N ^ 2 = 2 * (1 + a) := Real.sq_sqrt (by positivity)
      refine ⟨(1 + a) / N, b / N, ?_, ?_, ?_⟩
      · field_simp [hNne]; rw [hN2]; nlinarith
      · field_simp [hNne]; nlinarith
      · field_simp [hNne]; ring
  obtain ⟨u0, u1, hu_norm, hu0, hu1⟩ := hex_u
  let v0 := c * u0 + d * u1
  let v1 := d * u0 - c * u1
  have hv0 : a * v0 + b * v1 = -v0 := by
    have hid : a * (c * u0 + d * u1) + b * (d * u0 - c * u1) +
        (c * (a * u0 + b * u1) + d * (b * u0 - a * u1)) = 2 * (a * c + b * d) * u0 := by ring
    rw [hu0, hu1, hacbd] at hid
    dsimp only [v0, v1]
    linarith
  have hv1 : b * v0 - a * v1 = -v1 := by
    have hid : b * (c * u0 + d * u1) - a * (d * u0 - c * u1) +
        (d * (a * u0 + b * u1) - c * (b * u0 - a * u1)) = 2 * (a * c + b * d) * u1 := by ring
    rw [hu0, hu1, hacbd] at hid
    dsimp only [v0, v1]
    linarith
  have hVv0 : c * v0 + d * v1 = u0 := by
    calc c * v0 + d * v1 = (c ^ 2 + d ^ 2) * u0 := by dsimp only [v0, v1]; ring
      _ = u0 := by rw [hcd, one_mul]
  have hVv1 : d * v0 - c * v1 = u1 := by
    calc d * v0 - c * v1 = (c ^ 2 + d ^ 2) * u1 := by dsimp only [v0, v1]; ring
      _ = u1 := by rw [hcd, one_mul]
  have hv_norm : v0 ^ 2 + v1 ^ 2 = 1 := by
    calc v0 ^ 2 + v1 ^ 2 = (c ^ 2 + d ^ 2) * (u0 ^ 2 + u1 ^ 2) := by dsimp only [v0, v1]; ring
      _ = 1 := by rw [hcd, hu_norm, one_mul]
  have huv_orth : u0 * v0 + u1 * v1 = 0 := by
    have hneg : u0 * v0 + u1 * v1 = -(u0 * v0 + u1 * v1) := by
      calc u0 * v0 + u1 * v1
          = (a * u0 + b * u1) * v0 + (b * u0 - a * u1) * v1 := by rw [hu0, hu1]
        _ = u0 * (a * v0 + b * v1) + u1 * (b * v0 - a * v1) := by ring
        _ = -(u0 * v0 + u1 * v1) := by rw [hv0, hv1]; ring
    linarith
  have hvu_orth : v0 * u0 + v1 * u1 = 0 := by linarith
  have hU_eq : U = !![a, b; b, -a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, hU10, hU11]
  have hV_eq : V = !![c, d; d, -c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, d, hV10, hV11]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![u0, v0; u1, v1]
  have hUQ : U * Q = !![u0, -v0; u1, -v1] := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hu0
    · exact hv0
    · linarith [hu1]
    · linarith [hv1]
  have hVQ : V * Q = !![v0, u0; v1, u1] := by
    rw [hV_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · rfl
    · exact hVv0
    · dsimp only [v1]; ring
    · linarith [hVv1]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, ← sq, hu_norm, hv_norm, huv_orth, hvu_orth]
  · rw [Matrix.mul_assoc, hUQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two, ← sq]
    · exact hu_norm
    · linarith [huv_orth]
    · exact hvu_orth
    · linarith [hv_norm]
  · rw [Matrix.mul_assoc, hVQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, pauliX2, Matrix.mul_apply, Fin.sum_univ_two, ← sq, hu_norm, hv_norm, huv_orth, hvu_orth]

/-- **At most two pairwise anticommuting symmetric involutions on `ℝ²` (`d = 2`):** no third
symmetric involution `W` on `Fin 2` can anticommute with both `U` and `V` (`d = 2` real System O
saturates at two ports, whereas on `ℚ³` complex Bloch space `Forms.QubitPortBound.one_qubit_bound`
allows three and forbids four with `|vᵢ · vⱼ| ≤ c < 1/3`). -/
theorem no_third_anticommuting_on_fin2 (U V W : Matrix (Fin 2) (Fin 2) ℝ)
    (hUsym : Uᵀ = U) (hVsym : Vᵀ = V) (hWsym : Wᵀ = W)
    (hU : U * U = 1) (hV : V * V = 1) (hW : W * W = 1)
    (hUV : U * V + V * U = 0) (hUW : U * W + W * U = 0) (hVW : V * W + W * V = 0) :
    False := by
  obtain ⟨Q, hQ, hQU, hQV⟩ := two_dim_orthogonal_pauli U V hUsym hVsym hU hV hUV
  let W' : Matrix (Fin 2) (Fin 2) ℝ := Qᵀ * W * Q
  have hW'sym : W'ᵀ = W' := by
    simp only [W', Matrix.transpose_mul, Matrix.transpose_transpose, hWsym, Matrix.mul_assoc]
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hZW' : pauliZ2 * W' + W' * pauliZ2 = 0 := by
    have h1 : pauliZ2 * W' = Qᵀ * (U * W) * Q := by
      simp only [← hQU, W', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ (W * Q), hQQT, Matrix.one_mul]
    have h2 : W' * pauliZ2 = Qᵀ * (W * U) * Q := by
      simp only [← hQU, W', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ (U * Q), hQQT, Matrix.one_mul]
    rw [h1, h2]
    calc Qᵀ * (U * W) * Q + Qᵀ * (W * U) * Q
        = Qᵀ * (U * W + W * U) * Q := by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hUW]; simp
  have hXW' : pauliX2 * W' + W' * pauliX2 = 0 := by
    have h1 : pauliX2 * W' = Qᵀ * (V * W) * Q := by
      simp only [← hQV, W', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ (W * Q), hQQT, Matrix.one_mul]
    have h2 : W' * pauliX2 = Qᵀ * (W * V) * Q := by
      simp only [← hQV, W', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ (V * Q), hQQT, Matrix.one_mul]
    rw [h1, h2]
    calc Qᵀ * (V * W) * Q + Qᵀ * (W * V) * Q
        = Qᵀ * (V * W + W * V) * Q := by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hVW]; simp
  have hW'sq : W' * W' = 1 := by
    simp only [W', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ (W * Q), hQQT, Matrix.one_mul,
      ← Matrix.mul_assoc W W Q, hW, Matrix.one_mul, hQ]
  have z00 := congr_fun (congr_fun hZW' 0) 0
  have z11 := congr_fun (congr_fun hZW' 1) 1
  have x00 := congr_fun (congr_fun hXW' 0) 0
  have s01 := congr_fun (congr_fun hW'sym 0) 1
  simp [pauliZ2, pauliX2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at z00 z11 x00 s01
  have w00 : W' 0 0 = 0 := by linarith
  have w10 : W' 1 0 = 0 := by linarith
  have w01 : W' 0 1 = 0 := by linarith
  have sq00 := congr_fun (congr_fun hW'sq 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, w00, w01, w10] at sq00

/-- **Complex one-qubit port ceiling (`Forms.QubitPortBound.one_qubit_bound` at `c = 0`):** even
extending from real `ℝ²` (`2` anticommuting ports) to `ℚ³` Bloch vectors (`3` anticommuting ports),
four unit Bloch ports cannot pairwise satisfy `|vᵢ · vⱼ| ≤ c` for any `c < 1 / 3`. -/
theorem no_four_nearly_orthogonal_qubit_ports
    (v : Nat → Nat → Rat) (hu : ∀ i, ObeliskV6.Forms.QubitPortBound.dot (v i) (v i) = 1)
    (c : Rat) (hc : c < 1 / 3) :
    ¬ ∀ i j, i ≠ j →
      -c ≤ ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ∧
        ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ≤ c :=
  ObeliskV6.Forms.QubitPortBound.one_qubit_bound v hu c hc

end ObeliskV6.Analysis.Information.SystemOMultiplicity
