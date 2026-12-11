import ObeliskV6.Analysis.Information.Shannon

/-!
# Games — the records of permitted readings are blind to the protected state; the choice of port is not

Mathlib. A port is an involution `N` (`N² = 1`) of an algebra `R` over `ℝ` (operators on the cell);
its reading `+1` is the projector `P_N = (1 + N)/2` (`proj`), and the reading `−1` is `P_{−N}`.

**Compression.** If two ports have a scalar anticommutator, `NM + MN = 2c`, then
`P_N P_M P_N = ((1 + c)/2) P_N` (`compress`): reading `M` between two readings of `N` only rescales.

**A run of readings.** For ports `N₁, …, N_T` (signs absorbed: `−N` is a port), the record operator
is `K = P_{N_T} ⋯ P_{N₁}` and its probability operator `K†K = P_{N₁} ⋯ P_{N_T} ⋯ P_{N₁}` (`kdk_eq_pal`).
* `pal_eq`: if each **consecutive** pair has a scalar anticommutator `c_t`, then
  `K†K = ∏_t (1 + c_t)/2 · P_{N₁}`; no other pair enters.
* `blind`: so for every state `φ` (a linear functional), the probability of the whole record is
  `∏_t (1 + c_t)/2 · φ(P_{N₁})`. Two preparations that agree on the first reading (for example,
  both inside a known port sector, `φ(P_{N₁}) = 1`) give every record, of every length, the same
  probability: the permitted records are blind to the protected state. This is proved here for
  every fixed run of settings `N₁, …, N_T` (adaptive decision trees are treated separately via
  `Forms.AdaptiveProtocol`).

**A decoder is not a port of the same cone.** On two cells, `U = Z ⊗ I` and the decoder `D = I ⊗ Z`
commute; `decoder_section`: `tI + xU + yD ⪰ 0 ⟺ t ≥ |x| + |y|`, a square, not a disc: admitting the
decoder makes the positivity section non-round.

**The choice of port is free.** `port_choice`: under the Markov hypothesis that a private state `M`
chooses the port `J` and the response `B` depends on `M` only through `J` (`P(m, j, b) = Q(m, j) K(j, b)`
— the hypothesis of `port_choice`, not its conclusion), `I(M; J, B) = I(M; J)`: the response adds
nothing about `M` beyond the choice (for each value of an environment `E`, so also conditionally on `E`).

**A fair bit can be uninformative.** `fisher_binary`: a `±1` reading of mean `κ(e)` has Fisher
information `κ'(e)²/(1 − κ(e)²)` about `e`; at `κ = 0` the reading has one bit of entropy and
carries information about `e` only through `κ'`.
-/

namespace ObeliskV6.Analysis.Games.PortRecords

open ObeliskV6.Analysis.Information.Shannon Finset

noncomputable section

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The projector of the reading `+1` of the port `N`. -/
def proj (N : R) : R := (1 / 2 : ℝ) • (1 + N)

theorem proj_idem (N : R) (hN : N * N = 1) : proj N * proj N = proj N := by
  unfold proj
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hN]
  have : (1 : R) + N + (N + 1) = (2 : ℝ) • (1 + N) := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

/-- **Compression**: `P_N P_M P_N = ((1 + c)/2) P_N` when `NM + MN = 2c`. -/
theorem compress (N M : R) (c : ℝ) (hN : N * N = 1)
    (hNM : N * M + M * N = (2 * c) • (1 : R)) :
    proj N * proj M * proj N = ((1 + c) / 2) • proj N := by
  have hNMN : N * M * N = (2 * c) • N - M := by
    have h := congrArg (N * ·) hNM
    simp only [mul_add, mul_smul_comm, mul_one] at h
    rw [← mul_assoc, ← mul_assoc, hN, one_mul] at h
    rw [mul_assoc]; rw [eq_sub_iff_add_eq, add_comm, ← h, mul_assoc]
  have key : (1 + N) * (1 + M) * (1 + N) = (2 * (1 + c)) • (1 + N) := by
    simp only [mul_add, add_mul, one_mul, mul_one, hN, hNMN]
    have : M * N = (2 * c) • (1 : R) - N * M := by rw [← hNM]; abel
    rw [this]
    simp only [smul_add, add_smul, mul_smul]
    module
  unfold proj
  rw [smul_mul_smul_comm, smul_mul_smul_comm, key]
  simp only [smul_smul]
  congr 1
  ring

/-- The palindrome `P_{N₁} ⋯ P_{N_T} ⋯ P_{N₁}`. -/
def pal : List R → R
  | [] => 1
  | [N] => proj N
  | N :: M :: L => proj N * pal (M :: L) * proj N

/-- The record operator `K = P_{N_T} ⋯ P_{N₁}` and its adjoint order `P_{N₁} ⋯ P_{N_T}`. -/
def kr : List R → R
  | [] => 1
  | N :: L => kr L * proj N

def kd : List R → R
  | [] => 1
  | N :: L => proj N * kd L

/-- `K†K` is the palindrome. -/
theorem kdk_eq_pal (L : List R) (hL : ∀ N ∈ L, N * N = 1) : kd L * kr L = pal L := by
  induction L with
  | nil => simp [kd, kr, pal]
  | cons N L ih =>
    have hN := hL N (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [kd, kr]
    rw [show proj N * kd L * (kr L * proj N) = proj N * (kd L * kr L) * proj N by
      simp only [mul_assoc], ih']
    cases L with
    | nil => simp [pal, proj_idem N hN]
    | cons M L => rfl

/-- Every consecutive pair satisfies `rel`. -/
def Consec (rel : R → R → Prop) : List R → Prop
  | [] => True
  | [_] => True
  | A :: B :: L => rel A B ∧ Consec rel (B :: L)

/-- The weight `∏_t (1 + c_t)/2` over consecutive pairs. -/
def weight (corr : R → R → ℝ) : List R → ℝ
  | [] => 1
  | [_] => 1
  | N :: M :: L => (1 + corr N M) / 2 * weight corr (M :: L)

/-- **The probability operator of a run is the first reading, rescaled.** Only consecutive pairs
need a scalar anticommutator. -/
theorem pal_eq (corr : R → R → ℝ) :
    ∀ (N : R) (L : List R), (∀ x ∈ N :: L, x * x = 1) →
      Consec (fun A B => A * B + B * A = (2 * corr A B) • (1 : R)) (N :: L) →
      pal (N :: L) = weight corr (N :: L) • proj N
  | N, [], _, _ => by simp [pal, weight]
  | N, M :: L, hinv, hch => by
    have hN := hinv N (List.mem_cons_self ..)
    have hNM := hch.1
    have ih := pal_eq corr M L (fun x hx => hinv x (List.mem_cons_of_mem _ hx))
      hch.2
    simp only [pal, weight]
    rw [ih, mul_smul_comm, smul_mul_assoc, compress N M _ hN hNM, smul_smul]
    ring_nf

/-- **The records are blind to the protected state.** -/
theorem blind (corr : R → R → ℝ) (φ : R →ₗ[ℝ] ℝ) (N : R) (L : List R)
    (hinv : ∀ x ∈ N :: L, x * x = 1)
    (hch : Consec (fun A B => A * B + B * A = (2 * corr A B) • (1 : R)) (N :: L)) :
    φ (kd (N :: L) * kr (N :: L)) = weight corr (N :: L) * φ (proj N) := by
  rw [kdk_eq_pal _ hinv, pal_eq corr N L hinv hch, map_smul, smul_eq_mul]

/-- Two preparations agreeing on the first reading give every record the same probability. -/
theorem blind_pair (corr : R → R → ℝ) (φ ψ : R →ₗ[ℝ] ℝ) (N : R) (L : List R)
    (hinv : ∀ x ∈ N :: L, x * x = 1)
    (hch : Consec (fun A B => A * B + B * A = (2 * corr A B) • (1 : R)) (N :: L))
    (hfirst : φ (proj N) = ψ (proj N)) :
    φ (kd (N :: L) * kr (N :: L)) = ψ (kd (N :: L) * kr (N :: L)) := by
  rw [blind corr φ N L hinv hch, blind corr ψ N L hinv hch, hfirst]

end

/-! ## The decoder section -/

section Decoder

open Matrix

/-- `Z` on one cell. -/
def Zm : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]

/-- `tI + x (Z ⊗ I) + y (I ⊗ Z)` on two cells. -/
noncomputable def sec (t x y : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  t • (1 : Matrix _ _ ℝ) + x • kroneckerMap (· * ·) Zm (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    y • kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) Zm

theorem sec_diagonal (t x y : ℝ) :
    sec t x y = diagonal (fun p => t + x * ![1, -1] p.1 + y * ![1, -1] p.2) := by
  unfold sec Zm
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [diagonal_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

/-- The two readings commute. -/
theorem decoder_commutes :
    kroneckerMap (· * ·) Zm (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) Zm =
      kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) Zm *
        kroneckerMap (· * ·) Zm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

/-- **The decoder section is a square, not a disc.** -/
theorem decoder_section (t x y : ℝ) : (sec t x y).PosSemidef ↔ |x| + |y| ≤ t := by
  rw [sec_diagonal, posSemidef_diagonal_iff]
  constructor
  · intro h
    have h1 := h (0, 0); have h2 := h (0, 1); have h3 := h (1, 0); have h4 := h (1, 1)
    simp at h1 h2 h3 h4
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rw [hx, hy] <;> linarith
  · intro h p
    have hx := le_abs_self x; have hx' := neg_abs_le x
    have hy := le_abs_self y; have hy' := neg_abs_le y
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp <;> linarith

end Decoder

/-! ## The choice of port -/

section Choice

variable {M J B : Type*} [Fintype M] [Fintype J] [Fintype B]

/-- The law of `(m, (j, b))` when the response depends on `m` only through `j`. -/
def respond (Q : M × J → ℝ) (K : J → B → ℝ) : M × (J × B) → ℝ := fun z => Q (z.1, z.2.1) * K z.2.1 z.2.2

/-- **The response adds nothing about the private state beyond the chosen port.** -/
theorem port_choice (Q : M × J → ℝ) (K : J → B → ℝ) (hK : ∀ j b, 0 ≤ K j b)
    (hK1 : ∀ j, ∑ b, K j b = 1) : sharedInfo (respond Q K) = sharedInfo Q := by
  have hrow : ∀ m, rowTot (respond Q K) m = rowTot Q m := by
    intro m
    simp only [rowTot, respond, Fintype.sum_prod_type, ← Finset.mul_sum, hK1, mul_one]
  have hcol : ∀ j b, colTot (respond Q K) (j, b) = colTot Q j * K j b := by
    intro j b
    simp only [colTot, respond, Finset.sum_mul]
  have hg : grand (respond Q K) = grand Q := by
    simp only [grand, respond, Fintype.sum_prod_type, ← Finset.mul_sum, hK1, mul_one]
  have term : ∀ m j b, respond Q K (m, (j, b)) * Real.log (respond Q K (m, (j, b)) /
      (rowTot Q m * (colTot Q j * K j b) / grand Q)) =
      K j b * (Q (m, j) * Real.log (Q (m, j) / (rowTot Q m * colTot Q j / grand Q))) := by
    intro m j b
    simp only [respond]
    rcases (hK j b).lt_or_eq with hk | hk
    · rw [show rowTot Q m * (colTot Q j * K j b) / grand Q =
          (rowTot Q m * colTot Q j / grand Q) * K j b by ring, mul_div_mul_right _ _ hk.ne']
      ring
    · rw [← hk]; simp
  unfold sharedInfo relEnt productPart
  simp only [hrow, hcol, hg]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [term, ← Finset.sum_mul, hK1, one_mul]

end Choice

/-! ## Fisher information of a binary reading -/

/-- **A `±1` reading of mean `κ` has Fisher information `κ'²/(1 − κ²)`.** -/
theorem fisher_binary (κ κ' : ℝ) (h1 : κ < 1) (h2 : -1 < κ) :
    (κ' / 2) ^ 2 / ((1 + κ) / 2) + (-κ' / 2) ^ 2 / ((1 - κ) / 2) = κ' ^ 2 / (1 - κ ^ 2) := by
  have a : (1 + κ) ≠ 0 := by linarith
  have b : (1 - κ) ≠ 0 := by linarith
  have c : (1 - κ ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

end ObeliskV6.Analysis.Games.PortRecords
