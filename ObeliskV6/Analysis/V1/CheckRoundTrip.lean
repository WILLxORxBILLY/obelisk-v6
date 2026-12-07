import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.CastGeometry
import ObeliskV6.Analysis.V1.RecordSharpenings
import ObeliskV6.Analysis.V1.WholeSystem

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/CheckRoundTrip.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing. Taken into the proof tree on 2026-11-12 by the Claude Code
session `e13cf057` (tracker #171) from the research session's file `T2_RoundTrip.lean`
(tracker #163; pinned copy and SHA-256 in `records/runs/20261112-theorist-check-intake/input/`).
Nothing in the definitions, statements or proofs is changed. The only edits are this note and the
removal of the file's 52 `#print axioms` lines; the axiom report is `check/CheckRoundTripAxioms.lean`.
This module is outside the build root: build it with `lake build ObeliskV1.CheckRoundTrip`.

# T2: the structure of the round trip, checked

Agent-written 2026-11-11 (theorist check, group T2), **tracker #163**
(`records/runs/20261111-theorist-check/`). A candidate check kept outside the theory tree; it
adopts nothing. Nothing here is Will's, nothing here is theory text, no law of change is chosen,
nothing is read as activation or its measure, and no definition is motivated by Canonicle or any
other application. Every definition below is marked `ADDED candidate encoding, adopts nothing`.

The round trip is C-044's `SurfaceLoop.loopM K w ρ x y = Σ_s K x s · w s · ρ s · K y s`.
-/

namespace ObeliskV1.TheoristCheck.T2

open Finset Filter Topology
open ObeliskV1.SurfaceLoop
open scoped Matrix

noncomputable section

/-! ## Part A. Weyl's monotonicity (Courant–Fischer step), for symmetric maps in general -/

section Weyl

open Module InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (hn : finrank ℝ E = n)

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- The quadratic form in the eigenvector basis: `⟪T x, x⟫ = Σ λᵢ ⟪bᵢ, x⟫²`. -/
theorem rq_expand {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (x : E) :
    ⟪T x, x⟫ = ∑ i, hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner (T x) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT x (b i), LinearMap.IsSymmetric.apply_eigenvectorBasis, real_inner_smul_right,
    real_inner_comm x (b i)]
  simp only [RCLike.ofReal_real_eq_id, id]
  ring

/-- Parseval in the eigenvector basis. -/
theorem norm_expand {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (x : E) :
    ⟪x, x⟫ = ∑ i, ⟪hT.eigenvectorBasis hn i, x⟫ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x (b i)]; ring

/-- The span of the eigenvectors with index in a set `P`. -/
def spanOf {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (P : Fin n → Prop) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : {i : Fin n // P i} => hT.eigenvectorBasis hn i)

theorem coord_zero_of_mem {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {P : Fin n → Prop} {x : E}
    (hx : x ∈ spanOf hn hT P) {j : Fin n} (hj : ¬ P j) :
    ⟪hT.eigenvectorBasis hn j, x⟫ = 0 := by
  set b := hT.eigenvectorBasis hn
  have hle : spanOf hn hT P ≤ LinearMap.ker (innerₛₗ ℝ (b j)) := by
    rw [spanOf, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hij : j ≠ i.1 := fun h => hj (h ▸ i.2)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
    exact b.orthonormal.2 hij
  have := hle hx
  simpa using this

theorem finrank_spanOf {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (P : Fin n → Prop)
    [DecidablePred P] : finrank ℝ (spanOf hn hT P) = Fintype.card {i : Fin n // P i} := by
  unfold spanOf
  exact finrank_span_eq_card
    ((hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp Subtype.val
      Subtype.val_injective)

theorem card_le_add_card_ge (k : Fin n) :
    Fintype.card {i : Fin n // i ≤ k} + Fintype.card {i : Fin n // k ≤ i} = n + 1 := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_add_card_inter]
  have h1 : (univ.filter (· ≤ k)) ∪ (univ.filter (k ≤ ·)) = (univ : Finset (Fin n)) := by
    ext i; simp [le_total i k]
  have h2 : (univ.filter (· ≤ k)) ∩ (univ.filter (k ≤ ·)) = ({k} : Finset (Fin n)) := by
    ext i; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨a, b⟩; exact le_antisymm a b
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
  rw [h1, h2, card_univ, Fintype.card_fin, card_singleton]

/-- **Weyl's monotonicity, every value in order.** If `T` and `S` are symmetric on a real inner
product space of dimension `n` and `⟪T x, x⟫ ≤ ⟪S x, x⟫` for every `x`, then the `k`-th largest
characteristic value of `T` is at most the `k`-th largest of `S`, for every `k`. (Proof: the span
of `T`'s first `k + 1` eigenvectors and the span of `S`'s eigenvectors from `k` on have dimensions
adding to `n + 1`, so they share a non-zero `x`; there `λ_k(T)|x|² ≤ ⟪Tx,x⟫ ≤ ⟪Sx,x⟫ ≤ λ_k(S)|x|²`.) -/
theorem eigenvalues_mono {T S : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hle : ∀ x, ⟪T x, x⟫ ≤ ⟪S x, x⟫) (k : Fin n) :
    hT.eigenvalues hn k ≤ hS.eigenvalues hn k := by
  classical
  set V := spanOf hn hT (· ≤ k)
  set W := spanOf hn hS (k ≤ ·)
  have hdim : finrank ℝ V + finrank ℝ W = n + 1 := by
    rw [finrank_spanOf, finrank_spanOf]; exact card_le_add_card_ge k
  have hsup : finrank ℝ ↥(V ⊔ W) ≤ n := hn ▸ Submodule.finrank_le _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinf : finrank ℝ ↥(V ⊓ W) ≠ 0 := by omega
  have hne : V ⊓ W ≠ ⊥ := fun h => hinf (by rw [h]; exact finrank_bot ℝ E)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxV : x ∈ V := (Submodule.mem_inf.mp hx).1
  have hxW : x ∈ W := (Submodule.mem_inf.mp hx).2
  -- lower bound on V
  have h1 : hT.eigenvalues hn k * ⟪x, x⟫ ≤ ⟪T x, x⟫ := by
    rw [rq_expand hn hT, norm_expand hn hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (sq_nonneg _)
    · rw [coord_zero_of_mem hn hT hxV hi]; simp
  -- upper bound on W
  have h2 : ⟪S x, x⟫ ≤ hS.eigenvalues hn k * ⟪x, x⟫ := by
    rw [rq_expand hn hS, norm_expand hn hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn hi) (sq_nonneg _)
    · rw [coord_zero_of_mem hn hS hxW hi]; simp
  have hpos : 0 < ⟪x, x⟫ := real_inner_self_pos.mpr hx0
  have := (h1.trans (hle x)).trans h2
  exact le_of_mul_le_mul_right this hpos

/-- **Positive semi-definite maps have no negative characteristic value.** -/
theorem eigenvalues_nonneg {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpsd : ∀ x, 0 ≤ ⟪T x, x⟫)
    (k : Fin n) : 0 ≤ hT.eigenvalues hn k := by
  have h := hpsd (hT.eigenvectorBasis hn k)
  rw [LinearMap.IsSymmetric.apply_eigenvectorBasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (hT.eigenvectorBasis hn).orthonormal.1 k] at h
  simpa using h

end Weyl

/-! ## Part B. Candidates 1 and 2: the round trip as a Gram matrix, and every value in order -/

section RoundTripMatrix

variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq X]

/-- ADDED candidate encoding, adopts nothing. C-044's round trip `loopM` as a matrix. -/
def Mρ (K : X → S → ℝ) (w ρ : S → ℝ) : Matrix X X ℝ := Matrix.of (loopM K w ρ)

/-- ADDED candidate encoding, adopts nothing. Where each place lands, weighted:
`B x s = K x s · √(w s ρ s)`. -/
def Bmat (K : X → S → ℝ) (w ρ : S → ℝ) : Matrix X S ℝ :=
  Matrix.of fun x s => K x s * Real.sqrt (w s * ρ s)

/-- **Candidate 1, the factorisation.** With `w s ρ s ≥ 0` at every patch, the round trip is
`B Bᵀ`. -/
theorem Mρ_eq_B_Bt (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s) :
    Mρ K w ρ = Bmat K w ρ * (Bmat K w ρ)ᵀ := by
  ext x y
  simp only [Mρ, Bmat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, loopM]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := Real.mul_self_sqrt (hwρ s)
  calc K x s * w s * ρ s * K y s
        = K x s * (Real.sqrt (w s * ρ s) * Real.sqrt (w s * ρ s)) * K y s := by rw [h]; ring
    _ = K x s * Real.sqrt (w s * ρ s) * (K y s * Real.sqrt (w s * ρ s)) := by ring

theorem Mρ_isHermitian (K : X → S → ℝ) (w ρ : S → ℝ) : (Mρ K w ρ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [Mρ, Matrix.of_apply, star_trivial]
  exact loopM_symm K w ρ y x

theorem Mρ_isSymmetric (K : X → S → ℝ) (w ρ : S → ℝ) :
    (Matrix.toEuclideanLin (Mρ K w ρ)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Mρ_isHermitian K w ρ)

/-- The inner product `⟪M u, u⟫` on Euclidean space is C-044's quadratic form `quad`. -/
theorem Mρ_inner (K : X → S → ℝ) (w ρ : S → ℝ) (u : EuclideanSpace ℝ X) :
    @inner ℝ _ _ (Matrix.toEuclideanLin (Mρ K w ρ) u) u = quad (loopM K w ρ) (WithLp.ofLp u) := by
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Mρ, Matrix.of_apply, quad]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **Candidate 1, every characteristic value is non-negative** (sorted values, Mathlib's
`eigenvalues₀`). -/
theorem Mρ_eigenvalues_nonneg (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s)
    (k : Fin (Fintype.card X)) : 0 ≤ (Mρ_isHermitian K w ρ).eigenvalues₀ k := by
  unfold Matrix.IsHermitian.eigenvalues₀
  refine eigenvalues_nonneg _ _ (fun u => ?_) k
  rw [Mρ_inner]
  exact RecordSharpenings.loopM_quad_nonneg K w ρ hwρ _

/-- **Candidate 1, elementary form** (on C-044's own `HasEigen`): every characteristic value of the
round trip is non-negative. -/
theorem loopM_eigen_nonneg (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s) {μ : ℝ}
    {u : X → ℝ} (hu : HasEigen (loopM K w ρ) μ u) : 0 ≤ μ := by
  have h1 := quad_of_eigen hu
  have h2 := RecordSharpenings.loopM_quad_nonneg K w ρ hwρ u
  have h3 := normSq_pos hu.1
  rw [h1] at h2
  exact nonneg_of_mul_nonneg_left h2 h3

/-- **Candidate 2, every value in order.** If `ρ ≤ ρ'` at every patch (with `w ≥ 0`), the `k`-th
largest characteristic value of `loopM K w ρ` is at most the `k`-th largest of `loopM K w ρ'`,
for every `k`. -/
theorem Mρ_eigenvalues_mono (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) (k : Fin (Fintype.card X)) :
    (Mρ_isHermitian K w ρ).eigenvalues₀ k ≤ (Mρ_isHermitian K w ρ').eigenvalues₀ k := by
  unfold Matrix.IsHermitian.eigenvalues₀
  refine eigenvalues_mono _ _ _ (fun u => ?_) k
  rw [Mρ_inner, Mρ_inner]
  exact loopM_quad_mono K w ρ ρ' hw hρ _

/-- **Candidate 2, the trace** (the sum of all values) is monotone in `ρ`. -/
theorem loopM_trace_mono (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) : ∑ x, loopM K w ρ x x ≤ ∑ x, loopM K w ρ' x x :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => by
    have : 0 ≤ K x s * K x s * w s * (ρ' s - ρ s) :=
      mul_nonneg (mul_nonneg (mul_self_nonneg _) (hw s)) (by linarith [hρ s])
    nlinarith

end RoundTripMatrix

/-! ## Part C. Candidate 3: the switch computed on the patch side -/

section PatchSide

/-- **Candidate 3, the eigenvector transfer**, for any matrices `A : m × n`, `C : n × m`: a
characteristic vector of `A C` with value `μ ≠ 0` is carried by `C` to a non-zero characteristic
vector of `C A` with the same value. (With `A = B`, `C = Bᵀ` this is places to patches; with
`A = Bᵀ`, `C = B`, patches to places.) -/
theorem eigvec_transfer {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (C : Matrix n m ℝ) {μ : ℝ} (hμ : μ ≠ 0) {v : m → ℝ} (hv : v ≠ 0)
    (h : (A * C) *ᵥ v = μ • v) : C *ᵥ v ≠ 0 ∧ (C * A) *ᵥ (C *ᵥ v) = μ • (C *ᵥ v) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h
    exact hv ((smul_eq_zero.mp h.symm).resolve_left hμ)
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]

variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]

/-- **Candidate 3, with multiplicity** (Mathlib's `charpoly_mul_comm'`): the characteristic
polynomials of the place-side `B Bᵀ` and the patch-side `Bᵀ B` agree up to a power of `X`. -/
theorem place_patch_charpoly (K : X → S → ℝ) (w ρ : S → ℝ) :
    Polynomial.X ^ Fintype.card S * (Bmat K w ρ * (Bmat K w ρ)ᵀ).charpoly =
      Polynomial.X ^ Fintype.card X * ((Bmat K w ρ)ᵀ * Bmat K w ρ).charpoly :=
  Matrix.charpoly_mul_comm' _ _

/-- So every non-zero value has the same multiplicity on both sides. -/
theorem place_patch_multiplicity (K : X → S → ℝ) (w ρ : S → ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (Bmat K w ρ * (Bmat K w ρ)ᵀ).charpoly.rootMultiplicity μ =
      ((Bmat K w ρ)ᵀ * Bmat K w ρ).charpoly.rootMultiplicity μ := by
  have key := place_patch_charpoly K w ρ
  have hX : ∀ a : ℕ, (Polynomial.X ^ a : Polynomial ℝ).rootMultiplicity μ = 0 := fun a =>
    Polynomial.rootMultiplicity_eq_zero (by simp [hμ])
  have h1 : (Polynomial.X ^ Fintype.card S * (Bmat K w ρ * (Bmat K w ρ)ᵀ).charpoly).rootMultiplicity μ
      = (Bmat K w ρ * (Bmat K w ρ)ᵀ).charpoly.rootMultiplicity μ := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero), hX, zero_add]
  have h2 : (Polynomial.X ^ Fintype.card X * ((Bmat K w ρ)ᵀ * Bmat K w ρ).charpoly).rootMultiplicity μ
      = ((Bmat K w ρ)ᵀ * Bmat K w ρ).charpoly.rootMultiplicity μ := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero), hX, zero_add]
  rw [← h1, ← h2, key]

/-- The patch-side matrix is `D^{1/2} Kᵀ K D^{1/2}` with `D = diag(w ρ)`. -/
theorem patch_side_entry (K : X → S → ℝ) (w ρ : S → ℝ) (s t : S) :
    ((Bmat K w ρ)ᵀ * Bmat K w ρ) s t =
      Real.sqrt (w s * ρ s) * (∑ x, K x s * K x t) * Real.sqrt (w t * ρ t) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Bmat, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Candidate 3, the rank bound.** The round trip has rank at most the number of patches with
`w ρ > 0`; so it has at most that many non-zero values. -/
theorem Mρ_rank_le (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s) :
    (Mρ K w ρ).rank ≤ Fintype.card {s : S // 0 < w s * ρ s} := by
  have hB : Bmat K w ρ = Matrix.of K * Matrix.diagonal (fun s => Real.sqrt (w s * ρ s)) := by
    ext x s; simp [Bmat, Matrix.mul_diagonal]
  rw [Mρ_eq_B_Bt K w ρ hwρ]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [hB]
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  rw [Matrix.rank_diagonal]
  exact le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun s => Real.sqrt_ne_zero'))

end PatchSide

/-! ## Part D. Candidate 4: what never comes back -/

section NeverBack

variable {X S : Type*} [Fintype X] [Fintype S]

/-- The round trip applied to a sending pattern, written through the patches. -/
theorem loopM_apply_eq (K : X → S → ℝ) (w ρ : S → ℝ) (u : X → ℝ) (x : X) :
    ∑ y, loopM K w ρ x y * u y = ∑ s, K x s * (w s * ρ s) * ∑ y, K y s * u y := by
  unfold loopM
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring

/-- **Candidate 4, exactly.** With `w ρ ≥ 0`: a (signed) sending pattern `u` comes back as zero
at every place **iff** `Σ_x K x s u x = 0` at every patch with `w s ρ s > 0`. (The forward
direction uses the quadratic form; the converse is the factorisation.) -/
theorem loopM_kills_iff (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s) (u : X → ℝ) :
    (∀ x, ∑ y, loopM K w ρ x y * u y = 0) ↔ ∀ s, 0 < w s * ρ s → ∑ x, K x s * u x = 0 := by
  constructor
  · intro h s hs
    have hq : quad (loopM K w ρ) u = 0 := by
      unfold quad
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ∑ y, u x * loopM K w ρ x y * u y = u x * ∑ y, loopM K w ρ x y * u y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, h x, mul_zero]
    rw [loopM_quad] at hq
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
      have := hwρ s; positivity)).1 hq s (Finset.mem_univ _)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hs.ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  · intro h x
    rw [loopM_apply_eq]
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases (hwρ s).lt_or_eq with hs | hs
    · rw [h s hs, mul_zero]
    · rw [← hs]; ring

/-- The same, as `Bᵀ u = 0`. -/
theorem Bt_mulVec_eq_zero_iff (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s)
    (u : X → ℝ) :
    (Bmat K w ρ)ᵀ *ᵥ u = 0 ↔ ∀ s, 0 < w s * ρ s → ∑ x, K x s * u x = 0 := by
  constructor
  · intro h s hs
    have := congrFun h s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat, Matrix.of_apply,
      Pi.zero_apply] at this
    have e : ∑ x, K x s * Real.sqrt (w s * ρ s) * u x =
        Real.sqrt (w s * ρ s) * ∑ x, K x s * u x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_ne_zero'.2 hs)
  · intro h
    funext s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat, Matrix.of_apply,
      Pi.zero_apply]
    have e : ∑ x, K x s * Real.sqrt (w s * ρ s) * u x =
        Real.sqrt (w s * ρ s) * ∑ x, K x s * u x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    rcases (hwρ s).lt_or_eq with hs | hs
    · rw [h s hs, mul_zero]
    · rw [← hs, Real.sqrt_zero, zero_mul]

end NeverBack

/-! ## Part E. Candidate 5: one block per direction -/

section Blocks

variable {X S D : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. **The missing hypothesis.** Places and patches carry
a direction label, and each place's landing weights are supported on patches of its own
direction. -/
def OwnDirection (dirX : X → D) (dirS : S → D) (K : X → S → ℝ) : Prop :=
  ∀ x s, dirS s ≠ dirX x → K x s = 0

omit [Fintype X] in
/-- **Candidate 5.** Under `OwnDirection`, the round trip between places in different directions
is zero: `loopM` is block-diagonal by direction. -/
theorem loopM_cross_zero {dirX : X → D} {dirS : S → D} {K : X → S → ℝ}
    (hK : OwnDirection dirX dirS K) (w ρ : S → ℝ) {x y : X} (hxy : dirX x ≠ dirX y) :
    loopM K w ρ x y = 0 := by
  unfold loopM
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : dirS s = dirX x
  · rw [hK y s (hs ▸ hxy), mul_zero]
  · rw [hK x s hs]; ring

/-- ADDED candidate encoding, adopts nothing. A sending pattern restricted to one direction. -/
def restrictDir [DecidableEq D] (dirX : X → D) (d : D) (u : X → ℝ) : X → ℝ :=
  fun x => if dirX x = d then u x else 0

theorem loopM_apply_restrict [DecidableEq D] {dirX : X → D} {dirS : S → D} {K : X → S → ℝ}
    (hK : OwnDirection dirX dirS K) (w ρ : S → ℝ) (d : D) (u : X → ℝ) (x : X) :
    ∑ y, loopM K w ρ x y * restrictDir dirX d u y =
      if dirX x = d then ∑ y, loopM K w ρ x y * u y else 0 := by
  split_ifs with hx
  · refine Finset.sum_congr rfl fun y _ => ?_
    unfold restrictDir
    split_ifs with hy
    · rfl
    · rw [loopM_cross_zero hK w ρ (fun h => hy (h ▸ hx))]; simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    unfold restrictDir
    split_ifs with hy
    · rw [loopM_cross_zero hK w ρ (fun h => hx (h.trans hy)), zero_mul]
    · rw [mul_zero]

/-- **Candidate 5, the values are the blocks' values.** Every characteristic vector of the round
trip, restricted to some direction, is a characteristic vector with the same value supported in
that direction. (Conversely a vector supported in one direction that is characteristic is one of
the whole round trip: it is the same equation.) -/
theorem eigen_block [DecidableEq D] {dirX : X → D} {dirS : S → D} {K : X → S → ℝ}
    (hK : OwnDirection dirX dirS K) (w ρ : S → ℝ) {μ : ℝ} {u : X → ℝ}
    (hu : HasEigen (loopM K w ρ) μ u) :
    ∃ d, HasEigen (loopM K w ρ) μ (restrictDir dirX d u) ∧
      ∀ x, dirX x ≠ d → restrictDir dirX d u x = 0 := by
  obtain ⟨x0, hx0⟩ : ∃ x0, u x0 ≠ 0 := by
    by_contra h; push Not at h; exact hu.1 (funext h)
  refine ⟨dirX x0, ⟨fun h => hx0 ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · have := congrFun h x0; simpa [restrictDir] using this
  · rw [loopM_apply_restrict hK w ρ, hu.2 x]
    unfold restrictDir; split_ifs <;> ring
  · unfold restrictDir; simp [hx]

/-- **Candidate 5, the largest value is the largest of the blocks'** (quadratic-form bound form):
`λ` bounds the round trip's form exactly when it bounds it on every direction's patterns. -/
theorem rayleigh_blocks [Fintype D] [DecidableEq D] {dirX : X → D} {dirS : S → D}
    {K : X → S → ℝ} (hK : OwnDirection dirX dirS K) (w ρ : S → ℝ) (lam : ℝ) :
    IsRayleighBound (loopM K w ρ) lam ↔
      ∀ d u, quad (loopM K w ρ) (restrictDir dirX d u) ≤
        lam * normSq (restrictDir dirX d u) := by
  constructor
  · intro h d u; exact h _
  · intro h u
    have hq : quad (loopM K w ρ) u = ∑ d, quad (loopM K w ρ) (restrictDir dirX d u) := by
      unfold quad
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : dirX x = dirX y
      · rw [Finset.sum_eq_single (dirX x)]
        · simp [restrictDir, hxy]
        · intro d _ hd; simp [restrictDir, Ne.symm hd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [loopM_cross_zero hK w ρ hxy]; simp
    have hn : normSq u = ∑ d, normSq (restrictDir dirX d u) := by
      unfold normSq
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (dirX x)]
      · simp [restrictDir]
      · intro d _ hd; simp [restrictDir, Ne.symm hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => h d u

omit [Fintype X] in
/-- **Candidate 5, a change in one direction leaves the other blocks alone.** If `ρ` and `ρ'`
differ only at patches of direction `d'`, the round trip from any place not in direction `d'` is
unchanged. (`SurfaceLoop.strict_fails_across` is the smallest instance.) -/
theorem block_unchanged {dirX : X → D} {dirS : S → D} {K : X → S → ℝ}
    (hK : OwnDirection dirX dirS K) (w ρ ρ' : S → ℝ) {d' : D}
    (hρ : ∀ s, dirS s ≠ d' → ρ s = ρ' s) {x : X} (hx : dirX x ≠ d') (y : X) :
    loopM K w ρ x y = loopM K w ρ' x y := by
  unfold loopM
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : dirS s = d'
  · rw [hK x s (fun h => hx (h ▸ hs))]; ring
  · rw [hρ s hs]

end Blocks

/-! ### The link to the cast (C-041), made exact

`CastGeometry.cell_strips_disjoint` is about strips, sets of surface points; `loopM` takes any `K`.
The two theorems below are the missing link, under stated hypotheses on the patches. -/

section CastBridge

open ObeliskV1.CastGeometry

variable {X S D : Type*} [Fintype S]

/-- ADDED candidate encoding, adopts nothing. A patch all of whose points are in one direction
round the axis (horizontal positions pairwise on one ray). -/
def SingleRay (P : Set ObeliskV1.Point) : Prop := ∀ q ∈ P, ∀ q' ∈ P, SameRay ℝ q.1 q'.1

theorem strip_ne_zero {p q : ObeliskV1.Point} (hp : p.2 < 1) (hq : q ∈ strip p) : q.1 ≠ 0 := by
  obtain ⟨⟨-, -, hs⟩, -, -, hhi⟩ := hq
  intro h; rw [h, norm_zero] at hs; linarith

/-- **Candidate 5, the link under single-ray patches.** Places strictly below the apex; each
patch a set of surface points all in one direction; a place lands on a patch (`K x s ≠ 0`) only
if its strip meets that patch. Then the round trip between places in different directions is
zero. -/
theorem cast_cross_zero (pos : X → ObeliskV1.Point) (hlow : ∀ x, (pos x).2 < 1)
    (Pl : S → Set ObeliskV1.Point) (hP : ∀ s, SingleRay (Pl s)) (K : X → S → ℝ)
    (hK : ∀ x s, K x s ≠ 0 → (strip (pos x) ∩ Pl s).Nonempty) (w ρ : S → ℝ) {x y : X}
    (hxy : ¬ SameRay ℝ (pos x).1 (pos y).1) : loopM K w ρ x y = 0 := by
  unfold loopM
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hx : K x s = 0
  · rw [hx]; ring
  by_cases hy : K y s = 0
  · rw [hy]; ring
  exfalso
  obtain ⟨q, hq, hqP⟩ := hK x s hx
  obtain ⟨q', hq', hq'P⟩ := hK y s hy
  have h1 : SameRay ℝ (pos x).1 q.1 := hq.2.1.symm
  have h2 : SameRay ℝ q.1 q'.1 := hP s q hqP q' hq'P
  have h3 : SameRay ℝ q'.1 (pos y).1 := hq'.2.1
  have hq0 := strip_ne_zero (hlow x) hq
  have hq'0 := strip_ne_zero (hlow y) hq'
  exact hxy ((h1.trans h2 fun h => absurd h hq0).trans h3 fun h => absurd h hq'0)

/-- **Candidate 5, the link under sectors.** If the surface is cut into sectors (`sec`), every
place's strip lies in the place's sector, every patch lies in one sector, and a place lands on a
patch only if its strip meets it, then `OwnDirection` holds for the sector labels. -/
theorem ownDirection_of_sectors (sec : ObeliskV1.Point → D) (pos : X → ObeliskV1.Point)
    (dirX : X → D) (dirS : S → D) (Pl : S → Set ObeliskV1.Point)
    (hstrip : ∀ x, ∀ q ∈ strip (pos x), sec q = dirX x)
    (hpatch : ∀ s, ∀ q ∈ Pl s, sec q = dirS s) (K : X → S → ℝ)
    (hK : ∀ x s, K x s ≠ 0 → (strip (pos x) ∩ Pl s).Nonempty) : OwnDirection dirX dirS K := by
  intro x s hne
  by_contra hK0
  obtain ⟨q, hq, hqP⟩ := hK x s hK0
  exact hne ((hpatch s q hqP).symm.trans (hstrip x q hq))

/-! ### Comparison with C-052 (`WholeSystem.RespectsDirections`)

C-052's hypothesis has two halves: the sending table and the return table each respect
directions. Its first half is exactly `OwnDirection`; for the reciprocal encoding of C-044
(return table = sending table read backwards) the second half follows from the first. -/

theorem respects_iff_own {D : Type*} [DecidableEq D] {X S : Type*} [Fintype X] [Fintype S]
    (dX : X → D) (dS : S → D) (W : ObeliskV1.WholeSystem.System X S) :
    ObeliskV1.WholeSystem.System.RespectsDirections dX dS W ↔
      OwnDirection dX dS W.K ∧ OwnDirection dX dS (fun x s => W.R s x) := by
  unfold ObeliskV1.WholeSystem.System.RespectsDirections OwnDirection
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x s h => h1 x s (Ne.symm h), fun x s h => h2 s x h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x s h => h1 x s (Ne.symm h), fun s x h => h2 x s h⟩

/-- For a reciprocal system (`R s x = K x s`), `OwnDirection` of the sending table alone gives
C-052's `RespectsDirections`. -/
theorem respects_of_reciprocal {D : Type*} [DecidableEq D] {X S : Type*} [Fintype X] [Fintype S]
    (dX : X → D) (dS : S → D) (W : ObeliskV1.WholeSystem.System X S)
    (hrec : ∀ s x, W.R s x = W.K x s) (h : OwnDirection dX dS W.K) :
    ObeliskV1.WholeSystem.System.RespectsDirections dX dS W :=
  (respects_iff_own dX dS W).2 ⟨h, fun x s hne => by simp only [hrec]; exact h x s hne⟩

end CastBridge

/-! ## Part F. Candidate 6: the rank of a response that factors through `r` channels -/

/-- **Candidate 6.** A response `P · C · Q` that passes through an intermediate space indexed by
`R` has rank at most `|R|`; so the number of channels is at least the rank. Pure linear algebra:
it presupposes the factorisation. -/
theorem rank_through_channels {m n R : Type*} [Fintype m] [Fintype n] [Fintype R]
    (P : Matrix m R ℝ) (C : Matrix R R ℝ) (Q : Matrix R n ℝ) :
    (P * C * Q).rank ≤ Fintype.card R :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-! ## Part G. Candidate 7: shared outside supply, with no coupling of any kind -/

section SharedSupply

/-- ADDED candidate encoding, adopts nothing. Two places in two directions (`Fin 2`, direction
label the identity), each landing only on its own patch. -/
def K2 : Fin 2 → Fin 2 → ℝ := fun x s => if x = s then 1 else 0

theorem K2_own : OwnDirection (id : Fin 2 → Fin 2) id K2 := fun x s h => by
  simp only [K2, id] at h ⊢; exact if_neg (Ne.symm h)

theorem loopM_K2 (lam : ℝ) (x y : Fin 2) :
    loopM K2 (fun _ => 1) (fun _ => lam) x y = if x = y then lam else 0 := by
  unfold loopM K2
  fin_cases x <;> fin_cases y <;> simp

/-- The round trip of `K2` couples the two places not at all (`loopM_cross_zero`). -/
theorem K2_uncoupled (lam : ℝ) : loopM K2 (fun _ => 1) (fun _ => lam) 0 1 = 0 ∧
    loopM K2 (fun _ => 1) (fun _ => lam) 1 0 = 0 :=
  ⟨loopM_cross_zero K2_own _ _ (by decide), loopM_cross_zero K2_own _ _ (by decide)⟩

variable {g : ℝ → ℝ} {γ : ℝ}

/-- **Candidate 7, equal at all times.** Two uncoupled places with the same self-return `λ > 0`,
the same response in C-044's class, and the same positive outside drive `f t` at each time `t`:
any non-negative states of the loop at each time are equal at the two places, at every time. -/
theorem shared_drive_equal (hg : Response g γ) {lam : ℝ} (hl : 0 < lam) (f : ℝ → ℝ)
    (hf : ∀ t, 0 < f t) (e : ℝ → Fin 2 → ℝ) (he : ∀ t x, 0 ≤ e t x)
    (hfix : ∀ t, loopMap (loopM K2 (fun _ => 1) (fun _ => lam)) (fun _ => f t) g (e t) = e t)
    (t : ℝ) : e t 0 = e t 1 := by
  have one : ∀ x, e t x = g (lam * e t x + f t) := fun x => by
    have h := fixed_apply (hfix t) x
    have hs : ∑ y, loopM K2 (fun _ => 1) (fun _ => lam) x y * e t y = lam * e t x := by
      rw [Fin.sum_univ_two]; fin_cases x <;> simp [loopM_K2]
    rw [hs] at h; exact h
  have pos : ∀ x, 0 < e t x := fun x => by
    rw [one x]; exact hg.pos (by nlinarith [he t x, hf t])
  have unit : ∀ x, loopMap (fun _ _ => lam) (fun _ => f t) g (fun _ : Unit => e t x) =
      fun _ => e t x := fun x =>
    (RecordSharpenings.loopMap_unit_iff lam (f t) _).2 (one x)
  have := fixed_unique (fun _ _ => lam) (fun _ _ => hl.le) (fun _ => f t) (fun _ => (hf t).le) hg
    (fun _ => Or.inl ⟨(), hl⟩) (fun _ => e t 0) (fun _ => e t 1) (fun _ => pos 0)
    (fun _ => pos 1) (unit 0) (unit 1)
  exact congrFun this ()

/-- **Candidate 7, such states exist** at every time and are equal at the two places. -/
theorem shared_drive_exists (hg : Response g γ) {lam : ℝ} (hl : 0 < lam) (f : ℝ → ℝ)
    (hf : ∀ t, 0 < f t) :
    ∃ e : ℝ → Fin 2 → ℝ, ∀ t, (∀ x, 0 ≤ e t x) ∧
      loopMap (loopM K2 (fun _ => 1) (fun _ => lam)) (fun _ => f t) g (e t) = e t ∧
      e t 0 = e t 1 := by
  have hT : ∀ x y, 0 ≤ loopM K2 (fun _ => 1) (fun _ => lam) x y := fun x y => by
    rw [loopM_K2]; split_ifs <;> linarith
  have h := fun t => forced_exists _ hT (fun _ => f t) (fun _ => (hf t).le) ⟨0, hf t⟩ hg
  choose e he _ hfix using h
  exact ⟨e, fun t => ⟨he t, hfix t, shared_drive_equal hg hl f hf e he hfix t⟩⟩

/-- ADDED candidate encoding, adopts nothing. A loop step with its own response at each place. -/
def loopMapP {X : Type*} [Fintype X] (T : X → X → ℝ) (f : X → ℝ) (G : X → ℝ → ℝ)
    (e : X → ℝ) : X → ℝ := fun x => G x (∑ y, T x y * e y + f x)

/-- **Candidate 7, any monotone responses.** Two places with no round trip between or within
them, each with its own non-decreasing response, and the same outside drive: their states move
the same way between any two times. -/
theorem shared_drive_comonotone (G : Fin 2 → ℝ → ℝ) (hG : ∀ x, Monotone (G x)) (f : ℝ → ℝ)
    (e : ℝ → Fin 2 → ℝ) (hfix : ∀ t, loopMapP 0 (fun _ => f t) G (e t) = e t) (t t' : ℝ) :
    0 ≤ (e t 0 - e t' 0) * (e t 1 - e t' 1) := by
  have h : ∀ t x, e t x = G x (f t) := fun t x => by
    rw [← congrFun (hfix t) x]; simp [loopMapP]
  rw [h t 0, h t' 0, h t 1, h t' 1]
  rcases le_total (f t) (f t') with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hG 0 hle]) (by linarith [hG 1 hle])
  · exact mul_nonneg (by linarith [hG 0 hle]) (by linarith [hG 1 hle])

end SharedSupply

/-! ## Part H. Candidate 8: a lit state seen through its local slope -/

section LitSlope

variable {g : ℝ → ℝ} {γ : ℝ}

/-- A function that does not rise to the right of `y` has derivative `≤ 0` at `y`. -/
theorem deriv_nonpos_of_right {φ : ℝ → ℝ} {y d : ℝ} (hφ : ∀ z, y < z → φ z ≤ φ y)
    (hd : HasDerivAt φ d y) : d ≤ 0 := by
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  have h2 : Tendsto (slope φ y) (𝓝[>] y) (𝓝 d) :=
    h.mono_left (nhdsWithin_mono _ fun z hz => Set.mem_compl_singleton_iff.mpr (ne_of_gt hz))
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field]
  have hz' : y < z := hz
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hφ z hz']) (by linarith)

/-- **Candidate 8, local slope against secant.** For a response in C-044's class differentiable
at `y > 0`: `g'(y) ≤ g(y)/y`. (Only `≤`: see `g8_counterexample` for equality.) -/
theorem slope_le_secant (hg : Response g γ) {y d : ℝ} (hy : 0 < y) (hd : HasDerivAt g d y) :
    d ≤ g y / y := by
  have hφ : HasDerivAt (fun z => g z / z) ((d * y - g y * 1) / y ^ 2) y :=
    hd.div (hasDerivAt_id y) hy.ne'
  have hle := deriv_nonpos_of_right (fun z hz => (hg.sub hy (hy.trans hz) hz).le) hφ
  have hy2 : 0 < y ^ 2 := by positivity
  have : d * y - g y * 1 ≤ 0 := by
    by_contra hc; push Not at hc; linarith [div_pos hc hy2]
  rw [le_div_iff₀ hy]; linarith

/-- **Candidate 8, one place.** At a lit state `e > 0` of `e = g(λ e)` (no drive), wherever `g` is
differentiable, the linearised round-trip gain `g'(λe)·λ` is at most one. -/
theorem lit_local_gain_le (hg : Response g γ) {lam e d : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = g (lam * e)) (hd : HasDerivAt g d (lam * e)) : d * lam ≤ 1 := by
  have hy : 0 < lam * e := mul_pos hl he
  have h := slope_le_secant hg hy hd
  rw [← hfix] at h
  have : e / (lam * e) = 1 / lam := by field_simp
  rw [this, le_div_iff₀ hl] at h
  linarith

/-- A straight-line loop fitted through the lit state with the local slope infers an outside drive
`e − g'(λe)·λe = e(1 − g'(λe)λ) ≥ 0`. -/
theorem fitted_drive_nonneg (hg : Response g γ) {lam e d : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = g (lam * e)) (hd : HasDerivAt g d (lam * e)) : 0 ≤ e - d * (lam * e) := by
  have := lit_local_gain_le hg hl he hfix hd
  nlinarith

/-- **Candidate 8, exactly for `γ y / (1 + y)`** (`CoupledMemory.answer γ`): above the switch
(`γλ > 1`) the lit state is `e = (γλ − 1)/λ`, the local slope there is `1/(γλ²)`, the local gain
is `1/(γλ) < 1`, and the fitted straight-line loop infers a positive outside drive. -/
theorem answer_local_gain {lam : ℝ} (hl : 0 < lam) (hgl : 1 < γ * lam) :
    let e := (γ * lam - 1) / lam
    e = CoupledMemory.answer γ (lam * e) ∧
      HasDerivAt (CoupledMemory.answer γ) (1 / (γ * lam ^ 2)) (lam * e) ∧
      1 / (γ * lam ^ 2) * lam = 1 / (γ * lam) ∧ 1 / (γ * lam) < 1 ∧
      0 < e - 1 / (γ * lam ^ 2) * (lam * e) := by
  intro e
  have hγ : 0 < γ := by
    by_contra h; push Not at h; nlinarith
  have hy : lam * e = γ * lam - 1 := by simp only [e]; field_simp
  have hy0 : 0 < lam * e := by rw [hy]; linarith
  have hgl0 : 0 < γ * lam := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [CoupledMemory.answer_of_pos hy0.le, hy]; simp only [e]; field_simp; ring
  · have := CoupledMemory.answer_hasDerivAt (γ := γ) hy0
    convert this using 1
    rw [hy]; field_simp; ring
  · field_simp
  · rw [div_lt_one hgl0]; exact hgl
  · rw [hy]
    have he0 : 0 < e := by simp only [e]; exact div_pos (by linarith) hl
    have : 1 / (γ * lam ^ 2) * (γ * lam - 1) = e / (γ * lam) := by
      simp only [e]; field_simp
    rw [this]
    have : e / (γ * lam) < e := by rw [div_lt_iff₀ hgl0]; nlinarith
    linarith

/-- ADDED candidate encoding, adopts nothing: **a counterexample, not a candidate response.**
`g₈(y) = y(8 − (y − 1)³)` on `(0, 2]`, `14` above, `0` below. -/
def g8 (y : ℝ) : ℝ := if y ≤ 0 then 0 else if y ≤ 2 then y * (8 - (y - 1) ^ 3) else 14

theorem cube_le_one {p : ℝ} (hp : p ≤ 1) : p ^ 3 ≤ 1 := by
  have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone hp
  simpa using this

theorem poly_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    a * (8 - (a - 1) ^ 3) ≤ b * (8 - (b - 1) ^ 3) := by
  set p := a - 1 with hp
  set q := b - 1 with hq
  have hp1 : -1 ≤ p := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hpq : p ≤ q := by linarith
  have key : b * (8 - (b - 1) ^ 3) - a * (8 - (a - 1) ^ 3) =
      (q - p) * (8 - ((q + p) * (q ^ 2 + p ^ 2) + (q ^ 2 + q * p + p ^ 2))) := by
    rw [hp, hq]; ring
  have hQ : 0 ≤ 8 - ((q + p) * (q ^ 2 + p ^ 2) + (q ^ 2 + q * p + p ^ 2)) := by
    have h1 : p ^ 2 ≤ 1 := by nlinarith
    have h2 : q ^ 2 ≤ 1 := by nlinarith
    have h3 : (q + p) * (q ^ 2 + p ^ 2) ≤ 4 := by nlinarith
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hpq) hQ]

theorem g8_nonneg (y : ℝ) : 0 ≤ g8 y := by
  unfold g8; split_ifs with h1 h2
  · exact le_rfl
  · have := poly_mono (a := 0) (b := y) le_rfl (by linarith) h2; simpa using this
  · norm_num

theorem g8_le (y : ℝ) : g8 y ≤ 14 := by
  unfold g8; split_ifs with h1 h2
  · norm_num
  · have := poly_mono (a := y) (b := 2) (by linarith) h2 le_rfl; norm_num at this; linarith
  · exact le_rfl

theorem g8_phi_small {y : ℝ} (h0 : 0 < y) (h2 : y ≤ 2) : g8 y / y = 8 - (y - 1) ^ 3 := by
  unfold g8; rw [if_neg (not_le.2 h0), if_pos h2]; field_simp

theorem g8_phi_large {y : ℝ} (h2 : 2 < y) : g8 y / y = 14 / y := by
  unfold g8; rw [if_neg (by linarith), if_neg (not_le.2 h2)]

/-- `g₈` is in C-044's class, with slope `9` at zero. -/
theorem g8_response : Response g8 9 where
  mono := by
    intro a b hab
    by_cases ha : a ≤ 0
    · have : g8 a = 0 := by unfold g8; rw [if_pos ha]
      rw [this]; exact g8_nonneg b
    by_cases hb2 : 2 < b
    · have : g8 b = 14 := by unfold g8; rw [if_neg (by linarith), if_neg (not_le.2 hb2)]
      rw [this]; exact g8_le a
    push Not at ha hb2
    have hga : g8 a = a * (8 - (a - 1) ^ 3) := by
      unfold g8; rw [if_neg (not_le.2 ha), if_pos (hab.trans hb2)]
    have hgb : g8 b = b * (8 - (b - 1) ^ 3) := by
      unfold g8; rw [if_neg (by linarith), if_pos hb2]
    rw [hga, hgb]; exact poly_mono ha.le hab hb2
  zero := by simp [g8]
  bdd := ⟨14, by rintro _ ⟨y, rfl⟩; exact g8_le y⟩
  sub := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    show g8 b / b < g8 a / a
    by_cases hb2 : b ≤ 2
    · rw [g8_phi_small hb0 hb2, g8_phi_small ha0 (hab.le.trans hb2)]
      have := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3) (by linarith : a - 1 < b - 1)
      linarith
    push Not at hb2
    rw [g8_phi_large hb2]
    by_cases ha2 : a ≤ 2
    · rw [g8_phi_small ha0 ha2]
      have h1 := cube_le_one (p := a - 1) (by linarith)
      have h2 : 14 / b < 7 := by rw [div_lt_iff₀ hb0]; linarith
      linarith
    · push Not at ha2
      rw [g8_phi_large ha2]
      exact div_lt_div_of_pos_left (by norm_num) ha0 hab
  slope := by
    have hc : Tendsto (fun y : ℝ => 8 - (y - 1) ^ 3) (𝓝[>] 0) (𝓝 9) := by
      have hcont : Continuous (fun y : ℝ => 8 - (y - 1) ^ 3) := by fun_prop
      have := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      convert this using 2; norm_num
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with y hy
    exact (g8_phi_small hy.1 hy.2.le).symm

theorem g8_hasDerivAt : HasDerivAt g8 8 1 := by
  have hp : HasDerivAt (fun y : ℝ => y * (8 - (y - 1) ^ 3)) 8 1 := by
    have := (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_const (1 : ℝ) (8 : ℝ)).sub
      (((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 3))
    convert this using 1
    · funext y; simp
    · norm_num
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with y hy
  unfold g8; rw [if_neg (not_le.2 hy.1), if_pos hy.2.le]

/-- **Candidate 8 as worded is false: the strict inequality fails.** `g₈` is in C-044's class
(`γ = 9`); with round trip `λ = 1/8` the loop is past its switch (`γλ = 9/8 > 1`), the state
`e = 8` is lit, `g₈` is differentiable there with slope `8 = g₈(y*)/y*`, and the linearised gain
`g₈'(y*)·λ` is exactly `1`, not below one. -/
theorem g8_counterexample :
    Response g8 9 ∧ 1 < 9 * (1 / 8 : ℝ) ∧ (8 : ℝ) = g8 (1 / 8 * 8) ∧
      HasDerivAt g8 8 (1 / 8 * 8) ∧ g8 (1 / 8 * 8) / (1 / 8 * 8) = 8 ∧
      (8 : ℝ) * (1 / 8) = 1 := by
  have h1 : (1 / 8 * 8 : ℝ) = 1 := by norm_num
  refine ⟨g8_response, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · rw [h1]; unfold g8; norm_num
  · rw [h1]; exact g8_hasDerivAt
  · rw [h1]; unfold g8; norm_num

end LitSlope

end

end ObeliskV1.TheoristCheck.T2

/-! ## Axiom report -/

-- the theory's own theorems relied on or cited
