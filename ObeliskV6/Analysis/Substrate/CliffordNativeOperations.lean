import ObeliskV6.Analysis.Substrate.CliffordQ8FusionJoin

/-!
# Native boundary operations: first order versus higher Clifford words

Mathlib (`ObeliskV6.Analysis.Substrate`). JOIN between the sharp tests of
`CliffordSharpProtocol`, the Choi sign law of `CliffordChoiSignLaw`, the multiplier channels of
`CliffordMultiplierChannel` and the `d = 2` fusion channels of `CliffordQ8FusionJoin`.

A channel `L` between balanced frames `D` (input) and `F` (output) has the contrast matrix
`M j i = card⁻¹ tr (Γ^F_j L(Γ^D_i))`. The nuclear norm is taken in its dual form
`‖M‖_* = sup_{O orthogonal} Tr (Oᵀ M)` (`nuclearNorm`). A channel is `q`-factoring
(`QFactoring`) when on Hermitian inputs it depends only on the first-order boundary state `q A`.

**Proved.**
* `QFactoring.pairing_le_one`, `QFactoring.nuclearNorm_le_one`: a `q`-factoring CPTP channel whose
  input frame has traceless words (every cube frame) has `‖M‖_* ≤ 1`, in any output frame. The
  proof rotates the output frame by `O` (`rotate`), where `Tr (Oᵀ M)` is the first-order transfer
  sum (`pairing_contrast`) and every higher word is erased (`QFactoring.transfer_higher`), and
  applies `channel_first_order_bound`. This is the non-diagonal form of `diagonal_nuclear_iff`.
* `MeasurePrepare.cptp`, `MeasurePrepare.nuclearNorm_le_one`: every finite measure-and-prepare
  channel `A ↦ Σ_k tr (A E_k) ρ_k` is CPTP and has `‖M‖_* ≤ 1`, in any pair of frames, from the
  cone bound `|q(E)| ≤ tr E` (`q_cone`) and Cauchy–Schwarz (`dot_le_of_cone`).
* `SharpMixture.first_order_sufficient`: every convex mixture of single-axis sharp tests has a
  `q`-factoring CPTP realization (measure `P_{±v_k}`, prepare `Φ(1, ±v_k)`) with contrast matrix
  `Σ_k w_k v_k v_kᵀ`, of nuclear norm `≤ 1`. `sharp_projection_first_order`: the selective Lüders
  branch `P_u · P_u` has contrast `½ u uᵀ` (`‖·‖_* ≤ ½`), and the measurement-and-update
  `P_u · P_u + P_{-u} · P_{-u}` has the same contrast `u uᵀ` as its `q`-factoring realization.
* `threshold_crossing`: `Tr (Oᵀ M) > 1` for one orthogonal `O` gives `‖M‖_* > 1`, and no
  `q`-factoring CPTP channel and no measure-and-prepare channel has contrast `M`.
  `orthogonal_crosses`: every orthogonal `M` in `d ≥ 2` directions has `Tr (Mᵀ M) = d > 1`;
  `planeRotation_not_first_order`, `braidStep_not_first_order` for the planar rotation
  `e_i ↦ c e_i + s e_j` (`c² + s² = 1`) and the braid step `e_i ↦ e_j`, `e_j ↦ -e_i`.
* `two_axis_fermion_transfer`: on a two-direction carrier, any CPTP channel with visibilities
  `c₀, c₁ ≥ p` has `c₀₁ ≥ 2p - 1` on the second-order word, with `4 μ(f) = 1 - c₀ - c₁ + c₀₁ ≥ 0`
  for the fermion channel of its Choi sign law; `two_axis_fermion_positive` (`p > ½` gives
  `c₀₁ > 0`), `two_axis_fermion_lossless` (`c₀ = c₁ = 1` gives `c₀₁ = 1` and `μ(f) = 0`).
* `two_axis_fermion_sharp`: the constant `2p - 1` is attained for every `0 ≤ p ≤ 1` by the
  multiplier channel of `edgeLaw p` on the `d = 2` cube.
* `q8_fermion_necessity`: on the `d = 2` cube, visibility `p > ½` on `Γ₀` and `Γ₁` forces
  `¼ tr (W₁₂ L(W₁₂)) ≥ 2p - 1 > 0` for `W₁₂ = √−1 Γ₀ Γ₁`, whose doubled operator is `L₀ L₁`, the
  `χ(k)` operator on the fusion channels of `ρ ⊗ ρ`; at `p = 1` it equals `1`
  (`transfer_full_cube`).
-/

namespace Obelisk.Substrate.CliffordSign

open Obelisk.Substrate.CliffordCarrier
open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

universe u

/-! ## The nuclear norm of a contrast matrix -/

/-- Real `d × d` matrices acting on the contrast coordinates. -/
abbrev CMat (d : Nat) := Matrix (Fin d) (Fin d) ℝ

/-- The pairing `Tr (Oᵀ M)`. -/
def pairing {d : Nat} (O M : CMat d) : ℝ := (Oᵀ * M).trace

theorem pairing_eq {d : Nat} (O M : CMat d) :
    pairing O M = ∑ i, ∑ j, O j i * M j i := by
  simp [pairing, Matrix.trace, Matrix.mul_apply]

theorem orth_entry_abs {d : Nat} {O : CMat d} (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (i j : Fin d) : |O i j| ≤ 1 := by
  have h := congrArg (fun A : CMat d => A j j) ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : O i j * O i j ≤ ∑ k, O k j * O k j :=
    Finset.single_le_sum (f := fun k => O k j * O k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h] at hle
  rw [← sq_le_one_iff_abs_le_one, sq]
  exact hle

theorem pairing_le_entries {d : Nat} {O : CMat d} (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (M : CMat d) : pairing O M ≤ ∑ i, ∑ j, |M j i| := by
  rw [pairing_eq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    O j i * M j i ≤ |O j i * M j i| := le_abs_self _
    _ = |O j i| * |M j i| := abs_mul _ _
    _ ≤ 1 * |M j i| := mul_le_mul_of_nonneg_right (orth_entry_abs hO j i) (abs_nonneg _)
    _ = |M j i| := one_mul _

/-- The values `Tr (Oᵀ M)` over the orthogonal group. -/
def pairingSet {d : Nat} (M : CMat d) : Set ℝ :=
  (fun O => pairing O M) '' (orthogonalGroup (Fin d) ℝ : Set (CMat d))

theorem pairingSet_nonempty {d : Nat} (M : CMat d) : (pairingSet M).Nonempty :=
  ⟨_, 1, (orthogonalGroup (Fin d) ℝ).one_mem, rfl⟩

theorem pairingSet_bdd {d : Nat} (M : CMat d) : BddAbove (pairingSet M) := by
  refine ⟨∑ i, ∑ j, |M j i|, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  exact pairing_le_entries hO M

/-- **The nuclear norm**, in its dual form `‖M‖_* = max_{O orthogonal} Tr (Oᵀ M)`. -/
def nuclearNorm {d : Nat} (M : CMat d) : ℝ := sSup (pairingSet M)

theorem nuclearNorm_le_iff {d : Nat} (M : CMat d) (r : ℝ) :
    nuclearNorm M ≤ r ↔ ∀ O ∈ orthogonalGroup (Fin d) ℝ, pairing O M ≤ r := by
  unfold nuclearNorm
  rw [csSup_le_iff (pairingSet_bdd M) (pairingSet_nonempty M)]
  constructor
  · intro h O hO
    exact h _ ⟨O, hO, rfl⟩
  · rintro h _ ⟨O, hO, rfl⟩
    exact h O hO

theorem pairing_le_nuclearNorm {d : Nat} (M : CMat d) {O : CMat d}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) : pairing O M ≤ nuclearNorm M :=
  le_csSup (pairingSet_bdd M) ⟨O, hO, rfl⟩

theorem lt_nuclearNorm {d : Nat} (M : CMat d) {O : CMat d}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) {r : ℝ} (h : r < pairing O M) : r < nuclearNorm M :=
  lt_of_lt_of_le h (pairing_le_nuclearNorm M hO)

/-! ## Euclidean facts on the contrast coordinates -/

theorem dot_eq_dotProduct {d : Nat} (x y : Contrast d) : dot x y = x ⬝ᵥ y := rfl

theorem dot_mulVec_self {d : Nat} {O : CMat d} (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (x : Contrast d) : dot (O *ᵥ x) (O *ᵥ x) = dot x x := by
  rw [dot_eq_dotProduct, dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO, Matrix.one_mulVec]

/-- Cauchy–Schwarz in cone form: `|x| ≤ s`, `|y| ≤ t` give `x · y ≤ s t`. -/
theorem dot_le_of_cone {d : Nat} {x y : Contrast d} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : dot x x ≤ s ^ 2) (hy : dot y y ≤ t ^ 2) : dot x y ≤ s * t := by
  have e : dot (t • x - s • y) (t • x - s • y) =
      t ^ 2 * dot x x - 2 * t * s * dot x y + s ^ 2 * dot y y := by
    simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h0 := dot_self_nonneg (t • x - s • y)
  rw [e] at h0
  have hxx := dot_self_nonneg x
  have hyy := dot_self_nonneg y
  by_cases hst : s * t = 0
  · rcases mul_eq_zero.mp hst with h | h
    · subst h
      have : x = 0 := dot_self_eq_zero (le_antisymm (by simpa using hx) hxx)
      subst this
      simp [dot]
    · subst h
      have : y = 0 := dot_self_eq_zero (le_antisymm (by simpa using hy) hyy)
      subst this
      simp [dot]
  · have hpos : 0 < s * t := lt_of_le_of_ne (mul_nonneg hs ht) (Ne.symm hst)
    have h1 : t ^ 2 * dot x x ≤ t ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
    have h2 : s ^ 2 * dot y y ≤ s ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hy (sq_nonneg s)
    nlinarith

/-! ## Rotated output frames -/

variable {d : Nat} {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A balanced frame rotated by an orthogonal matrix: `γ' x = γ (O x)`. -/
def rotate (F : BalancedData d ι) (O : CMat d) (hO : O ∈ orthogonalGroup (Fin d) ℝ) :
    BalancedData d ι where
  gamma := F.gamma ∘ₗ Matrix.mulVecLin O
  hermitian x := F.hermitian _
  square x := by
    change F.gamma (O *ᵥ x) * F.gamma (O *ᵥ x) = _
    rw [F.square, dot_mulVec_self hO]
  trace_zero x := F.trace_zero _

theorem gamma_eq_sum (F : BalancedData d ι) (x : Contrast d) :
    F.gamma x = ∑ j, x j • gen F j := by
  conv_lhs => rw [← sum_axes x]
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem gen_rotate (F : BalancedData d ι) (O : CMat d) (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (i : Fin d) : gen (rotate F O hO) i = ∑ j, O j i • gen F j := by
  change F.gamma (O *ᵥ axis i) = _
  rw [gamma_eq_sum]
  congr 1
  funext j
  congr 1
  simp [axis, Matrix.mulVec, dotProduct, Pi.single_apply]

/-! ## The contrast matrix of a channel -/

/-- `M j i = card⁻¹ tr (Γ^F_j L(Γ^D_i))`: the output contrast along `j` of the input axis `i`. -/
def contrast (D F : BalancedData d ι) (L : ChannelMap ι) : CMat d :=
  Matrix.of fun j i => (Fintype.card ι : ℝ)⁻¹ * tr (gen F j * L (gen D i))

theorem transfer_single_contrast [Nonempty ι] (D F : BalancedData d ι) (L : ChannelMap ι) (i : Fin d) :
    transfer D F L (singletonMask i) = contrast D F L i i := by
  rw [transfer_single]
  rfl

theorem transfer_rotate_single [Nonempty ι] (D F : BalancedData d ι) (O : CMat d)
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) (L : ChannelMap ι) (i : Fin d) :
    transfer D (rotate F O hO) L (singletonMask i) = ∑ j, O j i * contrast D F L j i := by
  rw [transfer_single, gen_rotate, Finset.sum_mul, tr_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, tr_smul]
  simp only [contrast, Matrix.of_apply]
  ring

/-- **The pairing is the first-order transfer in the rotated output frame.** -/
theorem pairing_contrast [Nonempty ι] (D F : BalancedData d ι) (O : CMat d)
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) (L : ChannelMap ι) :
    pairing O (contrast D F L) = ∑ i, transfer D (rotate F O hO) L (singletonMask i) := by
  rw [pairing_eq]
  simp_rw [transfer_rotate_single]

/-! ## Input-forgetting channels -/

/-- **`q`-factoring**: on Hermitian inputs the channel sees only the first-order boundary state
`q A = (tr A, (tr (A Γ_i))_i)`. -/
def QFactoring (D : BalancedData d ι) (L : ChannelMap ι) : Prop :=
  ∀ A B : Mat ι, Aᴴ = A → Bᴴ = B → D.q A = D.q B → L A = L B

theorem q_zero_of_traces (D : BalancedData d ι) (H : Mat ι) (h0 : H.trace = 0)
    (h1 : ∀ i, (H * gen D i).trace = 0) : D.q H = D.q 0 := by
  apply Prod.ext
  · change tr H = tr 0
    simp [tr, h0]
  · funext i
    change tr (H * gen D i) = tr (0 * gen D i)
    simp [tr, h1 i]

/-- A `q`-factoring channel kills every input with vanishing complex first-order data. -/
theorem QFactoring.apply_eq_zero {D : BalancedData d ι} {L : ChannelMap ι} (hL : QFactoring D L)
    (A : Mat ι) (h0 : A.trace = 0) (h1 : ∀ i, (A * gen D i).trace = 0) : L A = 0 := by
  have h0' : Aᴴ.trace = 0 := by rw [trace_conjTranspose, h0, star_zero]
  have h1' : ∀ i, (Aᴴ * gen D i).trace = 0 := by
    intro i
    have : Aᴴ * gen D i = (gen D i * A)ᴴ := by
      rw [conjTranspose_mul, gen_hermitian]
    rw [this, trace_conjTranspose, trace_mul_comm, h1 i, star_zero]
  obtain ⟨H₁, hH₁⟩ : ∃ H : Mat ι, H = (1 / 2 : ℂ) • (A + Aᴴ) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H : Mat ι, H = (-Complex.I / 2) • (A - Aᴴ) := ⟨_, rfl⟩
  have hA : A = H₁ + Complex.I • H₂ := by
    rw [hH₁, hH₂, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      field_simp
      rw [Complex.I_sq]
      ring
    rw [this]
    module
  have herm₁ : H₁ᴴ = H₁ := by
    rw [hH₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have herm₂ : H₂ᴴ = H₂ := by
    rw [hH₂, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have : star (-Complex.I / 2) = Complex.I / 2 := by
      simp [star_div₀, Complex.conj_I]
    rw [this, ← neg_sub, smul_neg, ← neg_smul]
    congr 1
    ring
  have hz : L 0 = 0 := map_zero L
  have q₁ : D.q H₁ = D.q 0 := by
    apply q_zero_of_traces
    · rw [hH₁, trace_smul, trace_add, h0, h0']; simp
    · intro i
      rw [hH₁, smul_mul_assoc, trace_smul, add_mul, trace_add, h1 i, h1' i]; simp
  have q₂ : D.q H₂ = D.q 0 := by
    apply q_zero_of_traces
    · rw [hH₂, trace_smul, trace_sub, h0, h0']; simp
    · intro i
      rw [hH₂, smul_mul_assoc, trace_smul, sub_mul, trace_sub, h1 i, h1' i]; simp
  have e₁ := hL H₁ 0 herm₁ (by simp) q₁
  have e₂ := hL H₂ 0 herm₂ (by simp) q₂
  rw [hA, map_add, map_smul, e₁, e₂, hz, smul_zero, add_zero]

/-- **Higher words are erased by a `q`-factoring channel**, in every output frame. -/
theorem QFactoring.transfer_higher {D : BalancedData d ι} {L : ChannelMap ι} [Nonempty ι]
    (hD : WordTraceless D) (hL : QFactoring D L) (F : BalancedData d ι) (a : Mask d)
    (ha : Higher a) : transfer D F L a = 0 := by
  have hz : L (word (gen D) a)ᴴ = 0 := by
    apply hL.apply_eq_zero
    · rw [trace_conjTranspose, hD a ha.1, star_zero]
    · intro i
      rw [trace_mul_comm, ← word_single (gen D) i, word_orthogonal D hD,
        ite_eq_right (Ne.symm (ha.2 i))]
  simp [transfer, hz, tr]

/-- **The nuclear bound for `q`-factoring channels.** A `q`-factoring CPTP channel with input frame
having traceless words (every cube frame) has `Tr (Oᵀ M) ≤ 1` for every orthogonal `O`. -/
theorem QFactoring.pairing_le_one {D : BalancedData d ι} {L : ChannelMap ι} [Nonempty ι]
    (hD : WordTraceless D) (hL : QFactoring D L) (hc : CPTP L) (F : BalancedData d ι)
    {O : CMat d} (hO : O ∈ orthogonalGroup (Fin d) ℝ) : pairing O (contrast D F L) ≤ 1 := by
  have hb := channel_first_order_bound D (rotate F O hO) L hc
    (fun i => transfer D (rotate F O hO) L (singletonMask i)) (fun i => rfl)
    (fun a ha => hL.transfer_higher hD (rotate F O hO) a ha)
  rw [pairing_contrast D F O hO]
  exact le_trans (Finset.sum_le_sum fun i _ => le_abs_self _) hb

theorem QFactoring.nuclearNorm_le_one {D : BalancedData d ι} {L : ChannelMap ι} [Nonempty ι]
    (hD : WordTraceless D) (hL : QFactoring D L) (hc : CPTP L) (F : BalancedData d ι) :
    nuclearNorm (contrast D F L) ≤ 1 :=
  (nuclearNorm_le_iff _ 1).mpr fun _ hO => hL.pairing_le_one hD hc F hO

/-! ## Classical measure-and-prepare channels -/

/-- A finite measure-and-prepare channel: a POVM `E` and prepared states `ρ`. -/
structure MeasurePrepare (ι : Type u) [Fintype ι] [DecidableEq ι] (K : Type) [Fintype K] where
  E : K → Mat ι
  ρ : K → Mat ι
  E_psd : ∀ k, (E k).PosSemidef
  ρ_psd : ∀ k, (ρ k).PosSemidef
  E_total : ∑ k : K, E k = (1 : Mat ι)
  ρ_trace : ∀ k, (ρ k).trace = 1

namespace MeasurePrepare

variable {K : Type} [Fintype K] (m : MeasurePrepare ι K)

def choi : Mat (ι × ι) := ∑ k : K, (m.E k)ᵀ ⊗ₖ m.ρ k

/-- `A ↦ Σ_k tr (A E_k) ρ_k`. -/
def map : ChannelMap ι := fromChoi m.choi

theorem map_apply (A : Mat ι) : m.map A = ∑ k : K, (A * m.E k).trace • m.ρ k := by
  ext k l
  simp only [map, fromChoi, choi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring)

theorem cptp : CPTP m.map := by
  refine ⟨cp_fromChoi_of_psd _ ?_, ?_⟩
  · exact Matrix.posSemidef_sum _ fun k _ => (m.E_psd k).transpose.kronecker (m.ρ_psd k)
  · intro A
    rw [map_apply, Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, m.ρ_trace, smul_eq_mul, mul_one, ← Matrix.trace_sum,
      ← Matrix.mul_sum, m.E_total, Matrix.mul_one]

end MeasurePrepare

omit [DecidableEq ι] in
theorem trace_mul_im_eq_zero {A B : Mat ι} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA, hB, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

omit [DecidableEq ι] in
theorem trace_mul_eq_tr {A B : Mat ι} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A * B).trace = ((tr (A * B) : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero hA hB])

theorem MeasurePrepare.contrast_eq {K : Type} [Fintype K] (m : MeasurePrepare ι K)
    (D F : BalancedData d ι) (j i : Fin d) :
    contrast D F m.map j i = (Fintype.card ι : ℝ)⁻¹ *
      ∑ k : K, (D.q (m.E k)).2 i * (F.q (m.ρ k)).2 j := by
  have hk : ∀ k : K, tr (gen F j * ((gen D i * m.E k).trace • m.ρ k)) =
      (D.q (m.E k)).2 i * (F.q (m.ρ k)).2 j := by
    intro k
    have hE : (m.E k)ᴴ = m.E k := (m.E_psd k).1
    rw [trace_mul_eq_tr (gen_hermitian D i) hE, mul_smul_comm,
      show ((tr (gen D i * m.E k) : ℝ) : ℂ) • (gen F j * m.ρ k) =
        (tr (gen D i * m.E k)) • (gen F j * m.ρ k) from (Complex.coe_smul _ _).symm,
      tr_smul, tr_mul_comm (gen D i), tr_mul_comm (gen F j)]
    rfl
  simp only [contrast, Matrix.of_apply, m.map_apply, Matrix.mul_sum, tr_sum, hk]

/-- **The nuclear bound for measure-and-prepare channels**, in any pair of frames. -/
theorem MeasurePrepare.pairing_le_one [Nonempty ι] {K : Type} [Fintype K]
    (m : MeasurePrepare ι K) (D F : BalancedData d ι) {O : CMat d}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) : pairing O (contrast D F m.map) ≤ 1 := by
  have hc := BalancedData.card_pos (ι := ι)
  have hsum : pairing O (contrast D F m.map) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ k : K, dot (F.q (m.ρ k)).2 (O *ᵥ (D.q (m.E k)).2) := by
    rw [pairing_eq]
    simp_rw [m.contrast_eq D F]
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring)
  have hterm : ∀ k : K, dot (F.q (m.ρ k)).2 (O *ᵥ (D.q (m.E k)).2) ≤ tr (m.E k) := by
    intro k
    have hρ := F.q_cone (m.ρ_psd k)
    have hE := D.q_cone (m.E_psd k)
    have htρ : (F.q (m.ρ k)).1 = 1 := by
      change tr (m.ρ k) = 1
      simp [tr, m.ρ_trace k]
    have hρ2 : dot (F.q (m.ρ k)).2 (F.q (m.ρ k)).2 ≤ 1 ^ 2 := by
      have := hρ.2
      rwa [htρ] at this
    have h := dot_le_of_cone (x := (F.q (m.ρ k)).2) (y := O *ᵥ (D.q (m.E k)).2)
      zero_le_one hE.1 hρ2 (by rw [dot_mulVec_self hO]; exact hE.2)
    exact h.trans_eq (one_mul _)
  have htot : ∑ k : K, tr (m.E k) = Fintype.card ι := by
    rw [← tr_sum, m.E_total, tr_one]
  rw [hsum]
  calc
    (Fintype.card ι : ℝ)⁻¹ * ∑ k : K, dot (F.q (m.ρ k)).2 (O *ᵥ (D.q (m.E k)).2) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ k : K, tr (m.E k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (inv_nonneg.mpr hc.le)
    _ = 1 := by rw [htot, inv_mul_cancel₀ hc.ne']

theorem MeasurePrepare.nuclearNorm_le_one [Nonempty ι] {K : Type} [Fintype K]
    (m : MeasurePrepare ι K) (D F : BalancedData d ι) :
    nuclearNorm (contrast D F m.map) ≤ 1 :=
  (nuclearNorm_le_iff _ 1).mpr fun _ hO => m.pairing_le_one D F hO

/-! ## First-order sufficiency of sharp tests -/

/-- A convex mixture of single-axis sharp tests: weights `w` and unit directions `v`. -/
structure SharpMixture (d : Nat) (K : Type) [Fintype K] where
  w : K → ℝ
  v : K → UnitAxis d
  w_nonneg : ∀ k, 0 ≤ w k
  w_total : ∑ k : K, w k = 1

/-- The contrast matrix `Σ_k w_k v_k v_kᵀ` of a sharp mixture. -/
def SharpMixture.contrastMatrix {K : Type} [Fintype K] (S : SharpMixture d K) : CMat d :=
  Matrix.of fun j i => ∑ k : K, S.w k * ((S.v k).val j * (S.v k).val i)

theorem signedAxis_unit (v : UnitAxis d) (b : Bool) :
    dot (signedAxis v b).val (signedAxis v b).val = 1 := (signedAxis v b).property

theorem signedAxis_mul (v : UnitAxis d) (b : Bool) (i j : Fin d) :
    (signedAxis v b).val j * (signedAxis v b).val i = v.val j * v.val i := by
  cases b <;> simp [signedAxis]

theorem _root_.Obelisk.Substrate.CliffordCarrier.BalancedData.proj_add_neg
    (D : BalancedData d ι) (u : Contrast d) : D.proj u + D.proj (-u) = 1 := by
  unfold BalancedData.proj
  rw [map_neg]
  module

theorem _root_.Obelisk.Substrate.CliffordCarrier.BalancedData.proj_psd
    (D : BalancedData d ι) (u : Contrast d) (hu : dot u u = 1) : (D.proj u).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (D.proj u)
  rwa [D.proj_hermitian, D.proj_idempotent u hu] at h

theorem _root_.Obelisk.Substrate.CliffordCarrier.BalancedData.tr_proj_gen
    (D : BalancedData d ι) (u : Contrast d) (i : Fin d) :
    tr (D.proj u * gen D i) = (Fintype.card ι : ℝ) * u i / 2 := by
  unfold BalancedData.proj
  rw [smul_mul_assoc, add_mul, one_mul, tr_smul, tr_add]
  change (1 / 2 : ℝ) * (tr (D.gamma (axis i)) + tr (D.gamma u * D.gamma (axis i))) = _
  rw [D.tr_gamma, D.trace_pair, dot_axis_right]
  ring

theorem _root_.Obelisk.Substrate.CliffordCarrier.BalancedData.trace_Phi [Nonempty ι]
    (D : BalancedData d ι) (z : Boundary d) : (D.Phi z).trace = (z.1 : ℂ) := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (BalancedData.card_pos (ι := ι)).ne'
  unfold BalancedData.Phi
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, D.trace_zero,
    add_zero]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp

variable [Nonempty ι]

/-- **The `q`-factoring realization of a sharp mixture**: measure the sharp test `k` with outcome
`b` with weight `w_k`, and prepare the sharp boundary state `Φ(1, ±v_k)`. -/
def SharpMixture.realize {K : Type} [Fintype K] (S : SharpMixture d K)
    (D : BalancedData d ι) : MeasurePrepare ι (K × Bool) where
  E p := S.w p.1 • D.proj (signedAxis (S.v p.1) p.2).val
  ρ p := D.Phi (1, (signedAxis (S.v p.1) p.2).val)
  E_psd p := (D.proj_psd _ (signedAxis_unit _ _)).smul (S.w_nonneg _)
  ρ_psd p := (D.Phi_psd_iff _).mpr ⟨zero_le_one, by rw [signedAxis_unit]; norm_num⟩
  E_total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h (k : K) : S.w k • D.proj (signedAxis (S.v k) true).val +
        S.w k • D.proj (signedAxis (S.v k) false).val = S.w k • (1 : Mat ι) := by
      rw [← smul_add]
      congr 1
      simpa [signedAxis] using D.proj_add_neg (S.v k).val
    simp_rw [h]
    rw [← Finset.sum_smul, S.w_total, one_smul]
  ρ_trace p := by rw [D.trace_Phi]; simp

theorem SharpMixture.realize_cptp {K : Type} [Fintype K] (S : SharpMixture d K)
    (D : BalancedData d ι) : CPTP (S.realize D).map := (S.realize D).cptp

theorem SharpMixture.realize_qfactoring {K : Type} [Fintype K] (S : SharpMixture d K)
    (D : BalancedData d ι) : QFactoring D (S.realize D).map := by
  intro A B hA hB hq
  rw [MeasurePrepare.map_apply, MeasurePrepare.map_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hE : ((S.realize D).E p)ᴴ = (S.realize D).E p := ((S.realize D).E_psd p).1
  rw [trace_mul_eq_tr hA hE, trace_mul_eq_tr hB hE]
  congr 2
  change tr (A * (S.w p.1 • D.proj _)) = tr (B * (S.w p.1 • D.proj _))
  rw [mul_smul_comm, mul_smul_comm, tr_smul, tr_smul, D.tr_A_proj, D.tr_A_proj, hq]

theorem SharpMixture.contrast_realize {K : Type} [Fintype K] (S : SharpMixture d K)
    (D : BalancedData d ι) : contrast D D (S.realize D).map = S.contrastMatrix := by
  have hc := BalancedData.card_pos (ι := ι)
  ext j i
  rw [MeasurePrepare.contrast_eq]
  have hterm (p : K × Bool) : (D.q ((S.realize D).E p)).2 i * (D.q ((S.realize D).ρ p)).2 j =
      (Fintype.card ι : ℝ) / 2 * (S.w p.1 * ((S.v p.1).val j * (S.v p.1).val i)) := by
    change tr ((S.w p.1 • D.proj _) * gen D i) * D.moment (D.Phi _) (axis j) = _
    rw [smul_mul_assoc, tr_smul, D.tr_proj_gen, D.moment_Phi, dot_axis_right,
      ← signedAxis_mul (S.v p.1) p.2 i j]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, SharpMixture.contrastMatrix, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-- **First-order sufficiency of sharp tests.** Every convex mixture of single-axis sharp tests has
a `q`-factoring CPTP realization whose contrast matrix is `Σ_k w_k v_k v_kᵀ`, and that matrix has
nuclear norm at most `1`. -/
theorem SharpMixture.first_order_sufficient {K : Type} [Fintype K] (S : SharpMixture d K)
    (D : BalancedData d ι) :
    CPTP (S.realize D).map ∧ QFactoring D (S.realize D).map ∧
      contrast D D (S.realize D).map = S.contrastMatrix ∧ nuclearNorm S.contrastMatrix ≤ 1 := by
  refine ⟨S.realize_cptp D, S.realize_qfactoring D, S.contrast_realize D, ?_⟩
  rw [← S.contrast_realize D]
  exact (S.realize D).nuclearNorm_le_one D D

/-! ## The Lüders branch of a single sharp test -/

/-- The selective Lüders branch `A ↦ P_u A P_u` as a linear map. -/
def ludersMap (D : BalancedData d ι) (u : Contrast d) : ChannelMap ι :=
  (LinearMap.mulLeft ℂ (D.proj u)) ∘ₗ (LinearMap.mulRight ℂ (D.proj u))

omit [Nonempty ι] in
theorem ludersMap_apply (D : BalancedData d ι) (u : Contrast d) (A : Mat ι) :
    ludersMap D u A = D.luders u A := by
  simp [ludersMap, BalancedData.luders, mul_assoc]

omit [Nonempty ι] in
theorem contrast_add (D F : BalancedData d ι) (L₁ L₂ : ChannelMap ι) :
    contrast D F (L₁ + L₂) = contrast D F L₁ + contrast D F L₂ := by
  ext j i
  simp [contrast, mul_add]

/-- **The selective branch of the sharp test `P_u`** has contrast matrix `½ u uᵀ`. -/
theorem contrast_ludersMap (D : BalancedData d ι) (u : UnitAxis d) :
    contrast D D (ludersMap D u.val) = Matrix.of fun j i => (1 / 2 : ℝ) * (u.val j * u.val i) := by
  have hc := BalancedData.card_pos (ι := ι)
  ext j i
  simp only [contrast, Matrix.of_apply, ludersMap_apply]
  rw [tr_mul_comm]
  change (Fintype.card ι : ℝ)⁻¹ * D.moment (D.luders u.val (gen D i)) (axis j) = _
  rw [D.moment_luders u.val (axis j) u.property, dot_axis_left]
  unfold weight
  rw [← D.moment_eq_dot]
  change (Fintype.card ι : ℝ)⁻¹ * ((tr (gen D i) + tr (gen D i * D.gamma u.val)) / 2 * u.val j) = _
  rw [show gen D i = D.gamma (axis i) from rfl, D.tr_gamma, D.trace_pair, dot_axis_left]
  field_simp
  ring

/-- The single sharp test along `u`, as a mixture with one component. -/
def SharpMixture.single (u : UnitAxis d) : SharpMixture d Unit where
  w _ := 1
  v _ := u
  w_nonneg _ := zero_le_one
  w_total := by simp

theorem SharpMixture.single_contrast (u : UnitAxis d) :
    (SharpMixture.single u).contrastMatrix = Matrix.of fun j i => u.val j * u.val i := by
  ext j i
  simp [SharpMixture.contrastMatrix, SharpMixture.single]

omit [Nonempty ι] in
theorem pairing_smul (O M : CMat d) (c : ℝ) : pairing O (c • M) = c * pairing O M := by
  simp [pairing, Matrix.trace_smul]

/-- **Repeatable sharp projections are first-order.** For a unit direction `u`: the selective branch
`P_u · P_u` has contrast `½ u uᵀ` with nuclear norm at most `½`; the measurement-and-update
`P_u · P_u + P_{-u} · P_{-u}` has contrast `u uᵀ`, the same as its `q`-factoring CPTP realization,
with nuclear norm at most `1`. -/
theorem sharp_projection_first_order (D : BalancedData d ι) (u : UnitAxis d) :
    nuclearNorm (contrast D D (ludersMap D u.val)) ≤ 1 / 2 ∧
      contrast D D (ludersMap D u.val + ludersMap D (signedAxis u false).val) =
        contrast D D ((SharpMixture.single u).realize D).map ∧
      nuclearNorm (contrast D D (ludersMap D u.val + ludersMap D (signedAxis u false).val)) ≤ 1 := by
  have hsingle := (SharpMixture.single u).first_order_sufficient D
  have hsum : contrast D D (ludersMap D u.val + ludersMap D (signedAxis u false).val) =
      contrast D D ((SharpMixture.single u).realize D).map := by
    rw [contrast_add, contrast_ludersMap, contrast_ludersMap, hsingle.2.2.1,
      SharpMixture.single_contrast]
    ext j i
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [signedAxis_mul u false i j]
    ring
  refine ⟨?_, hsum, ?_⟩
  · have h : contrast D D (ludersMap D u.val) =
        (1 / 2 : ℝ) • (SharpMixture.single u).contrastMatrix := by
      rw [contrast_ludersMap, SharpMixture.single_contrast]
      ext j i
      simp
    rw [nuclearNorm_le_iff]
    intro O hO
    rw [h, pairing_smul]
    have := (nuclearNorm_le_iff _ 1).mp hsingle.2.2.2 O hO
    linarith
  · rw [hsum]
    exact ((SharpMixture.single u).realize D).nuclearNorm_le_one D D

/-! ## Multi-axis threshold crossing -/

/-- **Threshold crossing.** If `Tr (Oᵀ M) > 1` for some orthogonal `O`, then `‖M‖_* > 1`, and no
`q`-factoring CPTP channel and no measure-and-prepare channel has contrast matrix `M`. -/
theorem threshold_crossing {D : BalancedData d ι} (hD : WordTraceless D) (F : BalancedData d ι)
    (M : CMat d) {O : CMat d} (hO : O ∈ orthogonalGroup (Fin d) ℝ) (h : 1 < pairing O M) :
    1 < nuclearNorm M ∧
      (∀ L : ChannelMap ι, CPTP L → QFactoring D L → contrast D F L ≠ M) ∧
      (∀ (K : Type) [Fintype K] (m : MeasurePrepare ι K), contrast D F m.map ≠ M) := by
  refine ⟨lt_nuclearNorm M hO h, ?_, ?_⟩
  · intro L hc hq hM
    have := hq.pairing_le_one hD hc F hO
    rw [hM] at this
    linarith
  · intro K _ m hM
    have := m.pairing_le_one D F hO
    rw [hM] at this
    linarith

omit [Nonempty ι] in
/-- An orthogonal contrast map in `d ≥ 2` directions crosses the threshold: `Tr (Mᵀ M) = d`. -/
theorem orthogonal_crosses {M : CMat d} (hM : M ∈ orthogonalGroup (Fin d) ℝ) (hd : 2 ≤ d) :
    1 < pairing M M := by
  rw [pairing, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hM, Matrix.trace_one, Fintype.card_fin]
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- The planar rotation `e_i ↦ c e_i + s e_j`, `e_j ↦ c e_j - s e_i`, fixing the other axes. -/
def planeRotation (i j : Fin d) (c s : ℝ) : CMat d :=
  1 + (c - 1) • (Matrix.single i i 1 + Matrix.single j j 1) +
    s • (Matrix.single j i 1 - Matrix.single i j 1)

/-- The two-direction braid step `e_i ↦ e_j`, `e_j ↦ -e_i`. -/
def braidStep (i j : Fin d) : CMat d := planeRotation i j 0 1

omit [Nonempty ι] in
theorem planeRotation_orthogonal {i j : Fin d} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    planeRotation i j c s ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff']
  set P : CMat d := Matrix.single i i 1 + Matrix.single j j 1 with hP
  set J : CMat d := Matrix.single j i 1 - Matrix.single i j 1 with hJ
  have hPt : Pᵀ = P := by
    rw [hP, transpose_add, transpose_single, transpose_single]
  have hJt : Jᵀ = -J := by
    rw [hJ, transpose_sub, transpose_single, transpose_single, neg_sub]
  have zji : ∀ a b : Fin d, (Matrix.single a j (1 : ℝ)) * Matrix.single i b 1 = 0 :=
    fun a b => Matrix.single_mul_single_of_ne 1 a j i hij.symm 1
  have zij : ∀ a b : Fin d, (Matrix.single a i (1 : ℝ)) * Matrix.single j b 1 = 0 :=
    fun a b => Matrix.single_mul_single_of_ne 1 a i j hij 1
  have hPP : P * P = P := by
    simp [hP, add_mul, mul_add, single_mul_single_same, zij, zji]
  have hPJ : P * J = J := by
    simp [hP, hJ, add_mul, mul_sub, single_mul_single_same, zij, zji]
  have hJP : J * P = J := by
    simp [hP, hJ, sub_mul, mul_add, single_mul_single_same, zij, zji]
    abel
  have hJJ : J * J = -P := by
    simp [hP, hJ, sub_mul, mul_sub, single_mul_single_same, zij, zji]
    abel
  have ht : (planeRotation i j c s)ᵀ = 1 + (c - 1) • P - s • J := by
    rw [planeRotation, ← hP, ← hJ, transpose_add, transpose_add, transpose_one, transpose_smul,
      transpose_smul, hPt, hJt, smul_neg]
    abel
  rw [ht, planeRotation, ← hP, ← hJ]
  have e : (1 + (c - 1) • P - s • J) * (1 + (c - 1) • P + s • J) =
      1 + ((c - 1) ^ 2 + 2 * (c - 1) + s ^ 2) • P := by
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hPP, hPJ, hJP, hJJ]
    module
  rw [e, show (c - 1) ^ 2 + 2 * (c - 1) + s ^ 2 = c ^ 2 + s ^ 2 - 1 by ring, hcs, sub_self,
    zero_smul, add_zero]

omit [Nonempty ι] in
theorem braidStep_orthogonal {i j : Fin d} (hij : i ≠ j) :
    braidStep i j ∈ orthogonalGroup (Fin d) ℝ :=
  planeRotation_orthogonal hij (by norm_num)

/-- **Planar rotations and braid steps are not first-order.** On a frame with traceless words (every
cube frame), in `d ≥ 2` directions, no `q`-factoring CPTP channel and no measure-and-prepare channel
has the contrast matrix of a planar rotation or a braid step; both have nuclear norm `≥ d > 1`. -/
theorem planeRotation_not_first_order {D : BalancedData d ι} (hD : WordTraceless D)
    (F : BalancedData d ι) (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    1 < nuclearNorm (planeRotation i j c s) ∧
      (∀ L : ChannelMap ι, CPTP L → QFactoring D L → contrast D F L ≠ planeRotation i j c s) ∧
      (∀ (K : Type) [Fintype K] (m : MeasurePrepare ι K),
        contrast D F m.map ≠ planeRotation i j c s) :=
  threshold_crossing hD F _ (planeRotation_orthogonal hij hcs)
    (orthogonal_crosses (planeRotation_orthogonal hij hcs) hd)

theorem braidStep_not_first_order {D : BalancedData d ι} (hD : WordTraceless D)
    (F : BalancedData d ι) (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    1 < nuclearNorm (braidStep i j) ∧
      (∀ L : ChannelMap ι, CPTP L → QFactoring D L → contrast D F L ≠ braidStep i j) ∧
      (∀ (K : Type) [Fintype K] (m : MeasurePrepare ι K), contrast D F m.map ≠ braidStep i j) :=
  planeRotation_not_first_order hD F hd hij (by norm_num)

/-! ## The `d = 2` fermion word is forced by two-axis visibility -/

theorem xor_single_zero_one : xorMask (singletonMask (0 : Fin 2)) (singletonMask 1) = fullMask 2 := by
  decide

/-- **Two-axis visibility forces the fermion word.** For any CPTP channel on a two-direction
carrier, in any pair of frames, visibilities `c₀, c₁ ≥ p` on the two contrast directions force the
transfer `c₀₁ ≥ 2p - 1` on the second-order word, and `4 μ(f) = 1 - c₀ - c₁ + c₀₁`, `μ(f) ≥ 0`, for
the mass of the fermion channel of the channel's Choi sign law. -/
theorem two_axis_fermion_transfer (D F : BalancedData 2 ι) (L : ChannelMap ι) (hL : CPTP L)
    {p : ℝ} (h0 : p ≤ transfer D F L (singletonMask 0))
    (h1 : p ≤ transfer D F L (singletonMask 1)) :
    2 * p - 1 ≤ transfer D F L (fullMask 2) ∧
      4 * (channelSignLaw D F L hL).mass (fullMask 2) =
        1 - transfer D F L (singletonMask 0) - transfer D F L (singletonMask 1) +
          transfer D F L (fullMask 2) ∧
      0 ≤ (channelSignLaw D F L hL).mass (fullMask 2) := by
  have hm := channelSignLaw_transfer D F L hL
  have hlow := pair_moment_lower (channelSignLaw D F L hL) 0 1
  have hf := fermion_mass (channelSignLaw D F L hL)
  rw [xor_single_zero_one, hm, hm, hm] at hlow hf
  exact ⟨by linarith, hf, (channelSignLaw D F L hL).nonneg _⟩

/-- **Above half visibility the fermion transfer is strictly positive.** -/
theorem two_axis_fermion_positive (D F : BalancedData 2 ι) (L : ChannelMap ι) (hL : CPTP L)
    {p : ℝ} (hp : 1 / 2 < p) (h0 : p ≤ transfer D F L (singletonMask 0))
    (h1 : p ≤ transfer D F L (singletonMask 1)) :
    0 < 2 * p - 1 ∧ 0 < transfer D F L (fullMask 2) := by
  have h := (two_axis_fermion_transfer D F L hL h0 h1).1
  constructor <;> linarith

/-- **Lossless two-axis visibility forces lossless fermion transfer** `c₀₁ = 1`, and the fermion
channel then carries no mass. -/
theorem two_axis_fermion_lossless (D F : BalancedData 2 ι) (L : ChannelMap ι) (hL : CPTP L)
    (h0 : transfer D F L (singletonMask 0) = 1) (h1 : transfer D F L (singletonMask 1) = 1) :
    transfer D F L (fullMask 2) = 1 ∧ (channelSignLaw D F L hL).mass (fullMask 2) = 0 := by
  have h := two_axis_fermion_transfer D F L hL (p := 1) h0.ge h1.ge
  have hup := ((channelSignLaw D F L hL).moment_bounds (fullMask 2)).2
  rw [channelSignLaw_transfer] at hup
  have hc : transfer D F L (fullMask 2) = 1 := by linarith [h.1]
  refine ⟨hc, ?_⟩
  have := h.2.1
  rw [h0, h1, hc] at this
  linarith

/-! ## Sharpness of `2p - 1` -/

/-- The sign law on two bits with masses `p, (1-p)/2, (1-p)/2, 0` on `1, e, m, f`. -/
def edgeLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law 2 where
  mass s := if s = zeroMask 2 then p else if s = fullMask 2 then 0 else (1 - p) / 2
  nonneg s := by
    split_ifs
    · exact hp0
    · exact le_refl 0
    · linarith
  total := by
    rw [sum_masks_succ, sum_masks_succ, sum_masks_succ]
    simp [zeroMask, fullMask, funext_iff, Fin.forall_fin_two]
    ring

theorem edgeLaw_moments (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    moment (edgeLaw p hp0 hp1).mass (singletonMask 0) = p ∧
      moment (edgeLaw p hp0 hp1).mass (singletonMask 1) = p ∧
      moment (edgeLaw p hp0 hp1).mass (fullMask 2) = 2 * p - 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold moment
    rw [sum_masks_succ, sum_masks_succ, sum_masks_succ]
    simp [edgeLaw, chi, sign, zeroMask, fullMask, singletonMask, funext_iff, Fin.forall_fin_two,
      Fin.prod_univ_two]
  ring

/-- **The constant `2p - 1` is attained.** For every `0 ≤ p ≤ 1` the multiplier channel of
`edgeLaw p` on the `d = 2` cube is CPTP with visibilities `p, p` and fermion transfer `2p - 1`. -/
theorem two_axis_fermion_sharp (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let D := Cube.balancedCube 2
    CPTP (multiplier D D (edgeLaw p hp0 hp1)) ∧
      transfer D D (multiplier D D (edgeLaw p hp0 hp1)) (singletonMask 0) = p ∧
      transfer D D (multiplier D D (edgeLaw p hp0 hp1)) (singletonMask 1) = p ∧
      transfer D D (multiplier D D (edgeLaw p hp0 hp1)) (fullMask 2) = 2 * p - 1 := by
  intro D
  have hD : WordTraceless D := cube_wordTraceless 2
  obtain ⟨h0, h1, h2⟩ := edgeLaw_moments p hp0 hp1
  refine ⟨multiplier_cptp D D hD _, ?_, ?_, ?_⟩ <;> rw [transfer_multiplier D D hD]
  · exact h0
  · exact h1
  · exact h2

/-- **The fermion word on the `d = 2` cube.** With `W₁₂ = √−1 Γ₀ Γ₁` (`CliffordQ8FusionJoin`), the
fermion transfer is `¼ tr (W₁₂ L(W₁₂))`. -/
theorem transfer_full_cube (L : ChannelMap (Cube.Index 2)) :
    transfer (Cube.balancedCube 2) (Cube.balancedCube 2) L (fullMask 2) =
      (1 / 4 : ℝ) * tr (W₁₂ * L W₁₂) := by
  have hw : word (gen (Cube.balancedCube 2)) (fullMask 2) = Γ 0 * Γ 1 := by
    simp [word, fullMask, Fin.tail]
  have hX : (Γ 0 * Γ 1)ᴴ = -(Γ 0 * Γ 1) := by
    rw [conjTranspose_mul, gen_hermitian, gen_hermitian]
    exact gen_anticomm _ (by decide)
  have hc : (Fintype.card (Cube.Index 2) : ℝ) = 4 := by
    rw [Cube.index_card]; norm_num
  rw [transfer, hw, hX, hc, W₁₂, map_smul, smul_mul_smul_comm, Complex.I_mul_I, map_neg,
    mul_neg]
  simp [tr]

/-- **The `Q₈` fermion-sector join.** On the `d = 2` cube, a CPTP channel with visibility `p > ½`
on both `Γ₀` and `Γ₁` has `¼ tr (W₁₂ L(W₁₂)) ≥ 2p - 1 > 0` on the fermion word `W₁₂ = √−1 Γ₀ Γ₁`,
whose doubled operator is `L₀ L₁` (`pair_word_doubled`), the operator acting as `χ(k)` on the
fusion channels of `ρ ⊗ ρ` (`q8_fusion_join`); at `p = 1` it is exactly `1`. -/
theorem q8_fermion_necessity (L : ChannelMap (Cube.Index 2)) (hL : CPTP L) {p : ℝ}
    (hp : 1 / 2 < p)
    (h0 : p ≤ (1 / 4 : ℝ) * tr (Γ 0 * L (Γ 0)))
    (h1 : p ≤ (1 / 4 : ℝ) * tr (Γ 1 * L (Γ 1))) :
    2 * p - 1 ≤ (1 / 4 : ℝ) * tr (W₁₂ * L W₁₂) ∧ 0 < 2 * p - 1 ∧
      (p = 1 → (1 / 4 : ℝ) * tr (W₁₂ * L W₁₂) = 1) := by
  have hc : (Fintype.card (Cube.Index 2) : ℝ) = 4 := by
    rw [Cube.index_card]; norm_num
  have hs (i : Fin 2) : transfer (Cube.balancedCube 2) (Cube.balancedCube 2) L (singletonMask i) =
      (1 / 4 : ℝ) * tr (Γ i * L (Γ i)) := by
    rw [transfer_single, hc]
    norm_num
  rw [← hs 0] at h0
  rw [← hs 1] at h1
  have h := (two_axis_fermion_transfer _ _ L hL h0 h1).1
  rw [transfer_full_cube] at h
  refine ⟨h, by linarith, fun hp1 => ?_⟩
  subst hp1
  have hu0 := ((channelSignLaw (Cube.balancedCube 2) (Cube.balancedCube 2) L hL).moment_bounds
    (singletonMask (0 : Fin 2))).2
  have hu1 := ((channelSignLaw (Cube.balancedCube 2) (Cube.balancedCube 2) L hL).moment_bounds
    (singletonMask (1 : Fin 2))).2
  rw [channelSignLaw_transfer] at hu0 hu1
  have := (two_axis_fermion_lossless _ _ L hL (by linarith) (by linarith)).1
  rwa [transfer_full_cube] at this

end
end Obelisk.Substrate.CliffordSign
