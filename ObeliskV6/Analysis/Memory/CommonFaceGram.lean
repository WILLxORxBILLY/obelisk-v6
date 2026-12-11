import Mathlib
import ObeliskV6.Forms.CommonFace

/-!
# The orthonormal quotient dictionary for C90: `Gram_q = SᵀS − zzᵀ`

Mathlib, over `ℝ`. Writes out the join that `ObeliskV6.Forms.CommonFace` names as still to build:
the three inputs of the saturation step are stated there in their own coordinates (the quotient
basis of the classes of `e₁, e₂` for `Coord`, the Euclidean coefficient vector of a gate in the
regular triangle for `Face` and `Tangent`). This module gives the dictionary between them and
instantiates `Face.common_face` on two stochastic gates directly from their quotient Gram matrix.

**The dictionary.** A `3 × 3` gate `U` fixing the constants acts on functions modulo constants by
`L = Coord.quot U`, a `2 × 2` matrix written `(a, b, c, d)`. The quadratic form of C90 is
`q(L°) = −det L°` on the traceless part `L° = L − (tr L/2) I`; its polarisation is
`⟪L, M⟫ = (tr(LM) − tr L tr M/2)/2` (`qform`), which does not depend on the basis. The three
transpositions of the states have quotients `Xa = quot (0 1)`, `Xb = quot (0 2)`, `Xc = quot (1 2)`
(`quot_Xa`, `quot_Xb`, `quot_Xc`): unit vectors, `⟪X, X⟫ = 1`, at mutual pairing `−1/2`, summing to
`0` (`Xs_sum`). With `ρ² = 3`, the frame `Xa`, `Et = (Xb − Xc)/ρ`, `J = (1, −2, 2, −1)/ρ` is
`q`-orthonormal of signature `(+, +, −)` (`frame_orthonormal`), and every traceless part decomposes
as `L° = x₁ Xa + x₂ Et + z J` (`decompose`) with
`x₁ = ⟪L, Xa⟫`, `x₂ = ⟪L, Et⟫`, `z = −⟪L, J⟫`.

**Proved.**
* `gram`: `⟪A, B⟫ = x₁(A) x₁(B) + x₂(A) x₂(B) − z(A) z(B)`, i.e. `Gram_q = SᵀS − zzᵀ` with
  `S = [x(A), x(B)]` the Euclidean coefficient vectors and `z = (z(A), z(B))` the skew coordinates.
  `qform_self` identifies `⟪L, L⟫` with the left side of `Coord.q_coords`.
* `normal_Xa`, `normal_Xb`, `normal_Xc`: the pairings with the three transpositions are
  `nᵢ · x` for the unit normals `(1, 0)`, `(−1/2, ρ/2)`, `(−1/2, −ρ/2)` of `Face.common_face`.
  `nrm_eq`: `Coord.nrm L = x₁`, so the face normal coordinate of `Coord` is the first Euclidean
  coordinate.
* `leak_Xa`, `leak_Xb`, `leak_Xc`: for a gate fixing the constants, `⟪quot U, Xᵢ⟫ = −1/2 + ℓᵢ/2`
  with `ℓᵢ = tr(Pᵢ U)` the off-face mass of face `i` (`Coord.normal_is_leak` for all three faces).
  `weight_nonneg`: for a stochastic gate the barycentric weights `1 + 2 nᵢ · x = ℓᵢ` are
  nonnegative, the hypotheses `hx`, `hy` of `Face.common_face`.
* `psd_lift`: `G − gI ⪰ 0` with `G = SᵀS − zzᵀ` gives `SᵀS − gI ⪰ 0` (diagonals and determinant).
* `common_face_of_gram`: **C90's common face from the quotient Gram matrix.** Two stochastic gates
  whose quotient Gram matrix satisfies `Gram_q ⪰ gI`, with `r² = 4g − 1`, `r ≥ 0` and
  `g > (1 − r)²/2`, have a common face `i` with combined off-face mass `ℓᵢ(A) + ℓᵢ(B) ≤ 1 − r`.
  No hypothesis beyond the gates and their Gram matrix is left.
-/

namespace ObeliskV6.Analysis.Memory.CommonFaceGram

open ObeliskV6.Forms.CommonFace

noncomputable section

/-- A `2 × 2` matrix `[[a, b], [c, d]]`, as `Coord.quot` returns it. -/
abbrev Q2 := ℝ × ℝ × ℝ × ℝ

def tr2 (L : Q2) : ℝ := L.1 + L.2.2.2

/-- `tr(LM)`. -/
def trMul (L M : Q2) : ℝ :=
  L.1 * M.1 + L.2.1 * M.2.2.1 + L.2.2.1 * M.2.1 + L.2.2.2 * M.2.2.2

/-- The polarisation of `q(L°) = −det L°`: `⟪L, M⟫ = (tr(LM) − tr L tr M/2)/2`. -/
def qform (L M : Q2) : ℝ := (trMul L M - tr2 L * tr2 M / 2) / 2

/-- The quotients of the three transpositions. -/
def Xa : Q2 := (0, 1, 1, 0)
def Xb : Q2 := (-1, 0, -1, 1)
def Xc : Q2 := (1, -1, 0, -1)

/-- The tangent of face `a`, `(Xb − Xc)/ρ`. -/
def Et (ρ : ℝ) : Q2 := (-2 / ρ, 1 / ρ, -1 / ρ, 2 / ρ)

/-- The skew generator, `q(J) = −1`. -/
def Jq (ρ : ℝ) : Q2 := (1 / ρ, -2 / ρ, 2 / ρ, -1 / ρ)

/-- The Euclidean coordinates and the skew coordinate of a quotient. -/
def x1 (L : Q2) : ℝ := qform L Xa
def x2 (ρ : ℝ) (L : Q2) : ℝ := qform L (Et ρ)
def zc (ρ : ℝ) (L : Q2) : ℝ := -qform L (Jq ρ)

/-! ## 1. The transpositions -/

/-- The transposition `(0 2)` of the states. -/
def swap02 : Coord.M3 ℝ := fun i j =>
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- The transposition `(1 2)` of the states. -/
def swap12 : Coord.M3 ℝ := fun i j =>
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 0) then 1 else 0

theorem quot_Xa : Coord.quot (Coord.swapP : Coord.M3 ℝ) = Xa := Coord.quot_swap

theorem quot_Xb : Coord.quot swap02 = Xb := by
  simp [Coord.quot, swap02, Xb]

theorem quot_Xc : Coord.quot swap12 = Xc := by
  simp [Coord.quot, swap12, Xc]

theorem Xs_sum : (Xa.1 + Xb.1 + Xc.1, Xa.2.1 + Xb.2.1 + Xc.2.1, Xa.2.2.1 + Xb.2.2.1 + Xc.2.2.1,
    Xa.2.2.2 + Xb.2.2.2 + Xc.2.2.2) = ((0, 0, 0, 0) : Q2) := by
  simp [Xa, Xb, Xc]

theorem Xs_unit : qform Xa Xa = 1 ∧ qform Xb Xb = 1 ∧ qform Xc Xc = 1 := by
  simp [qform, trMul, tr2, Xa, Xb, Xc]

theorem Xs_pair : qform Xa Xb = -1 / 2 ∧ qform Xa Xc = -1 / 2 ∧ qform Xb Xc = -1 / 2 := by
  simp [qform, trMul, tr2, Xa, Xb, Xc]

/-! ## 2. The orthonormal frame -/

variable {ρ : ℝ}

theorem Et_eq (hρ : ρ ≠ 0) :
    Et ρ = ((Xb.1 - Xc.1) / ρ, (Xb.2.1 - Xc.2.1) / ρ, (Xb.2.2.1 - Xc.2.2.1) / ρ,
      (Xb.2.2.2 - Xc.2.2.2) / ρ) := by
  simp only [Et, Xb, Xc, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> norm_num

/-- `Xa, Et, J` is `q`-orthonormal of signature `(+, +, −)`. -/
theorem frame_orthonormal (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) :
    qform Xa Xa = 1 ∧ qform (Et ρ) (Et ρ) = 1 ∧ qform (Jq ρ) (Jq ρ) = -1 ∧
      qform Xa (Et ρ) = 0 ∧ qform Xa (Jq ρ) = 0 ∧ qform (Et ρ) (Jq ρ) = 0 := by
  simp only [qform, trMul, tr2, Xa, Et, Jq]
  refine ⟨by norm_num, ?_, ?_, by ring, by ring, by ring⟩
  · field_simp; linear_combination (-2 : ℝ) * hρ3
  · field_simp; linear_combination (4 : ℝ) * hρ3

/-- **The decomposition** `L° = x₁ Xa + x₂ Et + z J`, entry by entry. -/
theorem decompose (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) (L : Q2) :
    L.1 - tr2 L / 2 = x1 L * Xa.1 + x2 ρ L * (Et ρ).1 + zc ρ L * (Jq ρ).1 ∧
    L.2.1 = x1 L * Xa.2.1 + x2 ρ L * (Et ρ).2.1 + zc ρ L * (Jq ρ).2.1 ∧
    L.2.2.1 = x1 L * Xa.2.2.1 + x2 ρ L * (Et ρ).2.2.1 + zc ρ L * (Jq ρ).2.2.1 ∧
    L.2.2.2 - tr2 L / 2 = x1 L * Xa.2.2.2 + x2 ρ L * (Et ρ).2.2.2 + zc ρ L * (Jq ρ).2.2.2 := by
  obtain ⟨a, b, c, d⟩ := L
  simp only [x1, x2, zc, qform, trMul, tr2, Xa, Et, Jq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination (2 * (a - d)) * hρ3
  · field_simp; linear_combination (2 * (b - c)) * hρ3
  · field_simp; linear_combination (2 * (c - b)) * hρ3
  · field_simp; linear_combination (2 * (d - a)) * hρ3

/-! ## 3. `Gram_q = SᵀS − zzᵀ` -/

/-- **The Gram identity.** `⟪A, B⟫ = x₁(A) x₁(B) + x₂(A) x₂(B) − z(A) z(B)`. -/
theorem gram (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) (A B : Q2) :
    qform A B = x1 A * x1 B + x2 ρ A * x2 ρ B - zc ρ A * zc ρ B := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨a', b', c', d'⟩ := B
  simp only [x1, x2, zc, qform, trMul, tr2, Xa, Et, Jq]
  field_simp
  linear_combination (4 * (a * a' - a * d' - a' * d + b * c' - b * b' - c * c' + c * b' + d * d')) * hρ3

/-- `⟪L, L⟫` is the quadratic form of `Coord.q_coords`. -/
theorem qform_self (L : Q2) :
    qform L L = (L.1 - (L.1 + L.2.2.2) / 2) * (L.1 - (L.1 + L.2.2.2) / 2) + L.2.1 * L.2.2.1 := by
  obtain ⟨a, b, c, d⟩ := L
  simp only [qform, trMul, tr2]; ring

/-! ## 4. The face normals -/

theorem normal_Xa (L : Q2) : qform L Xa = 1 * x1 L + 0 * x2 ρ L := by
  simp [x1]

theorem normal_Xb (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) (L : Q2) :
    qform L Xb = -1 / 2 * x1 L + ρ / 2 * x2 ρ L := by
  obtain ⟨a, b, c, d⟩ := L
  simp only [x1, x2, qform, trMul, tr2, Xa, Xb, Et]
  field_simp
  linear_combination (0 : ℝ) * hρ3

theorem normal_Xc (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) (L : Q2) :
    qform L Xc = -1 / 2 * x1 L - ρ / 2 * x2 ρ L := by
  obtain ⟨a, b, c, d⟩ := L
  simp only [x1, x2, qform, trMul, tr2, Xa, Xc, Et]
  field_simp
  linear_combination (0 : ℝ) * hρ3

/-- The normal coordinate of `Coord` is the first Euclidean coordinate. -/
theorem nrm_eq (L : Q2) : Coord.nrm L = x1 L := by
  obtain ⟨a, b, c, d⟩ := L
  simp only [Coord.nrm, x1, qform, trMul, tr2, Xa]; ring

/-! ## 5. Off-face mass of the three faces -/

/-- Off-face mass of the three faces: `ℓ_a = U₀₁ + U₁₀ + U₂₂`, `ℓ_b = U₀₂ + U₂₀ + U₁₁`,
`ℓ_c = U₁₂ + U₂₁ + U₀₀`. -/
def leakA (U : Coord.M3 ℝ) : ℝ := U 0 1 + U 1 0 + U 2 2
def leakB (U : Coord.M3 ℝ) : ℝ := U 0 2 + U 2 0 + U 1 1
def leakC (U : Coord.M3 ℝ) : ℝ := U 1 2 + U 2 1 + U 0 0

theorem leak_Xa (U : Coord.M3 ℝ) (h : Coord.FixesOne U) :
    qform (Coord.quot U) Xa = -1 / 2 + leakA U / 2 := by
  have h2 := h 2
  simp only [qform, trMul, tr2, Coord.quot, Xa, leakA]
  linear_combination (-1 / 2 : ℝ) * h2

theorem leak_Xb (U : Coord.M3 ℝ) (h : Coord.FixesOne U) :
    qform (Coord.quot U) Xb = -1 / 2 + leakB U / 2 := by
  have h0 := h 0
  simp only [qform, trMul, tr2, Coord.quot, Xb, leakB]
  linear_combination (-1 / 2 : ℝ) * h0

theorem leak_Xc (U : Coord.M3 ℝ) (h : Coord.FixesOne U) :
    qform (Coord.quot U) Xc = -1 / 2 + leakC U / 2 := by
  have h1 := h 1
  simp only [qform, trMul, tr2, Coord.quot, Xc, leakC]
  linear_combination (-1 / 2 : ℝ) * h1

/-- A stochastic gate: nonnegative entries, rows summing to `1`. -/
def Stochastic (U : Coord.M3 ℝ) : Prop :=
  (∀ i j, i < 3 → j < 3 → 0 ≤ U i j) ∧ Coord.FixesOne U

/-- **The barycentric weights are nonnegative**: `1 + 2 nᵢ · x = ℓᵢ ≥ 0` for the three faces, in
the form of the hypotheses of `Face.common_face`. -/
theorem weight_nonneg (hρ : ρ ≠ 0) (hρ3 : ρ * ρ = 3) (U : Coord.M3 ℝ) (hU : Stochastic U) :
    ∀ i : Nat, i < 3 → 0 ≤ 1 + 2 * ((if i = 0 then -1/2 else if i = 1 then -1/2 else 1) *
      x1 (Coord.quot U) + (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) *
      x2 ρ (Coord.quot U)) := by
  obtain ⟨hnn, h1⟩ := hU
  intro i hi
  have nn : ∀ i j, i < 3 → j < 3 → 0 ≤ U i j := hnn
  interval_cases i
  · have := normal_Xb hρ hρ3 (Coord.quot U)
    rw [leak_Xb U h1] at this
    simp only [ite_true]
    have : 0 ≤ leakB U := by
      unfold leakB; linarith [nn 0 2 (by decide) (by decide), nn 2 0 (by decide) (by decide),
        nn 1 1 (by decide) (by decide)]
    linarith
  · have := normal_Xc hρ hρ3 (Coord.quot U)
    rw [leak_Xc U h1] at this
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
    have : 0 ≤ leakC U := by
      unfold leakC; linarith [nn 1 2 (by decide) (by decide), nn 2 1 (by decide) (by decide),
        nn 0 0 (by decide) (by decide)]
    linarith
  · have := normal_Xa (ρ := ρ) (Coord.quot U)
    rw [leak_Xa U h1] at this
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false]
    have : 0 ≤ leakA U := by
      unfold leakA; linarith [nn 0 1 (by decide) (by decide), nn 1 0 (by decide) (by decide),
        nn 2 2 (by decide) (by decide)]
    linarith

/-! ## 6. From `Gram_q ⪰ gI` to `SᵀS ⪰ gI` -/

/-- `G − gI ⪰ 0` with `G = SᵀS − zzᵀ` gives `SᵀS − gI ⪰ 0`: adding the rank-one `zzᵀ` keeps the
diagonals and the determinant nonnegative. `p₁₁, p₁₂, p₂₂` are the entries of `SᵀS`. -/
theorem psd_lift (g p11 p12 p22 z1 z2 : ℝ) (hA : 0 ≤ p11 - z1 * z1 - g)
    (hD : 0 ≤ p22 - z2 * z2 - g)
    (hdet : 0 ≤ (p11 - z1 * z1 - g) * (p22 - z2 * z2 - g) - (p12 - z1 * z2) * (p12 - z1 * z2)) :
    0 ≤ p11 - g ∧ 0 ≤ p22 - g ∧ 0 ≤ (p11 - g) * (p22 - g) - p12 * p12 := by
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hq := Face.psd_form (p11 - z1 * z1 - g) (-(p12 - z1 * z2)) (p22 - z2 * z2 - g) z2 z1 hA hD
    (by linarith)
  nlinarith

/-! ## 7. The common face from the quotient Gram matrix -/

/-- **C90's common face from the quotient Gram matrix.** Two stochastic gates whose quotient Gram
matrix `Gram_q = [[⟪A, A⟫, ⟪A, B⟫], [⟪A, B⟫, ⟪B, B⟫]]` satisfies `Gram_q ⪰ gI`, with `r² = 4g − 1`,
`r ≥ 0` and `g > (1 − r)²/2`, have a common face: for one of the three transpositions the
combined off-face mass is at most `1 − r`. -/
theorem common_face_of_gram (ρ g r : ℝ) (hρ : 0 < ρ) (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r)
    (hr2 : r * r = 4 * g - 1) (hthr : (1 - r) * (1 - r) / 2 < g)
    (UA UB : Coord.M3 ℝ) (hA : Stochastic UA) (hB : Stochastic UB)
    (h11 : 0 ≤ qform (Coord.quot UA) (Coord.quot UA) - g)
    (h22 : 0 ≤ qform (Coord.quot UB) (Coord.quot UB) - g)
    (hdet : 0 ≤ (qform (Coord.quot UA) (Coord.quot UA) - g) *
        (qform (Coord.quot UB) (Coord.quot UB) - g) -
        qform (Coord.quot UA) (Coord.quot UB) * qform (Coord.quot UA) (Coord.quot UB)) :
    leakA UA + leakA UB ≤ 1 - r ∨ leakB UA + leakB UB ≤ 1 - r ∨ leakC UA + leakC UB ≤ 1 - r := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set LA := Coord.quot UA
  set LB := Coord.quot UB
  rw [gram hρ0 hρ3 LA LA] at h11
  rw [gram hρ0 hρ3 LB LB] at h22
  rw [gram hρ0 hρ3 LA LA, gram hρ0 hρ3 LB LB, gram hρ0 hρ3 LA LB] at hdet
  obtain ⟨s11, s22, sdet⟩ := psd_lift g (x1 LA * x1 LA + x2 ρ LA * x2 ρ LA)
    (x1 LA * x1 LB + x2 ρ LA * x2 ρ LB) (x1 LB * x1 LB + x2 ρ LB * x2 ρ LB) (zc ρ LA) (zc ρ LB)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨i, hi, hface⟩ := Face.common_face ρ g r (x1 LA) (x2 ρ LA) (x1 LB) (x2 ρ LB) hρ3 hr hr2
    hthr (weight_nonneg hρ0 hρ3 UA hA) (weight_nonneg hρ0 hρ3 UB hB) s11 s22 sdet
  have nA := normal_Xa (ρ := ρ) LA; have nB := normal_Xa (ρ := ρ) LB
  have bA := normal_Xb hρ0 hρ3 LA; have bB := normal_Xb hρ0 hρ3 LB
  have cA := normal_Xc hρ0 hρ3 LA; have cB := normal_Xc hρ0 hρ3 LB
  rw [leak_Xa UA hA.2] at nA; rw [leak_Xa UB hB.2] at nB
  rw [leak_Xb UA hA.2] at bA; rw [leak_Xb UB hB.2] at bB
  rw [leak_Xc UA hA.2] at cA; rw [leak_Xc UB hB.2] at cB
  interval_cases i
  · right; left
    simp only [ite_true] at hface
    linarith
  · right; right
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true] at hface
    linarith
  · left
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false] at hface
    linarith

end

end ObeliskV6.Analysis.Memory.CommonFaceGram
