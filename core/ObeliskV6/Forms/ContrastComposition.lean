import ObeliskV6.Forms.PencilInvariant

/-!
# Two-step contrasts are fixed by one-step contrasts: `C_UV = C_U C₀⁻¹ C_V`

Lean core only, over any field of characteristic `0` (`Lean.Grind.Field`, the `2 × 2` matrices of
`Forms.PencilInvariant`). Branch-gaps item 103 (the BM-013
closure identity). A three-state model has preparation differences `F` (two rows, the `+X − −X` and
`+Z − −Z` preparation laws, each summing to zero), gates `T` (`3 × 3`, rows all summing to one) and
responses `Q` (`3 × 2`). The contrast of a gate is the `2 × 2` matrix `C_T = F T Q`; the identity
contrast is `C₀ = F Q`. No stationarity, reversibility or nonnegativity is used: only that the rows
of `F` sum to zero and the rows of every gate have one common sum.

**Proved.**
* `contrast_factor`, `contrast_one`: `C_T = Φ B_T Y` and `C₀ = Φ Y`, where `Φ`, `Y` are `F` and `Q`
  in the basis `(1, −1, 0)`, `(0, 1, −1)` of zero-sum rows and `B_T` is the matrix of `v ↦ vT` on
  zero-sum rows (two contrast directions in three states leave only the constant direction, which
  the gates preserve).
* `blk_mul`: `B_{UV} = B_U B_V`.
* `composition`: **`det C₀ · C_{UV} = C_U · adj C₀ · C_V`**, inverse-free.
* `composition_inv`: over a field, when `det C₀ ≠ 0`, `C_{UV} = C_U C₀⁻¹ C_V` (`C₀⁻¹ = adj C₀ / det C₀`),
  and likewise `C_{VU} = C_V C₀⁻¹ C_U`: the two-step tables of a three-state model are fixed by its
  one-step contrasts.
-/

namespace ObeliskV6.Forms.ContrastComposition

open ObeliskV6.Forms.PencilInvariant

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- `3 × 3` matrices (and `2 × 3`, `3 × 2` blocks) as functions on indices `0, 1, 2`. -/
abbrev N3 (K : Type) := Nat → Nat → K

def mul3 (A B : N3 K) : N3 K := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- The contrast `C_T = F T Q`. -/
def contrast (F T Q : N3 K) : M K :=
  let e : Nat → Nat → K := fun i c => mul3 (mul3 F T) Q i c
  ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩

/-- The identity contrast `C₀ = F Q`. -/
def contrast0 (F Q : N3 K) : M K := ⟨mul3 F Q 0 0, mul3 F Q 0 1, mul3 F Q 1 0, mul3 F Q 1 1⟩

/-- The gate on zero-sum rows, in the basis `(1, −1, 0)`, `(0, 1, −1)`. -/
def blk (T : N3 K) : M K :=
  ⟨T 0 0 - T 1 0, T 0 0 + T 0 1 - T 1 0 - T 1 1, T 1 0 - T 2 0, T 1 0 + T 1 1 - T 2 0 - T 2 1⟩

/-- The preparation differences in that basis. -/
def phi (F : N3 K) : M K := ⟨F 0 0, F 0 0 + F 0 1, F 1 0, F 1 0 + F 1 1⟩

/-- The responses of the basis rows. -/
def ymat (Q : N3 K) : M K := ⟨Q 0 0 - Q 1 0, Q 0 1 - Q 1 1, Q 1 0 - Q 2 0, Q 1 1 - Q 2 1⟩

/-- Rows of `F` sum to zero. -/
def ZeroRows (F : N3 K) : Prop := ∀ i, F i 0 + F i 1 + F i 2 = 0

/-- All rows of `T` have the common sum `s`. -/
def RowSum (T : N3 K) (s : K) : Prop := ∀ j, T j 0 + T j 1 + T j 2 = s

theorem contrast_one (F Q : N3 K) (hF : ZeroRows F) :
    contrast0 F Q = mul (phi F) (ymat Q) := by
  have h0 := hF 0; have h1 := hF 1
  simp only [contrast0, mul3, mul, phi, ymat, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem contrast_factor (F T Q : N3 K) (s : K) (hF : ZeroRows F) (hT : RowSum T s) :
    contrast F T Q = mul (phi F) (mul (blk T) (ymat Q)) := by
  have h0 := hF 0; have h1 := hF 1
  have t0 := hT 0; have t1 := hT 1; have t2 := hT 2
  simp only [contrast, mul3, mul, phi, ymat, blk, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem rowSum_mul (U V : N3 K) (s t : K) (hU : RowSum U s) (hV : RowSum V t) :
    RowSum (mul3 U V) (s * t) := by
  intro j
  have u := hU j; have v0 := hV 0; have v1 := hV 1; have v2 := hV 2
  simp only [mul3]; grind

theorem blk_mul (U V : N3 K) (s t : K) (hU : RowSum U s) (hV : RowSum V t) :
    blk (mul3 U V) = mul (blk U) (blk V) := by
  have u0 := hU 0; have u1 := hU 1; have u2 := hU 2
  have v0 := hV 0; have v1 := hV 1; have v2 := hV 2
  simp only [blk, mul3, mul, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## `2 × 2` algebra -/

omit [Lean.Grind.IsCharP K 0] in
theorem mul_assoc' (A B C : M K) : mul (mul A B) C = mul A (mul B C) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B; obtain ⟨i, j, k, l⟩ := C
  simp only [mul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem adj_mul (A B : M K) : adj (mul A B) = mul (adj B) (adj A) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [adj, mul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem mul_adj (A : M K) : mul A (adj A) = smul (det A) one := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [adj, mul, smul, det, one, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem adj_mul_self (A : M K) : mul (adj A) A = smul (det A) one := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [adj, mul, smul, det, one, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem mul_smul_one (k : K) (A : M K) : mul (smul k one) A = smul k A := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [mul, smul, one, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem mul_smul (k : K) (A B : M K) : mul A (smul k B) = smul k (mul A B) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [mul, smul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
theorem smul_smul' (k l : K) (A : M K) : smul k (smul l A) = smul (k * l) A := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [smul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `(Φ X Y) adj(Φ Y) (Φ W Y) = det(Φ Y) · Φ X W Y`. -/
theorem sandwich (P X W Y : M K) :
    mul (mul (mul P (mul X Y)) (adj (mul P Y))) (mul P (mul W Y)) =
      smul (det (mul P Y)) (mul P (mul (mul X W) Y)) := by
  rw [adj_mul]
  -- `Y adj Y = det Y`, `adj P P = det P`
  have e1 : mul (mul (mul P (mul X Y)) (mul (adj Y) (adj P))) (mul P (mul W Y)) =
      mul P (mul X (mul (mul Y (adj Y)) (mul (mul (adj P) P) (mul W Y)))) := by
    simp only [mul_assoc']
  rw [e1, mul_adj, adj_mul_self, mul_smul_one, mul_smul_one]
  simp only [mul_smul, smul_smul']
  rw [det_mul, ← mul_assoc' X W Y]
  obtain ⟨a, b, c, d⟩ := (mul P (mul (mul X W) Y))
  simp only [smul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The composition law, inverse-free**: `det C₀ · C_{UV} = C_U · adj C₀ · C_V`. -/
theorem composition (F U V Q : N3 K) (s t : K) (hF : ZeroRows F) (hU : RowSum U s)
    (hV : RowSum V t) :
    smul (det (contrast0 F Q)) (contrast F (mul3 U V) Q) =
      mul (mul (contrast F U Q) (adj (contrast0 F Q))) (contrast F V Q) := by
  rw [contrast_factor F (mul3 U V) Q (s * t) hF (rowSum_mul U V s t hU hV),
    contrast_factor F U Q s hF hU, contrast_factor F V Q t hF hV, contrast_one F Q hF,
    blk_mul U V s t hU hV, sandwich]

/-- `C₀⁻¹ = adj C₀ / det C₀`. -/
def inv0 (C : M K) : M K := smul (1 / det C) (adj C)

/-- **The composition law over a field**: `C_{UV} = C_U C₀⁻¹ C_V` when `det C₀ ≠ 0`. -/
theorem composition_inv (F U V Q : N3 K) (s t : K)
    (hF : ZeroRows F) (hU : RowSum U s) (hV : RowSum V t) (h0 : det (contrast0 F Q) ≠ 0) :
    contrast F (mul3 U V) Q = mul (mul (contrast F U Q) (inv0 (contrast0 F Q))) (contrast F V Q) := by
  have hc := composition F U V Q s t hF hU hV
  have e : mul (mul (contrast F U Q) (inv0 (contrast0 F Q))) (contrast F V Q) =
      smul (1 / det (contrast0 F Q)) (mul (mul (contrast F U Q) (adj (contrast0 F Q)))
        (contrast F V Q)) := by
    simp only [inv0]
    obtain ⟨a, b, c, d⟩ := contrast F U Q; obtain ⟨e, f, g, h⟩ := adj (contrast0 F Q)
    obtain ⟨i, j, k, l⟩ := contrast F V Q
    simp only [mul, smul, M.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  rw [e, ← hc, smul_smul']
  obtain ⟨a, b, c, d⟩ := contrast F (mul3 U V) Q
  simp only [smul, M.mk.injEq]
  have : 1 / det (contrast0 F Q) * det (contrast0 F Q) = 1 := by
    have := h0; grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Forms.ContrastComposition
