import ObeliskV6.Bridges.ConeField

/-!
# Join: transposed congruences carry the same `ConeField` scale law, and flip `J₋`'s halves

Lean core only, over `ℚ` and the Gaussian rationals (`Forms.Gauss`). Settles the `ConeField`
congruence choice from the forced-or-chosen audit (`ConeField` joins neighbouring cells by
`Q ↦ g Q g†`; determinant-preserving linear maps of Hermitian `2 × 2` forms up to positive scale
also include transposed congruences `Q ↦ g Qᵀ g†`).

**Forced:** Weyl scale integrability holds unchanged across the full graded group
`GL(2, ℚ(i)) ⋊ ℤ/2` of congruences and transposed congruences, and fixing `J₋` per cell selects
`Q ↦ g Q g†` because `transpose` swaps the `−i` and `+i` halves of `J₋`.

**1. Transpose is the `y ↦ −y` reflection, in the proper-Lorentz coset of spatial parity `adjM`.**
* `isHerm_transpose`, `det_transpose`, `transpose_herm`: `transpose Q` keeps Hermitian forms
  Hermitian, fixes `det Q`, and maps `herm t x y z ↦ herm t x (−y) z`.
* `transpose_eq_lorentz_adj`: **`transpose Q = Yc · adjM Q · Yc†` for every `2 × 2` matrix `Q`.**
  So transposed congruences `g Qᵀ g† = (g Yc) (adjM Q) (g Yc)†` form the exact same improper
  Lorentz coset as spatial-parity congruences.

**2. `ConeField`'s scale holonomy and Weyl integrability hold unchanged on the graded group.**
* `GradedJoin := MC × Bool`, acting by `joinGraded (g, false) Q = g Q g†` and
  `joinGraded (g, true) Q = g Qᵀ g†`, with group product
  `mulGraded (g, false) (h, δ) = (g h, δ)`, `mulGraded (g, true) (h, δ) = (g h̄, ¬δ)`
  (`joinGraded_mul`), where `conjM` is entrywise complex conjugation.
* `scale_conjM`, `scaleGraded_mul`, `joinGraded_det`: `scale (conjM h) = scale h`, so the graded
  scale `scaleGraded (g, ε) = scale g = |det g|²` is multiplicative across both cosets and
  `det (joinGraded u Q) = scaleGraded u · det Q`.
* `graded_joins_integrable`: **Weyl's scale integrability on the grid (`Flat ↔ ∃ Ω, Potential`)
  holds verbatim for arbitrary invertible graded joins (congruences and transposed congruences
  mixed freely along links).**

**3. What rules out `transpose` when `J₋` is fixed per cell (`transpose_swaps_halves`).**
* `transpose_swaps_halves`: for all `2 × 2` matrices `P, Q`,
  `pairM (transpose P) (transpose Q) = − transpose (dualPair P Q)` and
  `dualPair (transpose P) (transpose Q) = − transpose (pairM P Q)`.
  While `g Q g†` preserves each half of `J₋` (`SpinorTwoForms.pair_lorentz`, `dual_lorentz`),
  `transpose` exchanges the `−i` half (`pairM`, `Φ₋`) with the `+i` half (`dualPair`, `Φ₊`),
  reversing `J₋ ↦ −J₋`. Fixing `J₋` per cell therefore selects `ε = false` (`g Q g†`).
-/

namespace ObeliskV6.Bridges.ConeFieldTranspose

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone
open ObeliskV6.Bridges.SpinorTwoForms
open ObeliskV6.Bridges.ConeField

/-! ## 1. Matrix transpose, entrywise conjugation, and the parity coset -/

/-- Matrix transpose `[[a, b], [c, d]]ᵀ = [[a, c], [b, d]]`. -/
def transpose (M : MC) : MC := ⟨M.a, M.c, M.b, M.d⟩

/-- Entrywise complex conjugation `M̄`. -/
def conjM (M : MC) : MC := ⟨conj M.a, conj M.b, conj M.c, conj M.d⟩

theorem transpose_involutive (M : MC) : transpose (transpose M) = M := by
  cases M; rfl

theorem conjM_involutive (M : MC) : conjM (conjM M) = M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [conjM, GQ.conj_conj]

theorem dagger_eq_transpose_conjM (M : MC) : dagger M = transpose (conjM M) := by
  cases M; rfl

theorem transpose_mul (A B : MC) : transpose (A.mul B) = (transpose B).mul (transpose A) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [transpose, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conjM_mul (A B : MC) : conjM (A.mul B) = (conjM A).mul (conjM B) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [conjM, M2.mul, GQ.conj_add, GQ.conj_mul]

theorem transpose_dagger (M : MC) : transpose (dagger M) = conjM M := by
  cases M; rfl

theorem dagger_conjM (M : MC) : dagger (conjM M) = transpose M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [dagger, conjM, transpose, GQ.conj_conj]

/-- `transpose` preserves Hermitianness. -/
theorem isHerm_transpose (Q : MC) : IsHerm (transpose Q) ↔ IsHerm Q := by
  rw [isHerm_iff, isHerm_iff]
  obtain ⟨a, b, c, d⟩ := Q
  simp only [transpose, dagger, M2.mk.injEq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h3, h2, h4⟩

/-- `transpose` preserves `det`. -/
theorem det_transpose (Q : MC) : detM (transpose Q) = detM Q := by
  obtain ⟨a, b, c, d⟩ := Q
  simp only [detM, transpose]; grind

/-- On `herm t x y z`, `transpose` is the improper reflection `y ↦ −y`. -/
theorem transpose_herm (t x y z : Rat) : transpose (herm t x y z) = herm t x (-y) z := by
  simp only [transpose, herm, M2.mk.injEq, true_and, and_true]
  ext <;> simp <;> grind

/-- **`transpose Q = Yc · adjM Q · Yc†`:** `transpose` lies in the proper-Lorentz coset of `adjM`. -/
theorem transpose_eq_lorentz_adj (Q : MC) : transpose Q = lorentz Yc (adjM Q) := by
  obtain ⟨a, b, c, d⟩ := Q
  have := GQ.I_sq
  simp only [transpose, lorentz, Yc, adjM, dagger, M2.mul, M2.mk.injEq]
  have h0 : conj (0 : GQ) = 0 := by ext <;> simp
  have hI_conj : conj I = -I := by ext <;> simp [I]
  have hnI_conj : conj (-I) = I := by ext <;> simp [I]
  rw [h0, hI_conj, hnI_conj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 2. Graded congruences `GL(2, ℚ(i)) ⋊ ℤ/2` and Weyl integrability -/

/-- A join with an optional transpose (`false` = `g Q g†`, `true` = `g Qᵀ g†`). -/
abbrev GradedJoin := MC × Bool

/-- Action of a graded join on `2 × 2` matrices. -/
def joinGraded (u : GradedJoin) (Q : MC) : MC :=
  lorentz u.1 (if u.2 then transpose Q else Q)

/-- Semidirect product `(g, ε) · (h, δ)` matching composition of `joinGraded`. -/
def mulGraded (u v : GradedJoin) : GradedJoin :=
  (u.1.mul (if u.2 then conjM v.1 else v.1), xor u.2 v.2)

/-- Scale of a graded join (`|det g|²`, independent of the transpose bit). -/
def scaleGraded (u : GradedJoin) : Rat := scale u.1

theorem transpose_lorentz (h Q : MC) :
    transpose (lorentz h Q) = lorentz (conjM h) (transpose Q) := by
  obtain ⟨a, b, c, d⟩ := h; obtain ⟨p, q, r, s⟩ := Q
  simp only [lorentz, transpose, dagger, conjM, M2.mul, GQ.conj_conj, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `joinGraded` is a group action under `mulGraded`. -/
theorem joinGraded_mul (u v : GradedJoin) (Q : MC) :
    joinGraded (mulGraded u v) Q = joinGraded u (joinGraded v Q) := by
  obtain ⟨g, ε⟩ := u; obtain ⟨h, δ⟩ := v
  cases ε <;> cases δ <;> simp only [joinGraded, mulGraded, Bool.xor_false, Bool.xor_true,
    Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true]
  · exact lorentz_comp g h Q
  · exact lorentz_comp g h (transpose Q)
  · rw [lorentz_comp, transpose_lorentz]
  · rw [lorentz_comp, transpose_lorentz, transpose_involutive]

/-- `joinGraded` preserves Hermitianness across both cosets. -/
theorem joinGraded_herm (u : GradedJoin) (Q : MC) (hQ : IsHerm Q) :
    IsHerm (joinGraded u Q) := by
  obtain ⟨g, ε⟩ := u
  cases ε
  · exact lorentz_herm g Q hQ
  · exact lorentz_herm g (transpose Q) ((isHerm_transpose Q).mpr hQ)

/-- Entrywise conjugation preserves `scale` (`|det h̄|² = |det h|²`). -/
theorem scale_conjM (h : MC) : scale (conjM h) = scale h := by
  obtain ⟨a, b, c, d⟩ := h
  have hdet : detM (conjM ⟨a, b, c, d⟩) = conj (detM ⟨a, b, c, d⟩) := by
    simp only [detM, conjM]; ext <;> simp <;> grind
  simp only [scale]
  rw [hdet]
  generalize detM ⟨a, b, c, d⟩ = z
  obtain ⟨zr, zi⟩ := z
  simp only [GQ.normSq, conj]; grind

/-- `scaleGraded` is a multiplicative homomorphism on `GradedJoin`. -/
theorem scaleGraded_mul (u v : GradedJoin) :
    scaleGraded (mulGraded u v) = scaleGraded u * scaleGraded v := by
  obtain ⟨g, ε⟩ := u; obtain ⟨h, δ⟩ := v
  cases ε <;> simp only [scaleGraded, mulGraded, ite_true, ite_false, Bool.false_eq_true,
    scale_mul, scale_conjM]

/-- Both `g Q g†` and `g Qᵀ g†` multiply `det Q` by `scale g = |det g|²`. -/
theorem joinGraded_det (u : GradedJoin) (Q : MC) :
    detM (joinGraded u Q) = rq (scaleGraded u) * detM Q := by
  obtain ⟨g, ε⟩ := u
  cases ε <;> simp only [joinGraded, scaleGraded, ite_true, ite_false, Bool.false_eq_true,
    join_det, det_transpose]

/-- **Weyl integrability holds verbatim for graded joins (allowing transposed congruences).** -/
theorem graded_joins_integrable (uA uB : Nat → Nat → GradedJoin)
    (ha : ∀ x y, detM (uA x y).1 ≠ 0) (hb : ∀ x y, detM (uB x y).1 ≠ 0) :
    Flat (fun x y => scaleGraded (uA x y)) (fun x y => scaleGraded (uB x y)) ↔
      ∃ Ω, Potential (fun x y => scaleGraded (uA x y)) (fun x y => scaleGraded (uB x y)) Ω :=
  joins_integrable (fun x y => (uA x y).1) (fun x y => (uB x y).1) ha hb

/-! ## 3. Why fixing `J₋` per cell rules out `transpose` -/

/-- **Transpose exchanges the `−i` half (`pairM`) and the `+i` half (`dualPair`) of `J₋`.** -/
theorem transpose_swaps_halves (P Q : MC) :
    pairM (transpose P) (transpose Q) = (transpose (dualPair P Q)).neg ∧
      dualPair (transpose P) (transpose Q) = (transpose (pairM P Q)).neg := by
  obtain ⟨a, b, c, d⟩ := P; obtain ⟨e, f, g, h⟩ := Q
  simp only [pairM, dualPair, subM, adjM, transpose, M2.mul, M2.neg, M2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

end ObeliskV6.Bridges.ConeFieldTranspose
