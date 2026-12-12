import ObeliskV6.Forms.HarmonicQuadruple
import ObeliskV6.Bridges.SpinBoundary

/-!
# Join: the `n = 3` rung's anticommuting generators need `4 × 4`

Lean core only. Joins `Forms.HarmonicQuadruple` (the signed words `±XᵃZᵇ` of two anticommuting
involutions on `ℚ²`, the dihedral group of order 8) with `Bridges.SpinBoundary` (the sign of the
square). The `n = 3` rung of `Bridges.Ladder` asks for three pairwise anticommuting involutions.

* `traceless_of_anticommute`: an involution anticommuting with another `2 × 2` involution is
  traceless.
* `gram_det`: for traceless `A, B, C` with coefficient rows `(a, b, c)`, the Gram matrix of
  `½(AB + BA)` has determinant `−¼ (det M)²` (`M` the `3 × 3` matrix of coefficients): the form
  `a² + bc` on traceless matrices has signature `(2, 1)`.
* `no_three_in_two`: **no three pairwise anticommuting involutions in `M₂(ℚ)`** — they would be
  orthonormal for that form, with Gram determinant `1 > 0`.
* `three_in_four`: in `M₄(ℤ)`, `A = Z ⊗ 1`, `B = X ⊗ 1`, `C = XZ ⊗ XZ` are pairwise
  anticommuting involutions.
* `signed_words`: their signed words `±AᵃBᵇCᶜ` are sixteen distinct matrices closed under
  product; `ABC` squares to `−1` and is central (`abc_central`), so the centre contains
  `{±1, ±ABC} ≅ ℤ/4`.
-/

namespace ObeliskV6.Bridges.ThreeAnticommuting

open ObeliskV6.Forms.HarmonicQuadruple

/-! ## No three in `M₂(ℚ)` -/

def add2 (M N : M2 Rat) : M2 Rat := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

/-- `A` and `B` anticommute. -/
def Anti (A B : M2 Rat) : Prop := add2 (A.mul B) (B.mul A) = ⟨0, 0, 0, 0⟩

/-- `A² = 1`. -/
def Inv (A : M2 Rat) : Prop := A.mul A = M2.one

theorem traceless_of_anticommute (A B : M2 Rat) (hB : Inv B) (h : Anti A B) : A.a + A.d = 0 := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨p, q, r, s⟩ := B
  simp only [Inv, Anti, add2, M2.mul, M2.one, M2.mk.injEq] at hB h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := hB
  -- `tr A = tr (B A B) = − tr A`
  have e : (a + d) * (p * s - q * r) = 0 := by grobner
  have hdet : (p * s - q * r) * (p * s - q * r) = 1 := by grobner
  have hne : p * s - q * r ≠ 0 := by intro h0; rw [h0] at hdet; simp at hdet
  rcases Rat.mul_eq_zero.mp e with h | h
  · exact h
  · exact absurd h hne

/-- The symmetric form on traceless matrices `[[a, b], [c, −a]]`: `½(AB + BA) = ⟨A, B⟩ · 1`. -/
def form (a b c a' b' c' : Rat) : Rat := a * a' + (b * c' + c * b') / 2

/-- The determinant of a `3 × 3` matrix by rows. -/
def det3 (a b c a' b' c' a'' b'' c'' : Rat) : Rat :=
  a * (b' * c'' - c' * b'') - b * (a' * c'' - c' * a'') + c * (a' * b'' - b' * a'')

/-- **The form has signature `(2, 1)`**: Gram determinant `−¼ (det M)²`. -/
theorem gram_det (a b c a' b' c' a'' b'' c'' : Rat) :
    det3 (form a b c a b c) (form a b c a' b' c') (form a b c a'' b'' c'')
      (form a' b' c' a b c) (form a' b' c' a' b' c') (form a' b' c' a'' b'' c'')
      (form a'' b'' c'' a b c) (form a'' b'' c'' a' b' c') (form a'' b'' c'' a'' b'' c'') =
      -(det3 a b c a' b' c' a'' b'' c'' * det3 a b c a' b' c' a'' b'' c'') / 4 := by
  simp only [det3, form]; grobner

theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

/-- On traceless matrices, anticommutation and squares are read by the form. -/
theorem anti_form (a b c a' b' c' : Rat) :
    Anti ⟨a, b, c, -a⟩ ⟨a', b', c', -a'⟩ ↔ form a b c a' b' c' = 0 := by
  simp only [Anti, add2, M2.mul, M2.mk.injEq, form]
  constructor
  · rintro ⟨h1, -, -, -⟩; grind
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem inv_form (a b c : Rat) : Inv ⟨a, b, c, -a⟩ ↔ form a b c a b c = 1 := by
  simp only [Inv, M2.mul, M2.one, M2.mk.injEq, form]
  constructor
  · rintro ⟨h1, -, -, -⟩; grind
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **No three pairwise anticommuting involutions in `M₂(ℚ)`.** -/
theorem no_three_in_two (A B C : M2 Rat) (hA : Inv A) (hB : Inv B) (hC : Inv C)
    (hAB : Anti A B) (hAC : Anti A C) (hBC : Anti B C) : False := by
  have anti_symm : ∀ X Y : M2 Rat, Anti X Y → Anti Y X := by
    intro X Y h
    simp only [Anti, add2, M2.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have tA := traceless_of_anticommute A B hB hAB
  have tB := traceless_of_anticommute B C hC hBC
  have tC := traceless_of_anticommute C A hA (anti_symm A C hAC)
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨a', b', c', d'⟩ := B
  obtain ⟨a'', b'', c'', d''⟩ := C
  simp only at tA tB tC
  obtain rfl : d = -a := by grind
  obtain rfl : d' = -a' := by grind
  obtain rfl : d'' = -a'' := by grind
  rw [inv_form] at hA hB hC
  rw [anti_form] at hAB hAC hBC
  have g := gram_det a b c a' b' c' a'' b'' c''
  have s1 : form a' b' c' a b c = 0 := by simp only [form] at hAB ⊢; grind
  have s2 : form a'' b'' c'' a b c = 0 := by simp only [form] at hAC ⊢; grind
  have s3 : form a'' b'' c'' a' b' c' = 0 := by simp only [form] at hBC ⊢; grind
  rw [hA, hB, hC, hAB, hAC, hBC, s1, s2, s3] at g
  generalize det3 a b c a' b' c' a'' b'' c'' = D at g
  simp only [det3] at g
  have := sq_nn D
  grind

/-! ## Three in `M₄(ℤ)` -/

/-- A `4 × 4` integer matrix as a function. -/
abbrev M4 := Fin 4 → Fin 4 → Int

def mul4 (M N : M4) : M4 := fun i j => M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j

def one4 : M4 := fun i j => if i = j then 1 else 0

def neg4 (M : M4) : M4 := fun i j => - M i j

/-- `P ⊗ Q` for `2 × 2` integer matrices (index `2i + k`). -/
def kron (P Q : M2 Int) : M4 := fun r s =>
  let e : M2 Int → Nat → Nat → Int := fun M i j =>
    if i = 0 then (if j = 0 then M.a else M.b) else (if j = 0 then M.c else M.d)
  e P (r.val / 2) (s.val / 2) * e Q (r.val % 2) (s.val % 2)

def A4 : M4 := kron Z M2.one
def B4 : M4 := kron X M2.one
def C4 : M4 := kron (X.mul Z) (X.mul Z)

def eq4 (M N : M4) : Bool := decide (∀ i j, M i j = N i j)

/-- **Three pairwise anticommuting involutions in `M₄(ℤ)`.** -/
theorem three_in_four :
    eq4 (mul4 A4 A4) one4 ∧ eq4 (mul4 B4 B4) one4 ∧ eq4 (mul4 C4 C4) one4 ∧
      eq4 (mul4 A4 B4) (neg4 (mul4 B4 A4)) ∧ eq4 (mul4 A4 C4) (neg4 (mul4 C4 A4)) ∧
      eq4 (mul4 B4 C4) (neg4 (mul4 C4 B4)) := by decide

/-- The signed word `(−1)ˢ AᵃBᵇCᶜ`. -/
def word (s a b c : Bool) : M4 :=
  let m := mul4 (mul4 (if a then A4 else one4) (if b then B4 else one4)) (if c then C4 else one4)
  if s then neg4 m else m

def bools : List Bool := [false, true]

def allWords4 : List (Bool × Bool × Bool × Bool) :=
  bools.flatMap fun s => bools.flatMap fun a => bools.flatMap fun b => bools.map fun c => (s, a, b, c)

def W (t : Bool × Bool × Bool × Bool) : M4 := word t.1 t.2.1 t.2.2.1 t.2.2.2

/-- **Sixteen distinct signed words, closed under product.** -/
theorem signed_words :
    allWords4.length = 16 ∧
      allWords4.all (fun t => allWords4.all fun t' => (eq4 (W t) (W t')) == (t == t')) = true ∧
      allWords4.all (fun t => allWords4.all fun t' =>
        allWords4.any fun u => eq4 (mul4 (W t) (W t')) (W u)) = true := by
  decide

def ABC : M4 := mul4 (mul4 A4 B4) C4

/-- **`ABC` squares to `−1` and is central.** -/
theorem abc_central :
    eq4 (mul4 ABC ABC) (neg4 one4) ∧ eq4 (mul4 ABC A4) (mul4 A4 ABC) ∧
      eq4 (mul4 ABC B4) (mul4 B4 ABC) ∧ eq4 (mul4 ABC C4) (mul4 C4 ABC) := by decide

end ObeliskV6.Bridges.ThreeAnticommuting
