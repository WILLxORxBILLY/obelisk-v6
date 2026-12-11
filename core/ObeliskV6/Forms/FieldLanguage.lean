import ObeliskV6.Forms.GodelBridge

/-!
# Forms — the language of the forms is the language of fields, and it defines `ℤ` in `ℚ`

Lean core only. A first-order language with `0`, `1`, `+`, `·`, `−`, `=`, the connectives and the
two quantifiers, its formulas, and their meaning in `ℚ` (`Formula.eval`, under an assignment of
rationals to variables). This is the language Gödel–Rosser and Tarski–Mostowski–Robinson speak
about.

* `portF`: a formula with free variables `a, b, c` that holds exactly when `[[a, b], [c, −a]]` has
  a port (`eval_portF`). `squareF`: "`x` is a square" (`eval_squareF`). So the port layer of the
  invariants (`SquareClass`) is written in the field language, with no further symbol.
* `robinsonF`: **Julia Robinson's formula as a formula of the language**, one free variable
  (`eval_robinsonF`: its meaning is `GodelBridge.RobinsonSet`).
* **`Z_definable`**: with the cited half `GodelBridge.RobinsonHard` (Robinson 1949), there is a
  formula of the language of the forms, `robinsonF`, whose solutions in `ℚ` are exactly the
  integers; every integer is a solution unconditionally (`robinsonF_int`).

What follows from `Z_definable` by published theorems, not formalised here: the theory of `ℚ` in
this language interprets Robinson's arithmetic `Q`, hence is essentially undecidable
(Tarski–Mostowski–Robinson, *Undecidable theories*, 1953) and, by Gödel–Rosser, no consistent
computably axiomatised set of sentences true in `ℚ` proves all of them. What is still to build for
a kernel-checked Gödel theorem: proofs (a derivation system), the coding of formulas by integers,
and the fixed point.
-/
namespace ObeliskV6.Forms.FieldLanguage

open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.GodelBridge

inductive Term where
  | var : Nat → Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term

inductive Formula where
  | eq : Term → Term → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | ex : Nat → Formula → Formula
  | all : Nat → Formula → Formula

/-- Change the value of one variable. -/
def update (v : Nat → Rat) (n : Nat) (x : Rat) : Nat → Rat := fun k => if k = n then x else v k

def Term.eval (v : Nat → Rat) : Term → Rat
  | var n => v n
  | zero => 0
  | one => 1
  | add s t => s.eval v + t.eval v
  | mul s t => s.eval v * t.eval v
  | neg t => -(t.eval v)

/-- The meaning of a formula in `ℚ`. -/
def Formula.eval : (Nat → Rat) → Formula → Prop
  | v, eq s t => s.eval v = t.eval v
  | v, not φ => ¬ φ.eval v
  | v, and φ ψ => φ.eval v ∧ ψ.eval v
  | v, or φ ψ => φ.eval v ∨ ψ.eval v
  | v, imp φ ψ => φ.eval v → ψ.eval v
  | v, ex n φ => ∃ x, φ.eval (update v n x)
  | v, all n φ => ∀ x, φ.eval (update v n x)

open Term Formula

/-- `x − y`. -/
def sub (s t : Term) : Term := add s (neg t)
def two : Term := add one one

/-! ## Squares and ports -/

/-- "`v₀` is a square". -/
def squareF : Formula := ex 1 (eq (var 0) (mul (var 1) (var 1)))

theorem eval_squareF (v : Nat → Rat) : squareF.eval v ↔ IsSquare (v 0) := by
  simp only [squareF, Formula.eval, Term.eval, update, IsSquare]
  simp

/-- "`[[v₀, v₁], [v₂, −v₀]]` has a port": `∃ u w, (u ≠ 0 ∨ w ≠ 0) ∧ c u² − 2 a u w − b w² = 0`. -/
def portF : Formula :=
  ex 3 (ex 4 (and (or (not (eq (var 3) zero)) (not (eq (var 4) zero)))
    (eq (sub (sub (mul (var 2) (mul (var 3) (var 3)))
                  (mul (mul two (var 0)) (mul (var 3) (var 4))))
             (mul (var 1) (mul (var 4) (var 4)))) zero)))

theorem eval_portF (v : Nat → Rat) :
    portF.eval v ↔ ∃ u w : Rat, IsPort (⟨v 0, v 1, v 2⟩ : T Rat) u w := by
  simp only [portF, Formula.eval, Term.eval, sub, two, update, IsPort, T.fixPoly]
  simp
  constructor
  · rintro ⟨u, w, h1, h2⟩; exact ⟨u, w, h1, by grind⟩
  · rintro ⟨u, w, h1, h2⟩; exact ⟨u, w, h1, by grind⟩

/-! ## Robinson's formula -/

/-- `φ(A, B, K)` with `A, B, K` given as terms not using variables `4, 5, 6`. -/
def phiF (A B K : Term) : Formula :=
  ex 4 (ex 5 (ex 6 (eq (add (add two (mul (mul A B) (mul K K))) (mul B (mul (var 6) (var 6))))
    (add (mul (var 4) (var 4)) (mul A (mul (var 5) (var 5)))))))

/-- Robinson's formula; free variable `0`; `A, B, m` are variables `1, 2, 3`. -/
def robinsonF : Formula :=
  all 1 (all 2 (imp
    (and (phiF (var 1) (var 2) zero)
         (all 3 (imp (phiF (var 1) (var 2) (var 3)) (phiF (var 1) (var 2) (add (var 3) one)))))
    (phiF (var 1) (var 2) (var 0))))

/-- A term using only variables below `4`. -/
def Term.Low : Term → Prop
  | var n => n < 4
  | zero => True
  | one => True
  | add s t => s.Low ∧ t.Low
  | mul s t => s.Low ∧ t.Low
  | neg t => t.Low

theorem Term.eval_update_low (t : Term) (h : t.Low) (v : Nat → Rat) (n : Nat) (hn : 4 ≤ n)
    (x : Rat) : t.eval (update v n x) = t.eval v := by
  induction t with
  | var k =>
    simp only [Term.Low] at h
    simp only [Term.eval, update]
    have : k ≠ n := by omega
    simp [this]
  | zero => rfl
  | one => rfl
  | add s t ihs iht => simp only [Term.eval]; rw [ihs h.1, iht h.2]
  | mul s t ihs iht => simp only [Term.eval]; rw [ihs h.1, iht h.2]
  | neg t ih => simp only [Term.eval]; rw [ih h]

/-- **The meaning of `phiF` is `phi`.** -/
theorem eval_phiF (A B K : Term) (hA : A.Low) (hB : B.Low) (hK : K.Low) (v : Nat → Rat) :
    (phiF A B K).eval v ↔ phi (A.eval v) (B.eval v) (K.eval v) := by
  have e : ∀ (t : Term), t.Low → ∀ x y z : Rat,
      t.eval (update (update (update v 4 x) 5 y) 6 z) = t.eval v := by
    intro t ht x y z
    rw [Term.eval_update_low t ht _ 6 (by omega), Term.eval_update_low t ht _ 5 (by omega),
      Term.eval_update_low t ht _ 4 (by omega)]
  simp only [phiF, Formula.eval, Term.eval, two, phi]
  constructor
  · rintro ⟨x, y, z, h⟩
    rw [e A hA, e B hB, e K hK] at h
    simp only [update] at h
    exact ⟨x, y, z, by simp at h; grind⟩
  · rintro ⟨x, y, z, h⟩
    refine ⟨x, y, z, ?_⟩
    rw [e A hA, e B hB, e K hK]
    simp only [update]
    simp; grind

theorem eval_robinsonF (v : Nat → Rat) : robinsonF.eval v ↔ RobinsonSet (v 0) := by
  simp only [robinsonF, Formula.eval]
  have L : ∀ n, n < 4 → (var n).Low := fun n h => h
  simp only [eval_phiF (var 1) (var 2) zero (L 1 (by omega)) (L 2 (by omega)) trivial,
    eval_phiF (var 1) (var 2) (var 3) (L 1 (by omega)) (L 2 (by omega)) (L 3 (by omega)),
    eval_phiF (var 1) (var 2) (add (var 3) one) (L 1 (by omega)) (L 2 (by omega))
      ⟨L 3 (by omega), trivial⟩,
    eval_phiF (var 1) (var 2) (var 0) (L 1 (by omega)) (L 2 (by omega)) (L 0 (by omega)),
    Term.eval, update]
  simp only [RobinsonSet]
  simp

/-- **Every integer satisfies Robinson's formula.** -/
theorem robinsonF_int (v : Nat → Rat) (n : Int) (h : v 0 = n) : robinsonF.eval v := by
  rw [eval_robinsonF, h]; exact int_robinson n

/-- **`ℤ` is definable in `ℚ` by a formula of the language of the forms** (with the cited half). -/
theorem Z_definable (hR : RobinsonHard) :
    ∃ φ : Formula, ∀ v : Nat → Rat, φ.eval v ↔ ∃ n : Int, v 0 = n :=
  ⟨robinsonF, fun v => by rw [eval_robinsonF]; exact robinson_defines_Z hR (v 0)⟩

end ObeliskV6.Forms.FieldLanguage
