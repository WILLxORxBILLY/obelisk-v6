import ObeliskV6.Cocycles.Z2xZ2

/-!
# Cocycles — the cohomological ladder: a nonzero class in degree 5

Lean core only. Finite tables over `ℤ/2` and `ℤ/2 × ℤ/2`; values in units of `1/2`.

A pointed fusion `k`-category over a finite group `G` carries a class in `H^{k+2}(BG, ℂ×)`:
degree 3 for a fusion 1-category (`Vec_G^ω`), degree 4 for a fusion 2-category (`2Vect_G^π`,
arXiv:2411.05907 Example 1.6, quoted in `Cited.FusionTwo`), degree 5 for a fusion 3-category.
Degree 2 is one rung below: a projective representation, the sign of a pair of anticommuting
operators. This module supplies degree 5.

**Degree 2** is `Bridges.SignedWords`: the sign `ω(a, b) = a₁b₂` of the signed words `X^{a₁}Z^{a₂}`
is a 2-cocycle that is not a coboundary over `ℚ/ℤ` (`omega_not_coboundary_Q`), and
`π = ω ⌣ σ` (`pi_eq_cup`).

**Degree 5 on `ℤ/2`: `π₅ = a₁a₂a₃a₄a₅ / 2`.** Proved:
* `pi5_cocycle`: a 5-cocycle mod 2 on all 64 sextuples.
* `I5_kills_coboundary`: the sum `I5 f = Σ_{a, b} f(1, a, 1, b, 1)` is exactly zero on every
  rational coboundary.
* `pi5_not_coboundary_Q`: `I5 π₅ = 1/2`, so no rational relabelling removes `π₅/2` modulo
  integers: a nonzero class in `H⁵(Bℤ/2, ℚ/ℤ)`. With `G = ℤ/2` it is the cohomological datum
  of a pointed fusion 3-category, one rung above `Cocycles.Z2xZ2.pi` (degree 4). By the long exact
  sequence the same `π₅` is nonzero with `ℂ×` coefficients; that step is cited, not proved here.

The detector `I5` is the degree-5 member of the family of `Cocycles.Z3`'s loop sum (degree 3,
`Σ_a ω(1, a, 1)`), evaluated on the cycle `Σ_{a,b} [1|a|1|b|1]`.
-/
namespace ObeliskV6.Cocycles.Ladder

open ObeliskV6.Cocycles.Z2xZ2

/-! ## Degree 5 on `ℤ/2` -/

def vb (b : Bool) : Int := if b then 1 else 0

/-- `π₅(a₁, …, a₅) = a₁ a₂ a₃ a₄ a₅`, in units of `1/2`. -/
def pi5 (a b c d e : Bool) : Int := vb a * vb b * vb c * vb d * vb e

def d5 (f : Bool → Bool → Bool → Bool → Bool → Int) (g1 g2 g3 g4 g5 g6 : Bool) : Int :=
  f g2 g3 g4 g5 g6 - f (xor g1 g2) g3 g4 g5 g6 + f g1 (xor g2 g3) g4 g5 g6
    - f g1 g2 (xor g3 g4) g5 g6 + f g1 g2 g3 (xor g4 g5) g6 - f g1 g2 g3 g4 (xor g5 g6)
    + f g1 g2 g3 g4 g5

def bools : List Bool := [false, true]

theorem pi5_cocycle :
    bools.all (fun g1 => bools.all fun g2 => bools.all fun g3 => bools.all fun g4 =>
      bools.all fun g5 => bools.all fun g6 => d5 pi5 g1 g2 g3 g4 g5 g6 % 2 == 0) = true := by
  decide

/-- The coboundary of a rational 4-cochain on `ℤ/2`. -/
def cob5Q (β : Bool → Bool → Bool → Bool → Rat) (g1 g2 g3 g4 g5 : Bool) : Rat :=
  β g2 g3 g4 g5 - β (xor g1 g2) g3 g4 g5 + β g1 (xor g2 g3) g4 g5 - β g1 g2 (xor g3 g4) g5
    + β g1 g2 g3 (xor g4 g5) - β g1 g2 g3 g4

/-- The detector: `Σ_{a, b} f(1, a, 1, b, 1)`. -/
def I5 (f : Bool → Bool → Bool → Bool → Bool → Rat) : Rat :=
  f true false true false true + f true false true true true + f true true true false true +
    f true true true true true

theorem I5_kills_coboundary (β : Bool → Bool → Bool → Bool → Rat) : I5 (cob5Q β) = 0 := by
  simp only [I5, cob5Q, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false]
  grind

/-- **A nonzero class in degree 5.** No rational relabelling removes `π₅/2` modulo integers. -/
theorem pi5_not_coboundary_Q :
    ¬ ∃ β : Bool → Bool → Bool → Bool → Rat, ∀ g1 g2 g3 g4 g5, ∃ m : Int,
      (pi5 g1 g2 g3 g4 g5 : Rat) / 2 - cob5Q β g1 g2 g3 g4 g5 = m := by
  rintro ⟨β, hβ⟩
  have hz := I5_kills_coboundary β
  simp only [I5] at hz
  obtain ⟨m1, h1⟩ := hβ true false true false true
  obtain ⟨m2, h2⟩ := hβ true false true true true
  obtain ⟨m3, h3⟩ := hβ true true true false true
  obtain ⟨m4, h4⟩ := hβ true true true true true
  have p1 : (pi5 true false true false true : Rat) = 0 := by simp [pi5, vb]
  have p2 : (pi5 true false true true true : Rat) = 0 := by simp [pi5, vb]
  have p3 : (pi5 true true true false true : Rat) = 0 := by simp [pi5, vb]
  have p4 : (pi5 true true true true true : Rat) = 1 := by simp [pi5, vb]
  have e : ((2 * (m1 + m2 + m3 + m4) : Int) : Rat) = 1 := by
    push_cast; grind
  have : (2 * (m1 + m2 + m3 + m4) : Int) = 1 := by exact_mod_cast e
  omega

end ObeliskV6.Cocycles.Ladder
