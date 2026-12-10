import ObeliskV6.Forms.ComplexChange
import Obelisk.Readings.Games.Triangle
import Obelisk.Readings.Games.PortGraph

/-!
# Games — when ports are complex: what survives, and what replaces linking

Lean core only, over the Gaussian rationals `GQ = ℚ(i)` of `ObeliskV6.Forms.Gauss`. Join: the games
on agents (`Obelisk.Readings.Games`) with the complex changes of `ObeliskV6.Forms.ComplexChange`.
A direction is now a point of the sphere `ℚ(i) ∪ {∞}`, an agent a pair of points on it, and the
cross-ratio of four ports is a complex number.

**What survives verbatim.** Everything that was an identity of a commutative ring.
* (a) Agents as pairs and the graph of agents: `Obelisk.Readings.Games.PortGraph` and
  `Congestion` are stated for any type of directions; `sphere_two_shared_same` is them on the
  sphere `Option GQ` (`none` is `∞`). Two different agents share at most one port; the
  commutator criterion is `ComplexChange.shares_one_iff`.
* (b) Cross-ratio payoffs. `bracketC_apply`: a complex projective change multiplies every
  bracket by its determinant, so `crossNumC` and `crossDenC` both scale by `det²`
  (`crossNumC_apply`): the complex cross-ratio is a projective invariant. `crossC_swap`:
  exchanging the two agents leaves it unchanged; `crossC_flip`: reading one agent the other way
  round exchanges numerator and denominator (`χ ↦ 1/χ`). **The real payoffs** are therefore the
  real-valued functions of the one complex invariant of the unordered pair of unordered pairs,
  `τ = ((χ + 1)/(χ − 1))² = tr(AB)² / (tr(A²) tr(B²))` (`tau_flip`, `tau_swap`): every such payoff
  is a projective invariant and pays both agents the same (`complexTable_commonInterest`), so it
  is of common interest with no zero-sum and no cyclic part, as over `ℝ`. If orientation-reversing
  changes (conjugation) are symmetries too, `f(τ̄) = f(τ)` as well.
* (d) The triangle term. `Obelisk.Readings.Games.Triangle` is stated over any commutative ring:
  `triple_star_C`, `triple_triangle_C`: zero on a star, `−8[a,b][b,c][c,a]` on a triangle, now a
  complex number; `triangle_ne_zero_C`: nonzero for three distinct ports, so the three-agent game
  is a coboundary exactly on a star, on the sphere as on the line.

**(c) What replaces linking.** On a sphere two pairs of points do not separate each other. Four
points of the sphere lie on one circle exactly when their cross-ratio is real (`Concyclic`:
`num · conj(den)` real); on that circle the two pairs separate each other exactly when the
cross-ratio is negative (`CLinked`: `num · conj(den)` real and negative).
* `real_points_linked`: for ports with real coordinates `num · conj(den)` is the rational
  resultant of `Obelisk.SharedPorts`, so `CLinked` is `Linked`: the real statement is the case of
  the real circle. So "the interior rest point is a mix exactly when linked"
  (`Cubic.interior_iff_linked`) reads, on the sphere: exactly when the four points (ports, rest
  point, pole) are concyclic **and** separate on their circle. **Reality of the cross-ratio alone is
  not enough**: `concyclic_not_linked` (the pairs `{0, ∞}`, `{1, 2}` lie on the real circle and do
  not separate). `not_concyclic`: `{0, ∞}` and `{1, i}` lie on no common circle.
* `octahedron_linked`: the ports of `Z`, `X` and `Y` are three pairs each linked with each other:
  each two lie on a great circle and separate on it.

Exact certificate: `engine/games/complex_ports.py`.
-/
namespace ObeliskV6.Bridges.Games.ComplexPorts
open ObeliskV6.Forms.Gauss ObeliskV6.Forms.ComplexChange
open ObeliskV6.Forms.Gauss.GQ (I conj)

abbrev PC := GQ × GQ

/-! ## (a) Agents on the sphere -/

/-- **Two agents on the sphere that share two different ports are the same agent.** -/
theorem sphere_two_shared_same (A B : Obelisk.Games.Agent (Option GQ)) (v w : Option GQ) (hvw : v ≠ w)
    (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : A.Same B :=
  Obelisk.Games.Agent.two_shared_same A B v w hvw hv hw

/-! ## (b) Cross-ratio payoffs over `ℚ(i)` -/

/-- A complex `2 × 2` matrix `[[a, b], [c, d]]`. -/
structure M2C where
  a : GQ
  b : GQ
  c : GQ
  d : GQ

def appC (g : M2C) (p : PC) : PC := (g.a * p.1 + g.b * p.2, g.c * p.1 + g.d * p.2)
def detC (g : M2C) : GQ := g.a * g.d - g.b * g.c

theorem bracketC_apply (g : M2C) (p q : PC) : br (appC g p) (appC g q) = detC g * br p q := by
  simp only [br, appC, detC]; grind

def crossNumC (a b c d : PC) : GQ := br a c * br b d
def crossDenC (a b c d : PC) : GQ := br a d * br b c

theorem crossNumC_apply (g : M2C) (a b c d : PC) :
    crossNumC (appC g a) (appC g b) (appC g c) (appC g d) = detC g * detC g * crossNumC a b c d ∧
      crossDenC (appC g a) (appC g b) (appC g c) (appC g d) = detC g * detC g * crossDenC a b c d := by
  simp only [crossNumC, crossDenC, bracketC_apply]; constructor <;> grind

theorem crossC_swap (a b c d : PC) :
    crossNumC c d a b = crossNumC a b c d ∧ crossDenC c d a b = crossDenC a b c d := by
  simp only [crossNumC, crossDenC, br]; constructor <;> grind

theorem crossC_flip (a b c d : PC) :
    crossNumC b a c d = crossDenC a b c d ∧ crossDenC b a c d = crossNumC a b c d := by
  simp only [crossNumC, crossDenC]; constructor <;> grind

/-- The invariant of the unordered pair of unordered pairs: `τ = (num + den)² / (num − den)²`,
`((χ + 1)/(χ − 1))²`, written by its numerator and denominator. -/
def tauNum (a b c d : PC) : GQ := (crossNumC a b c d + crossDenC a b c d) * (crossNumC a b c d + crossDenC a b c d)
def tauDen (a b c d : PC) : GQ := (crossNumC a b c d - crossDenC a b c d) * (crossNumC a b c d - crossDenC a b c d)

theorem tau_flip (a b c d : PC) : tauNum b a c d = tauNum a b c d ∧ tauDen b a c d = tauDen a b c d := by
  obtain ⟨h1, h2⟩ := crossC_flip a b c d
  simp only [tauNum, tauDen, h1, h2]; constructor <;> grind

theorem tau_swap (a b c d : PC) : tauNum c d a b = tauNum a b c d ∧ tauDen c d a b = tauDen a b c d := by
  obtain ⟨h1, h2⟩ := crossC_swap a b c d
  refine ⟨?_, ?_⟩ <;> simp only [tauNum, tauDen, h1, h2]

/-- A population of agents with ports `a i, b i` on the sphere, and a real payoff read from `τ`. -/
def complexTable (f : GQ → GQ → Rat) (a b : Nat → PC) : Obelisk.Games.Table Nat Rat :=
  fun i j => f (tauNum (a i) (b i) (a j) (b j)) (tauDen (a i) (b i) (a j) (b j))

theorem complexTable_commonInterest (f : GQ → GQ → Rat) (a b : Nat → PC) :
    Obelisk.Games.CommonInterest (complexTable f a b) := by
  intro i j
  simp only [complexTable, (tau_swap (a i) (b i) (a j) (b j)).1, (tau_swap (a i) (b i) (a j) (b j)).2]

/-! ## (c) What replaces linking -/

/-- `num · conj(den)`: the cross-ratio times `|den|²`. -/
def ratio (a b c d : PC) : GQ := crossNumC a b c d * conj (crossDenC a b c d)

/-- The four ports lie on one circle: the cross-ratio is real. -/
def Concyclic (a b c d : PC) : Prop := (ratio a b c d).im = 0

/-- On that circle the two pairs separate each other: the cross-ratio is real and negative. -/
def CLinked (a b c d : PC) : Prop := (ratio a b c d).im = 0 ∧ (ratio a b c d).re < 0

def rp (x y : Rat) : PC := (⟨x, 0⟩, ⟨y, 0⟩)

/-- The real resultant of the pairs `(p, q)` and `(r, s)`, as in `Obelisk.SharedPorts`. -/
def resultantR (p q r s : Rat × Rat) : Rat :=
  ((r.1 * p.2 - r.2 * p.1) * (s.1 * p.2 - s.2 * p.1)) * ((r.1 * q.2 - r.2 * q.1) * (s.1 * q.2 - s.2 * q.1))

/-- **For real ports, `num · conj(den)` is the real resultant**, so `CLinked` is `Linked`. -/
theorem real_points_linked (p q r s : Rat × Rat) :
    (ratio (rp p.1 p.2) (rp q.1 q.2) (rp r.1 r.2) (rp s.1 s.2)).im = 0 ∧
      (ratio (rp p.1 p.2) (rp q.1 q.2) (rp r.1 r.2) (rp s.1 s.2)).re = resultantR p q r s := by
  simp only [ratio, crossNumC, crossDenC, br, rp, conj]
  constructor
  · simp; grind
  · simp [resultantR]; grind

/-- `{0, ∞}` and `{1, 2}` lie on the real circle and do not separate. -/
theorem concyclic_not_linked :
    Concyclic pZero pInf (rp 1 1) (rp 2 1) ∧ ¬ CLinked pZero pInf (rp 1 1) (rp 2 1) := by
  simp only [Concyclic, CLinked, ratio, crossNumC, crossDenC, br, pZero, pInf, rp, conj]
  constructor
  · simp; grind
  · simp; grind

/-- `{0, ∞}` and `{1, i}` lie on no common circle. -/
theorem not_concyclic : ¬ Concyclic pZero pInf pOne pI := by
  simp only [Concyclic, ratio, crossNumC, crossDenC, br, pZero, pInf, pOne, pI, conj, I]
  simp; grind

/-- **The three dualities' ports are pairwise linked on great circles.** -/
theorem octahedron_linked :
    CLinked pZero pInf pOne pMinus ∧ CLinked pZero pInf pI pMinusI ∧ CLinked pOne pMinus pI pMinusI := by
  simp only [CLinked, ratio, crossNumC, crossDenC, br, pZero, pInf, pOne, pMinus, pI, pMinusI, conj, I]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> grind

/-! ## (d) The triangle term over `ℚ(i)` -/

open Obelisk.ExteriorField Obelisk.Games

theorem triple_star_C (a b c d : Port GQ) : triple (el ⟨a, b⟩) (el ⟨a, c⟩) (el ⟨a, d⟩) = 0 :=
  triple_star a b c d

theorem triple_triangle_C (a b c : Port GQ) :
    triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) = -8 * (bracket a b * bracket b c * bracket c a) :=
  triple_triangle a b c

/-- **On the sphere a triangle of distinct ports has a nonzero triple number.** -/
theorem triangle_ne_zero_C (a b c : Port GQ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) : triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) ≠ 0 := by
  rw [triple_triangle_C]
  intro h
  have h8 : (8 : GQ) ≠ 0 := by
    intro e
    have h' : ((8 : Nat) : Rat) = 0 := congrArg GQ.re e
    grind
  have h1 : bracket a b * bracket b c * bracket c a = 0 := by
    have : (-8 : GQ) * (bracket a b * bracket b c * bracket c a) = 0 := h
    rcases GQ.mul_eq_zero this with e | e
    · exact absurd (by grind : (8 : GQ) = 0) h8
    · exact e
  rcases GQ.mul_eq_zero h1 with h2 | h2
  · rcases GQ.mul_eq_zero h2 with h3 | h3
    · exact hab h3
    · exact hbc h3
  · exact hca h2

end ObeliskV6.Bridges.Games.ComplexPorts
