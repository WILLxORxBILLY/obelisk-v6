import ObeliskV6.Bridges.OneFormSandwich
import ObeliskV6.Forms.ComplexChange
import ObeliskV6.Forms.Traceless
import ObeliskV6.Fusion.TermCount

/-!
# Join: the spin boundary is the interior duality

Lean core only. Joins `Bridges.OneFormSandwich` (the quadratic refinement `q(a) = ω(a, a)` of the
linking of the surfaces `X`, `Z`, `XZ`) to `Forms.Traceless` (exterior and interior elements),
`Forms.ComplexChange` (the octahedron of ports over `ℚ(i)`) and `Fusion.TermCount`.

**1. `q` is the sign of the square.** `word_square`: for every signed word,
`W(a)² = (−1)^{2q(a)} I`: `X² = Z² = I` and `(XZ)² = −I`. `traceless_sign`: as elements of
`Forms.Traceless`, `X = ⟨0, 1, 1⟩` and `Z = ⟨1, 0, 0⟩` have `A² = +1` (exterior: two real ports)
and `XZ = ⟨0, −1, 1⟩` has `A² = −1` (interior: no real port), so `A² = 1 − 2q`.

In plain words: the two boundaries that need nothing, `⟨X⟩` and `⟨Z⟩`, are the two exterior
dualities, and the boundary that needs a spin structure, `⟨XZ⟩`, is the interior one. The
exterior/interior split of the emergent cone is the bosonic/spin split of the 1-form symmetry's
boundaries.

**2. The angle is not the surface's dimension.** One level down the duality line `N` of Ising has
`d_N² = 2` (`Fusion.Dimensions.ising_dim`), the rung of `cos² = 1/2` (`Bridges.Ladder.rung_rings`).
For the `3+1`-dimensional duality surface the analogue of `d²` in Kaidi–Ohmori–Zheng's rule
(`Cited.OneFormDefects`, eq. (5)) is `|H₂(M₃, ℤ/2)| / |H⁰(M₃, ℤ/2)|`, which depends on `M₃`:
`surface_ratio`: on `S³, L(3,1), ℝP³, S¹ × S², T³` the numerator is `1, 1, 2, 2, 8`, so the ratio
is `1/2, 1/2, 1, 1, 4`, never `2`. So `cos² = 1/2` does not carry over as the surface's
dimension; what carries over is that the surface's square is a sum over the condensation defect's
surfaces, with as many terms as `H₂(M₃, ℤ/2)` has elements.

**3. The six permutations on the octahedron.** With the ports `[1:0], [0:1]` of `Z`, `[1:1],
[1:−1]` of `X` and `[i:1], [−i:1]` of `Y = iXZ`:
* `duality_on_ports`: `H = [[1, 1], [1, −1]]` sends the `Z` pair to the `X` pair and back and the
  `Y` pair to itself: the mirror `X ↔ Z` fixing `XZ`.
* `triality_on_ports`: `T = [[1, 1], [i, −i]]` sends the `X` pair to the `Z` pair, the `Z` pair
  to the `Y` pair and the `Y` pair to the `X` pair: the cycle `X → Z → XZ`.
* `duality_real`, `triality_not_real`: `H` has rational entries, so it keeps the real slice;
  `T` sends the real port `[0:1]` to the non-real port `[1:−i] = [i:1]`. The real derivation sees
  the duality, not the triality.

**4. The triality's term counts.** Choi–Córdova–Hsin–Lam–Shao's rule (eq. (3.11), cited) puts the
cube of the triality defect at `U(1)₂ × 𝒞₀`; `𝒞₀` and `𝒞₁` on `M₃` are sums over `H₂(M₃, ℤ/2)`
(with different signs), so their term counts are again `Fusion.TermCount.terms 2`; no further
finite datum is added here.
-/
namespace ObeliskV6.Bridges.SpinBoundary

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.OneFormSandwich
open ObeliskV6.Forms.HarmonicQuadruple (Word M2)
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I)

/-! ## 1. The sign of the square -/

theorem word_square :
    allG.all (fun a =>
      (SignedWords.W a).matrix.mul (SignedWords.W a).matrix ==
        (if qf a == 1 then (M2.one : M2 Int).neg else M2.one)) = true := by
  decide

def tX : ObeliskV6.Forms.Traceless.Traceless := ⟨0, 1, 1⟩
def tZ : ObeliskV6.Forms.Traceless.Traceless := ⟨1, 0, 0⟩
def tXZ : ObeliskV6.Forms.Traceless.Traceless := ⟨0, -1, 1⟩

/-- The matrices of the three nonzero words are these traceless elements. -/
theorem words_are_traceless :
    (SignedWords.W LadderBoundaries.gX).matrix = ⟨0, 1, 1, 0⟩ ∧
    (SignedWords.W LadderBoundaries.gZ).matrix = ⟨1, 0, 0, -1⟩ ∧
    (SignedWords.W LadderBoundaries.gXZ).matrix = ⟨0, -1, 1, 0⟩ := by
  decide

/-- `A² = 1 − 2q`: exterior (`+1`) for `X, Z`, interior (`−1`) for `XZ`. -/
theorem traceless_sign :
    tX.sq = 1 - 2 * (qf LadderBoundaries.gX : Rat) ∧ tZ.sq = 1 - 2 * (qf LadderBoundaries.gZ : Rat) ∧
    tXZ.sq = 1 - 2 * (qf LadderBoundaries.gXZ : Rat) ∧ 0 < tX.sq ∧ 0 < tZ.sq ∧ tXZ.sq < 0 := by
  have h1 : qf LadderBoundaries.gX = 0 := q_values.1
  have h2 : qf LadderBoundaries.gZ = 0 := q_values.2.1
  have h3 : qf LadderBoundaries.gXZ = 1 := q_values.2.2
  rw [h1, h2, h3]
  simp only [ObeliskV6.Forms.Traceless.Traceless.sq, tX, tZ, tXZ]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ## 2. The surface's ratio -/

open ObeliskV6.Fusion.TermCount in
theorem surface_ratio :
    terms 2 S3 = 1 ∧ terms 2 L31 = 1 ∧ terms 2 RP3 = 2 ∧ terms 2 S1S2 = 2 ∧ terms 2 T3 = 8 ∧
    [S3, L31, RP3, S1S2, T3].all (fun M => terms 2 M != 2 * 2) = true := by
  decide

/-! ## 3. Duality and triality on the octahedron -/

/-- A Möbius map `[[a, b], [c, d]]` on a direction `(u, w)`. -/
def mob (a b c d : GQ) (p : GQ × GQ) : GQ × GQ := (a * p.1 + b * p.2, c * p.1 + d * p.2)

/-- Same direction. -/
def same (p q : GQ × GQ) : Prop := p.1 * q.2 - p.2 * q.1 = 0

def zInf : GQ × GQ := (1, 0)
def zZero : GQ × GQ := (0, 1)
def xOne : GQ × GQ := (1, 1)
def xMinus : GQ × GQ := (-1, 1)
def yI : GQ × GQ := (I, 1)
def yMinusI : GQ × GQ := (-I, 1)

def dual (p : GQ × GQ) : GQ × GQ := mob 1 1 1 (-1) p
def trial (p : GQ × GQ) : GQ × GQ := mob 1 1 I (-I) p

theorem duality_on_ports :
    same (dual zInf) xOne ∧ same (dual zZero) xMinus ∧ same (dual xOne) zInf ∧
    same (dual xMinus) zZero ∧ same (dual yI) yMinusI ∧ same (dual yMinusI) yI := by
  have hI : I * I = -1 := GQ.I_sq
  simp only [same, dual, mob, zInf, zZero, xOne, xMinus, yI, yMinusI]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem triality_on_ports :
    same (trial xOne) zInf ∧ same (trial xMinus) zZero ∧ same (trial zInf) yMinusI ∧
    same (trial zZero) yI ∧ same (trial yI) xMinus ∧ same (trial yMinusI) xOne := by
  have hI : I * I = -1 := GQ.I_sq
  simp only [same, trial, mob, zInf, zZero, xOne, xMinus, yI, yMinusI]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- `H` has rational entries. -/
theorem duality_real :
    (1 : GQ).im = 0 ∧ (-1 : GQ).im = 0 := by decide

/-- `T` sends the real port `[0:1]` to `[1:−i]`, the same direction as `[i:1]`, which is not real:
no real `(u, w) ≠ 0` gives the same direction. -/
theorem triality_not_real :
    same (trial zZero) yI ∧
    ∀ u w : Rat, same ((⟨u, 0⟩ : GQ), (⟨w, 0⟩ : GQ)) yI → u = 0 ∧ w = 0 := by
  have hI : I * I = -1 := GQ.I_sq
  refine ⟨by simp only [same, trial, mob, zZero, yI]; grind, ?_⟩
  intro u w h
  simp only [same, yI] at h
  have hre := congrArg GQ.re h
  have him := congrArg GQ.im h
  simp [GQ.I] at hre him
  constructor <;> grind

end ObeliskV6.Bridges.SpinBoundary
