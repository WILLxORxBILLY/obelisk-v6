import ObeliskV6.Bridges.Games.Commutator
import ObeliskV6.Bridges.Games.CrossRatio

/-!
# Games — composition, credit, and the three degrees of obstruction

Lean core only, over `ℚ`. Join: the games of `Obelisk.Readings.Games` with the `2 × 2` matrices of
`ObeliskV6.Forms.HarmonicQuadruple`. Four principles about composing agents and crediting them,
each as a statement (the credit statement is on Mathlib, `ObeliskV6.Analysis.Games.Credit`).

**1. A composite can do what neither part can.** `group_commutator`: two moves `I + tA` and
`I + tB`, done and undone in turn, give `I + t²([A, B] − A² − B²) + t³(…) + t⁴(AB)²`; for traceless
`A`, `B` the squares are multiples of `I`, so up to scale the first new direction is the commutator
`[A, B]`. `exterior_compose_interior`: for the two dualities `X`, `Z` (exterior: `X² = Z² = I`) the
commutator `[X, Z] = 2XZ` has square `−4 I`: an interior direction, reached by composing two
exterior moves and held by neither. By contrast the replicator steps of a population-free fitness
compose within their class (`Obelisk.Readings.Games.Bayes.repStep_comp`): Bayes updates gain no
new capability by composition.

**2. The three degrees of obstruction, for games.**
* Degree 0, the shared freedom: `rating_unique`: two ratings of one table differ by a constant;
  the constants are the kernel of `δ` on 0-cochains.
* Degree 1, the obstruction to one consistent rating: a table is a gradient exactly when every
  triangle sum vanishes (`Obelisk.Readings.Games.Tables.gradient_iff_cocycle`); the cyclic part is
  the obstruction (`Split`, `Cochains`).
* Degree 2, the obstruction to lifting: `symmetries_commute`: the exchange of ports (conjugation
  by `X`) and the transposition of zero-sum against common interest (conjugation by `J`) commute
  on every payoff table, while `lifts_anticommute_XJ`: the matrices `X` and `J` that carry them
  out anticommute, `XJ = −JX`. The two symmetries of a game do not lift to commuting matrices; the
  obstruction is the sign 2-cocycle (`ObeliskV6.Bridges.SignedWords.omega_not_coboundary_Q`).

**3. Relational invariants modulo gauge.** `frame_a`, `frame_b`, `frame_c`, `frame_d`: the frame
map of three ports `a, b, c` (a projective change, `frame_det = [c,b][c,a][a,b]`) sends them to
`0, ∞, 1` and a fourth port `d` to `[den : num]`, the point `1/χ` given by the cross-ratio alone.
`same_frame_iff`: two configurations of four ports land on the same four points exactly when they
have the same cross-ratio. So two representations of four ports agree up to a projective change
(a gauge) exactly when their relational invariant agrees; what converges is the invariant, not the
representation.
-/
namespace ObeliskV6.Bridges.Games.Composition
open ObeliskV6.Forms.HarmonicQuadruple (M2 Same zero infty one)

def m (P Q : M2 Rat) : M2 Rat := P.mul Q
def ad (P Q : M2 Rat) : M2 Rat := ⟨P.a + Q.a, P.b + Q.b, P.c + Q.c, P.d + Q.d⟩
def sc (t : Rat) (P : M2 Rat) : M2 Rat := ⟨t * P.a, t * P.b, t * P.c, t * P.d⟩
def I2 : M2 Rat := ⟨1, 0, 0, 1⟩
def br (P Q : M2 Rat) : M2 Rat := ad (m P Q) (sc (-1) (m Q P))

/-! ## 1. Composition -/

/-- **The group commutator of two moves**, exactly. -/
theorem group_commutator (A B : M2 Rat) (t : Rat) :
    m (m (m (ad I2 (sc t A)) (ad I2 (sc t B))) (ad I2 (sc (-t) A))) (ad I2 (sc (-t) B)) =
      ad (ad (ad I2 (sc (t * t) (ad (br A B) (sc (-1) (ad (m A A) (m B B))))))
        (sc (t * t * t) (ad (m (ad A B) (m A B)) (sc (-1) (m (m A B) (ad A B))))))
        (sc (t * t * t * t) (m (m A B) (m A B))) := by
  simp only [m, ad, sc, I2, br, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

def Xr : M2 Rat := ⟨0, 1, 1, 0⟩
def Zr : M2 Rat := ⟨1, 0, 0, -1⟩

/-- **Two exterior moves compose to an interior direction.** -/
theorem exterior_compose_interior :
    m Xr Xr = I2 ∧ m Zr Zr = I2 ∧ br Xr Zr = sc 2 (m Xr Zr) ∧
      m (br Xr Zr) (br Xr Zr) = sc (-4) I2 := by
  simp only [m, br, ad, sc, Xr, Zr, I2, M2.mul, M2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-! ## 2. The three degrees -/

/-- **Degree 0.** Two ratings of one table differ by a constant. -/
theorem rating_unique {S β : Type} [Lean.Grind.CommRing β] (r s : S → β)
    (h : ∀ i j, r i - r j = s i - s j) (i0 : S) : ∀ i, r i = s i + (r i0 - s i0) := by
  intro i; have := h i i0; grind

def Jr : M2 Rat := ⟨0, 1, -1, 0⟩
def Jinv : M2 Rat := ⟨0, -1, 1, 0⟩

/-- **Degree 2.** Exchanging ports and transposing commute on every table ... -/
theorem symmetries_commute (M : M2 Rat) :
    m (m Xr (m (m Jr M) Jinv)) Xr = m (m Jr (m (m Xr M) Xr)) Jinv := by
  simp only [m, Xr, Jr, Jinv, M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- ... while the matrices that carry them out anticommute. -/
theorem lifts_anticommute_XJ : m Xr Jr = sc (-1) (m Jr Xr) := by
  simp only [m, Xr, Jr, sc, M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 3. Relational invariants modulo gauge -/

open ObeliskV6.Forms.HarmonicQuadruple (bracket)
open ObeliskV6.Bridges.Games.CrossRatio (crossNum crossDen)

/-- The frame map of `a, b, c`: `v ↦ ([v,a][c,b], [v,b][c,a])`. -/
def frame (a b c v : Rat × Rat) : Rat × Rat := (bracket v a * bracket c b, bracket v b * bracket c a)

/-- It is the projective change with this matrix. -/
def frameMat (a b c : Rat × Rat) : M2 Rat :=
  ⟨bracket c b * a.2, -(bracket c b * a.1), bracket c a * b.2, -(bracket c a * b.1)⟩

theorem frame_linear (a b c v : Rat × Rat) :
    frame a b c v = ObeliskV6.Forms.HarmonicQuadruple.apply (frameMat a b c) v := by
  simp only [frame, frameMat, bracket, ObeliskV6.Forms.HarmonicQuadruple.apply, Prod.mk.injEq]
  constructor <;> grind

theorem frame_det (a b c : Rat × Rat) :
    ObeliskV6.Forms.HarmonicQuadruple.det (frameMat a b c) = bracket c b * bracket c a * bracket a b := by
  simp only [ObeliskV6.Forms.HarmonicQuadruple.det, frameMat, bracket]; grind

theorem frame_a (a b c : Rat × Rat) : Same (frame a b c a) zero := by
  simp only [Same, frame, bracket, zero]; grind

theorem frame_b (a b c : Rat × Rat) : Same (frame a b c b) infty := by
  simp only [Same, frame, bracket, infty]; grind

theorem frame_c (a b c : Rat × Rat) : Same (frame a b c c) one := by
  simp only [Same, frame, bracket, one]; grind

/-- The fourth port lands on `[den : num]`, determined by the cross-ratio. -/
theorem frame_d (a b c d : Rat × Rat) : frame a b c d = (crossDen a b c d, crossNum a b c d) := by
  simp only [frame, crossDen, crossNum, bracket, Prod.mk.injEq]; constructor <;> grind

/-- **Same landing exactly when same cross-ratio.** -/
theorem same_frame_iff (a b c d a' b' c' d' : Rat × Rat) :
    Same (frame a b c d) (frame a' b' c' d') ↔
      crossDen a b c d * crossNum a' b' c' d' = crossNum a b c d * crossDen a' b' c' d' := by
  rw [frame_d, frame_d]; simp only [Same]; constructor <;> intro h <;> grind

end ObeliskV6.Bridges.Games.Composition
