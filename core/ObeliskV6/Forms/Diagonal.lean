import ObeliskV6.Forms.Traceless
import ObeliskV6.Forms.NoRationalPort
import ObeliskV6.Forms.ComplexChange

/-!
# Forms — the diagonal: which changes of directions defeat every self-description

Lean core only. Rational arithmetic, and Gaussian rationals `ℚ(i)` in part 4.

**The diagonal argument.** Let a family `R` describe itself in directions: each member `r`
assigns to each member `r'` a direction `φ r r'` (`φ : R → R → Dir`). A change of directions `f`
gives the diagonal description `r ↦ f (φ r r)`: what `f` does to each member's account of itself.
The description is *represented* when some member `r₀` gives it, up to the same direction
(`Represents`). Cantor's and Gödel's arguments, and the liar, are the case where `f` moves every
value (Lawvere 1969: in a cartesian closed category, a point-surjective `A → B^A` forces every
`B → B` to have a fixed point).

**Proved.**
1. `diagonal_not_represented`: if `f` moves every direction, no member of any family gives the
   diagonal description. `escape_iff_moves_all`: conversely, a change that fixes one direction
   is represented in some family (one member that describes itself at that direction). So "defeats
   every self-description" (`Escape`) is exactly "moves every direction".
2. **For a change of directions this is having no port.** `act` is the action of a traceless `A`
   on directions (a kernel direction is left where it is, and is a port). `act_same_iff`: `A`
   leaves `d` where it is exactly when `d` is a port (`fixPoly = 0`). So `escape_iff_no_port`, and
   `escape_iff_not_square`: `A` defeats every self-description exactly when `A² = s·I` has no
   rational `s`. `port_sq_square`: a port with eigenvalue `λ` gives `A² = λ²·I`.
3. **The interior defeats every self-description; the boundary and the point `A` never do.**
   `interior_escape` (`A² = s·I`, `s < 0`). `J_escape`: the interior duality `J = XZ`.
   `boundary_not_escape`: a square-zero element has a port; `boundary_fixed_unique`:
   exactly one direction is left where it is, so a self-description that agrees with itself under
   a boundary element is unique. `zero_not_escape`. `X_not_escape`, `Z_not_escape`: the two
   exterior dualities each leave their ports. **Over `ℚ` the exterior can also be an escape**
   (`exterior_rational_escape`): the cell `(r, h) = (1, 1/2)` read with `(x, z) = (1, 0)` has an
   exterior remainder with no rational port (`NoRationalPort`); its escape depends on the ground
   field (a square root of `3` gives it ports), the interior's does not (`s < 0` is a square in no
   ordered field).
4. **Over `ℚ(i)` the interior duality stops being an escape, and its fixed directions come in a
   conjugate pair.** `dirC`, `actC`, `escapeC_iff_no_port` repeat parts 1–2 over `ℚ(i)`.
   `J_not_escape_complex`: `J` leaves `[1 : i]` where it is. `J_fixed_pair`: its two fixed
   directions `[1 : i]`, `[1 : −i]` are different and conjugate. `interior_fixed_not_real`: for
   every rational interior element, each complex fixed direction is moved by conjugation to a
   different one (`ComplexChange.real_interior_ports_swap`). So a self-description that agrees with
   itself under `J` must choose `i` or `−i`, and no description fixed by conjugation can.

**Reading of the result (stated, not a theorem beyond the above).** The elements whose action
moves every direction, the ones that play the role of negation in the diagonal argument, are
exactly the interior ones (over `ℝ`; over `ℚ`, also exterior elements with irrational ports). The
interior duality `J`, whose square is `−1`, is the self-applied distinction; it defeats every real
self-description, and over `ℚ(i)` the obstruction becomes a choice between two conjugate fixed
directions. Prior art: Lawvere, "Diagonal arguments and cartesian closed categories" (1969);
Yanofsky, "A universal approach to self-referential paradoxes, incompleteness and fixed points",
Bull. Symbolic Logic 9 (2003); Spencer-Brown, *Laws of Form* (1969), on re-entry and the imaginary
value. The generic part 1 is Lawvere's argument in `Set`; parts 2–4 are this module's.
-/
namespace ObeliskV6.Forms.Diagonal

open ObeliskV6.Forms.BinaryForm (Same remainder)
open ObeliskV6.Forms.Traceless

/-! ## 1. The diagonal argument -/

/-- A description `g` is given by the member `r₀` of the family `φ`, up to `same`. -/
def Represents {R B : Type} (same : B → B → Prop) (φ : R → R → B) (g : R → B) : Prop :=
  ∃ r₀ : R, ∀ r, same (g r) (φ r₀ r)

/-- **The diagonal argument.** If `f` moves every value, the diagonal description
`r ↦ f (φ r r)` is given by no member. -/
theorem diagonal_not_represented {R B : Type} (same : B → B → Prop) (f : B → B)
    (hf : ∀ b, ¬ same (f b) b) (φ : R → R → B) :
    ¬ Represents same φ (fun r => f (φ r r)) := by
  rintro ⟨r₀, h⟩
  exact hf _ (h r₀)

/-- `f` defeats every self-description: in no family is the diagonal description given. -/
def Escape {B : Type} (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ (R : Type) (φ : R → R → B), ¬ Represents same φ (fun r => f (φ r r))

/-- **Exactly the changes that move everything defeat every self-description.** -/
theorem escape_iff_moves_all {B : Type} (same : B → B → Prop) (f : B → B) :
    Escape same f ↔ ∀ b, ¬ same (f b) b := by
  constructor
  · intro he b hb
    exact he Unit (fun _ _ => b) ⟨(), fun _ => hb⟩
  · intro hf R φ
    exact diagonal_not_represented same f hf φ

/-! ## 2. Directions and the action of a change -/

/-- A direction: a nonzero vector `(u, w)`, compared by `Same`. -/
structure Dir where
  u : Rat
  w : Rat
  ne : u ≠ 0 ∨ w ≠ 0

/-- Two vectors give the same direction. -/
def SameDir (d d' : Dir) : Prop := Same d.u d.w d'.u d'.w

theorem app_ne (A : Traceless) (u w : Rat) (h : A.app u w ≠ (0, 0)) :
    (A.app u w).1 ≠ 0 ∨ (A.app u w).2 ≠ 0 := by
  refine Classical.byContradiction fun hn => h ?_
  have h1 : (A.app u w).1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
  have h2 : (A.app u w).2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
  exact Prod.ext h1 h2

/-- The action of `A` on directions; a direction `A` kills is left where it is. -/
def act (A : Traceless) (d : Dir) : Dir :=
  if h : A.app d.u d.w = (0, 0) then d else ⟨(A.app d.u d.w).1, (A.app d.u d.w).2, app_ne A _ _ h⟩

/-- **`A` leaves a direction where it is exactly at a port.** -/
theorem act_same_iff (A : Traceless) (d : Dir) : SameDir (act A d) d ↔ A.fixPoly d.u d.w = 0 := by
  unfold act SameDir
  by_cases h : A.app d.u d.w = (0, 0)
  · simp only [h, dite_true, Same]
    rw [fixPoly_wedge, h]
    constructor <;> intro _ <;> grind
  · simp only [h, dite_false, Same]
    rw [fixPoly_wedge]
    constructor <;> intro e <;> grind

/-- A change of directions defeats every self-description. -/
def EscapeT (A : Traceless) : Prop := Escape SameDir (act A)

/-- **Defeating every self-description is having no port.** -/
theorem escape_iff_no_port (A : Traceless) : EscapeT A ↔ ∀ d : Dir, A.fixPoly d.u d.w ≠ 0 := by
  unfold EscapeT
  rw [escape_iff_moves_all]
  exact forall_congr' fun d => not_congr (act_same_iff A d)

/-- **A port makes the square a square.** If `A` fixes a nonzero `(u, w)`, then `A² = λ²·I`. -/
theorem port_sq_square (A : Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) (h : A.fixPoly u w = 0) :
    ∃ s : Rat, A.sq = s * s := by
  obtain ⟨l, hl⟩ := (fixed_iff_eigen A u w hv).mp h
  refine ⟨l, ?_⟩
  simp only [Traceless.app, Prod.mk.injEq] at hl
  obtain ⟨h1, h2⟩ := hl
  -- `A(Av) = l² v` and `A(Av) = sq · v`.
  have e1 : (A.a * A.a + A.b * A.c) * u = (l * l) * u := by
    have : A.a * (A.a * u + A.b * w) + A.b * (A.c * u - A.a * w) = (A.a * A.a + A.b * A.c) * u := by
      grind
    rw [← this, h1, h2]; grind
  have e2 : (A.a * A.a + A.b * A.c) * w = (l * l) * w := by
    have : A.c * (A.a * u + A.b * w) - A.a * (A.c * u - A.a * w) = (A.a * A.a + A.b * A.c) * w := by
      grind
    rw [← this, h1, h2]; grind
  simp only [Traceless.sq]
  rcases hv with hu | hw
  · have : (A.a * A.a + A.b * A.c - l * l) * u = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · grind
    · exact absurd e hu
  · have : (A.a * A.a + A.b * A.c - l * l) * w = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · grind
    · exact absurd e hw

/-- A square square gives a port. -/
theorem square_port (A : Traceless) (s : Rat) (hs : A.sq = s * s) :
    ∃ d : Dir, A.fixPoly d.u d.w = 0 := by
  by_cases hz : A = Traceless.zero
  · subst hz; exact ⟨⟨1, 0, Or.inl (by decide)⟩, zero_all_ports 1 0⟩
  by_cases hc : A.c = 0
  · refine ⟨⟨1, 0, Or.inl (by decide)⟩, ?_⟩
    simp only [Traceless.fixPoly]; rw [hc]; grind
  by_cases h0 : s = 0
  · subst h0
    have hsq : A.sq = 0 := by rw [hs]; grind
    obtain ⟨hk, hkn⟩ := kerVec_spec A hz hsq
    refine ⟨⟨(kerVec A).1, (kerVec A).2, hkn⟩, ?_⟩
    rw [fixPoly_wedge, hk]; grind
  · obtain ⟨u₁, w₁, -, -, h1, -, n1, -, -⟩ := exterior_two_ports A s h0 hs hc
    exact ⟨⟨u₁, w₁, n1⟩, h1⟩

/-- **Defeating every self-description is `A² = s·I` with no rational `s`.** -/
theorem escape_iff_not_square (A : Traceless) : EscapeT A ↔ ¬ ∃ s : Rat, A.sq = s * s := by
  rw [escape_iff_no_port]
  constructor
  · rintro h ⟨s, hs⟩
    obtain ⟨d, hd⟩ := square_port A s hs
    exact h d hd
  · intro h d hd
    exact h (port_sq_square A d.u d.w d.ne hd)

/-! ## 3. The interior defeats every self-description -/

/-- **The interior is an escape.** -/
theorem interior_escape (A : Traceless) (h : A.sq < 0) : EscapeT A := by
  rw [escape_iff_no_port]
  intro d hd
  obtain ⟨hu, hw⟩ := interior_no_port A h d.u d.w hd
  rcases d.ne with e | e
  · exact e hu
  · exact e hw

/-- `J = XZ = [[0, −1], [1, 0]]`. -/
def J : Traceless := ⟨0, -1, 1⟩

theorem J_sq : J.sq = -1 := by simp only [J, Traceless.sq]; grind

/-- **The interior duality defeats every self-description.** -/
theorem J_escape : EscapeT J := interior_escape J (by rw [J_sq]; decide)

/-- **The boundary (and the point `A`, `A = 0`) never does.** -/
theorem boundary_not_escape (A : Traceless) (h : A.sq = 0) :
    ¬ EscapeT A := by
  rw [escape_iff_not_square]; exact fun hn => hn ⟨0, by rw [h]; grind⟩

/-- **On the boundary the self-consistent direction is unique.** -/
theorem boundary_fixed_unique (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) (d d' : Dir)
    (hd : SameDir (act A d) d) (hd' : SameDir (act A d') d') : SameDir d d' := by
  rw [act_same_iff] at hd hd'
  exact boundary_one_port A hA h _ _ _ _ hd hd'

theorem zero_not_escape : ¬ EscapeT Traceless.zero := by
  rw [escape_iff_not_square]; exact fun hn => hn ⟨0, by simp only [Traceless.sq, Traceless.zero]; grind⟩

/-- `Z = [[1, 0], [0, −1]]` and `X = [[0, 1], [1, 0]]`. -/
def Zt : Traceless := ⟨1, 0, 0⟩
def Xt : Traceless := ⟨0, 1, 1⟩

theorem Z_not_escape : ¬ EscapeT Zt := by
  rw [escape_iff_not_square]; exact fun hn => hn ⟨1, by simp only [Traceless.sq, Zt]; grind⟩

theorem X_not_escape : ¬ EscapeT Xt := by
  rw [escape_iff_not_square]; exact fun hn => hn ⟨1, by simp only [Traceless.sq, Xt]; grind⟩

/-- **Over `ℚ` an exterior element can be an escape.** `J D` for the exterior remainder
`D = ⟨1/4, 1/2, 0⟩` of `NoRationalPort` has `sq = 3/16 > 0` and no rational port. -/
theorem exterior_rational_escape :
    0 < (ofForm (remainder 1 0 (1 / 2))).sq ∧ EscapeT (ofForm (remainder 1 0 (1 / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [sq_ofForm, NoRationalPort.remainder_exterior]; grind
  · rw [escape_iff_no_port]
    intro d hd
    rw [fixPoly_ofForm] at hd
    obtain ⟨hu, hw⟩ := NoRationalPort.no_rational_port d.u d.w hd
    rcases d.ne with e | e
    · exact e hu
    · exact e hw

/-! ## 4. Over `ℚ(i)`: the obstruction becomes a conjugate pair -/

section Complex

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.ComplexChange

/-- A complex direction. -/
structure DirC where
  u : GQ
  w : GQ
  ne : u ≠ 0 ∨ w ≠ 0

def SameDirC (d d' : DirC) : Prop := ComplexChange.Same d.u d.w d'.u d'.w

theorem appC_ne (A : CT) (u w : GQ) (h : A.app u w ≠ (0, 0)) :
    (A.app u w).1 ≠ 0 ∨ (A.app u w).2 ≠ 0 := by
  refine Classical.byContradiction fun hn => h ?_
  have h1 : (A.app u w).1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
  have h2 : (A.app u w).2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
  exact Prod.ext h1 h2

def actC (A : CT) (d : DirC) : DirC :=
  if h : A.app d.u d.w = (0, 0) then d else ⟨(A.app d.u d.w).1, (A.app d.u d.w).2, appC_ne A _ _ h⟩

theorem fixPolyC_wedge (A : CT) (u w : GQ) :
    A.fixPoly u w = u * (A.app u w).2 - w * (A.app u w).1 := by
  simp only [CT.fixPoly, CT.app]; ext <;> simp <;> grind

theorem negC_eq_zero (z : GQ) : -z = 0 ↔ z = 0 := by
  constructor
  · intro e; have h1 := congrArg GQ.re e; have h2 := congrArg GQ.im e
    ext <;> simp at h1 h2 ⊢ <;> grind
  · intro e; rw [e]; ext <;> simp

theorem sameC_act_eq (A : CT) (u w : GQ) :
    (A.app u w).1 * w - (A.app u w).2 * u = -(A.fixPoly u w) := by
  simp only [CT.fixPoly, CT.app]; ext <;> simp <;> grind

theorem actC_same_iff (A : CT) (d : DirC) : SameDirC (actC A d) d ↔ A.fixPoly d.u d.w = 0 := by
  unfold actC SameDirC
  by_cases h : A.app d.u d.w = (0, 0)
  · simp only [h, dite_true, ComplexChange.Same]
    rw [fixPolyC_wedge, h]
    constructor <;> intro _ <;> ext <;> simp <;> grind
  · simp only [h, dite_false, ComplexChange.Same]
    rw [sameC_act_eq, negC_eq_zero]

def EscapeC (A : CT) : Prop := Escape SameDirC (actC A)

theorem escapeC_iff_no_port (A : CT) : EscapeC A ↔ ∀ d : DirC, A.fixPoly d.u d.w ≠ 0 := by
  unfold EscapeC
  rw [escape_iff_moves_all]
  exact forall_congr' fun d => not_congr (actC_same_iff A d)

/-- **Over `ℚ(i)` the interior duality is no longer an escape:** it leaves `[1 : i]` where it is. -/
theorem J_not_escape_complex : ¬ EscapeC ComplexChange.J := by
  rw [escapeC_iff_no_port]
  intro h
  exact h ⟨1, I, Or.inl (by decide)⟩ (J_ports.1.2)

/-- **Its fixed directions are a conjugate pair.** `[1 : i]` and `[1 : −i]` are fixed by `J`, are
different, and conjugation carries one to the other. -/
theorem J_fixed_pair :
    SameDirC (actC ComplexChange.J ⟨1, I, Or.inl (by decide)⟩) ⟨1, I, Or.inl (by decide)⟩ ∧
      SameDirC (actC ComplexChange.J ⟨1, -I, Or.inl (by decide)⟩) ⟨1, -I, Or.inl (by decide)⟩ ∧
      ¬ ComplexChange.Same 1 I 1 (-I) ∧ conj I = -I := by
  obtain ⟨p1, p2, d, c⟩ := J_ports
  exact ⟨(actC_same_iff _ _).mpr p1.2, (actC_same_iff _ _).mpr p2.2, d, c⟩

/-- **No fixed direction of a rational interior element is fixed by conjugation.** -/
theorem interior_fixed_not_real (A : Traceless) (h : A.sq < 0) (d : DirC)
    (hd : SameDirC (actC (ofReal A) d) d) :
    (ofReal A).fixPoly (conj d.u) (conj d.w) = 0 ∧ ¬ ComplexChange.Same d.u d.w (conj d.u) (conj d.w) := by
  rw [actC_same_iff] at hd
  obtain ⟨⟨-, p⟩, n⟩ := real_interior_ports_swap A h d.u d.w ⟨d.ne, hd⟩
  exact ⟨p, n⟩

end Complex

end ObeliskV6.Forms.Diagonal
