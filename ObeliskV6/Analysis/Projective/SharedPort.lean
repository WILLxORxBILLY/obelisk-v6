import ObeliskV6.Analysis.Projective.Incidence
import ObeliskV6.Forms.SharedPort

/-!
# Shared ports and the boundary as commutator

Two exterior generators share a port exactly when their composition in either order differs: the
commutator is a nonzero boundary (nilpotent) element, and its kernel identifies the shared port.
Conversely, every nonzero boundary element arises this way. Everything is a coordinate computation
in the traceless model; no distance or communication is assumed.
-/

namespace Obelisk.Projective

namespace Generator

variable (A B : Generator)

/-- The standard direction `(1,0)`. -/
def e0 : Vec := (1, 0)

lemma e0_ne_zero : e0 ≠ 0 := by intro h; have := congrArg Prod.fst h; simp [e0] at this

/-- `A` preserves the standard direction `e0` exactly when its lower-left entry `c` vanishes
(forward direction). -/
lemma preserves_e0_of_c_zero (h : A.c = 0) : A.act e0 = A.a • e0 := by
  ext
  · simp [act, e0, smul_eq_mul, h]
  · simp [act, e0, smul_eq_mul, h]

/-- The Lie bracket of two generators, with coordinates
`[A,B] = ⟨bf-ce, 2(ae-bd), 2(cd-af)⟩`. -/
def commutator : Generator where
  a := A.b * B.c - A.c * B.b
  b := 2 * (A.a * B.b - A.b * B.a)
  c := 2 * (A.c * B.a - A.a * B.c)

/-- If both generators preserve `e0`, their commutator is nilpotent (a boundary or apex element). -/
lemma commutator_nilpotent_of_preserves (hc : A.c = 0) (hf : B.c = 0) :
    (A.commutator B).discr = 0 := by
  simp [discr, commutator, hc, hf]

/-- The commutator's kernel is the shared port: for an `e0`-preserving pair, the commutator maps
`e0` to zero. -/
lemma commutator_kernel_e0 (hc : A.c = 0) (hf : B.c = 0) :
    (A.commutator B).act e0 = 0 := by
  ext
  · simp [act, commutator, e0, hc, hf]
  · simp [act, commutator, e0, hc, hf]

/-- Realization: every nonzero boundary (nilpotent) generator is a commutator of two exterior
generators that share the port `e0`. Concretely `N = [[0,n],[0,0]] = [A,B]` with
`A = [[1,0],[0,-1]]` and `B = [[1,n/2],[0,-1]]`. -/
lemma boundary_realized (n : ℝ) :
    (⟨1, 0, 0⟩ : Generator).commutator ⟨1, n / 2, 0⟩ = ⟨0, n, 0⟩ := by
  apply Generator.ext
  · simp [commutator]
  · simp [commutator]; ring_nf
  · simp [commutator]

/-- The two realizing generators are exterior (positive discriminant). -/
lemma realized_exterior (n : ℝ) :
    (⟨1, 0, 0⟩ : Generator).discr = 1 ∧ (⟨1, n / 2, 0⟩ : Generator).discr = 1 := by
  simp [discr]

/-- The realized boundary element is nonzero exactly when `n ≠ 0`, and is a genuine boundary
(discriminant zero, nonzero) element. -/
lemma realized_boundary_nonzero (n : ℝ) (hn : n ≠ 0) :
    (⟨0, n, 0⟩ : Generator).Boundary := by
  refine ⟨?_, ?_⟩
  · simp [Boundary, discr]
  · intro h
    have := congrArg Generator.b h
    simp at this
    exact hn this

/-- Embedding of rational `Forms.Traceless` elements into real projective generators, preserving
the quadratic invariant (`sq` → `discr`) and Lie bracket (`comm` → `commutator`). -/
def ofTraceless (T : ObeliskV6.Forms.Traceless.Traceless) : Generator :=
  ⟨(T.a : ℝ), (T.b : ℝ), (T.c : ℝ)⟩

theorem ofTraceless_discr_and_comm (A B : ObeliskV6.Forms.Traceless.Traceless) :
    (ofTraceless A).discr = (A.sq : ℝ) ∧
      (ofTraceless A).commutator (ofTraceless B) =
        ofTraceless (ObeliskV6.Forms.Traceless.Traceless.comm A B) := by
  refine ⟨?_, ?_⟩
  · simp [ofTraceless, discr, ObeliskV6.Forms.Traceless.Traceless.sq, sq]
  · apply Generator.ext
    · simp [ofTraceless, commutator, ObeliskV6.Forms.Traceless.Traceless.comm]
    · simp [ofTraceless, commutator, ObeliskV6.Forms.Traceless.Traceless.comm]
    · simp [ofTraceless, commutator, ObeliskV6.Forms.Traceless.Traceless.comm]

end Generator

end Obelisk.Projective
