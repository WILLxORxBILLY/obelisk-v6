import ObeliskV6.Cocycles.Ladder
import ObeliskV6.Bridges.SignedWords
import ObeliskV6.Forms.CodePair
import ObeliskV6.Forms.HarmonicQuadruple
import ObeliskV6.Fusion.Rings

/-!
# Join: the ladder above the n = 2 boundary

Lean core only. Joins `Cocycles.Ladder` (the sign of anticommuting words), `Forms.CodePair` (two
gapped boundaries of `(ℤ/4)⁴`) and `Fusion.Rings` (the shared fusion rings), along the
emergent-boundary derivation's `n = 2` case: traceless `2 × 2` matrices, the boundary their nonzero
square-zero members, two exterior elements sharing a port exactly when their commutator is on the
boundary.

**The stated choice:** the `ℤ/4` junction words `xLab = [0, 0, 1, 1]` (Enriques, not GTVW) and
`zLab = [0, 2, 0, 2]` (GTVW, not Enriques) representing the annulus generators between the two
gapped boundaries of `Forms.CodePair`.

**1. The sign at a larger size.** `junction_is_pauli`: on the junction labels of `CodePair`,
`x = 0011` (Enriques, not GTVW) and `z = 0202` (GTVW, not Enriques), the form `β` of the bulk is
twice the commutator sign of `Bridges.SignedWords.omega`: `β(a, b) = 2 (ω(a, b) + ω(b, a)) mod 4`. The anticommuting labels on the annulus between two boundaries are the `X, Z` of
the `n = 2` construction.

**2. The angle.** `cos² = 1/n` for a rank-one form against the identity in every dimension is
`Bridges.SignedWords.rank_one_angle`. `rung_rings`: a label realises rung `n` when `a ⊗ ā`
is a sum of exactly `n` distinct invertible labels (then `d_a² = n`, `Fusion.Dimensions`). Ising's
`N` is rung 2 (`cos² = 1/2`), `TY(ℤ/3)` rung 3, `Rep(D₄)` and `TY(ℤ/4)` rung 4, `TY(ℤ/5)` rung 5; Fibonacci's
`τ` and `Rep(S₃)`'s `std` realise no rung (`τ ⊗ τ` and `std ⊗ std` contain a non-invertible label).

**3. Three exterior elements.** For traceless `2 × 2` integer matrices:
* `jacobi`: `[A,[B,C]] + [B,[C,A]] + [C,[A,B]] = 0` identically. Jacobi restricted to the strata
  gives nothing new: no associator appears at the level of the commutator.
* `triple_is_det`: the triple product `ω(A, B, C) = tr(A[B,C])`, the Cartan 3-cocycle of the Lie
  algebra, is `4` times the determinant of the coordinates `(x, z, t)` of `A, B, C`.
* `star_triple_zero`: three elements with one common port (all upper triangular in a basis whose
  first vector is the port) have `ω = 0`.
* `triangle`: three exterior elements `A, B, C` (each squaring to `I`) whose shared ports form a
  triangle (`A, B` share one, `B, C` another, `C, A` a third; each commutator is nonzero with
  square zero) have `ω(A, B, C) = −8 ≠ 0`.
So the 3-cocycle that enters with three elements is the Cartan form, and it separates a triangle
of shared ports from a star. That this form is the infinitesimal associator of the quantised
theory (Drinfeld; the Chern–Simons level as its class) is cited, not proved here.
-/
namespace ObeliskV6.Bridges.Ladder

open ObeliskV6.Cocycles.Z2xZ2 ObeliskV6.Forms.CodePair ObeliskV6.Fusion
open ObeliskV6.Bridges

/-! ## 1. The junction labels anticommute as `X` and `Z` -/

def xLab : W := [0, 0, 1, 1]
def zLab : W := [0, 2, 0, 2]

/-- The junction label `a₁ x + a₂ z`. -/
def lab (a : G) : W := addW (smul (Int.toNat (v a.1)) xLab) (smul (Int.toNat (v a.2)) zLab)

theorem junction_is_pauli :
    allG.all (fun a => allG.all fun b =>
      (beta (lab a) (lab b) : Int) =
        2 * ((SignedWords.omega a b + SignedWords.omega b a) % 2)) = true := by
  decide

/-! ## 2. The angle `cos² = 1/n` and the rungs of the test rings -/

/-- Label `a` realises rung `n`: `a ⊗ ā` is a sum of exactly `n` distinct invertible labels. -/
def Rung (F : FusionRing) (a n : Nat) : Bool :=
  F.outcomes a (F.dual a) == n &&
  allTo F.size fun c => F.N a (F.dual a) c == 0 ||
    (F.N a (F.dual a) c == 1 && F.outcomes c (F.dual c) == 1)

theorem rung_rings :
    Rung ising 2 2 = true ∧ Rung ty3 3 3 = true ∧ Rung tyKlein 4 4 = true ∧
    Rung ty4 4 4 = true ∧ Rung ty5 5 5 = true ∧
    (∀ n, n < 6 → Rung fib 1 n = false) ∧ (∀ n, n < 6 → Rung repS3 2 n = false) := by
  decide

/-! ## 3. Three exterior elements: Jacobi and the Cartan 3-cocycle -/

/-- A `2 × 2` integer matrix `[[a, b], [c, d]]`, unified with `Forms.HarmonicQuadruple.M2 Int`. -/
abbrev M2 := ObeliskV6.Forms.HarmonicQuadruple.M2 Int

def mul (P Q : M2) : M2 := ObeliskV6.Forms.HarmonicQuadruple.M2.mul P Q

def sub (P Q : M2) : M2 := ⟨P.a - Q.a, P.b - Q.b, P.c - Q.c, P.d - Q.d⟩
def plus (P Q : M2) : M2 := ⟨P.a + Q.a, P.b + Q.b, P.c + Q.c, P.d + Q.d⟩
def br (P Q : M2) : M2 := sub (mul P Q) (mul Q P)
def tr (P : M2) : Int := P.a + P.d
def zero2 : M2 := ⟨0, 0, 0, 0⟩
def one2 : M2 := ObeliskV6.Forms.HarmonicQuadruple.M2.one

/-- The traceless matrix with coordinates `(x, z, t)`: `[[x, z − t], [z + t, −x]]`. -/
def tl (x z t : Int) : M2 := ⟨x, z - t, z + t, -x⟩

theorem jacobi (A B C : M2) :
    plus (plus (br A (br B C)) (br B (br C A))) (br C (br A B)) = zero2 := by
  obtain ⟨a1, b1, c1, d1⟩ := A
  obtain ⟨a2, b2, c2, d2⟩ := B
  obtain ⟨a3, b3, c3, d3⟩ := C
  simp only [plus, br, sub, mul, ObeliskV6.Forms.HarmonicQuadruple.M2.mul, zero2,
    ObeliskV6.Forms.HarmonicQuadruple.M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `ω(A, B, C) = tr(A[B, C]) = 4 det` of the coordinates. -/
theorem triple_is_det (x1 z1 t1 x2 z2 t2 x3 z3 t3 : Int) :
    tr (mul (tl x1 z1 t1) (br (tl x2 z2 t2) (tl x3 z3 t3))) =
      4 * (x1 * (z2 * t3 - t2 * z3) - z1 * (x2 * t3 - t2 * x3) + t1 * (x2 * z3 - z2 * x3)) := by
  simp only [tr, mul, ObeliskV6.Forms.HarmonicQuadruple.M2.mul, br, sub, tl]
  grind

/-- Three traceless elements with one common port (upper triangular) have `ω = 0`. -/
theorem star_triple_zero (a1 b1 a2 b2 a3 b3 : Int) :
    tr (mul ⟨a1, b1, 0, -a1⟩ (br ⟨a2, b2, 0, -a2⟩ ⟨a3, b3, 0, -a3⟩)) = 0 := by
  simp only [tr, mul, ObeliskV6.Forms.HarmonicQuadruple.M2.mul, br, sub]
  grind

/-- Ports `[1:0], [0:1]` for `A`; `[0:1], [1:1]` for `B`; `[1:1], [1:0]` for `C`. -/
def tA : M2 := ⟨1, 0, 0, -1⟩
def tB : M2 := ⟨1, 0, 2, -1⟩
def tC : M2 := ⟨-1, 2, 0, 1⟩

/-- **A triangle of shared ports.** Each of `A, B, C` squares to `I` (exterior); each pairwise
commutator is nonzero with square zero (on the boundary: one shared port); `ω(A, B, C) = −8`. -/
theorem triangle :
    mul tA tA = one2 ∧ mul tB tB = one2 ∧ mul tC tC = one2 ∧
    br tA tB ≠ zero2 ∧ mul (br tA tB) (br tA tB) = zero2 ∧
    br tB tC ≠ zero2 ∧ mul (br tB tC) (br tB tC) = zero2 ∧
    br tC tA ≠ zero2 ∧ mul (br tC tA) (br tC tA) = zero2 ∧
    tr (mul tA (br tB tC)) = -8 := by
  decide

end ObeliskV6.Bridges.Ladder
