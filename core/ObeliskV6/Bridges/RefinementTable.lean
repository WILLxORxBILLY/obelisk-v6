import ObeliskV6.Bridges.OneFormSandwich
import ObeliskV6.Bridges.ConeSign

/-!
# Join: the four quadratic refinements of the commutator sign, their groups and their walls

Lean core only; closed by `decide`. Joins `Bridges.OneFormSandwich` (the words' refinement
`q(a) = ω(a, a)` of the linking sign `χ`, with bosonic walls `⟨X⟩`, `⟨Z⟩`) to `Bridges.ConeSign`
(the cone's quaternion lift `F̂`, `ĉ`), through one table: every quadratic refinement of `χ` on
`K = ℤ/2 × ℤ/2`, its extension group, its Gauss sum and its bosonic walls.

**The construction.** `K` is `Cocycles.Z2xZ2.G`, with `X = (0, 1)` and `Z = (1, 0)`
(`LadderBoundaries.gX`, `gZ`). The commutator sign is `χ(a, b) = a₁b₂ + a₂b₁` (`chiB`; it is
`LadderSurface.chi` mod 2, `chiB_eq_chi`). A quadratic refinement is a `q : K → ℤ/2` with
`q(a + b) = q(a) + q(b) + χ(a, b)`; it is fixed by `q(X)` and `q(Z)` (`refine`,
`refine_is_refinement`, `refinements_all`). Its extension of `K` by `ℤ/2` multiplies the lifts
`W(a) = X^{a₂} Z^{a₁}` with the bilinear cocycle `β(a, b) = a₁b₂ + q(X) a₂b₂ + q(Z) a₁b₁`, whose
diagonal is `q` (`beta_diag`): `W(a)² = (−1)^{q(a)}`, and `W(a)`, `W(b)` commute up to `χ`.

**Proved.**
* `words_row`: the words' refinement (`q(X) = q(Z) = 0`, `q(XZ) = 1`; it is `OneFormSandwich.qf`,
  `qWords_eq_qf`) has extension `D₄`, Gauss sum `Σ (−1)^q = +2`, and bosonic walls `⟨X⟩`, `⟨Z⟩`,
  the walls of `OneFormSandwich.quadratic_lagrangians` (`words_walls_eq`).
* `cone_row`: the cone's refinement (`q = 1` on `X`, `Z`, `XZ`) has extension `Q₈`, Gauss sum
  `−2`, and no bosonic wall.
* `table_all`: the other two refinements are `D₄`, `+2`, with walls `⟨Z⟩, ⟨XZ⟩` and `⟨X⟩, ⟨XZ⟩`.
* `differ_by_character`: `q_cone(a) = q_words(a) + a₁ + a₂`: two refinements differ by a
  character of `K`.
* `cone_lift_hom`, `cone_lift_injective`: the cone's extension is the group of `ConeSign`'s
  quaternion lift: `(s, a) ↦ (−1)^s F̂^{a₂} ĉ^{a₁}` is an injective homomorphism into the signed
  blades of `ConeSign.bmul`.
* `s3_torsor`: the six automorphisms of `K` (`GL(2, 𝔽₂) = Sp(2, 𝔽₂) ≅ S₃`) act on the 6 pairs
  (refinement with Gauss sum `+2`, bosonic wall of it) simply transitively.
  `cone_fixed`: the cone's refinement is kept by all six (its Gauss sum is the Arf invariant).
* `extension_classes`: all 8 bilinear cocycles `β(a, b) = u a₁b₂ + x a₂b₂ + z a₁b₁`:
  `u = 0` gives `ℤ/2³` (`x = z = 0`) and three `ℤ/4 × ℤ/2`; `u = 1` gives three `D₄` and one `Q₈`.
  Each group is named by whether it is abelian and how many elements of order 4 it has (`0, 4,
  2, 6`), which separates these four groups of order 8.

So the one commutator sign has two kinds of refinement: three with Gauss sum `+2`, each with two
bosonic walls and extension `D₄`, permuted by the symmetries of `K`; and one, the cone's, with
Gauss sum `−2`, no wall, extension `Q₈`, fixed by every symmetry.

Not built here: the Drinfeld centres of `Vec_{Q₈}` and `Vec_{D₈}` (22 simples each), the
anomaly class as `4γ`, the gapped boundaries of the `D₈` bulk, and the pentagonator.
-/
namespace ObeliskV6.Bridges.RefinementTable

open ObeliskV6.Cocycles.Z2xZ2

def gX : G := (false, true)
def gZ : G := (true, false)
def gXZ : G := (true, true)

theorem gens_eq : gX = LadderBoundaries.gX ∧ gZ = LadderBoundaries.gZ ∧ gXZ = LadderBoundaries.gXZ :=
  ⟨rfl, rfl, rfl⟩

/-- The commutator sign `χ(a, b) = a₁b₂ + a₂b₁`. -/
def chiB (a b : G) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)

theorem chiB_eq_chi :
    allG.all (fun a => allG.all fun b => chiB a b == (LadderSurface.chi a b % 2 == 1)) = true := by
  decide

/-- The refinement with `q(X) = r.1`, `q(Z) = r.2`. -/
def refine (r : Bool × Bool) (a : G) : Bool := (r.1 && a.2) ^^ (r.2 && a.1) ^^ (a.1 && a.2)

def isRefinement (q : G → Bool) : Bool :=
  allG.all fun a => allG.all fun b => q (add a b) == (q a ^^ q b ^^ chiB a b)

def allR : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

theorem refine_is_refinement : allR.all (fun r => isRefinement (refine r)) = true := by decide

/-- **Every refinement is one of the four.** -/
theorem refinements_all (q : G → Bool) (hq : isRefinement q = true) (h0 : q zero = false) :
    ∀ a, q a = refine (q gX, q gZ) a := by
  have hxz : q gXZ = !(q gZ ^^ q gX) := by
    simp only [isRefinement, allG, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq] at hq
    have := hq.2.2.1.2.1
    simpa [add, gX, gZ, gXZ, chiB] using this
  intro a
  obtain ⟨a1, a2⟩ := a
  cases a1 <;> cases a2
  · simpa [refine, zero] using h0
  · simp [refine, gX]
  · simp [refine, gZ]
  · cases hX : q gX <;> cases hZ : q gZ <;> simp_all [refine, gXZ]

def qWords : G → Bool := refine (false, false)
def qCone : G → Bool := refine (true, true)

theorem qWords_eq_qf :
    allG.all (fun a => qWords a == (OneFormSandwich.qf a == 1)) = true := by decide

/-- **Two refinements differ by a character.** -/
theorem differ_by_character : ∀ a : G, qCone a = (qWords a ^^ (a.1 ^^ a.2)) := by
  intro a
  obtain ⟨a1, a2⟩ := a
  cases a1 <;> cases a2 <;> rfl

/-- The bilinear cocycle `u a₁b₂ + x a₂b₂ + z a₁b₁`. -/
def betaG (c : Bool × Bool × Bool) (a b : G) : Bool :=
  (c.1 && a.1 && b.2) ^^ (c.2.1 && a.2 && b.2) ^^ (c.2.2 && a.1 && b.1)

/-- The cocycle of the refinement `r`: `u = 1`. -/
def beta (r : Bool × Bool) : G → G → Bool := betaG (true, r.1, r.2)

theorem beta_diag : allR.all (fun r => allG.all fun a => beta r a a == refine r a) = true := by
  decide

theorem beta_skew :
    allR.all (fun r => allG.all fun a => allG.all fun b =>
      (beta r a b ^^ beta r b a) == chiB a b) = true := by decide

/-- The extension: pairs `(s, a)`, `(s, a)(t, b) = (s + t + β(a, b), a + b)`. -/
def emul (β : G → G → Bool) (x y : Bool × G) : Bool × G := (x.1 ^^ y.1 ^^ β x.2 y.2, add x.2 y.2)

def elts : List (Bool × G) := [false, true].flatMap fun s => allG.map fun a => (s, a)

def isAbelian (β : G → G → Bool) : Bool := elts.all fun x => elts.all fun y => emul β x y == emul β y x

def order4 (β : G → G → Bool) : Nat := (elts.filter fun x => emul β x x != (false, zero)) |>.length

/-- The groups of order 8 that extend `K` by `ℤ/2`. -/
inductive Ext
  | z2cubed
  | z4z2
  | d4
  | q8
  deriving DecidableEq, Repr

def extType (β : G → G → Bool) : Option Ext :=
  match isAbelian β, order4 β with
  | true, 0 => some .z2cubed
  | true, 4 => some .z4z2
  | false, 2 => some .d4
  | false, 6 => some .q8
  | _, _ => none

def gauss (q : G → Bool) : Int := (allG.map fun a => if q a then (-1 : Int) else 1).sum

/-- Generators of the order-2 subgroups on which `q` vanishes (every order-2 subgroup is
isotropic for `χ`). -/
def walls (q : G → Bool) : List G := allG.filter fun u => u != zero && !q u

def table (r : Bool × Bool) : Option Ext × Int × List G := (extType (beta r), gauss (refine r), walls (refine r))

/-- **The words: `D₄`, `+2`, walls `⟨X⟩`, `⟨Z⟩`.** -/
theorem words_row : table (false, false) = (some .d4, 2, [gX, gZ]) := by decide

theorem words_walls_eq : walls qWords = OneFormSandwich.quadLagr := by decide

/-- **The cone: `Q₈`, `−2`, no wall.** -/
theorem cone_row : table (true, true) = (some .q8, -2, []) := by decide

theorem table_all :
    table (true, false) = (some .d4, 2, [gZ, gXZ]) ∧ table (false, true) = (some .d4, 2, [gX, gXZ]) := by
  decide

/-- **All eight bilinear cocycles.** -/
theorem extension_classes :
    ([false, true].flatMap fun u => [false, true].flatMap fun x => [false, true].map fun z =>
      extType (betaG (u, x, z))) =
      [some .z2cubed, some .z4z2, some .z4z2, some .z4z2, some .d4, some .d4, some .d4, some .q8] := by
  decide

/-- `(s, a) ↦ (−1)^s F̂^{a₂} ĉ^{a₁}`, into `ConeSign`'s signed blades. -/
def coneLift (x : Bool × G) : Int × Nat :=
  ConeSign.bmul (ConeSign.bmul (if x.1 then -1 else 1, 0) (if x.2.2 then ConeSign.Fhat else (1, 0)))
    (if x.2.1 then ConeSign.chat else (1, 0))

/-- **The cone's extension is the group of the quaternion lift.** -/
theorem cone_lift_hom :
    elts.all (fun x => elts.all fun y =>
      coneLift (emul (beta (true, true)) x y) == ConeSign.bmul (coneLift x) (coneLift y)) = true := by
  decide

theorem cone_lift_injective :
    elts.all (fun x => elts.all fun y => coneLift x != coneLift y || x == y) = true := by decide

/-- An automorphism of `K`: images of `X` and `Z`. -/
def auts : List (G × G) :=
  [(gX, gZ), (gZ, gX), (gX, gXZ), (gXZ, gX), (gZ, gXZ), (gXZ, gZ)]

def autApply (g : G × G) (a : G) : G := add (if a.2 then g.1 else zero) (if a.1 then g.2 else zero)

theorem auts_are_automorphisms :
    auts.all (fun g => allG.all fun a => allG.all fun b =>
      autApply g (add a b) == add (autApply g a) (autApply g b) &&
        (a == b || autApply g a != autApply g b)) = true := by decide

/-- `g` carries `(r, u)` to `(r', u')`: `q_{r'} ∘ g = q_r` and `g u = u'`. -/
def carries (g : G × G) (P P' : (Bool × Bool) × G) : Bool :=
  (allG.all fun a => refine P'.1 (autApply g a) == refine P.1 a) && autApply g P.2 == P'.2

def evenPairs : List ((Bool × Bool) × G) :=
  (allR.filter fun r => gauss (refine r) == 2).flatMap fun r => (walls (refine r)).map fun u => (r, u)

/-- **`S₃` acts simply transitively on the pairs (even refinement, bosonic wall).** -/
theorem s3_torsor :
    evenPairs.length = 6 ∧
      evenPairs.all (fun P => evenPairs.all fun P' => (auts.filter fun g => carries g P P').length == 1) =
        true := by decide

/-- **The cone's refinement is kept by every automorphism.** -/
theorem cone_fixed : auts.all (fun g => allG.all fun a => qCone (autApply g a) == qCone a) = true := by
  decide

end ObeliskV6.Bridges.RefinementTable
