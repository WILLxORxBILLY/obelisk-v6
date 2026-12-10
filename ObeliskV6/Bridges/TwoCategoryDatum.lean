import Obelisk.Readings.MeridianSymmetry
import ObeliskV6.Cited.FusionTwo

/-!
# Join: a full Theorem A datum read off the meridian

Lean core only. Joins `Obelisk.Readings.MeridianSymmetry` to `ObeliskV6.Cited.FusionTwo` and
`ObeliskV6.Cocycles.Z2xZ2`.

Theorem A of arXiv:2411.05907 (quoted in `Cited.FusionTwo`) parametrises bosonic fusion
2-categories by five data: a nondegenerate braided fusion 1-category `A`; an inclusion `H ↪ G`;
a monoidal functor `ρ : H → Aut^br(A)`; a class `π ∈ H⁴(BG, ℂ×)`; and a homotopy between the
anomaly of `ρ` and `π|_H`. This module assembles all five from the meridian, with `A = Vect`.

* **`G`**: the Klein group of the signed meridian, the normalizer of the half-turn
  (`MeridianSymmetry.normalizer_iff`). `toSym` identifies `ℤ/2 × ℤ/2` (the group of
  `Cocycles.Z2xZ2`) with it: `toSym_mul`, `toSym_in_klein`, `toSym_injective`, and every Klein
  element is hit (`toSym_onto_klein`). `(1, 0) ↦ sx`, `(0, 1) ↦ sy`, `(1, 1) ↦ c`.
* **`H`**: the half-turn subgroup `⟨sy⟩`, `{(0,0), (0,1)}` (`inHG_iff`).
* **`A = Vect`, `ρ` trivial**: the anomaly of the trivial functor is zero.
* **`π`**: `Cocycles.Z2xZ2.pi`, with nonzero class (`Cited.FusionTwo.klein_nontrivial`).
* **The homotopy**: `pi_vanishes_on_H`: `π` restricted to `H` is zero on the nose, so the zero
  homotopy joins it to the zero anomaly. (Any `π` would do here up to homotopy, since
  `H⁴(ℤ/2, ℂ×) = 0`; with this `π` no choice is needed.)

So `(Vect, ⟨sy⟩ ↪ Klein, trivial, π, 0)` is a Theorem A datum, and by the citation it names a
bosonic fusion 2-category whose `π` is not trivial. `double_coset_klein_iff`: the double cosets
of `H` in this `G` are the two cosets `x₁ = 0` (the axial ones, `e, sy`) and `x₁ = 1` (the ones
through `A`, `sx, c`), so under Corollary E it has two connected components
(`klein_components`). Against `Bridges.TwoCategory.meridian_components` (three, for
`⟨sy⟩ ↪ D₄`): the `wall` component, where the mirror lives, is exactly what is lost when `G` is cut
from `D₄` down to the normalizer.

Not built here: the 2-category itself (objects, 1-morphisms, the associator from `π`), and
whether the boundary's `G` is the Klein group or all of `D₄`.
-/
namespace ObeliskV6.Bridges.TwoCategoryDatum

open Obelisk.MeridianSymmetry
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Cited.FusionTwo

/-- `false ↦ +`, `true ↦ −`. -/
def sgn (b : Bool) : Sign := if b then .neg else .pos

/-- `ℤ/2 × ℤ/2` as the Klein group of the meridian: no swap, signs `(x₁, x₂)`. -/
def toSym (g : G) : Sym := ⟨false, sgn g.1, sgn g.2⟩

theorem toSym_mul (g h : G) : toSym (add g h) = (toSym g).mul (toSym h) := by
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem toSym_in_klein (g : G) : inKlein (toSym g) = true := rfl

theorem toSym_injective (g h : G) (e : toSym g = toSym h) : g = h := by
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | (exact absurd e (by decide))

theorem toSym_onto_klein (s : Sym) (hs : inKlein s = true) : ∃ g : G, toSym g = s := by
  obtain ⟨sw, ex, ey⟩ := s
  cases sw
  · cases ex <;> cases ey
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
  · simp [inKlein] at hs

theorem toSym_values :
    toSym (true, false) = sx ∧ toSym (false, true) = sy ∧ toSym (true, true) = c ∧
      toSym zero = e := by
  decide

/-- Membership in `H = ⟨sy⟩`, read in `ℤ/2 × ℤ/2`. -/
def inHG (g : G) : Bool := !g.1

theorem inHG_iff (g : G) : inHG g = true ↔ inH (toSym g) = true := by
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;> decide

/-- **The homotopy datum.** `π` is zero on `H`. -/
theorem pi_vanishes_on_H (a b c d : G) (ha : inHG a = true) : pi a b c d = 0 := by
  obtain ⟨a1, a2⟩ := a
  cases a1
  · simp [pi, v]
  · simp [inHG] at ha

/-- Double cosets of `H` in the Klein group: `g, g'` lie in one exactly when `g₁ = g'₁`. -/
theorem double_coset_klein_iff (g g' : G) :
    (∃ h1 h2 : G, inHG h1 = true ∧ inHG h2 = true ∧ add h1 (add g h2) = g') ↔ g.1 = g'.1 := by
  obtain ⟨a, b⟩ := g
  obtain ⟨a', b'⟩ := g'
  constructor
  · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩, hx, hy, hsum⟩
    cases x1
    · cases y1
      · simp only [add, Prod.mk.injEq] at hsum
        cases a <;> cases a' <;> simp_all
      · simp [inHG] at hy
    · simp [inHG] at hx
  · intro h
    simp only at h
    subst h
    refine ⟨zero, (false, xor b b'), rfl, rfl, ?_⟩
    cases a <;> cases b <;> cases b' <;> rfl

/-- The two double-coset labels. -/
def kleinLabels : List Bool := (allG.map (fun g => g.1)).eraseDups

theorem klein_label_count : kleinLabels.length = 2 := by decide

/-- Under Corollary E, `⟨sy⟩ ↪ Klein` gives two connected components. -/
theorem klein_components (components : Nat)
    (hE : CorollaryE components kleinLabels.length) : components = 2 := by
  rw [hE, klein_label_count]

end ObeliskV6.Bridges.TwoCategoryDatum
