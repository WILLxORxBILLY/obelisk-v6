import Obelisk.Readings.MeridianSymmetry
import ObeliskV6.Cited.FusionTwo

/-!
# Join: the meridian's double cosets as the components of a fusion 2-category

Lean core only. Joins `Obelisk.Readings.MeridianSymmetry` to `ObeliskV6.Cited.FusionTwo`
(arXiv:2411.05907, Corollary E, taken as a hypothesis).

**Proved.**
* `double_coset_count`: the double cosets of the half-turn subgroup `H = ⟨sy⟩` in the order-8
  group of the signed meridian are exactly three, `axial`, `apex` and `wall`
  (`MeridianSymmetry.axial_double_coset` and its two companions identify each with a fibre of
  `coset`), of sizes 2, 2, 4.
* `meridian_double_cosets`: the same count computed from the group (`Cited.FusionTwo.Inclusion`).
* `meridian_components`: so, under Corollary E, a fusion 2-category whose inclusion of finite groups
  is `⟨sy⟩ ↪ D₄` has three connected components. One is the component of the unit (`axial`);
  the `wall` component is the one the mirror lives in, the dimension-2 line of
  `Bridges.MirrorFusion`.
* `klein_datum_nontrivial`: the pointed datum `(ℤ/2 × ℤ/2, π)` of `Cocycles.Z2xZ2` has nonzero
  class, so by Example 1.6 it gives a fusion 2-category `2Vect^π` not equivalent to `2Vect`; the
  group is the Klein group, the normalizer of `⟨sy⟩` (`MeridianSymmetry.normalizer_iff`).

Which fusion 2-category the boundary carries, with which `π` and which `A`, is not decided here.
-/
namespace ObeliskV6.Bridges.TwoCategory

open Obelisk.MeridianSymmetry
open ObeliskV6.Cited.FusionTwo

/-- The double-coset labels the eight symmetries take. -/
def cosetLabels : List Coset := (elts.map coset).eraseDups

theorem double_coset_count : cosetLabels.length = 3 := by decide

/-- `⟨sy⟩ ↪ D₄`, the order-8 group of the signed meridian. -/
def meridianInclusion : Inclusion Sym := ⟨elts, Sym.mul, inH⟩

theorem meridian_double_cosets : meridianInclusion.doubleCosetCount = 3 := by decide

theorem meridian_components (components : Nat)
    (hE : CorollaryE meridianInclusion components) : components = 3 := by
  rw [hE, meridian_double_cosets]

theorem klein_datum_nontrivial : klein.Nontrivial := klein_nontrivial

end ObeliskV6.Bridges.TwoCategory
