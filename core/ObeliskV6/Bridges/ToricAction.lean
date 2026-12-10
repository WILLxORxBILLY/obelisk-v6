import ObeliskV6.Bridges.ToricDatum
import ObeliskV6.Cited.PointedBraided

/-!
# Join: the mirror acts on the toric code; the datum with `ρ = e ↔ m` and the braided category

Lean core only. Continues `Bridges.ToricDatum`. Cited facts in `Cited.PointedBraided`
(Drinfeld–Gelaki–Nikshych–Ostrik Prop. 2.41, Joyal–Street; Barkeshli–Bonderson–Cheng–Wang §I.1.1).

**1. The action.** `ρ` sends the generator `sy` of `H = ⟨sy⟩` to the swap `e ↔ m` of the metric
group `A = (ℤ/2 × ℤ/2, q)`: the duality `H = [[1, 1], [1, −1]]` of `Bridges.SpinBoundary`, which
swaps the `X` and `Z` port pairs and fixes `XZ`. `rho_preserves_q`: it preserves `q`; `rho_hom`: it
is a homomorphism `H → O(A, q)`. So `H = ⟨sy⟩` needs no change.

**2. The obstruction and the choices vanish.** For a cyclic group of order 2 with generator acting
by `t`, `H^odd = ker(1 + t) / im(1 − t)` and `H^even>0 = ker(1 − t) / im(1 + t)` (the standard
periodic resolution; not proved here). With `t` the swap on `ℤ/2 × ℤ/2`, `1 + t` and `1 − t` agree
mod 2, and `kernel_eq_image`: both kernels and both images are `{0, f}` (`f = XZ`). So
`H³_ρ(ℤ/2, A) = 0` and `H²_ρ(ℤ/2, A) = 0`: by BBCW (`Fractionalization`, cited) the action
fractionalizes, and uniquely (`fractionalization_unique`). The anomaly of `ρ` lies in
`H⁴(Bℤ/2, ℂ×) = 0` (standard), so it matches `π|_H = 0` with no choice.

**3. The datum.** `toricRhoDatum`: `A` the toric code's metric group, `H = ⟨sy⟩ ↪ G = Klein`,
`ρ(sy) = e ↔ m`, `π` the nonzero class, `π|_H = 0`.

**4. The braided category, with the gap closed.** `toric_category`: under DGNO Prop. 2.41 (the
functor from pointed braided fusion categories to pre-metric groups is an equivalence; Joyal–
Street), the metric group `(ℤ/2 × ℤ/2, q)` comes from a pointed braided fusion category, unique up
to braided equivalence: the toric code `Z(Vec_{ℤ/2})`, with `e = X`, `m = Z`, `f = XZ`. So the unit
of the 2-category carries the toric code's braiding and the mirror's action on it.
-/
namespace ObeliskV6.Bridges.ToricAction

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderSurface
open ObeliskV6.Bridges.OneFormSandwich

/-! ## 1. The action -/

/-- `ρ(h)` on `A`: the swap for the generator `sy = (false, true)` of `H`, the identity for `0`. -/
def rho (h : G) (a : G) : G := if h == (false, true) then swap a else a

def hList : List G := [zero, (false, true)]

theorem rho_preserves_q :
    hList.all (fun h => allG.all fun a => qf (rho h a) == qf a) = true := by decide

theorem rho_hom :
    hList.all (fun h => hList.all fun h' => allG.all fun a =>
      rho (add h h') a == rho h (rho h' a)) = true := by decide

theorem rho_is_mirror : rho (false, true) LadderBoundaries.gX = LadderBoundaries.gZ ∧
    rho (false, true) LadderBoundaries.gZ = LadderBoundaries.gX ∧
    rho (false, true) LadderBoundaries.gXZ = LadderBoundaries.gXZ := by decide

/-! ## 2. The obstruction and the choices -/

/-- `1 + t` on `A`, `t` the swap (mod 2 also `1 − t`). -/
def normMap (a : G) : G := add a (swap a)

def kerNorm : List G := allG.filter (fun a => normMap a == zero)
def imNorm : List G := (allG.map normMap).eraseDups

theorem kernel_eq_image :
    kerNorm = [zero, LadderBoundaries.gXZ] ∧ imNorm = [zero, LadderBoundaries.gXZ] := by decide

/-- Under BBCW, with both groups zero, the fractionalization exists and is unique. -/
theorem fractionalization_unique (existsFrac uniqueFrac : Prop)
    (h : ObeliskV6.Cited.PointedBraided.Fractionalization (kerNorm = imNorm) (kerNorm = imNorm)
      existsFrac uniqueFrac) : existsFrac ∧ uniqueFrac :=
  ⟨h.1 (kernel_eq_image.1.trans kernel_eq_image.2.symm),
    h.2 (kernel_eq_image.1.trans kernel_eq_image.2.symm) (kernel_eq_image.1.trans kernel_eq_image.2.symm)⟩

/-! ## 3. The datum -/

structure RhoDatum extends ToricDatum.MetricDatum where
  rhoA : G → G → G
  rho_q : hList.all (fun h => allG.all fun a => qA (rhoA h a) == qA a) = true
  rho_hom : hList.all (fun h => hList.all fun h' => allG.all fun a =>
    rhoA (add h h') a == rhoA h (rhoA h' a)) = true

def toricRhoDatum : RhoDatum where
  toMetricDatum := ToricDatum.toricDatum
  rhoA := rho
  rho_q := by decide
  rho_hom := by decide

/-! ## 4. The braided category -/

/-- The nondegeneracy check of a quadratic form on `ℤ/2 × ℤ/2` (in units of `1/2`). -/
def NondegQuadratic (q : G → Int) : Prop :=
  allG.all (fun a => a == zero || allG.any (fun b => (q (add a b) - q a - q b) % 2 == 1)) = true

theorem qf_nondeg : NondegQuadratic qf := by unfold NondegQuadratic; decide

/-- **Under Joyal–Street (DGNO Prop. 2.41)** the toric metric group comes from a pointed braided
fusion category, unique up to braided equivalence. -/
theorem toric_category (fromGroup : (G → Int) → Prop)
    (h : ObeliskV6.Cited.PointedBraided.PreMetricEquivalence NondegQuadratic fromGroup) :
    fromGroup qf :=
  h qf qf_nondeg

end ObeliskV6.Bridges.ToricAction
