import ObeliskV6.Bridges.FourStates
import ObeliskV6.Bridges.SpinBoundary
import ObeliskV6.Bridges.TwoCategoryDatum

/-!
# Join: the four states carry the e–m linking; a Theorem A datum with the toric code on the unit

Lean core only. Joins `Bridges.FourStates` (the dihedral quandle braiding `B`), `Bridges.OneFormSandwich`
(the linking `χ` and refinement `q` of the surfaces `X, Z, XZ`), `Bridges.TwoCategoryDatum` and
`Cited.ENO` / `Cited.FusionTwo`.

**1. The double braiding is the linking.** Send each of the four states to the surface over it:
*is* and *is not* (the pair of the first duality) to the electric surface `X`, *neither* and
*both* (the pair of the second) to the magnetic surface `Z` (`over`). `monodromy_is_linking`: the
double braiding `B²` fixes a pair of states exactly when `χ` of the surfaces over them is `0`; it
moves the pair exactly when one lies over `X` and the other over `Z`. So the braiding of the four
distinctions is the e–m braiding of the toric code, with two states over each boson: within a
pair the double braiding is trivial (the bosons have trivial self-monodromy, `q(X) = q(Z) = 0`),
across the pairs it is the mutual sign `−1`. `B` itself is not the linking: `B` has order 4 and
moves states within the fibres; only its square is read by `χ`.

**2. The unit's braiding.** `Bridges.TwoCategoryDatum` built a Theorem A datum (arXiv:2411.05907,
quoted in `Cited.FusionTwo`) with `A = Vect`, whose braiding on the unit is trivial. Replace `A`
by the metric group `(ℤ/2 × ℤ/2, q)` of `Bridges.OneFormSandwich`:
* `toric_metric`: `q(a) = ω(a, a)` is the hyperbolic form `q(a, f) = f(a)` on `A ⊕ A*` with
  `A = ℤ/2` (Etingof–Nikshych–Ostrik §2.4, quoted in `Cited.ENO`: "A ⊕ A* is a metric group, with
  hyperbolic quadratic form q(a, f) := f(a)"); its polarization `χ` is nondegenerate
  (`LadderSurface.chi_nondegenerate`): a metric group. Its values are the toric code's spins:
  `q = 0` on `X` (e) and `Z` (m), `q = 1/2` on `XZ` (the fermion f) (`OneFormSandwich.q_values`).
* `toricDatum`: the five data of Theorem A with `A` this metric group, `H = ⟨sy⟩ ↪ G = Klein`,
  `ρ` trivial, `π` the nonzero class of `Cocycles.Z2xZ2`, and the homotopy `π|_H = 0`
  (`TwoCategoryDatum.pi_vanishes_on_H`). With `H` trivial (Example 1.6) the 2-category is
  `2Vect^π_G ⊠ Mod(A)`, and `ΩC` has the braiding of `A`.

**Who carries it.** The braiding on the unit is carried by the exterior words `X`, `Z` (the bosons
`e`, `m`, the two bosonic boundaries of `SpinBoundary`) and the interior word `XZ` (the fermion
`f`, the spin boundary); its mutual sign is the commutator sign `XZ = −ZX`; on the four
distinctions it is the double braiding of `R₄`.

**The gap, stated.** That a metric group determines a nondegenerate braided fusion category (the
pointed braided category with that `q`; Joyal–Street) is not quoted in this repository. Until it
is, `toricDatum` is a Theorem A datum whose `A` is given by its metric group, and the passage to
the braided category is the missing citation. Also not built: a nontrivial `ρ` (the duality
`e ↔ m` acting on `A`, which the mirror realises); its anomaly lives in `H⁴(Bℤ/2, ℂ×) = 0`, but
lifting the action to a monoidal functor `H → Aut^br(A)` has its own obstruction, not computed here.
-/
namespace ObeliskV6.Bridges.ToricDatum

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderSurface
open ObeliskV6.Bridges.OneFormSandwich

/-! ## 1. The double braiding is the linking -/

/-- The surface over a state (labels of `FourStates`: *is* `0`, *neither* `1`, *is not* `2`,
*both* `3`): the first duality's pair over `X`, the second's over `Z`. -/
def over (x : Nat) : G := if x % 2 == 0 then LadderBoundaries.gX else LadderBoundaries.gZ

theorem monodromy_is_linking :
    FourStates.pairs4.all (fun p =>
      (FourStates.Bq (FourStates.Bq p) == p) == (chi (over p.1) (over p.2) == 0)) = true := by
  decide

theorem over_values : over 0 = LadderBoundaries.gX ∧ over 2 = LadderBoundaries.gX ∧
    over 1 = LadderBoundaries.gZ ∧ over 3 = LadderBoundaries.gZ := by decide

/-! ## 2. The toric code on the unit -/

/-- `q` as the hyperbolic form on `ℤ/2 ⊕ (ℤ/2)*`: `q(a, f) = f(a)`, mod 2. -/
def hyperbolic (a : G) : Int := ((if a.1 then 1 else 0) * (if a.2 then 1 else 0)) % 2

theorem toric_metric :
    allG.all (fun a => qf a == hyperbolic a) = true ∧
    allG.all (fun a => a == zero || allG.any (fun b => chi a b == 1)) = true ∧
    qf LadderBoundaries.gX = 0 ∧ qf LadderBoundaries.gZ = 0 ∧ qf LadderBoundaries.gXZ = 1 := by
  decide

/-- A Theorem A datum whose braided part is given by a metric group on `ℤ/2 × ℤ/2`. -/
structure MetricDatum where
  /-- The quadratic form of `A`, in units of `1/2`. -/
  qA : G → Int
  /-- Its polarization is nondegenerate. -/
  nondeg : allG.all (fun a => a == zero ||
    allG.any (fun b => (qA (add a b) - qA a - qA b) % 2 == 1)) = true
  /-- `H ⊂ G`, by membership. -/
  inH : G → Bool
  /-- The degree-4 class on `G`. -/
  piG : G → G → G → G → Int
  /-- The homotopy datum: `π` vanishes on `H` (with `ρ` trivial its anomaly is zero). -/
  vanish : allG.all (fun a => !inH a || allG.all (fun b => allG.all fun c => allG.all fun d =>
    piG a b c d == 0)) = true

/-- `A` the toric code's metric group, `H = ⟨sy⟩`, `π` of `Cocycles.Z2xZ2`. -/
def toricDatum : MetricDatum where
  qA := qf
  nondeg := by decide
  inH := TwoCategoryDatum.inHG
  piG := pi
  vanish := by decide

/-- The datum's `A` is the toric code's metric group, and its `π` is the nonzero class. -/
theorem toricDatum_spec :
    toricDatum.qA LadderBoundaries.gXZ = 1 ∧ toricDatum.qA LadderBoundaries.gX = 0 ∧
    ObeliskV6.Cited.FusionTwo.klein.Nontrivial :=
  ⟨by decide, by decide, ObeliskV6.Cited.FusionTwo.klein_nontrivial⟩

end ObeliskV6.Bridges.ToricDatum
