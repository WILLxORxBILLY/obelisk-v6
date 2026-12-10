import ObeliskV6.Bridges.WindingCondensate

/-!
# Join: reversing one field's winding is the mirror's `e ↔ m` after condensation

Lean core only. Continues `Bridges.WindingCondensate`: one field's windings `ℤ/4` with
`q(x) = x²/8`, its mirror with `−q`, and the condensate `H = ⟨(2, 2)⟩`, which leaves the toric
code's metric group on `H^⊥/H`.

**1. The symmetries of the double.** `isoms`: the group automorphisms `M` of `ℤ/4 × ℤ/4` (all `256`
integer matrices mod 4 are searched) with `Q(Mv) = Q(v)` are exactly the four sign changes
`(x, y) ↦ (±x, ±y)`. Each field's winding can be reversed alone. `antiIsoms`: those with
`Q(Mv) = −Q(v)` are exactly the four sign changes composed with the swap `(x, y) ↦ (y, x)`, which
exchanges the field with its mirror. Together they form a group of order 8. `rot` (`(x, y) ↦
(y, −x)`) has order 4 (`rot_order`), and with the swap it generates the dihedral group of order 8
(`swap_rot`).

**2. What survives the condensate.** Every one of these maps `H` to `H` and `H^⊥` to `H^⊥`
(`preserve_H`, `preserve_perp`), so each acts on `H^⊥/H`:
* `rev_is_em`: reversing one field's winding, `(x, y) ↦ (−x, y)`, acts as the mirror `e ↔ m`,
  fixing `1` and `f`. The same holds for reversing the other field's winding.
* `both_trivial`: reversing both acts trivially.
* `swap_trivial`: exchanging the field with its mirror acts trivially on the four sectors. It
  reverses `Q`, but `Q` on `H^⊥/H` takes only the real values `0, 1/2`, so nothing is changed.

So the mirror `e ↔ m` of `Bridges.ToricAction` is the reversal of one field's winding on the
normal link. The swap of the two fields, which was the reason for doubling, is invisible after
condensing. The Frobenius–Schur sign of the resulting `e ↔ m` defect is not fixed by this metric
data. `Bridges.ConeSign` §4 shows that stacking the class `abc` flips it while keeping all of the
above.
-/
namespace ObeliskV6.Bridges.WindingReversal

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.WindingCondensate

abbrev V := Fin 4 × Fin 4
abbrev Mat := V × V

/-- `(a b; c d)` applied to `(x, y)`. -/
def app (m : Mat) (v : V) : V := (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

def mats : List Mat := all16.flatMap fun r => all16.map fun s => (r, s)

def bij (m : Mat) : Bool := all16.all fun w => all16.any fun v => app m v == w

def signs : List Mat := [((1, 0), (0, 1)), ((1, 0), (0, 3)), ((3, 0), (0, 1)), ((3, 0), (0, 3))]
def swapSigns : List Mat := [((0, 1), (1, 0)), ((0, 1), (3, 0)), ((0, 3), (1, 0)), ((0, 3), (3, 0))]

theorem isoms :
    mats.filter (fun m => bij m && all16.all fun v => Qd 1 (app m v) == Qd 1 v) = signs := by
  decide

theorem antiIsoms :
    mats.filter (fun m => bij m && all16.all fun v => Qd 1 (app m v) == (8 - Qd 1 v) % 8) =
      swapSigns := by
  decide

def rev1 : Mat := ((3, 0), (0, 1))
def rev2 : Mat := ((1, 0), (0, 3))
def swap : Mat := ((0, 1), (1, 0))
def rot : Mat := ((0, 1), (3, 0))

theorem rot_order : (all16.all fun v => app rot (app rot (app rot (app rot v))) == v) = true ∧
    (all16.all fun v => app rot (app rot v) == v) = false := by decide

theorem swap_rot : ∀ v ∈ all16, app swap (app rot (app swap v)) = app rot (app rot (app rot v)) := by
  decide

theorem preserve_H : ∀ m ∈ signs ++ swapSigns, app m h = h ∧ app m (0, 0) = (0, 0) := by decide

theorem preserve_perp : ∀ m ∈ signs ++ swapSigns, ∀ v ∈ all16.filter perp, perp (app m v) = true := by
  decide

theorem rev_is_em : ∀ m ∈ [rev1, rev2], ∀ v ∈ all16.filter perp,
    toQuot (app m v) = (if toQuot v == LadderBoundaries.gX then LadderBoundaries.gZ
      else if toQuot v == LadderBoundaries.gZ then LadderBoundaries.gX else toQuot v) := by
  decide

theorem both_trivial : ∀ v ∈ all16.filter perp, toQuot (app ((3, 0), (0, 3)) v) = toQuot v := by
  decide

theorem swap_trivial : ∀ v ∈ all16.filter perp, toQuot (app swap v) = toQuot v := by decide

end ObeliskV6.Bridges.WindingReversal
