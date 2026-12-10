import ObeliskV6.Bridges.ToricDatum

/-!
# Join: the central winding condenses in the mirror double, and gives the toric code

Lean core only. Continues `Bridges.ConeSign` §3 (the normal link `L(4, 1)`, its group `ℤ/4` of
windings, the linking form `xy/4`) and lands on `Bridges.ToricDatum` (the toric code's metric group
on `ℤ/2 × ℤ/2`, `q = 0` on `e = X`, `m = Z` and `q = 1/2` on `f = XZ`).

**The refinements.** On `ℤ/4` a quadratic form `q(x) = k x²/8` (`k` odd; units of `1/8`) refines
the linking form `k xy/4`. `k = 1, 5` give the linking `xy/4`, and `k = 3, 7` give its opposite.
`Bridges.ConeSign` uses `k = 1`. In every case `q(2) = 1/2` (`central_fermion_all`): the central
winding is a fermion in one field, and cannot condense there.

**The double.** One field and its mirror: `ℤ/4 × ℤ/4` with `Q(x, y) = q(x) − q(y)`
(`Qd k`). Its polarization in units of `1/4` is `B((x, y), (x', y')) = k (x x' − y y')` (`Bd`).
* `diagonal_boson`: `Q(2, 2) = 0` for every `k`. The diagonal central winding is a boson, and
  `H = ⟨(2, 2)⟩` is isotropic (`H_isotropic`).
* `perp_iff`: `(x, y)` braids trivially with `(2, 2)` exactly when `x ≡ y (mod 2)`. This is the
  unconfined sector `H^⊥`, with `8` elements (`perp_card`).
* `toQuot`: `H^⊥ → ℤ/2 × ℤ/2`, with `(1, 1) ↦ e`, `(1, 3) ↦ m`, `(2, 0) ↦ f`.
  * `toQuot_hom`: it is additive on `H^⊥`.
  * `toQuot_kernel`: its kernel is `H`.
  * `toQuot_onto`: it is onto.
* `condensed_is_toric`: `Q` restricted to `H^⊥` is the toric code's `q` composed with `toQuot`, for
  every `k`. So `H^⊥/H` with the induced form is `Bridges.ToricDatum`'s metric group, whichever
  refinement and orientation was used.
* `sensitive_iff_confined`: `Q(x, y)` depends on the refinement `k` exactly when `(x, y)` is
  confined (`x ≢ y mod 2`). The neutral condensed theory cannot recover which refinement it came
  from.
* `one_bit`: `|ℤ/4 × ℤ/4| = |H|² · |H^⊥/H|`, so the global dimension drops by `|H| = 2`: one bit.

Cited, not quoted here: that a metric group determines a pointed braided fusion category, and
that condensing an isotropic subgroup `H` gives the category of `H^⊥/H` (the gap stated in
`Bridges.ToricDatum`). What is exact is the metric-group computation.
-/
namespace ObeliskV6.Bridges.WindingCondensate

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.OneFormSandwich

/-- `q(x) = k x² / 8`, in units of `1/8`. -/
def qk (k : Nat) (x : Fin 4) : Nat := (k * x.val * x.val) % 8

/-- The refinements: `k` odd. -/
def ks : List Nat := [1, 3, 5, 7]

theorem refines_linking : ∀ k ∈ ks, ∀ x y : Fin 4,
    (qk k (x + y) + 16 - qk k x - qk k y) % 8 = (2 * k * x.val * y.val) % 8 := by
  decide

theorem central_fermion_all : ∀ k ∈ ks, qk k 2 = 4 := by decide

/-- `Q(x, y) = q(x) − q(y)` on the double, units of `1/8`. -/
def Qd (k : Nat) (v : Fin 4 × Fin 4) : Nat := (qk k v.1 + 8 - qk k v.2) % 8

/-- The polarization, units of `1/4`. -/
def Bd (k : Nat) (v w : Fin 4 × Fin 4) : Nat :=
  (k * v.1.val * w.1.val + 4 * 4 - k * v.2.val * w.2.val % 4) % 4

def vadd (v w : Fin 4 × Fin 4) : Fin 4 × Fin 4 := (v.1 + w.1, v.2 + w.2)

def all16 : List (Fin 4 × Fin 4) :=
  [0, 1, 2, 3].flatMap fun (x : Fin 4) => [0, 1, 2, 3].map fun (y : Fin 4) => (x, y)

theorem polarization : ∀ k ∈ ks, ∀ v ∈ all16, ∀ w ∈ all16,
    (Qd k (vadd v w) + 16 - Qd k v - Qd k w) % 8 = (2 * Bd k v w) % 8 := by
  decide

def h : Fin 4 × Fin 4 := (2, 2)

theorem diagonal_boson : ∀ k ∈ ks, Qd k h = 0 := by decide

theorem H_isotropic : ∀ k ∈ ks, Qd k (0, 0) = 0 ∧ Qd k h = 0 ∧ Bd k h h = 0 := by decide

/-- `H^⊥`: same parity. -/
def perp (v : Fin 4 × Fin 4) : Bool := v.1.val % 2 == v.2.val % 2

theorem perp_iff : ∀ k ∈ ks, ∀ v ∈ all16, (Bd k v h == 0) = perp v := by decide

theorem perp_card : (all16.filter perp).length = 8 := by decide

/-- `H^⊥ → ℤ/2 × ℤ/2`: `(1,1) ↦ e = X`, `(1,3) ↦ m = Z`, `(2,0) ↦ f = XZ`. -/
def toQuot (v : Fin 4 × Fin 4) : G :=
  if v.1.val % 2 == 0 then
    (if v.1 == v.2 then zero else LadderBoundaries.gXZ)
  else
    (if v.1 == v.2 then LadderBoundaries.gX else LadderBoundaries.gZ)

theorem toQuot_hom : ∀ v ∈ all16.filter perp, ∀ w ∈ all16.filter perp,
    toQuot (vadd v w) = add (toQuot v) (toQuot w) := by decide

theorem toQuot_kernel : ∀ v ∈ all16.filter perp, (toQuot v == zero) = (v == (0, 0) || v == h) := by
  decide

theorem toQuot_onto : ∀ a ∈ allG, ∃ v ∈ all16.filter perp, toQuot v = a := by decide

theorem condensed_is_toric : ∀ k ∈ ks, ∀ v ∈ all16.filter perp,
    (Qd k v : Int) = 4 * qf (toQuot v) := by decide

theorem sensitive_iff_confined : ∀ v ∈ all16,
    (ks.all (fun k => Qd k v == Qd 1 v)) = perp v := by decide

theorem one_bit : all16.length = 2 * 2 * 4 ∧ (all16.filter perp).length = 2 * 4 := by decide

end ObeliskV6.Bridges.WindingCondensate
