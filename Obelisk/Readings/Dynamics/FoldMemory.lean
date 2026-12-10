import Obelisk.Readings.ProductChannel

/-!
# Reading: the fold of the grid's heat law keeps memory at every size

Lean core only. Adds nothing to `ProductChannel` beyond its sealed transport generator `L₀`
(`colL0`), a **generator** (mass-conserving rates; no semigroup law or inverse is used).

The fold forgets which field a site is in: it identifies each site `(s, i, j)` with its partner
`(flip s, j, i)`. A preparation of the fold (Rogers–Pitman) puts a fold-state's mass on its two
partner sites in fixed shares `w` and `1 − w`. If the fold is to evolve on its own from every such
preparation (`L J = J Q` for the lift `J`), then at the two sites `a`, `b` of a fibre `p` the lifted
column `v = w e_a + (1 − w) e_b` must satisfy `(L v)(a) = Q(p,p) w` and `(L v)(b) = Q(p,p)(1 − w)`,
because no other fibre's lift touches `a` or `b`. Call this the **fibre condition**. Partners are
never linked by `L₀`, so the fibre condition forces equal escape rates at `a` and `b`.

Proved here:
1. `applyCols_unit`: an operator built from columns, applied to a unit amount, is that column.
2. `cone_fibre01_rates`: on `Cone3D(n)`, every `n ≥ 3`, the partners of fibre `(0, 1)`, the sites
   `(I, 0, 1)` and `(E, 1, 0)`, escape at rates exactly `4` and `3`. (At `n = 2` they are `3` and
   `5/3`, `cone_fibre01_rates_two`.) `flat_fibre01_rates`: on `FlatMeridian(n)` both are `3`.
3. `cone_fold_no_preparation`: on `Cone3D(n)`, every `n ≥ 3`, **no** share `0 < w < 1` meets the
   fibre condition at fibre `(0, 1)`: no nondegenerate preparation makes the fold evolve on its
   own, at any size. `flat_fold_preparation`: on `FlatMeridian(n)` every share meets it.
The exact rates for `n = 2..8` are also recomputed by `engine/dynamics/check.py`.
-/

namespace Obelisk.Readings.Dynamics.FoldMemory

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel

/-- An operator built from columns, applied to one unit of amount at a valid site, is that column. -/
theorem applyCols_unit (n : Nat) (col : Side → Nat → Nat → Vec) (s₀ : Side) (i₀ j₀ : Nat)
    (h : validSite n s₀ i₀ j₀) : applyCols n col (unitVec s₀ i₀ j₀) = col s₀ i₀ j₀ := by
  funext s' i' j'
  unfold applyCols
  exact sumSites_unit n s₀ i₀ j₀ h (fun s i j => col s i j s' i' j')

/-- The escape rate of a site under `L₀`: minus the column's own entry. -/
def escape (ring : Bool) (n : Nat) (s : Side) (i j : Nat) : Rat := - colL0 ring n s i j s i j

/-- **Fibre `(0, 1)` on the grid: escape rates `4` and `3`, every `n ≥ 3`.** -/
theorem cone_fibre01_rates (n : Nat) (hn : 3 ≤ n) :
    escape true n Side.I 0 1 = 4 ∧ escape true n Side.E 1 0 = 3 := by
  have h2 : 2 < n := by omega
  have h2' : 1 + 1 < n := by omega
  constructor
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp, h2]
    grind
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp, radDn, h2']
    grind

theorem cone_fibre01_rates_two :
    escape true 2 Side.I 0 1 = 3 ∧ escape true 2 Side.E 1 0 = 5 / 3 := by
  constructor
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp]
    grind
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp, radDn]
    grind

/-- On the flat rival both partners of fibre `(0, 1)` escape at rate `3`, every `n ≥ 3`. -/
theorem flat_fibre01_rates (n : Nat) (hn : 3 ≤ n) :
    escape false n Side.I 0 1 = 3 ∧ escape false n Side.E 1 0 = 3 := by
  have h2 : 2 < n := by omega
  have h2' : 1 + 1 < n := by omega
  constructor
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp, h2]
    grind
  · simp [escape, colL0, dipole, addVec, scaleVec, unitVec, zeroVec, radUp, radDn, h2']
    grind

/-- Partners are not linked: the column of `(E, 1, 0)` is zero at `(I, 0, 1)`, and conversely. -/
theorem fibre01_unlinked (ring : Bool) (n : Nat) :
    colL0 ring n Side.E 1 0 Side.I 0 1 = 0 ∧ colL0 ring n Side.I 0 1 Side.E 1 0 = 0 := by
  constructor <;> simp [colL0, dipole, addVec, scaleVec, unitVec, zeroVec] <;> split <;> simp

/-- A preparation of fibre `(0, 1)`: share `w` on `(I, 0, 1)`, share `1 − w` on `(E, 1, 0)`. -/
def prep01 (w : Rat) : Vec :=
  addVec (scaleVec w (unitVec Side.I 0 1)) (scaleVec (1 - w) (unitVec Side.E 1 0))

/-- `L₀` applied to the preparation, read at the fibre's two sites. -/
theorem L0_prep01 (ring : Bool) (n : Nat) (hn : 2 ≤ n) (w : Rat) :
    L0 ring n (prep01 w) Side.I 0 1 = - w * escape ring n Side.I 0 1 ∧
    L0 ring n (prep01 w) Side.E 1 0 = - (1 - w) * escape ring n Side.E 1 0 := by
  have hI : validSite n Side.I 0 1 := ⟨by omega, by omega⟩
  have hE : validSite n Side.E 1 0 := ⟨by omega, by omega⟩
  have hL : L0 ring n (prep01 w) =
      addVec (scaleVec w (colL0 ring n Side.I 0 1)) (scaleVec (1 - w) (colL0 ring n Side.E 1 0)) := by
    unfold L0 prep01
    rw [applyCols_add, applyCols_scale, applyCols_scale, applyCols_unit n _ _ _ _ hI,
      applyCols_unit n _ _ _ _ hE]
  obtain ⟨u1, u2⟩ := fibre01_unlinked ring n
  rw [hL]
  unfold escape
  constructor <;> simp only [addVec, scaleVec, u1, u2] <;> grind

private theorem eq_zero_of_mul (a w : Rat) (hw : w ≠ 0) (h : a * w = 0) : a = 0 := by
  have hinv : w * w⁻¹ = 1 := Rat.mul_inv_cancel w hw
  calc a = a * (w * w⁻¹) := by rw [hinv]; grind
    _ = (a * w) * w⁻¹ := by grind
    _ = 0 := by rw [h]; grind

/-- The fibre condition at fibre `(0, 1)` with share `w` and fold rate `q`. -/
def FibreCondition (ring : Bool) (n : Nat) (w q : Rat) : Prop :=
  L0 ring n (prep01 w) Side.I 0 1 = q * w ∧ L0 ring n (prep01 w) Side.E 1 0 = q * (1 - w)

/-- **No nondegenerate preparation makes the grid's fold evolve on its own**, every `n ≥ 3`. -/
theorem cone_fold_no_preparation (n : Nat) (hn : 3 ≤ n) (w : Rat) (hw0 : 0 < w) (hw1 : w < 1) :
    ¬ ∃ q, FibreCondition true n w q := by
  rintro ⟨q, hI, hE⟩
  obtain ⟨r1, r2⟩ := cone_fibre01_rates n hn
  obtain ⟨l1, l2⟩ := L0_prep01 true n (by omega) w
  rw [l1, r1] at hI
  rw [l2, r2] at hE
  -- `−4 w = q w` and `−3 (1 − w) = q (1 − w)` with `w, 1 − w ≠ 0` give `q = −4` and `q = −3`.
  have hq1 : q + 4 = 0 := eq_zero_of_mul (q + 4) w (by grind) (by grind)
  have hq2 : q + 3 = 0 := eq_zero_of_mul (q + 3) (1 - w) (by grind) (by grind)
  grind

/-- **On the flat rival every share meets the fibre condition** (fold rate `−3`), every `n ≥ 3`. -/
theorem flat_fold_preparation (n : Nat) (hn : 3 ≤ n) (w : Rat) : FibreCondition false n w (-3) := by
  obtain ⟨r1, r2⟩ := flat_fibre01_rates n hn
  obtain ⟨l1, l2⟩ := L0_prep01 false n (by omega) w
  constructor
  · rw [l1, r1]; grind
  · rw [l2, r2]; grind

end Obelisk.Readings.Dynamics.FoldMemory
