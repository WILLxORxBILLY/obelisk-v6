import Obelisk.Geometry
import Obelisk.Readings.Distance

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/SmoothFold.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds squared distance: the polynomial core of the fold in `u = (1 − h)²`, `v = r²`. -/

/-! Polynomial core of the smooth fold. Put u=(1-h)^2 and v=r^2. In the
divided-power basis u^i v^j/(i!j!), partial derivatives shift the coefficient
array. A finite polynomial uses a finitely supported array; each result below
works degree by degree without a support hypothesis. -/
namespace Obelisk

/-- Doubled transverse derivative in squared coordinates. -/
def squaredFoldDifference (c : Nat → Nat → Rat) (i j : Nat) : Rat :=
  2 * (c i (j+1) - c (i+1) j)

/-- Vanishing transverse derivative is equivalent to one coefficient per total degree. -/
theorem squared_fold_kernel_iff (c : Nat → Nat → Rat) :
    (∀ i j, squaredFoldDifference c i j = 0) ↔ ∀ i j, c i j = c (i+j) 0 := by
  constructor
  · intro h i j
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      have e := h i j
      unfold squaredFoldDifference at e
      have step : c i (j+1) = c (i+1) j := by grind
      rw [step, ih (i+1)]
      congr 1 <;> omega
  · intro h i j
    unfold squaredFoldDifference
    rw [h i (j+1), h (i+1) j]
    have e : i+(j+1) = (i+1)+j := by omega
    rw [e]; grind

/-- Pascal evaluation of a homogeneous layer, before division by degree factorial.
Starting at (i,j), the leaves are c(i+a,j+b) at a+b=k. -/
def foldHomogeneous (c : Nat → Nat → Rat) (u v : Rat) : Nat → Nat → Nat → Rat
  | 0, i, j => c i j
  | k+1, i, j => u * foldHomogeneous c u v k (i+1) j + v * foldHomogeneous c u v k i (j+1)

/-- Each surviving homogeneous layer evaluates to a power of squared distance to `A`. -/
theorem smooth_fold_layer_sqDistApex {Θ : Type} (p : Pt Rat Θ) (c : Nat → Nat → Rat)
    (safe : ∀ i j, squaredFoldDifference c i j = 0) (k i j : Nat) :
    foldHomogeneous c ((1-p.h)^2) (p.r^2) k i j = c (i+j+k) 0 * (sqDistApex p)^k := by
  have layer := (squared_fold_kernel_iff c).mp safe
  induction k generalizing i j with
  | zero => simp [foldHomogeneous, layer i j]
  | succ k ih =>
    simp only [foldHomogeneous]
    rw [ih (i+1) j, ih i (j+1)]
    have a : i+1+j+k = i+j+(k+1) := by omega
    have b : i+(j+1)+k = i+j+(k+1) := by omega
    rw [a,b]
    simp only [sqDistApex, Rat.pow_succ]
    grind

/-- At x=0 the exterior y drift contributes the same 2φ' that the interior
axis limit gained. These are the full radial-profile heat rows there. -/
theorem smooth_fold_axis_balance (y slope curvature : Rat) :
    2*slope + (2*slope + 4*y^2*curvature) + 2*slope =
    4*slope + (2*slope + 4*y^2*curvature) := by grind

end Obelisk
