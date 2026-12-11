import Obelisk.Readings.Pairing.PairingIsingBasis

/-!
# Reading: exact coordinate duality for the Ising pairing basis

Lean core only. **This file adds one thing the invariants do not give:** the weighted coordinate
bilinear form `invDelta^(n+1) · dot` on `Cube n → Scalar` and dual coordinate extraction for the
interval-cup basis of `PairingIsingBasis`. The level-`(n+1)` form is the Boolean coordinate dot
product multiplied by
invDelta^(n+1). Its inverse weight is explicit, so nondegeneracy requires
neither an order nor a field instance. Orthogonality can be tested against
the interval-state basis because its synthesis map has an explicit inverse.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Duality

open Scalar
open Basis

abbrev Vector (n : Nat) := Cube n → Scalar

def form (n : Nat) (u v : Vector n) : Scalar :=
  metricWeight (n + 1) * Endpoint.cubeSum n (fun x => u x * v x)

def basisVector (n : Nat) (s : BitWord n) : Vector n :=
  fun x => Basis.state n s (ofCube n x)

theorem form_symm (n : Nat) (u v : Vector n) :
    form n u v = form n v u := by
  have h : (fun x : Cube n => u x * v x) = (fun x => v x * u x) := by
    funext x
    grind
  unfold form
  rw [h]

theorem form_zero_right (n : Nat) (u : Vector n) :
    form n u (fun _ => 0) = 0 := by
  have h : (fun x : Cube n => u x * 0) = (fun _ => 0) := by
    funext x
    grind
  unfold form
  rw [h, Endpoint.cubeSum_zero]
  grind

theorem form_zero_left (n : Nat) (u : Vector n) :
    form n (fun _ => 0) u = 0 := by
  rw [form_symm, form_zero_right]

theorem form_add_right (n : Nat) (u v w : Vector n) :
    form n u (fun x => v x + w x) = form n u v + form n u w := by
  have h : (fun x : Cube n => u x * (v x + w x)) =
      (fun x => u x * v x + u x * w x) := by
    funext x
    grind
  unfold form
  rw [h, Endpoint.cubeSum_add]
  grind

theorem form_add_left (n : Nat) (u v w : Vector n) :
    form n (fun x => u x + v x) w = form n u w + form n v w := by
  rw [form_symm n _ w, form_add_right, form_symm n w u, form_symm n w v]

theorem form_smul_right (n : Nat) (a : Scalar) (u v : Vector n) :
    form n u (fun x => a * v x) = a * form n u v := by
  have h : (fun x : Cube n => u x * (a * v x)) =
      (fun x => a * (u x * v x)) := by
    funext x
    grind
  unfold form
  rw [h, Endpoint.cubeSum_smul]
  grind

theorem form_smul_left (n : Nat) (a : Scalar) (u v : Vector n) :
    form n (fun x => a * u x) v = a * form n u v := by
  rw [form_symm n _ v, form_smul_right, form_symm n v u]

theorem form_sub_right (n : Nat) (u v w : Vector n) :
    form n u (fun x => v x - w x) = form n u v - form n u w := by
  have h : (fun x : Cube n => v x - w x) =
      (fun x => v x + (-1 : Scalar) * w x) := by
    funext x
    grind
  rw [h, form_add_right, form_smul_right]
  grind

theorem form_sub_left (n : Nat) (u v w : Vector n) :
    form n (fun x => u x - v x) w = form n u w - form n v w := by
  rw [form_symm n _ w, form_sub_right, form_symm n w u, form_symm n w v]

theorem sumWords_zero (k : Nat) : sumWords k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumWords k (fun _ => 0) + sumWords k (fun _ => 0) = 0
    rw [ih]
    grind

theorem form_sumWords_right (n k : Nat) (u : Vector n)
    (v : BitWord k → Vector n) :
    form n u (fun x => sumWords k (fun s => v s x)) =
      sumWords k (fun s => form n u (v s)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change form n u (fun x =>
        sumWords k (fun s => v (false, s) x) +
          sumWords k (fun s => v (true, s) x)) =
      sumWords k (fun s => form n u (v (false, s))) +
        sumWords k (fun s => form n u (v (true, s)))
    rw [form_add_right, ih, ih]

theorem form_sumWords_left (n k : Nat) (u : BitWord k → Vector n)
    (v : Vector n) :
    form n (fun x => sumWords k (fun s => u s x)) v =
      sumWords k (fun s => form n (u s) v) := by
  rw [form_symm, form_sumWords_right]
  congr 1
  funext s
  exact form_symm n v (u s)

theorem form_list_right {α : Type} (n : Nat) (xs : List α)
    (u : Vector n) (v : α → Vector n) :
    form n u (fun x => Scalar.sum (xs.map (fun s => v s x))) =
      Scalar.sum (xs.map (fun s => form n u (v s))) := by
  induction xs with
  | nil => exact form_zero_right n u
  | cons a xs ih =>
    change form n u (fun x => v a x + Scalar.sum (xs.map (fun s => v s x))) =
      form n u (v a) + Scalar.sum (xs.map (fun s => form n u (v s)))
    rw [form_add_right, ih]

theorem form_list_left {α : Type} (n : Nat) (xs : List α)
    (u : α → Vector n) (v : Vector n) :
    form n (fun x => Scalar.sum (xs.map (fun s => u s x))) v =
      Scalar.sum (xs.map (fun s => form n (u s) v)) := by
  rw [form_symm, form_list_right]
  congr 1
  apply List.map_congr_left
  intro s _
  exact form_symm n v (u s)

theorem form_synthCube_right (n : Nat) (u : Vector n)
    (a : BitWord n → Scalar) :
    form n u (synthCube n a) =
      sumWords n (fun s => a s * form n u (basisVector n s)) := by
  change form n u (fun x => sumWords n (fun s =>
      a s * basisVector n s x)) = _
  rw [form_sumWords_right]
  congr 1
  funext s
  exact form_smul_right n (a s) u (basisVector n s)

/-- A coordinate probe, defined recursively without a finite-function equality test. -/
def probe : (n : Nat) → BitWord n → Vector n
  | 0, _, _ => 1
  | n + 1, (b, w), x =>
    if Endpoint.head x = b then probe n w (Endpoint.tail x) else 0

theorem cubeSum_probe (n : Nat) (u : Vector n) (w : BitWord n) :
    Endpoint.cubeSum n (fun x => u x * probe n w x) = u (toCube n w) := by
  induction n with
  | zero =>
    cases w
    change u (fun i => Fin.elim0 i) * 1 = u (fun i => Fin.elim0 i)
    grind
  | succ n ih =>
    rcases w with ⟨b, w⟩
    cases b
    · simp only [Endpoint.cubeSum, probe, Endpoint.head_prepend,
        Endpoint.tail_prepend, Bool.true_eq_false,
        ↓reduceIte, toCube]
      have hz : (fun x : Cube n => u (Endpoint.prepend true x) * 0) =
          (fun _ => 0) := by funext x; grind
      rw [hz, Endpoint.cubeSum_zero, ih]
      grind
    · simp only [Endpoint.cubeSum, probe, Endpoint.head_prepend,
        Endpoint.tail_prepend, Bool.false_eq_true,
        ↓reduceIte, toCube]
      have hz : (fun x : Cube n => u (Endpoint.prepend false x) * 0) =
          (fun _ => 0) := by funext x; grind
      rw [hz, Endpoint.cubeSum_zero, ih]
      grind

theorem form_probe (n : Nat) (u : Vector n) (w : BitWord n) :
    form n u (probe n w) = metricWeight (n + 1) * u (toCube n w) := by
  unfold form
  rw [cubeSum_probe]

theorem form_nondegenerate (n : Nat) (u : Vector n)
    (h : ∀ v : Vector n, form n u v = 0) : u = fun _ => 0 := by
  funext x
  have hx := h (probe n (ofCube n x))
  rw [form_probe, toCube_ofCube] at hx
  have hi := delta_pow_inverse (n + 1)
  change invDelta ^ (n + 1) * u x = 0 at hx
  grind

theorem form_all_zero_iff (n : Nat) (u : Vector n) :
    (∀ v : Vector n, form n u v = 0) ↔ u = fun _ => 0 := by
  constructor
  · exact form_nondegenerate n u
  · intro h v
    rw [h, form_zero_left]

/-- The explicit synthesis inverse makes testing against the basis sufficient. -/
theorem form_basis_zero_iff (n : Nat) (u : Vector n) :
    (∀ s : BitWord n, form n u (basisVector n s) = 0) ↔
      u = fun _ => 0 := by
  constructor
  · intro h
    apply form_nondegenerate n u
    intro v
    have hv : synthCube n (analyse n (fun w => v (toCube n w))) = v := by
      funext x
      exact synthCube_analyse n v x
    rw [← hv, form_synthCube_right]
    have hz : (fun s : BitWord n =>
        analyse n (fun w => v (toCube n w)) s * form n u (basisVector n s)) =
          (fun _ => 0) := by
      funext s
      rw [h s]
      grind
    rw [hz, sumWords_zero]
  · intro h s
    rw [h, form_zero_left]

end Obelisk.Readings.Pairing.PairingIsing.Duality
