import ObeliskV6.Bridges.ReadingShadow

/-!
# Join: two agents that share a port, read at that port

Lean core only, rational arithmetic. Continues `Bridges.ReadingShadow` to products of flows.
`Forms.SharedPort`: two exterior elements share exactly one port when their commutator is a
nonzero square-zero element, whose kernel is the shared port. Put the shared port first in the
reading: both elements are upper triangular (`[[a, b], [0, −a]]`), and so is every product of their
flows, of their commutator's flow, of anything that fixes that port.

**Proved.**
* `upper_mul`: products of upper-triangular matrices are upper triangular; `perm_upper`: for them
  `perm = det`. So `never_collapses`: every word in the flows of two agents sharing a port, read
  with the shared port as the first direction and any second direction, has `perm = det = 1`: a
  determinant-one matrix fixing the first direction has permanent one, and its shadow never
  collapses. Read with the shared port elsewhere, the collapse of `Bridges.ReadingShadow` applies.
* `upper_shadow`: the shadow of an invertible upper-triangular `M` is `bndT x` (`Bridges.FlowShadow`)
  with `x = M₀₁²/(M₀₁² + M₁₁²)`, the squared sine of how far `M` has moved the second reading
  direction toward the shared port: in the affine coordinate `r = M₀₁/M₁₁` with the shared port at
  infinity and the second direction at `0`, `x = r²/(1 + r²)`.
* `bndT_divides_iff`: from `x₁ < 1` the shadow divides to `x₂` **exactly when `x₁ ≤ x₂`**.
  So the composite of the two flows is divisible along a path exactly when the image of the second
  reading direction never moves back toward it (`|r|` never decreases). Each single flow and the
  commutator's flow (`I + sN`, `r` linear in `s`, `Bridges.FlowShadow.bnd_divides`) do this; a
  composite of two flows can push the direction one way and then pull it back, and then it does not
  divide (exact certificate `engine/dynamics/shared_port_shadow.py`).
For two agents that share no port the reading has no common fixed direction and the collapse of
`Bridges.ReadingShadow` applies to the composite as to any flow.

**Prior work.** As for `Bridges.ReadingShadow`: indivisibility of squared-entry shadows is Barandes'
(arXiv:2302.10778); the criterion by `|r|` along a shared port is this module's.
-/

namespace ObeliskV6.Bridges.SharedPortShadow

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Bridges.FlowShadow
open ObeliskV6.Bridges.ReadingShadow

/-- Fixes the first reading direction. -/
def Upper (M : M2 Rat) : Prop := M.c = 0

theorem upper_mul (M N : M2 Rat) (hM : Upper M) (hN : Upper N) : Upper (M.mul N) := by
  simp only [Upper, M2.mul] at *; rw [hM, hN]; grind

theorem perm_upper (M : M2 Rat) (h : Upper M) : perm M = det M := by
  simp only [perm, det, Upper] at *; rw [h]; grind

/-- **Words in two agents sharing a port never collapse** when read with the shared port as the
first direction: a determinant-one matrix fixing the first direction has permanent one. -/
theorem never_collapses (M : M2 Rat) (h : Upper M) (hd : det M = 1) : perm M = 1 := by
  rw [perm_upper M h, hd]

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

/-- **The shadow of an upper-triangular matrix** is `bndT (b²/(b² + d²))`. -/
theorem upper_shadow (M : M2 Rat) (h : Upper M) (hd : det M ≠ 0) :
    TEq 2 (shadowM M) (bndT (M.b * M.b * (M.b * M.b + M.d * M.d)⁻¹)) := by
  have ha : M.a ≠ 0 := by intro h0; apply hd; simp only [det, Upper] at *; rw [h0, h]; grind
  have hdd : M.d ≠ 0 := by intro h0; apply hd; simp only [det, Upper] at *; rw [h0, h]; grind
  have n0 : colNorm M 0 = M.a * M.a := by simp only [colNorm, ent, Upper] at *; rw [h]; grind
  have n1 : colNorm M 1 = M.b * M.b + M.d * M.d := by simp only [colNorm, ent]
  have haa : M.a * M.a ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.1 h0 with h1 | h1 <;> exact ha h1
  have i0 : M.a * M.a * (M.a * M.a)⁻¹ = 1 := Rat.mul_inv_cancel _ haa
  have n1ne := colNorm_ne M hd 1 (by omega)
  rw [n1] at n1ne
  have i1 : (M.b * M.b + M.d * M.d) * (M.b * M.b + M.d * M.d)⁻¹ = 1 := Rat.mul_inv_cancel _ n1ne
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp only [shadowM, n0, n1] <;> simp [ent, bndT, Upper] at * <;> (try rw [h]) <;> (try grind)

/-- **Divisible exactly when the moved share does not fall back.** -/
theorem bndT_divides_iff (x₁ x₂ : Rat) (h₁ : 0 ≤ x₁) (h₁' : x₁ < 1) (h₂ : x₂ ≤ 1) :
    DividesFrom 2 (bndT x₁) (bndT x₂) ↔ x₁ ≤ x₂ := by
  constructor
  · rintro ⟨K, ⟨hKp, _⟩, hJ⟩
    have e01 := hJ 0 1 (by omega) (by omega)
    have e00 := hJ 0 0 (by omega) (by omega)
    have p01 := hKp 0 1 (by omega) (by omega)
    simp [tmul, sumTo, bndT] at e01 e00
    have : 0 ≤ K 0 1 * (1 - x₁) := Rat.mul_nonneg p01 (by grind)
    rw [← e00] at e01
    grind
  · intro hx
    have hne : (1 - x₁) ≠ 0 := by grind
    have hi : (1 - x₁) * (1 - x₁)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    have hinv : 0 ≤ (1 - x₁)⁻¹ := by
      have h2 : 0 ≤ (1 - x₁) * ((1 - x₁)⁻¹ * (1 - x₁)⁻¹) :=
        Rat.mul_nonneg (by grind) (by
          by_cases hp : 0 ≤ (1 - x₁)⁻¹
          · exact Rat.mul_nonneg hp hp
          · have : 0 ≤ -(1 - x₁)⁻¹ := by grind
            have := Rat.mul_nonneg this this; grind)
      have e : (1 - x₁) * ((1 - x₁)⁻¹ * (1 - x₁)⁻¹) = (1 - x₁)⁻¹ := by
        calc (1 - x₁) * ((1 - x₁)⁻¹ * (1 - x₁)⁻¹) = ((1 - x₁) * (1 - x₁)⁻¹) * (1 - x₁)⁻¹ := by grind
          _ = _ := by rw [hi]; grind
      rw [e] at h2; exact h2
    let k : Rat := (x₂ - x₁) * (1 - x₁)⁻¹
    have hk0 : 0 ≤ k := Rat.mul_nonneg (by grind) hinv
    have hk1 : 1 - k = (1 - x₂) * (1 - x₁)⁻¹ := by show 1 - (x₂ - x₁) * (1 - x₁)⁻¹ = _; grind
    have hk1' : 0 ≤ 1 - k := by rw [hk1]; exact Rat.mul_nonneg (by grind) hinv
    have key : x₁ + k * (1 - x₁) = x₂ := by
      show x₁ + (x₂ - x₁) * (1 - x₁)⁻¹ * (1 - x₁) = x₂
      calc x₁ + (x₂ - x₁) * (1 - x₁)⁻¹ * (1 - x₁)
          = x₁ + (x₂ - x₁) * ((1 - x₁) * (1 - x₁)⁻¹) := by grind
        _ = x₂ := by rw [hi]; grind
    refine ⟨bndT k, ⟨fun i j hi hj => ?_, fun j hj => ?_⟩, fun i j hi hj => ?_⟩
    · rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
        simp [bndT] <;> (try grind)
    · rcases two_cases j hj with rfl | rfl <;> simp [sumTo, bndT] <;> (try grind)
    · rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
        simp [tmul, sumTo, bndT] <;> (try grind)

end ObeliskV6.Bridges.SharedPortShadow
