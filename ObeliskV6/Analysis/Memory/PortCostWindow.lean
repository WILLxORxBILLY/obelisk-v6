import Mathlib
import ObeliskV6.Analysis.Information.MemoryPolygon
import ObeliskV6.Bridges.SharedPortMemory

/-!
# One invariant prices two ports in both backends: `2m` vectors undamped, `k` states when damped

Mathlib, over `ℝ`. Continues `Bridges.Information.PortCost` (the cost of two ports read by the
memory invariant over `ℚ`, at `𝓘 = 1, 2, 3` and at the shared-port end `𝓘 = 0`) and uses the regular
`k`-gons of `Analysis.Information.MemoryPolygon`. The pair is two reflections of the plane at angle
`π/m`, `A = a·S₀` and `B = a·S_{π/m}`, with memory invariant
`𝓘(a, m) = 2a²(1 + cos(2π/m))` (`𝓘 = 2(1 + g)` on dualities, `Bridges.Information.MemoryInvariant`);
undamped, `𝓘(1, m) = 4cos²(π/m)` (`inv_undamped`).

**Proved.**
* `refl_refl`: two reflections compose to the rotation by twice the angle between their axes;
  `refl_invol`: each reflection is an involution; `loop_pow`: the loop `S₀ S_{π/m}` taken `n` times
  is the rotation by `−2πn/m`, so `loop_order`: it has order dividing `m`.
* `deterministic_cost`: **undamped, the two ports together need at most `2m` states**: the vectors
  `(S₀S_{π/m})^k v`, `(S₀S_{π/m})^k S₀ v` (`k < m`) contain `v` and are closed under both ports
  (`Bridges.SharedPortMemory.orbit_closed`), for every `m ≥ 1`, while each port alone needs `2`;
  and there `𝓘 = 4cos²(π/m)`.
* `index_wins`, `bisector_wins`: in the window `k ≤ m ≤ 2k` the index placement of the regular
  `k`-gon tolerates more damping than the bisector placement, and for `m ≥ 2k` the bisector one does.
* `window_rule`: **damped, `k` states carry both ports whenever `𝓘 ≤ 4cos²(π/k)`** (any `m ≥ k`):
  every edge inequality of the index-placed regular `k`-gon holds for the images of its vertices
  under both gates (`MemoryPolygon.polygon_invariant`). Inside the window `k ≤ m ≤ 2k` this is the
  better of the two placements (`index_wins`); beyond it the bisector placement tolerates more.
* `better_rule`: for every `m ≥ k`, `k` states carry both ports whenever
  `a·cos(max(π/m, π/k − π/m)) ≤ cos(π/k)`: the better of the two placements.
* `port_cost_two_backends`: the deterministic cost and the stochastic window rule in one statement.

**What is classical and what is new.** That two reflections compose to a rotation and generate a
dihedral group is classical; the regular-polygon constructions are the memory-invariant lane's. The
new part is the per-port accounting read by one invariant across both backends. Necessity of the
`k`-gon rule above `k = 3` is open (numerical optima match it, `MemoryPolygon`'s header).
-/

namespace ObeliskV6.Analysis.Memory.PortCostWindow

open Real
open ObeliskV6.Analysis.Information.MemoryPolygon
open ObeliskV6.Bridges.SharedPortMemory (loop pow orbit_closed Orb)

/-- The memory invariant of `a·S₀`, `a·S_{π/m}`. -/
noncomputable def invD (a m : ℝ) : ℝ := 2 * a ^ 2 * (1 + cos (2 * π / m))

theorem inv_undamped (m : ℝ) : invD 1 m = 4 * cos (π / m) ^ 2 := by
  simp only [invD]
  rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul]; ring

/-- The rotation by `θ`. -/
noncomputable def rot (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * x.1 - sin θ * x.2, sin θ * x.1 + cos θ * x.2)

theorem refl_refl (β γ : ℝ) (x : ℝ × ℝ) : refl β (refl γ x) = rot (2 * β - 2 * γ) x := by
  unfold ObeliskV6.Analysis.Information.MemoryPolygon.refl rot
  rw [cos_sub, sin_sub]
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem refl_invol (β : ℝ) (x : ℝ × ℝ) : refl β (refl β x) = x := by
  rw [refl_refl]; simp [rot]

theorem rot_rot (θ φ : ℝ) (x : ℝ × ℝ) : rot θ (rot φ x) = rot (θ + φ) x := by
  simp only [rot, Prod.mk.injEq]
  rw [cos_add, sin_add]
  constructor <;> ring

theorem loop_pow (m : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    pow (loop (refl 0) (refl (π / m))) n x = rot (-(2 * π / m) * n) x := by
  induction n with
  | zero => simp [pow, rot]
  | succ n ih =>
    simp only [pow]
    rw [ih]
    simp only [loop]
    rw [refl_refl, rot_rot]
    congr 1; push_cast; ring

theorem loop_order (m : ℕ) (hm : 0 < m) (x : ℝ × ℝ) :
    pow (loop (refl 0) (refl (π / m))) m x = x := by
  rw [loop_pow]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : -(2 * π / m) * (m : ℝ) = -(2 * π) := by field_simp
  rw [this]; simp [rot]

/-- **Undamped, the two ports together need at most `2m` states, and `𝓘 = 4cos²(π/m)`.** -/
theorem deterministic_cost (m : ℕ) (hm : 0 < m) (x : ℝ × ℝ) :
    (∀ y, refl 0 (refl 0 y) = y ∧ refl (π / m) (refl (π / m) y) = y) ∧
    Orb (refl 0) (refl (π / m)) m x x ∧
    (∀ y, Orb (refl 0) (refl (π / m)) m x y → Orb (refl 0) (refl (π / m)) m x (refl 0 y)) ∧
    (∀ y, Orb (refl 0) (refl (π / m)) m x y →
      Orb (refl 0) (refl (π / m)) m x (refl (π / m) y)) ∧
    invD 1 m = 4 * cos (π / m) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := orbit_closed _ _ (refl_invol 0) (refl_invol (π / m)) m hm
    (loop_order m hm) x
  exact ⟨fun y => ⟨refl_invol 0 y, refl_invol _ y⟩, h1, h2, h3, inv_undamped m⟩

/-- In the window `k ≤ m ≤ 2k` the index placement tolerates more damping. -/
theorem index_wins (m k : ℕ) (hk : 0 < k) (hkm : k ≤ m) (hm2 : m ≤ 2 * k) :
    cos (π / m) ≤ cos (π / k - π / m) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hm2' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hm2
  have h1 : π / k - π / m ≤ π / m := by
    have : π / k ≤ 2 * (π / m) := by
      rw [mul_div_assoc', div_le_div_iff₀ hk0 hm0]; nlinarith [pi_pos]
    linarith
  have h0 : 0 ≤ π / k - π / m := by
    rw [sub_nonneg]; exact div_le_div_of_nonneg_left pi_pos.le hk0 hkm'
  have hπ : π / m ≤ π := by
    rw [div_le_iff₀ hm0]; nlinarith [pi_pos, (show (1 : ℝ) ≤ m by exact_mod_cast (lt_of_lt_of_le hk hkm))]
  exact cos_le_cos_of_nonneg_of_le_pi h0 hπ h1

/-- For `m ≥ 2k` the bisector placement tolerates more damping. -/
theorem bisector_wins (m k : ℕ) (hk : 0 < k) (hm2 : 2 * k ≤ m) :
    cos (π / k - π / m) ≤ cos (π / m) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2' : 2 * (k : ℝ) ≤ m := by exact_mod_cast hm2
  have h1 : π / m ≤ π / k - π / m := by
    have : 2 * (π / m) ≤ π / k := by
      rw [mul_div_assoc', div_le_div_iff₀ hm0 hk0]; nlinarith [pi_pos]
    linarith
  have h0 : 0 ≤ π / m := by have := pi_pos; positivity
  have hπ : π / k - π / m ≤ π := by
    have : π / k ≤ π := by
      rw [div_le_iff₀ hk0]; nlinarith [pi_pos, (show (1 : ℝ) ≤ k by exact_mod_cast hk)]
    linarith
  exact cos_le_cos_of_nonneg_of_le_pi h0 hπ h1

/-- **Damped, `k` states carry both ports whenever `𝓘 ≤ 4cos²(π/k)`** (the better placement
inside the window `k ≤ m ≤ 2k`, `index_wins`). -/
theorem window_rule (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
    (hI : invD a m ≤ 4 * cos (π / k) ^ 2) (j l : ℤ) (β : ℝ) (hβ : β = 0 ∨ β = π / m) :
    let α := π / (2 * m) - π / (2 * k)
    let x := refl β (v (α + 2 * π * j / k))
    let n := v (α + π / k + 2 * π * l / k)
    n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  -- `cos(π/k) ≥ 0` and `cos(π/m) ≥ 0` since `π/k, π/m ≤ π/3`
  have hck : 0 ≤ cos (π / k) := cos_nonneg_of_mem_Icc ⟨by
      have := pi_pos; have : 0 < π / k := by positivity
      linarith, by
      rw [div_le_iff₀ hk0]; nlinarith [pi_pos]⟩
  have hcm : 0 ≤ cos (π / m) := cos_nonneg_of_mem_Icc ⟨by
      have := pi_pos; have : 0 < π / m := by positivity
      linarith, by
      rw [div_le_iff₀ hm0]; nlinarith [pi_pos]⟩
  have hA : a * cos (π / m) ≤ cos (π / k) := by
    have h2 : cos (2 * π / m) = 2 * cos (π / m) ^ 2 - 1 := by
      rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul]
    simp only [invD, h2] at hI
    have hsq : (a * cos (π / m)) ^ 2 ≤ cos (π / k) ^ 2 := by nlinarith
    nlinarith [mul_nonneg ha hcm]
  exact polygon_invariant m k hk hkm a ha hA j l β hβ

/-- **The better `k`-gon:** for every `m ≥ k`, `k` states carry both ports whenever
`a·cos(max(π/m, π/k − π/m)) ≤ cos(π/k)`, by whichever placement attains the maximum. -/
theorem better_rule (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
    (hA : a * cos (max (π / m) (π / k - π / m)) ≤ cos (π / k)) :
    (∀ j l : ℤ, ∀ β : ℝ, β = 0 ∨ β = π / m →
      let α := π / (2 * m) - π / (2 * k)
      let x := refl β (v (α + 2 * π * j / k))
      let n := v (α + π / k + 2 * π * l / k)
      n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k)) ∨
    (∀ j l : ℤ, ∀ β : ℝ, β = 0 ∨ β = π / m →
      let α := π / (2 * m)
      let x := refl β (v (α + 2 * π * j / k))
      let n := v (α + π / k + 2 * π * l / k)
      n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k)) := by
  rcases le_total (π / k - π / m) (π / m) with h | h
  · rw [max_eq_left h] at hA
    exact Or.inl fun j l β hβ => polygon_invariant m k hk hkm a ha hA j l β hβ
  · rw [max_eq_right h] at hA
    exact Or.inr fun j l β hβ => polygon_invariant_bisector m k hk hkm a ha hA j l β hβ

/-- **Two ports, two backends, one invariant.** Undamped (`a = 1`), the joint orbit of any start
lies in `2m` vectors closed under both ports, with `𝓘 = 4cos²(π/m)`; damped, `𝓘 ≤ 4cos²(π/k)`
makes the index-placed regular `k`-gon carry both gates (the better placement for `k ≤ m ≤ 2k`). -/
theorem port_cost_two_backends (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (x : ℝ × ℝ) :
    (invD 1 m = 4 * cos (π / m) ^ 2 ∧
      ∀ y, Orb (refl 0) (refl (π / m)) m x y →
        Orb (refl 0) (refl (π / m)) m x (refl 0 y) ∧
          Orb (refl 0) (refl (π / m)) m x (refl (π / m) y)) ∧
    (∀ a : ℝ, 0 ≤ a → invD a m ≤ 4 * cos (π / k) ^ 2 →
      ∀ j l : ℤ, ∀ β : ℝ, β = 0 ∨ β = π / m →
        let α := π / (2 * m) - π / (2 * k)
        let x := refl β (v (α + 2 * π * j / k))
        let n := v (α + π / k + 2 * π * l / k)
        n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k)) := by
  obtain ⟨-, -, h1, h2, h3⟩ := deterministic_cost m (by omega) x
  exact ⟨⟨h3, fun y hy => ⟨h1 y hy, h2 y hy⟩⟩,
    fun a ha hI j l β hβ => window_rule m k hk hkm a ha hI j l β hβ⟩

end ObeliskV6.Analysis.Memory.PortCostWindow
