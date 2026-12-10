import Obelisk.Readings.Dynamics.Divisible

/-!
# Reading: two-state stochastic tables share one port, and the order effect it fixes

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible`. Every map here is a single
stochastic table on two readings; a sequence of them is a time-inhomogeneous chain, so divisible.

**The shared port.** A two-state stochastic table `K` keeps the total mass, so it keeps the line
`ker 1ᵀ` spanned by `(1, −1)` and scales it by `r = K₀₀ − K₀₁` (`kernel_line`). Written on the mass
`x` of reading `0`, `K` is the affine map `x ↦ r x + K₀₁` (`affine_form`). So every two-state table
fixes the same projective point, the direction `(1, −1)`, and when `0 < r < 1` that point is
repelling and the table's fixed mass `c` is attracting. Conversely every affine contraction
`x ↦ r x + (1 − r) c` with `0 ≤ r ≤ 1` and `0 ≤ c ≤ 1` is the stochastic table `affT r c`
(`affT_stochastic`, `affT_acts`). So a family of hyperbolic maps of the line is realised by
two-state tables in one frame exactly when they share their repelling point, put at `(1, −1)`.

**The order effect.** For two such tables the two orders differ on every input by the same amount:
the mass on reading `0` after `A` then `B`, minus that after `B` then `A`, is
`(1 − r_A)(1 − r_B)(c_B − c_A)` for every column (`order_effect`), so for every input distribution.
With the attracting points at the two readings it is `(1 − r_A)(1 − r_B)` (`order_effect_corners`).
The two orders have the same trace `1 + r_A r_B` (`same_trace`), hence the same eigenvalues
`1, r_A r_B`: the spectrum does not tell the orders apart. Their difference, the commutator, squares
to zero (`commutator_sq_zero`).

**What fails.** A two-state table whose inverse is also a stochastic table is the identity or the
swap (`stochastic_inverse`).
-/

namespace Obelisk.Readings.Dynamics.CommonPort

open Obelisk Obelisk.Readings.Dynamics

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

/-! ## 1. Every two-state table keeps the mass kernel -/

/-- `K` keeps `ker 1ᵀ`: it sends `(1, −1)` to `r (1, −1)` with `r = K₀₀ − K₀₁`. -/
theorem kernel_line (K : ChanceTable) (hK : Stochastic 2 K) :
    K 0 0 - K 0 1 = K 0 0 - K 0 1 ∧ K 1 0 - K 1 1 = -(K 0 0 - K 0 1) := by
  have h0 := hK.2 0 (by omega)
  have h1 := hK.2 1 (by omega)
  simp [sumTo] at h0 h1
  constructor
  · rfl
  · grind

/-- On the mass `x` of reading `0`, `K` acts as `x ↦ (K₀₀ − K₀₁) x + K₀₁`. -/
theorem affine_form (K : ChanceTable) (x : Rat) :
    K 0 0 * x + K 0 1 * (1 - x) = (K 0 0 - K 0 1) * x + K 0 1 := by grind

/-- The affine contraction `x ↦ r x + (1 − r) c` as a two-state table. -/
def affT (r c : Rat) : ChanceTable := fun i j =>
  if i = 0 then (if j = 0 then r + (1 - r) * c else (1 - r) * c)
  else (if j = 0 then (1 - r) * (1 - c) else 1 - (1 - r) * c)

theorem affT_stochastic (r c : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Stochastic 2 (affT r c) := by
  have h1r : 0 ≤ 1 - r := by grind
  have h1c : 0 ≤ 1 - c := by grind
  have hp : 0 ≤ (1 - r) * c := Rat.mul_nonneg h1r hc0
  have hq : 0 ≤ (1 - r) * (1 - c) := Rat.mul_nonneg h1r h1c
  refine ⟨fun i j hi hj => ?_, fun j hj => ?_⟩
  · rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
      simp [affT] <;> grind
  · rcases two_cases j hj with rfl | rfl <;> simp [sumTo, affT] <;> grind

/-- `affT r c` acts on the mass of reading `0` as `x ↦ r x + (1 − r) c`. -/
theorem affT_acts (r c x : Rat) :
    affT r c 0 0 * x + affT r c 0 1 * (1 - x) = r * x + (1 - r) * c := by
  simp [affT]; grind

/-- Every two-state stochastic table with `r = K₀₀ − K₀₁ ≠ 1` is `affT r c`, `c = K₀₁/(1 − r)`. -/
theorem is_affT (K : ChanceTable) (hK : Stochastic 2 K) (hr : K 0 0 - K 0 1 ≠ 1) :
    TEq 2 K (affT (K 0 0 - K 0 1) (K 0 1 / (1 - (K 0 0 - K 0 1)))) := by
  have h0 := hK.2 0 (by omega)
  have h1 := hK.2 1 (by omega)
  simp [sumTo] at h0 h1
  have hne : 1 - (K 0 0 - K 0 1) ≠ 0 := by grind
  have hc : (1 - (K 0 0 - K 0 1)) * (K 0 1 / (1 - (K 0 0 - K 0 1))) = K 0 1 := by
    rw [Rat.mul_comm, Rat.div_mul_cancel hne]
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [affT] <;> grind

/-! ## 2. The order effect -/

/-- **The order effect**: on every input column, the mass on reading `0` after `A` then `B` minus
that after `B` then `A` is `(1 − r_A)(1 − r_B)(c_B − c_A)`. -/
theorem order_effect (rA cA rB cB : Rat) (k : Nat) (hk : k < 2) :
    tmul 2 (affT rB cB) (affT rA cA) 0 k - tmul 2 (affT rA cA) (affT rB cB) 0 k
      = (1 - rA) * (1 - rB) * (cB - cA) := by
  rcases two_cases k hk with rfl | rfl <;> simp [tmul, sumTo, affT] <;> grind

/-- The same on any input distribution `(x, 1 − x)`. -/
theorem order_effect_mix (rA cA rB cB x : Rat) :
    (tmul 2 (affT rB cB) (affT rA cA) 0 0 * x + tmul 2 (affT rB cB) (affT rA cA) 0 1 * (1 - x))
      - (tmul 2 (affT rA cA) (affT rB cB) 0 0 * x + tmul 2 (affT rA cA) (affT rB cB) 0 1 * (1 - x))
      = (1 - rA) * (1 - rB) * (cB - cA) := by
  have e0 := order_effect rA cA rB cB 0 (by omega)
  have e1 := order_effect rA cA rB cB 1 (by omega)
  grind

/-- With the attracting points at the two readings (`c_A = 0`, `c_B = 1`) the effect is
`(1 − r_A)(1 − r_B)`, whatever the input. -/
theorem order_effect_corners (rA rB : Rat) (k : Nat) (hk : k < 2) :
    tmul 2 (affT rB 1) (affT rA 0) 0 k - tmul 2 (affT rA 0) (affT rB 1) 0 k
      = (1 - rA) * (1 - rB) := by
  rw [order_effect rA 0 rB 1 k hk]; grind

/-- Both orders have trace `1 + r_A r_B`, so the eigenvalues `1, r_A r_B`. -/
theorem same_trace (rA cA rB cB : Rat) :
    tmul 2 (affT rB cB) (affT rA cA) 0 0 + tmul 2 (affT rB cB) (affT rA cA) 1 1 = 1 + rA * rB ∧
    tmul 2 (affT rA cA) (affT rB cB) 0 0 + tmul 2 (affT rA cA) (affT rB cB) 1 1 = 1 + rA * rB := by
  simp [tmul, sumTo, affT]; constructor <;> grind

/-- The commutator `BA − AB`. -/
def comm (rA cA rB cB : Rat) : ChanceTable := fun i k =>
  tmul 2 (affT rB cB) (affT rA cA) i k - tmul 2 (affT rA cA) (affT rB cB) i k

/-- **The commutator squares to zero.** -/
theorem commutator_sq_zero (rA cA rB cB : Rat) (i k : Nat) (hi : i < 2) (hk : k < 2) :
    tmul 2 (comm rA cA rB cB) (comm rA cA rB cB) i k = 0 := by
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [tmul, sumTo, comm, affT] <;> grind

/-! ## 3. A stochastic inverse forces a permutation -/

/-- A two-state stochastic table with a stochastic left inverse is the identity or the swap. -/
theorem stochastic_inverse (K L : ChanceTable) (hK : Stochastic 2 K) (hL : Stochastic 2 L)
    (hinv : TEq 2 (tmul 2 L K) idT) :
    (K 0 0 = 1 ∧ K 0 1 = 0) ∨ (K 0 0 = 0 ∧ K 0 1 = 1) := by
  obtain ⟨pK, sK⟩ := hK
  obtain ⟨pL, sL⟩ := hL
  have k0 := sK 0 (by omega); have k1 := sK 1 (by omega)
  have l0 := sL 0 (by omega); have l1 := sL 1 (by omega)
  simp [sumTo] at k0 k1 l0 l1
  have a := pK 0 0 (by omega) (by omega); have b := pK 0 1 (by omega) (by omega)
  have a' := pK 1 0 (by omega) (by omega); have b' := pK 1 1 (by omega) (by omega)
  have c := pL 0 0 (by omega) (by omega); have d := pL 0 1 (by omega) (by omega)
  have c' := pL 1 0 (by omega) (by omega); have d' := pL 1 1 (by omega) (by omega)
  have e00 := hinv 0 0 (by omega) (by omega)
  have e01 := hinv 0 1 (by omega) (by omega)
  have e10 := hinv 1 0 (by omega) (by omega)
  have e11 := hinv 1 1 (by omega) (by omega)
  simp [tmul, sumTo, idT] at e00 e01 e10 e11
  -- slopes multiply: (L₀₀ − L₀₁)(K₀₀ − K₀₁) = 1, and both lie in [−1, 1]
  have slope : (L 0 0 - L 0 1) * (K 0 0 - K 0 1) = 1 := by grind
  have hK1 : K 0 0 - K 0 1 ≤ 1 := by grind
  have hK2 : -1 ≤ K 0 0 - K 0 1 := by grind
  have hL1 : L 0 0 - L 0 1 ≤ 1 := by grind
  have hL2 : -1 ≤ L 0 0 - L 0 1 := by grind
  have sq : (K 0 0 - K 0 1) * (K 0 0 - K 0 1) = 1 := by
    generalize K 0 0 - K 0 1 = u at *
    generalize L 0 0 - L 0 1 = v at *
    rcases (Rat.le_total : (0:Rat) ≤ u ∨ u ≤ 0) with hu | hu <;>
      rcases (Rat.le_total : (0:Rat) ≤ v ∨ v ≤ 0) with hv | hv
    · have : u * v ≤ u := by
        have := Rat.mul_le_mul_of_nonneg_left hL1 hu; grind
      have : u * v ≤ v := by
        have := Rat.mul_le_mul_of_nonneg_left hK1 hv; grind
      grind
    · have := Rat.mul_nonneg (show 0 ≤ -v by grind) hu; grind
    · have := Rat.mul_nonneg (show 0 ≤ -u by grind) hv; grind
    · have : u * v ≤ -u := by
        have := Rat.mul_le_mul_of_nonneg_left (show -1 ≤ v by grind) (show 0 ≤ -u by grind)
        grind
      have : u * v ≤ -v := by
        have := Rat.mul_le_mul_of_nonneg_left (show -1 ≤ u by grind) (show 0 ≤ -v by grind)
        grind
      have hu1 : u = -1 := by grind
      rw [hu1]; grind
  have : K 0 0 - K 0 1 = 1 ∨ K 0 0 - K 0 1 = -1 := by
    have h : (K 0 0 - K 0 1 - 1) * (K 0 0 - K 0 1 + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h with h | h
    · left; grind
    · right; grind
  rcases this with h | h
  · left; constructor <;> grind
  · right; constructor <;> grind

end Obelisk.Readings.Dynamics.CommonPort
