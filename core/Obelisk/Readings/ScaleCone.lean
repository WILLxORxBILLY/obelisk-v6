import Obelisk.Readings.CellTouching
import Obelisk.Contraction

/-!
# Reading: a cone in scale, from a touching ratio

Lean core only. Uses `Readings/Locality` (a Hamiltonian and a touching relation) and the two
setpoint depths `x`, `y`.

**The rule.** Fix a ratio `ρ ≥ 1`. Two cells touch when each setpoint depth of one is within a
factor `ρ` of the same setpoint depth of the other (`RatioNear ρ`). No cell is removed: the
cells are those of the locked file. The ratio enters only the touching rule.

**Proved, for any ordered ring:**
1. `ratioNear_contract`: the rule is unchanged by every rescaling `contract c` toward `A`,
   `c > 0`. It holds for the continuous family of rescalings; no discrete levels are needed.
2. `ratio_ball`: `k` touching steps from a cell `p` reach only cells whose setpoint depths are
   within a factor `ρ ^ k` of those of `p`.
3. `ratio_cone_commutes`: so an operator supported on cells with `ρ ^ k · x q < x p` (or any of
   the other three such bounds) commutes exactly with the `k`-th nested commutator of an
   operator supported at `p`.
4. `ratio_apex_unreachable`: no finite number of steps from a cell reaches the cells whose
   radial setpoint is below `x p / ρ ^ k`, for any `k`. Approaching `A` costs one step per
   factor `ρ`.

Compare `Readings/CellTouching`: rules that compare depths with no ratio (intervals meet; a
shared depth) put every two cells two steps apart and give no cone. A bound on the ratio is what
gives the cone here. The ratio `ρ` is not given by the invariants; `ρ = 1` makes cells touch only
when they have the same two depths.

Source of the idea: obelisk-v5 workspace `lemmas/locality/Cells.lean` (`cell_cone`,
`apex_unreachable`), where sites were single depths and an aspect bound `y ≤ ρ x` also removed
cells. Here sites are cells, and nothing is removed.
-/
namespace Obelisk.Readings.ScaleCone

open Obelisk Obelisk.ThreeOrders Obelisk.Readings.Locality Lean.Grind

variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Two cells touch when each setpoint depth is within a factor `ρ` of the other's. -/
def RatioNear (ρ : α) (p q : Pt α Θ) : Prop :=
  IsCell p ∧ IsCell q ∧
    x p ≤ ρ * x q ∧ x q ≤ ρ * x p ∧ y p ≤ ρ * y q ∧ y q ≤ ρ * y p

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem x_contract (c : α) (p : Pt α Θ) : x (contract c p) = c * x p := by
  simp only [x, radialSetpoint, contract]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem y_contract (c : α) (p : Pt α Θ) : y (contract c p) = c * y p := by
  simp only [y, verticalSetpoint, contract]

/-- Scaling both sides of `a ≤ ρ * b` by `c > 0`. -/
private theorem scale_ratio (ρ c a b : α) (c0 : 0 < c) :
    a ≤ ρ * b → c * a ≤ ρ * (c * b) := by
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt c0)
  grind

/-- **The rule is unchanged by every rescaling toward `A`** (between cells that stay cells). -/
theorem ratioNear_contract (ρ c : α) (c0 : 0 < c) (p q : Pt α Θ)
    (hp : IsCell (contract c p)) (hq : IsCell (contract c q)) (h : RatioNear ρ p q) :
    RatioNear ρ (contract c p) (contract c q) := by
  obtain ⟨_, _, h1, h2, h3, h4⟩ := h
  refine ⟨hp, hq, ?_, ?_, ?_, ?_⟩ <;> simp only [x_contract, y_contract]
  · exact scale_ratio ρ c _ _ c0 h1
  · exact scale_ratio ρ c _ _ c0 h2
  · exact scale_ratio ρ c _ _ c0 h3
  · exact scale_ratio ρ c _ _ c0 h4

/-- All four depth bounds between `p` and `q`, with factor `f`. -/
def Within (f : α) (p q : Pt α Θ) : Prop :=
  x q ≤ f * x p ∧ x p ≤ f * x q ∧ y q ≤ f * y p ∧ y p ≤ f * y q

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
private theorem pow_succ' (ρ : α) (k : Nat) : ρ ^ (k + 1) = ρ * ρ ^ k := by
  rw [Semiring.pow_succ]; grind

private theorem pow_nonneg (ρ : α) (ρ0 : 0 ≤ ρ) (k : Nat) : 0 ≤ ρ ^ k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ k ih =>
    rw [pow_succ']
    have := OrderedRing.mul_le_mul_of_nonneg_left ih ρ0
    grind

private theorem pow_le_succ (ρ : α) (hρ : 1 ≤ ρ) (k : Nat) : ρ ^ k ≤ ρ ^ (k + 1) := by
  have ρ0 : 0 ≤ ρ := by have := OrderedRing.zero_le_one (R := α); grind
  rw [pow_succ']
  have := OrderedRing.mul_le_mul_of_nonneg_right hρ (pow_nonneg ρ ρ0 k)
  grind

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Every point within `k` steps of a cell is a cell. -/
theorem ball_cells (ρ : α) (p : Pt α Θ) (hp : IsCell p) (k : Nat) (q : Pt α Θ)
    (h : ball (RatioNear ρ) k (· = p) q) : IsCell q := by
  induction k generalizing q with
  | zero => subst h; exact hp
  | succ k ih =>
    rcases h with h | ⟨_, _, hn⟩
    · exact ih q h
    · exact hn.2.1

/-- **`k` steps stay within a factor `ρ ^ k`.** -/
theorem ratio_ball (ρ : α) (hρ : 1 ≤ ρ) (p : Pt α Θ) (hp : IsCell p) (k : Nat)
    (q : Pt α Θ) (h : ball (RatioNear ρ) k (· = p) q) : Within (ρ ^ k) p q := by
  have ρ0 : 0 ≤ ρ := by have := OrderedRing.zero_le_one (R := α); grind
  have cp := (cell_iff p).1 hp
  induction k generalizing q with
  | zero =>
    subst h
    simp only [Within, Semiring.pow_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | succ k ih =>
    have pk := pow_nonneg ρ ρ0 k
    have ps := pow_le_succ ρ hρ k
    rcases h with h | ⟨t, ht, hn⟩
    · have cq := (cell_iff q).1 (ball_cells ρ p hp k q h)
      obtain ⟨a1, a2, a3, a4⟩ := ih q h
      have xp : 0 ≤ x p := by grind
      have yp : 0 ≤ y p := by grind
      have xq : 0 ≤ x q := by grind
      have yq : 0 ≤ y q := by grind
      have m1 := OrderedRing.mul_le_mul_of_nonneg_right ps xp
      have m2 := OrderedRing.mul_le_mul_of_nonneg_right ps xq
      have m3 := OrderedRing.mul_le_mul_of_nonneg_right ps yp
      have m4 := OrderedRing.mul_le_mul_of_nonneg_right ps yq
      exact ⟨by grind, by grind, by grind, by grind⟩
    · obtain ⟨a1, a2, a3, a4⟩ := ih t ht
      obtain ⟨_, _, b1, b2, b3, b4⟩ := hn
      have m1 := OrderedRing.mul_le_mul_of_nonneg_left a1 ρ0
      have m2 := OrderedRing.mul_le_mul_of_nonneg_left b1 pk
      have m3 := OrderedRing.mul_le_mul_of_nonneg_left a3 ρ0
      have m4 := OrderedRing.mul_le_mul_of_nonneg_left b3 pk
      rw [pow_succ']
      refine ⟨?_, ?_, ?_, ?_⟩
      · grind
      · grind
      · grind
      · grind

/-- **Outside the cone in scale nothing is felt.** -/
theorem ratio_cone_commutes {Op : Type} (ρ : α) (hρ : 1 ≤ ρ) (A : LocalAlgebra (Pt α Θ) Op)
    (H : List (Op × (Pt α Θ → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal (RatioNear ρ) t.2)
    (a b : Op) (p : Pt α Θ) (hp : IsCell p) (Y : Pt α Θ → Prop)
    (ha : A.SuppIn a (· = p)) (hb : A.SuppIn b Y) (k : Nat)
    (hfar : ∀ q, Y q → ¬ Within (ρ ^ k) p q) :
    A.br (adPow A H k a) b = A.zero :=
  outside_cone_commutes A (RatioNear ρ) H hH a b (· = p) Y ha hb k (by
    intro s ⟨hs, hy⟩
    exact hfar s hy (ratio_ball ρ hρ p hp k s hs))

/-- **`A` is not reached in finitely many steps:** a cell whose radial setpoint is more than a
factor `ρ ^ k` closer to `A` than `p`'s is outside the `k`-step ball. -/
theorem ratio_apex_unreachable (ρ : α) (hρ : 1 ≤ ρ) (p : Pt α Θ) (hp : IsCell p) (k : Nat)
    (q : Pt α Θ) (hq : ρ ^ k * x q < x p) : ¬ ball (RatioNear ρ) k (· = p) q := by
  intro h
  have := (ratio_ball ρ hρ p hp k q h).2.1
  grind

/-- **Not vacuous (over `ℚ`, `ρ = 2`):** the cell with depths `(1/16, 1)` is outside the two-step
ball of the cell with depths `(1/2, 1)`. Under `Readings/CellTouching`'s rules it is within two. -/
theorem ratio_two_far :
    ¬ ball (RatioNear (2 : Rat)) 2 (· = CellTouching.withDepths (1/2 : Rat) 1 ())
        (CellTouching.withDepths (1/16 : Rat) 1 ()) := by
  apply ratio_apex_unreachable 2 (by grind) _
    ((CellTouching.withDepths_isCell _ _ _).2 (by grind)) 2
  rw [CellTouching.x_withDepths, CellTouching.x_withDepths, Semiring.pow_succ, Semiring.pow_succ,
    Semiring.pow_zero]
  grind

end Obelisk.Readings.ScaleCone
