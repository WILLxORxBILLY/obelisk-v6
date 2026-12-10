import Obelisk.Readings.Locality
import Obelisk.ThreeOrders

/-!
# Reading: which cells touch, and what the commutator cone then says

Lean core only. Uses `Readings/Locality` (a Hamiltonian and a touching relation) and the two
setpoint depths `x`, `y` of `Obelisk/ThreeOrders.lean`.

**Question.** `Readings/Locality` proves that `k` nested commutators with a local Hamiltonian
reach at most `k` touching steps. Which cells touch is not given by the invariants. This file
tries the two rules that use the setpoints and nothing else, and one rule that adds a scale.

**Two rules from the setpoints alone:**
* `Overlap p q`: both are cells and their setpoint intervals `[x, y]` meet.
* `ShareLevel p q`: both are cells and they have a setpoint at the same depth.

**Proved, for any ordered ring:**
1. `overlap_two_steps`, `shareLevel_two_steps`: under either rule, any two cells are joined by a
   path of two steps. The middle cell for `Overlap` is the rim cell `(x = min, y = 1)`; for
   `ShareLevel` it is the cell with one setpoint of each.
2. `overlap_ball_two`, `shareLevel_ball_two`: so the two-step neighbourhood of any cell holds
   every cell.
3. `overlap_no_cone`, `shareLevel_no_cone`: so from `k = 2` on, `outside_cone_commutes` applies
   only to operators supported on no cell. The cone says nothing after two commutators.
4. `overlap_not_one_step`, `shareLevel_not_one_step` (over `ℚ`): two steps are needed; some pairs
   of cells do not touch.

**With a scale (grid levels, as in `Bridges.Meridian`):**
5. `grid_ball`: if cells touch when their level indices differ by at most one in each setpoint,
   then `k` steps reach at most `k` levels in each setpoint. A real cone, of slope one level per
   commutator.

**Reading (not proved here).** A Lieb–Robinson cone on cells needs something the setpoints alone
do not supply: a scale, such as the chosen levels in 5. Rules that only compare setpoint depths
have every cell within two steps, through the cells at the rim `r = 1`.
-/
namespace Obelisk.Readings.CellTouching

open Obelisk Obelisk.ThreeOrders Obelisk.Readings.Locality Lean.Grind

section Depths
variable {α Θ : Type} [CommRing α]

/-- The point with setpoint depths `(u, v)` on the meridian `θ`. -/
def withDepths (u v : α) (θ : Θ) : Pt α Θ := ⟨v, θ, 1 - u⟩

theorem x_withDepths (u v : α) (θ : Θ) : x (withDepths u v θ) = u := by
  simp only [x, radialSetpoint, withDepths]; grind

theorem y_withDepths (u v : α) (θ : Θ) : y (withDepths u v θ) = v := by
  simp only [y, verticalSetpoint, withDepths]

end Depths

section Rules
variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Two cells touch when their setpoint intervals `[x, y]` meet. -/
def Overlap (p q : Pt α Θ) : Prop := IsCell p ∧ IsCell q ∧ x p ≤ y q ∧ x q ≤ y p

/-- Two cells touch when they have a setpoint at the same depth. -/
def ShareLevel (p q : Pt α Θ) : Prop := IsCell p ∧ IsCell q ∧ (x p = x q ∨ y p = y q)

theorem withDepths_isCell (u v : α) (θ : Θ) : IsCell (withDepths u v θ) ↔ 0 < u ∧ u ≤ v ∧ v ≤ 1 := by
  rw [cell_iff, x_withDepths, y_withDepths]

/-- **Any two cells are two `Overlap` steps apart**, through a rim cell. -/
theorem overlap_two_steps (p q : Pt α Θ) (hp : IsCell p) (hq : IsCell q) :
    ∃ r, Overlap p r ∧ Overlap r q := by
  have cp := (cell_iff p).1 hp
  have cq := (cell_iff q).1 hq
  by_cases h : x p ≤ x q
  · refine ⟨withDepths (x p) 1 p.θ, ?_, ?_⟩
    · have hr := (withDepths_isCell (x p) 1 p.θ).2 ⟨cp.1, by grind, by grind⟩
      refine ⟨hp, hr, ?_, ?_⟩ <;> simp only [x_withDepths, y_withDepths] <;> grind
    · have hr := (withDepths_isCell (x p) 1 p.θ).2 ⟨cp.1, by grind, by grind⟩
      refine ⟨hr, hq, ?_, ?_⟩ <;> simp only [x_withDepths, y_withDepths] <;> grind
  · have h : x q ≤ x p := by grind
    refine ⟨withDepths (x q) 1 p.θ, ?_, ?_⟩
    · have hr := (withDepths_isCell (x q) 1 p.θ).2 ⟨cq.1, by grind, by grind⟩
      refine ⟨hp, hr, ?_, ?_⟩ <;> simp only [x_withDepths, y_withDepths] <;> grind
    · have hr := (withDepths_isCell (x q) 1 p.θ).2 ⟨cq.1, by grind, by grind⟩
      refine ⟨hr, hq, ?_, ?_⟩ <;> simp only [x_withDepths, y_withDepths] <;> grind

/-- **Any two cells are two `ShareLevel` steps apart.** -/
theorem shareLevel_two_steps (p q : Pt α Θ) (hp : IsCell p) (hq : IsCell q) :
    ∃ r, ShareLevel p r ∧ ShareLevel r q := by
  have cp := (cell_iff p).1 hp
  have cq := (cell_iff q).1 hq
  by_cases h : x p ≤ y q
  · have hr := (withDepths_isCell (x p) (y q) p.θ).2 ⟨cp.1, h, cq.2.2⟩
    refine ⟨withDepths (x p) (y q) p.θ, ⟨hp, hr, ?_⟩, ⟨hr, hq, ?_⟩⟩
    · left; rw [x_withDepths]
    · right; rw [y_withDepths]
  · have h' : x q ≤ y p := by grind
    have hr := (withDepths_isCell (x q) (y p) p.θ).2 ⟨cq.1, h', cp.2.2⟩
    refine ⟨withDepths (x q) (y p) p.θ, ⟨hp, hr, ?_⟩, ⟨hr, hq, ?_⟩⟩
    · right; rw [y_withDepths]
    · left; rw [x_withDepths]

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- Two steps of `adj` from a set holding the cell `p` reach every cell, when every two cells are
two steps apart. -/
theorem ball_two_of_two_steps (adj : Pt α Θ → Pt α Θ → Prop)
    (two : ∀ p q, IsCell p → IsCell q → ∃ r, adj p r ∧ adj r q)
    (X : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p) (q : Pt α Θ) (hq : IsCell q) :
    ball adj 2 X q := by
  obtain ⟨r, h1, h2⟩ := two p q hp hq
  exact Or.inr ⟨r, Or.inr ⟨p, hX, h1⟩, h2⟩

theorem overlap_ball_two (X : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p)
    (q : Pt α Θ) (hq : IsCell q) : ball Overlap 2 X q :=
  ball_two_of_two_steps Overlap overlap_two_steps X p hX hp q hq

theorem shareLevel_ball_two (X : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p)
    (q : Pt α Θ) (hq : IsCell q) : ball ShareLevel 2 X q :=
  ball_two_of_two_steps ShareLevel shareLevel_two_steps X p hX hp q hq

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- When every two cells are two steps apart, the far-set hypothesis of `outside_cone_commutes`
at any `k ≥ 2` leaves no cell in the far set. -/
theorem no_cone_of_two_steps (adj : Pt α Θ → Pt α Θ → Prop)
    (two : ∀ p q, IsCell p → IsCell q → ∃ r, adj p r ∧ adj r q)
    (X Y : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p) (k : Nat) (hk : 2 ≤ k)
    (hfar : ∀ s, ¬ (ball adj k X s ∧ Y s)) : ∀ q, Y q → ¬ IsCell q := by
  intro q hY hq
  exact hfar q ⟨ball_mono adj X hk q (ball_two_of_two_steps adj two X p hX hp q hq), hY⟩

theorem overlap_no_cone (X Y : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p)
    (k : Nat) (hk : 2 ≤ k) (hfar : ∀ s, ¬ (ball Overlap k X s ∧ Y s)) : ∀ q, Y q → ¬ IsCell q :=
  no_cone_of_two_steps Overlap overlap_two_steps X Y p hX hp k hk hfar

theorem shareLevel_no_cone (X Y : Pt α Θ → Prop) (p : Pt α Θ) (hX : X p) (hp : IsCell p)
    (k : Nat) (hk : 2 ≤ k) (hfar : ∀ s, ¬ (ball ShareLevel k X s ∧ Y s)) :
    ∀ q, Y q → ¬ IsCell q :=
  no_cone_of_two_steps ShareLevel shareLevel_two_steps X Y p hX hp k hk hfar

end Rules

/-! ## Two steps are needed -/

/-- The cell with depths `(1/4, 1/2)` and the cell with depths `(3/4, 1)` do not overlap. -/
theorem overlap_not_one_step :
    IsCell (withDepths (1/4 : Rat) (1/2) ()) ∧ IsCell (withDepths (3/4 : Rat) 1 ()) ∧
    ¬ Overlap (withDepths (1/4 : Rat) (1/2) ()) (withDepths (3/4 : Rat) 1 ()) := by
  refine ⟨(withDepths_isCell _ _ _).2 (by grind), (withDepths_isCell _ _ _).2 (by grind), ?_⟩
  intro ⟨_, _, _, h⟩
  rw [x_withDepths, y_withDepths] at h
  grind

/-- The same two cells share no setpoint depth. -/
theorem shareLevel_not_one_step :
    ¬ ShareLevel (withDepths (1/4 : Rat) (1/2) ()) (withDepths (3/4 : Rat) 1 ()) := by
  intro ⟨_, _, h⟩
  simp only [x_withDepths, y_withDepths] at h
  grind

/-! ## With a scale: grid levels -/

/-- Grid cells `(a, b)` and `(a', b')` touch when each level index moves by at most one. -/
def GridNear (u v : Nat × Nat) : Prop :=
  u.1 ≤ v.1 + 1 ∧ v.1 ≤ u.1 + 1 ∧ u.2 ≤ v.2 + 1 ∧ v.2 ≤ u.2 + 1

/-- **A real cone:** `k` steps from `u` reach at most `k` levels in each setpoint. -/
theorem grid_ball (u : Nat × Nat) (k : Nat) (v : Nat × Nat) (h : ball GridNear k (· = u) v) :
    v.1 ≤ u.1 + k ∧ u.1 ≤ v.1 + k ∧ v.2 ≤ u.2 + k ∧ u.2 ≤ v.2 + k := by
  induction k generalizing v with
  | zero => subst h; omega
  | succ k ih =>
    rcases h with h | ⟨t, ht, hn⟩
    · have := ih v h; omega
    · have := ih t ht; simp only [GridNear] at hn; omega

/-- Operators supported more than `k` levels away commute with the `k`-th nested commutator. -/
theorem grid_cone_commutes {Op : Type} (A : LocalAlgebra (Nat × Nat) Op)
    (H : List (Op × (Nat × Nat → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal GridNear t.2)
    (a b : Op) (u : Nat × Nat) (Y : Nat × Nat → Prop)
    (ha : A.SuppIn a (· = u)) (hb : A.SuppIn b Y) (k : Nat)
    (hfar : ∀ v, Y v → u.1 + k < v.1 ∨ v.1 + k < u.1 ∨ u.2 + k < v.2 ∨ v.2 + k < u.2) :
    A.br (adPow A H k a) b = A.zero :=
  outside_cone_commutes A GridNear H hH a b (· = u) Y ha hb k (by
    intro s ⟨hs, hy⟩
    have := grid_ball u k s hs
    have := hfar s hy
    omega)

end Obelisk.Readings.CellTouching
