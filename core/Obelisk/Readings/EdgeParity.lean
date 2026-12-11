import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/EdgeParity.lean`, branch `codex/edge-parity` (commit `33c7ae6`, 5 December 2026; pushed to GitHub 7 December). Proofs unchanged. Not reviewed in v5. Adds a graph-walk step relation (`Walk`) on bit-cubes and across the field-exchanging swap. -/

/-! Edge parity for walks, with two separate instances: the one-bit cube
and the geometric mirror on the strict Obelisk domains. -/
namespace Obelisk.EdgeParity

/-- A walk with exactly the indicated number of edges; vertices may repeat. -/
def Walk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop
  | 0, x, y => x = y
  | m+1, x, z => ∃ y, Walk edge m x y ∧ edge y z

/-- A two-valued label agrees at the endpoints exactly for even length. -/
theorem walk_parity {V : Type} {edge : V → V → Prop} (side : V → Prop)
    (switches : ∀ x y, edge x y → (side y ↔ ¬side x))
    {m : Nat} {x y : V} (w : Walk edge m x y) :
    (side y ↔ side x) ↔ m % 2 = 0 := by
  classical
  induction m generalizing y with
  | zero =>
    obtain rfl : x = y := w
    simp
  | succ k ih =>
    obtain ⟨b, shorterWalk, step⟩ := w
    have prior := ih shorterWalk
    have flip := switches b y step
    have arithmetic : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
    rw [arithmetic, ← prior, flip]
    grind

/-- Fixed-length bit strings. An edge changes one bit with common prefix and suffix. -/
abbrev Bits (n : Nat) := {l : List Bool // l.length = n}

def CubeEdge {n : Nat} (x y : Bits n) : Prop :=
  ∃ (pre post : List Bool) (b : Bool),
    x.val = pre ++ b :: post ∧ y.val = pre ++ (!b) :: post

def OddWeight {n : Nat} (x : Bits n) : Prop := x.val.count true % 2 = 1

theorem cube_walk_parity {n m : Nat} {x y : Bits n} (w : Walk CubeEdge m x y) :
    (OddWeight y ↔ OddWeight x) ↔ m % 2 = 0 := by
  apply walk_parity OddWeight _ w
  intro a b h
  obtain ⟨pre, post, bit, ha, hb⟩ := h
  unfold OddWeight
  rw [ha, hb]
  cases bit <;> simp [List.count_append] <;> omega

section Mirror

open Lean.Grind
variable {α Θ : Type} [CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Follow the existing meridional reflection from either strict domain. -/
def MirrorEdge (p q : Pt α Θ) : Prop :=
  (InStrictExterior p ∨ InStrictInterior p) ∧ q = swap p

theorem mirror_walk_parity {m : Nat} {p q : Pt α Θ} (w : Walk MirrorEdge m p q) :
    (InStrictExterior q ↔ InStrictExterior p) ↔ m % 2 = 0 := by
  apply walk_parity InStrictExterior _ w
  rintro a b ⟨domain, rfl⟩
  rw [← (swap_exchanges_strict_domains a).2.2]
  have disjoint : ¬(InStrictInterior a ∧ InStrictExterior a) := by
    simp only [InStrictInterior, InStrictExterior]
    grind
  grind

/-- Including fixed points on the boundary as steps prevents *every* Boolean grading. -/
theorem interface_obstructs_flip (label : Pt α Θ → Bool) (p : Pt α Θ)
    (hp : OnLateralInterface p) : label (swap p) ≠ !(label p) := by
  rw [(swap_exchanges_strict_domains p).1 hp]
  cases label p <;> decide

end Mirror
end Obelisk.EdgeParity
