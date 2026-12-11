import Obelisk.Geometry

/-! **Carried into v6** from an uncommitted Codex worktree on the owner's Mac (`codex/clifford-cone`, based on obelisk-v5 `380bafd`; path there `Obelisk/Bridges/CliffordCube.lean`). It was never committed or built there. Proofs unchanged. Archived copy: obelisk-v5 branch `archive/mac-codex-researchpass-20261207`. Adds weighted signed hypercube (Huang) matrices and the Boolean-cube inner product. -/

/-!
# Weighted Huang matrices on the n-cube

Lean core only. A state is a function on all bit strings of length `n`. The dot product sums over
the whole cube.

For weights `v = [a, …]`, `action v` is the block matrix `[[X(v'), a·I], [a·I, −X(v')]]` built by
recursion on the first bit (Huang's signed adjacency matrix when every weight is 1).
- `action_linear`: it is linear.
- `action_square`: it squares to `|v|²` times the identity.
- `action_symmetric`: it is symmetric for the cube dot product.

ESTABLISHED LITERATURE: with all weights 1 this is the signed hypercube matrix of H. Huang,
"Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture", Ann. of Math. 190
(2019) 949–955, whose square is `n·I`. The theorem joining this to the invariants (the branch name says
"clifford cone") is still to be built: the source file states none.
-/
namespace Obelisk.CliffordCube
open Lean.Grind

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

abbrev State (α : Type) (n : Nat) := Word n → α
variable {α : Type} [Field α]

def combine {n : Nat} (a : α) (f : State α n) (b : α) (g : State α n) : State α n :=
  fun x => a * f x + b * g x

def part {n : Nat} (f : State α (n+1)) (bit : Bool) : State α n := fun x => f (bit,x)

def dot : (n : Nat) → State α n → State α n → α
  | 0, f, g => f () * g ()
  | n+1, f, g => dot n (part f false) (part g false) + dot n (part f true) (part g true)

def normSq : List α → α
  | [] => 0
  | a :: v => a*a + normSq v

/-- Block matrix [[X(v), aI], [aI, -X(v)]]. Each tail flip acquires
a minus sign precisely when the first bit is true. -/
def action : (v : List α) → State α v.length → State α v.length
  | [], _, _ => 0
  | a :: v, f, (false,x) => action v (part f false) x + a * f (true,x)
  | a :: v, f, (true,x) => a * f (false,x) - action v (part f true) x

theorem action_linear (v : List α) (a b : α) (f g : State α v.length) :
    action v (combine a f b g) = combine a (action v f) b (action v g) := by
  induction v with
  | nil => funext x; simp only [action, combine]; grind
  | cons c v ih =>
    funext ⟨s,x⟩
    cases s <;> simp only [action, combine]
    all_goals first
      | rw [show part (combine a f b g) false = combine a (part f false) b (part g false) from rfl, ih]
      | rw [show part (combine a f b g) true = combine a (part f true) b (part g true) from rfl, ih]
    all_goals simp only [combine]; grind

theorem action_square (v : List α) (f : State α v.length) (x : Word v.length) :
    action v (action v f) x = normSq v * f x := by
  induction v with
  | nil => simp only [action, normSq]; grind
  | cons a v ih =>
    have lo : part (action (a::v) f) false =
        combine 1 (action v (part f false)) a (part f true) := by
      funext y; simp only [part, action, combine]; grind
    have hi : part (action (a::v) f) true =
        combine a (part f false) (-1) (action v (part f true)) := by
      funext y; simp only [part, action, combine]; grind
    obtain ⟨s,y⟩ := x
    cases s <;> simp only [action, normSq, lo, hi, action_linear, combine, ih, part] <;> grind

theorem dot_comm (n : Nat) (f g : State α n) : dot n f g = dot n g f := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot]; rw [ih (part f false), ih (part f true)]

theorem dot_combine (n : Nat) (f g h : State α n) (a b : α) :
    dot n (combine a f b g) h = a * dot n f h + b * dot n g h := by
  induction n with
  | zero => simp only [dot, combine]; grind
  | succ n ih =>
    have hp (s : Bool) : part (combine a f b g) s = combine a (part f s) b (part g s) := rfl
    simp only [dot, hp, ih]; grind

theorem action_symmetric (v : List α) (f g : State α v.length) :
    dot v.length (action v f) g = dot v.length (action v g) f := by
  induction v with
  | nil => simp only [List.length_nil, dot, action]; grind
  | cons a v ih =>
    have lo (u : State α (v.length+1)) : part (action (a::v) u) false =
        combine 1 (action v (part u false)) a (part u true) := by
      funext y; simp only [part, action, combine]; grind
    have hi (u : State α (v.length+1)) : part (action (a::v) u) true =
        combine a (part u false) (-1) (action v (part u true)) := by
      funext y; simp only [part, action, combine]; grind
    simp only [List.length_cons, dot, lo, hi, dot_combine]
    rw [ih (part f false), ih (part f true), dot_comm _ (part f true) (part g false),
        dot_comm _ (part f false) (part g true)]
    grind
end Obelisk.CliffordCube
