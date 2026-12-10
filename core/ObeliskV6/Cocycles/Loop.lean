import ObeliskV6.Sums

/-!
# Cocycles — the coboundary and the loop sum

Layer `Cocycles`: Lean core only. Moved from `lemmas/Lemma8.lean` (§1), proofs unchanged.

Vocabulary: technical terms are used in the sense of `lemmas/DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Labels `a ∈ D = ℤ/n` (`Fin n`). A 2-cochain `β : D² → α` changes a 3-cochain by the coboundary
`δβ(a,b,c) = β(b,c) − β(a+b,c) + β(a,b+c) − β(a,b)`. The loop sum is
`I_f(a,c) = Σ_{b ∈ D} f(a,b,c)`.

`loop_kills_coboundary`: `Σ_b δβ(a,b,c) = 0` exactly, for every `n` and for `β` with values in
any commutative ring (used for `Int` and `Rat`). Engine: `Sums.fsum_shift`. So the loop sum is a
function of the class of a 3-cochain modulo coboundaries. The loop sum is this repository's own
invariant; no source defines it.
-/
namespace ObeliskV6.Cocycles
open ObeliskV6.Sums

variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- The coboundary of a relabelling `β` (in units of `1/n` when `α = Int`). -/
def cob (β : Fin n → Fin n → α) (a b c : Fin n) : α := β b c - β (a + b) c + β a (b + c) - β a b

/-- The loop sum over the middle label. -/
def loop (f : Fin n → Fin n → Fin n → α) (a c : Fin n) : α := fsum n (fun b => f a b c)

/-- **1. Invariance, every `n`.** Every coboundary has zero loop sum, exactly. -/
theorem loop_kills_coboundary (β : Fin n → Fin n → α) (a c : Fin n) : loop (cob β) a c = 0 := by
  unfold loop cob
  have e1 : fsum n (fun b => β (a + b) c) = fsum n (fun b => β b c) := by
    rw [← fsum_shift (fun b => β b c) a]
    congr 1
    funext b
    show β (a + b) c = β (b + a) c
    rw [fadd_comm a b]
  have e2 : fsum n (fun b => β a (b + c)) = fsum n (fun b => β a b) := fsum_shift (fun b => β a b) c
  rw [fsum_sub, fsum_add, fsum_sub, e1, e2]
  grind

end ObeliskV6.Cocycles
