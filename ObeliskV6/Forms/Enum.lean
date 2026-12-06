/-!
# Forms — finite enumeration on `ℤ/n ⊕ ℤ/n`

Lean core only. The shared tools of the layer `Forms`: sublists, `k`-element sublists, the list of
all pairs below `n`, addition mod `n`, and the test "contains 0 and is closed under addition".

Why a sublist count is a subset count: the lists enumerated here have no duplicates, and each
subset of a duplicate-free list appears exactly once as a sublist. So a count of the sublists
with a property is a count of the subsets with that property.

Before this module, `lemmas/Lemma2.lean` and `lemmas/Lemma9.lean` each had a copy of `subs`,
`choose` and `allPairs`. There is one copy now.
-/
namespace ObeliskV6.Forms

/-- All sublists (subsets, keeping order) of a list. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subs xs).map (x :: ·) ++ subs xs

/-- All `k`-element sublists. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

/-- The elements of `ℤ/n ⊕ ℤ/n`, as pairs of representatives below `n`. -/
def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range n).map (fun b => (a, b)))

/-- Addition in `ℤ/n ⊕ ℤ/n`. -/
def addP (n : Nat) (x y : Nat × Nat) : Nat × Nat := ((x.1 + y.1) % n, (x.2 + y.2) % n)

/-- Isotropic for the hyperbolic form `q(a,b) = ab/n`: `n ∣ ab`. -/
def isoQ (n : Nat) (x : Nat × Nat) : Bool := x.1 * x.2 % n == 0

/-- Contains 0 and is closed under addition mod `n`: a subgroup of `ℤ/n ⊕ ℤ/n`. -/
def isSub (n : Nat) (L : List (Nat × Nat)) : Bool :=
  L.contains (0, 0) && L.all (fun x => L.all (fun y => L.contains (addP n x y)))

/-- A subgroup with exactly `n` elements. -/
def isSubgroupOfOrder (n : Nat) (L : List (Nat × Nat)) : Bool := L.length == n && isSub n L

end ObeliskV6.Forms
