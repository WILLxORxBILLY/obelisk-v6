/-!
# Lemma 2 — how many ways the two fields can meet

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma2.lean`.

A bulk is a finite abelian group of line labels with a quadratic form `q`. A way for the bulk to
end on a boundary (a gapped boundary) is a **Lagrangian subgroup**: a subgroup `L` with `q = 0` on
every element and `|L|² = |G|`.

Every element of a Lagrangian subgroup has `q = 0` (isotropic), so each one is a subset of the
isotropic elements. A subset is a sublist of the (duplicate-free) list of isotropic elements, and
each subset appears exactly once as such a sublist. So counting the sublists that are subgroups of
the right size counts the Lagrangian subgroups.

Results (kernel-checked):
1. Bulk `ℤ/n ⊕ ℤ/n` with `q(a,b) = ab/n` (the untwisted ℤ/n gauge theory): **2, 2, 3** boundaries
   for `n = 2, 3, 4` (`count_Z2`, `count_Z3`, `count_Z4`). For ℤ/2 these are the `e` and `m`
   boundaries of the toric code.
2. Bulk `ℤ/9` with `q(x) = k·x²/9`, for every `k` prime to 3: exactly **one** boundary, `{0,3,6}`
   (`count_Z9`).
3. For contrast, the symmetric bilinear form on `ℤ/2 ⊕ ℤ/2` (no quadratic refinement) admits
   **3** isotropic subgroups of order 2 (`count_Z2_bilinear`); the extra one, `{0,(1,1)}`, contains
   the fermion `(1,1)` with `q = 1/2`, so it is not a bosonic boundary.

So the plain ℤ/3 gives two ways for the fields to meet; the ℤ/9 bulk gives one.

**Not proved here (from memory):** that Lemma 0's twisted ℤ/3 has the ℤ/9 bulk (it is
Kapustin–Saulina's §5.3 setting, where the lines ending on the boundary are ℤ/3 ⊂ ℤ/9); and the
reading of the extra bilinear subgroup as a fermionic boundary. The full table of counts of
self-orthogonal subgroups of order `n` on `ℤ/n ⊕ ℤ/n` is also kernel-checked (`table`):

| n | quadratic `ab/n` | symmetric `(ab'+a'b)/n` | alternating `(ab'−a'b)/n` |
|---|---|---|---|
| 2 | 2 | 3 | 3 |
| 3 | 2 | 2 | 4 |
| 4 | 3 | 5 | 7 |

For the 2+1D bulks of this lemma, only the quadratic column counts bosonic boundaries; the other
two forget `q` and keep only a pairing. One dimension up, Bhardwaj–Décoppet–Schafer-Nameki–Yu
(arXiv:2408.13302v3, abstract and §1) describe the surface defects of the SymTFT of `3Vect(A[1])`
by `A ⊕ Â` "equipped with the canonical alternating 2-form", so the alternating column is the
form on that line. That its counts (3, 4, 7) are the gapped boundaries of that bulk is not
claimed here.

All of it is counting only: CORE. These are invertible (group) symmetries; the first
non-invertible case (Ising) is not in this lemma.
-/
namespace Obelisk.Lemma2

/-- All sublists (subsets, keeping order) of a list. Structural recursion, Lean core. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subs xs).map (x :: ·) ++ subs xs

/-! ## ℤ/n ⊕ ℤ/n with q(a,b) = ab/n -/

def addP (n : Nat) (x y : Nat × Nat) : Nat × Nat := ((x.1 + y.1) % n, (x.2 + y.2) % n)

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range n).map (fun b => (a, b)))

/-- Isotropic for `q(a,b) = ab/n`. -/
def isoQ (n : Nat) (x : Nat × Nat) : Bool := x.1 * x.2 % n == 0

/-- A subgroup of order `n` (contains 0, closed under addition). -/
def isSubgroupOfOrder (n : Nat) (L : List (Nat × Nat)) : Bool :=
  L.length == n && L.contains (0, 0) && L.all (fun x => L.all (fun y => L.contains (addP n x y)))

def lagrangians (n : Nat) : List (List (Nat × Nat)) :=
  ((allPairs n).filter (isoQ n)) |> subs |>.filter (isSubgroupOfOrder n)

theorem count_Z2 : (lagrangians 2).length = 2 := by decide +kernel
theorem count_Z3 : (lagrangians 3).length = 2 := by decide +kernel
theorem count_Z4 : (lagrangians 4).length = 3 := by decide +kernel

/-- The two ℤ/2 boundaries are `{0, (0,1)}` and `{0, (1,0)}`. -/
theorem list_Z2 : lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]] := by decide +kernel

/-! ## Contrast: symmetric bilinear form on ℤ/2 ⊕ ℤ/2 -/

/-- Pairwise isotropy for `b(x,y) = (a b' + a' b)/2`. -/
def bil2 (x y : Nat × Nat) : Bool := (x.1 * y.2 + y.1 * x.2) % 2 == 0

def bilinearIsotropic2 : List (List (Nat × Nat)) :=
  (allPairs 2) |> subs |>.filter (fun L =>
    isSubgroupOfOrder 2 L && L.all (fun x => L.all (fun y => bil2 x y)))

theorem count_Z2_bilinear : bilinearIsotropic2.length = 3 := by decide +kernel

/-- The extra one contains `(1,1)`, which has `q = ab/2 = 1/2`: not isotropic for `q`. -/
theorem extra_is_fermion : [(0, 0), (1, 1)] ∈ bilinearIsotropic2 ∧ isoQ 2 (1, 1) = false := by
  decide +kernel

/-! ## The full table, all three forms -/

/-- All `k`-element sublists. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def symB (n : Nat) (x y : Nat × Nat) : Bool := (x.1 * y.2 + y.1 * x.2) % n == 0
def altB (n : Nat) (x y : Nat × Nat) : Bool := (x.1 * y.2 + n * n - y.1 * x.2) % n == 0

/-- Order-`n` subgroups on which `ok` holds for every pair. -/
def selfOrth (n : Nat) (ok : Nat × Nat → Nat × Nat → Bool) : List (List (Nat × Nat)) :=
  (choose n (allPairs n)).filter (fun L =>
    isSubgroupOfOrder n L && L.all (fun x => L.all (fun y => ok x y)))

def quadCount (n : Nat) : Nat := (selfOrth n (fun x _ => isoQ n x)).length

theorem table :
    [2, 3, 4].map (fun n => (quadCount n, (selfOrth n (symB n)).length,
      (selfOrth n (altB n)).length)) = [(2, 3, 3), (2, 2, 4), (3, 5, 7)] := by
  decide +kernel

/-- The two enumerations of the quadratic column agree. -/
theorem quad_agrees : [2, 3, 4].map quadCount = [2, 3, 4].map (fun n => (lagrangians n).length) := by
  decide +kernel

/-! ## ℤ/9 with q(x) = k x²/9 -/

def lagr9 (k : Nat) : List (List Nat) :=
  ((List.range 9).filter (fun x => k * x * x % 9 == 0)) |> subs |>.filter (fun L =>
    L.length == 3 && L.contains 0 && L.all (fun x => L.all (fun y => L.contains ((x + y) % 9))))

/-- **One boundary only**, `{0,3,6}`, for every `k` prime to 3. -/
theorem count_Z9 : ∀ k ∈ [1, 2, 4, 5, 7, 8], lagr9 k = [[0, 3, 6]] := by decide +kernel

end Obelisk.Lemma2

#print axioms Obelisk.Lemma2.count_Z2
#print axioms Obelisk.Lemma2.count_Z3
#print axioms Obelisk.Lemma2.count_Z4
#print axioms Obelisk.Lemma2.list_Z2
#print axioms Obelisk.Lemma2.count_Z2_bilinear
#print axioms Obelisk.Lemma2.extra_is_fermion
#print axioms Obelisk.Lemma2.count_Z9
#print axioms Obelisk.Lemma2.table
#print axioms Obelisk.Lemma2.quad_agrees
