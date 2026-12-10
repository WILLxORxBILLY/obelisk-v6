import ObeliskV6.Forms.Hyperbolic

/-!
# Forms — the orthogonal group of hyperbolic `ℤ/2 ⊕ ℤ/2` (Lemma 3, part 4)

Lean core only. This module was part 4 of `lemmas/Lemma3.lean`.

The orthogonal group `O(E, q)` of a metric group is "the group of automorphisms of E preserving q"
(ENO arXiv:0909.3140v2, §2.4). Here `E = ℤ/2 ⊕ ℤ/2` and `q(a,b) = ab/2`.

Kernel-checked:
1. `O(ℤ/2 ⊕ ℤ/2, q)` has exactly two elements: the identity and the exchange `(a,b) ↦ (b,a)`
   (`bulk_symmetries`).
2. The exchange swaps the two Lagrangian subgroups and fixes neither
   (`exchange_swaps_lagrangians`, `exchange_fixes_none`). Lemma 3 had its own copy of the two
   subgroups (`bdryA`, `bdryB`); the statements here are on `Hyperbolic.lagrangians 2`.
3. `kerCount g` is the number of `f` in the second summand with `P(g(0,f)) = 0`, where `P` is
   the projection to the first summand. It is 2 for the identity and 1 for the exchange
   (`kerCount_values`), so `kerCount g = 1` exactly for the exchange (`kerCount_one_iff`).

`kerCount` is new. It is the `|K|` of ENO Prop. 10.8 for `A = ℤ/2`: "Let g ∈ O(A ⊕ A*), and C_g be
the corresponding invertible bimodule category. Let P be the projection A ⊕ A* → A, and K be the
kernel of P ∘ g|_{A*}. Then the number of isomorphism classes of simple objects of C_g equals |K|."
This module computes `|K|`. It does not define `C_g`; see `ObeliskV6.Cited.ENO`.

An automorphism is stored as the pair `(u, v)` of images of `(1,0)` and `(0,1)`.
-/
namespace ObeliskV6.Forms.Orthogonal

open ObeliskV6.Forms ObeliskV6.Forms.Hyperbolic

/-- `q(a,b) = ab/2`, in units of 1/2. -/
def q (x : Nat × Nat) : Nat := x.1 * x.2 % 2

/-- The linear map sending `(1,0) ↦ u`, `(0,1) ↦ v`. -/
def lin (u v : Nat × Nat) (x : Nat × Nat) : Nat × Nat :=
  ((x.1 * u.1 + x.2 * v.1) % 2, (x.1 * u.2 + x.2 * v.2) % 2)

def isSymmetry (u v : Nat × Nat) : Bool :=
  -- bijective: the four images are distinct
  (((allPairs 2).map (lin u v)).eraseDups.length == 4) &&
  -- preserves q
  (allPairs 2).all (fun x => q (lin u v x) == q x)

/-- The elements of `O(ℤ/2 ⊕ ℤ/2, q)`. -/
def symmetries : List ((Nat × Nat) × (Nat × Nat)) :=
  ((allPairs 2).flatMap (fun u => (allPairs 2).map (fun v => (u, v)))).filter
    (fun p => isSymmetry p.1 p.2)

def identityRel : (Nat × Nat) × (Nat × Nat) := ((1, 0), (0, 1))
def exchangeRel : (Nat × Nat) × (Nat × Nat) := ((0, 1), (1, 0))

/-- **Exactly two automorphisms of `ℤ/2 ⊕ ℤ/2` preserve `q`:** the exchange and the identity. -/
theorem bulk_symmetries : symmetries = [exchangeRel, identityRel] := by decide

def exch (x : Nat × Nat) : Nat × Nat := (x.2, x.1)

/-- `exchangeRel` is the exchange `(a,b) ↦ (b,a)`. -/
theorem exchangeRel_is_exch :
    (allPairs 2).all (fun x => exch x == lin exchangeRel.1 exchangeRel.2 x) = true := by decide

/-- The exchange swaps the two Lagrangian subgroups of `(ℤ/2 ⊕ ℤ/2, ab/2)`. -/
theorem exchange_swaps_lagrangians :
    (lagrangians 2).map (fun L => L.map exch) = (lagrangians 2).reverse := by decide +kernel

/-- It fixes neither. -/
theorem exchange_fixes_none : (lagrangians 2).all (fun L => L.map exch != L) = true := by
  decide +kernel

/-- ENO Prop. 10.8's `|K|` for `A = ℤ/2`: the number of `f` with `P(g(0,f)) = 0`. -/
def kerCount (g : (Nat × Nat) × (Nat × Nat)) : Nat :=
  ((List.range 2).filter (fun f => (lin g.1 g.2 (0, f)).1 == 0)).length

theorem kerCount_values : kerCount identityRel = 2 ∧ kerCount exchangeRel = 1 := by decide

/-- In `O(ℤ/2 ⊕ ℤ/2, q)`, `|K| = 1` exactly for the exchange. -/
theorem kerCount_one_iff :
    symmetries.all (fun g => (kerCount g == 1) == (g == exchangeRel)) = true := by decide

end ObeliskV6.Forms.Orthogonal
