import ObeliskV6.Forms.Hyperbolic

/-!
# Forms — quadratic, symmetric and alternating forms on `ℤ/n ⊕ ℤ/n`: the counts differ (Lemma 2)

Lean core only. This module was the contrast part of `lemmas/Lemma2.lean`.

Counts of the self-orthogonal subgroups of order `n` on `ℤ/n ⊕ ℤ/n`, kernel-checked (`table`):

| n | quadratic `ab/n` | symmetric `(ab'+a'b)/n` | alternating `(ab'−a'b)/n` |
|---|---|---|---|
| 2 | 2 | 3 | 3 |
| 3 | 2 | 2 | 4 |
| 4 | 3 | 5 | 7 |

Only the quadratic column counts Lagrangian subgroups of a metric group. The other two columns
use only a bilinear form. `quad_agrees` checks the quadratic column against
`Hyperbolic.lagrangians`.

For `n = 2` the symmetric bilinear form (no quadratic refinement) admits 3 isotropic subgroups of
order 2 (`count_Z2_bilinear`). The extra one, `{0, (1,1)}`, contains `(1,1)` with `q = 1/2`, so it
is not isotropic for `q` (`extra_not_isotropic`).

Old name → new name: `Obelisk.Lemma2.extra_is_fermion` → `extra_not_isotropic`. The statement is
the same. The new name says what the kernel checks.

Cited, not proved:
* In the braided category `C(E, q)` the twist of a simple object is `θ_g = q(g)` (DGNO §2.11.5,
  eq. (26)); a simple object of twist −1 is called a **fermion** (Gaiotto–Kulp arXiv:2008.05960
  §3: "one anyon f of topological spin −1"). So `(1,1)` is a fermion of `C(ℤ/2 ⊕ ℤ/2, ab/2)`.
  **Not proved here:** the reading of the extra bilinear subgroup as a fermionic boundary.
* *Reading*, one dimension up: Bhardwaj–Décoppet–Schafer-Nameki–Yu (arXiv:2408.13302v3, abstract
  and §1) describe the surface defects of the SymTFT of `3Vect(A[1])` by `A ⊕ Â` "equipped with
  the canonical alternating 2-form", so the alternating column is the form on that line. That its
  counts (3, 4, 7) are the gapped boundaries of that bulk is not claimed here.
-/
namespace ObeliskV6.Forms.Bilinear

open ObeliskV6.Forms

/-! ## `n = 2`: the symmetric bilinear form admits one more subgroup -/

/-- Pairwise isotropy for `b(x,y) = (a b' + a' b)/2`. -/
def bil2 (x y : Nat × Nat) : Bool := (x.1 * y.2 + y.1 * x.2) % 2 == 0

def bilinearIsotropic2 : List (List (Nat × Nat)) :=
  (allPairs 2) |> subs |>.filter (fun L =>
    isSubgroupOfOrder 2 L && L.all (fun x => L.all (fun y => bil2 x y)))

theorem count_Z2_bilinear : bilinearIsotropic2.length = 3 := by decide +kernel

/-- The extra one contains `(1,1)`, which has `q = ab/2 = 1/2`: not isotropic for `q`. -/
theorem extra_not_isotropic : [(0, 0), (1, 1)] ∈ bilinearIsotropic2 ∧ isoQ 2 (1, 1) = false := by
  decide +kernel

/-! ## The full table, all three forms -/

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

/-- The quadratic column is the count of Lagrangian subgroups. -/
theorem quad_agrees :
    [2, 3, 4].map quadCount = [2, 3, 4].map (fun n => (Hyperbolic.lagrangians n).length) := by
  decide +kernel

end ObeliskV6.Forms.Bilinear
