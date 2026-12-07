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
  The extra subgroup `{0, (1,1)}` is the only spin Lagrangian for `n = 2` (`spin_Z2`). There is
  none for `n = 3, 5` (`spin_Z3_Z5`); for `n = 4` there are two, and the exchange swaps them
  (`spin_Z4`, `spin_Z4_exchange`). The diagonal is never one for `n ≥ 3` (`diagonal_not_spin`). Cited,
  not proved: a spin Lagrangian is a gapped boundary at which the fermion condenses (Aasen–Lake–
  Walker arXiv:1709.01941). So `{0, (1,1)}` is not a bosonic boundary, but it has the form of the
  fermionic one.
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

/-! ## Spin (fermionic) Lagrangians

A *spin Lagrangian* here is a subgroup `L` of order `n` on which the symmetric bilinear form
`(ab' + a'b)/n` vanishes and `q = ab/n` takes only the values `0` and `1/2`, with at least one
value `1/2`. On such an `L`, `q` is a homomorphism `L → {0, 1/2}`, so `L` holds bosons and exactly
one class of fermions. Cited, not proved: in an abelian topological order such a subgroup is a
gapped boundary at which the fermion condenses, and it needs a spin structure (Aasen–Lake–Walker,
"Fermion condensation and super pivotal categories", arXiv:1709.01941). -/

/-- `q(x) ∈ {0, 1/2}`: `n ∣ 2ab`. -/
def spinQ (n : Nat) (x : Nat × Nat) : Bool := 2 * x.1 * x.2 % n == 0

/-- Spin Lagrangians of `ℤ/n ⊕ ℤ/n` with `q = ab/n` (at least one element with `q = 1/2`). -/
def spinLagrangians (n : Nat) : List (List (Nat × Nat)) :=
  (selfOrth n (symB n)).filter (fun L => L.all (spinQ n) && L.any (fun x => !isoQ n x))

/-- **For `n = 2` there is exactly one spin Lagrangian, the diagonal `{(0,0), (1,1)}`.** -/
theorem spin_Z2 : spinLagrangians 2 = [[(0, 0), (1, 1)]] := by decide +kernel

/-- For `n = 3` and `n = 5` there is none. -/
theorem spin_Z3_Z5 : spinLagrangians 3 = [] ∧ spinLagrangians 5 = [] := by decide +kernel

/-- **For `n = 4` there are exactly two, and the exchange `(a, b) ↦ (b, a)` swaps them.** -/
theorem spin_Z4 : spinLagrangians 4 =
    [[(0, 0), (0, 2), (2, 1), (2, 3)], [(0, 0), (1, 2), (2, 0), (3, 2)]] := by decide +kernel

theorem spin_Z4_exchange :
    ([(0, 0), (0, 2), (2, 1), (2, 3)] : List (Nat × Nat)).all
        (fun x => ([(0, 0), (1, 2), (2, 0), (3, 2)] : List (Nat × Nat)).contains (x.2, x.1)) ∧
      ([(0, 0), (1, 2), (2, 0), (3, 2)] : List (Nat × Nat)).all
        (fun x => ([(0, 0), (0, 2), (2, 1), (2, 3)] : List (Nat × Nat)).contains (x.2, x.1)) := by
  decide

/-- **For every `n ≥ 3` the diagonal element `(1,1)` has `q = 1/n`, which is neither `0` nor `1/2`.**
So the diagonal is a spin Lagrangian only at `n = 2`. -/
theorem diagonal_not_spin (n : Nat) (hn : 3 ≤ n) : spinQ n (1, 1) = false := by
  have h : 2 * 1 * 1 % n = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [spinQ, h]
  decide

end ObeliskV6.Forms.Bilinear
