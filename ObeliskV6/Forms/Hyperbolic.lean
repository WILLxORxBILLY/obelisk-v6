import ObeliskV6.Forms.Enum

/-!
# Forms — isotropic and Lagrangian subgroups of hyperbolic `ℤ/n ⊕ ℤ/n` (Lemmas 9 and 2)

Lean core only. This module was `lemmas/Lemma9.lean` (all of it but the `ℤ/p²` part) and the
hyperbolic counts of `lemmas/Lemma2.lean`.

A **metric group** is a finite abelian group `E` with a nondegenerate quadratic form
`q : E → ℚ/ℤ` (ENO arXiv:0909.3140 §2.4). A subgroup `L` is **isotropic** if `q = 0` on `L`, and
**Lagrangian** if also `|L|² = |E|` (ibid.). Here `E = ℤ/n ⊕ ℤ/n` with `q(a,b) = ab/n`, the
hyperbolic form `q(a,f) = f(a)` on `ℤ/n ⊕ (ℤ/n)*` with `f_b(a) = ab/n`.

For every `n` and every divisor `d ∣ n`:

  `L_d = { (a,b) : d ∣ a and (n/d) ∣ b }`   (that is, `dℤ/n ⊕ (n/d)ℤ/n`).

Proved for every `n`:
1. `L_d` is isotropic: `n ∣ a·b` on it (`Ld_isotropic`);
2. `L_d` contains 0 and is closed under addition mod `n` (`Ld_zero`, `Ld_closed`);
3. for divisors `d, d'` of `n`, if `L_d` and `L_{d'}` have the same elements below `n` then
   `d = d'` (`Ld_distinct`).
So for every `n` the hyperbolic metric group has at least as many isotropic subgroups as `n` has
divisors. That each `L_d` has exactly `n` elements (so is Lagrangian) is kernel-checked for
`n ≤ 7` only (`Ld_size`). It is not proved for every `n`.

Kernel-checked for `n = 1, …, 7`: each `L_d` has exactly `n` elements, and the Lagrangian
subgroups are exactly the `L_d`. Their number is the number of divisors of `n`:
1, 2, 2, 3, 2, 4, 2 (`count_eq_divisors`, `all_are_Ld`).

Lemma 2's counts are the cases `n = 2, 3, 4` (`count_Z2`, `count_Z3`, `count_Z4`), and `list_Z2`
gives the two for `n = 2`: `{0, (0,1)}` and `{0, (1,0)}`.

One definition: Lemma 2 enumerated all sublists of the isotropic elements and kept the subgroups
of order `n`; Lemma 9 enumerated the `n`-element sublists. `lagrangians` below is Lemma 9's.
`subs_enumeration_agrees` checks that Lemma 2's gives the same lists for `n = 2, 3, 4`.

Cited, not proved:
* that every Lagrangian subgroup is some `L_d`, for general `n`. Etingof–Nikshych–Ostrik,
  arXiv:0909.3140, Prop. 10.3: "There is a natural bijection τ: C(A) → ℒ(A⊕A*, q), where q is the
  standard hyperbolic quadratic form", with `C(A)` the pairs `(H, ψ)`, `H ⊂ A` a subgroup and `ψ`
  a skew-symmetric bicharacter of `H`. For cyclic `H` that `ψ` is trivial (argued), so there is
  one Lagrangian for each subgroup `H = dℤ/n`.
* *Reading* (argued, not proved, by the source): Kapustin–Saulina (arXiv:1008.0654, abstract)
  "argue that boundary conditions correspond to Lagrangian subgroups in the finite abelian group
  classifying bulk line operators". For `ℤ/2` the two subgroups of `list_Z2` are read as the `e`
  and `m` boundaries of the toric code.
* *Reading* (not proved): a Lagrangian subgroup as a way the two fields of
  `Obelisk/Primitives.lean` meet. This module does not import the primitives. What holds under one
  chosen labelling of meridian points is in `Bridges/Exchange.lean`: there the boundary is the
  diagonal, and the diagonal is not a Lagrangian subgroup.
-/
namespace ObeliskV6.Forms.Hyperbolic

open ObeliskV6.Forms

/-! ## Every `n`: the subgroups `L_d` -/

/-- Membership in `L_d`, on representatives (well defined mod `n` because `d ∣ n`). -/
def inL (n d : Nat) (x : Nat × Nat) : Prop := d ∣ x.1 ∧ (n / d) ∣ x.2

theorem Ld_isotropic (n d : Nat) (hd : d ∣ n) (x : Nat × Nat) (hx : inL n d x) :
    n ∣ x.1 * x.2 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hx
  refine ⟨i * j, ?_⟩
  rw [hi, hj, Nat.mul_mul_mul_comm, Nat.mul_div_cancel' hd]

theorem Ld_zero (n d : Nat) : inL n d (0, 0) := ⟨Nat.dvd_zero _, Nat.dvd_zero _⟩

theorem Ld_closed (n d : Nat) (hd : d ∣ n) (x y : Nat × Nat) (hx : inL n d x) (hy : inL n d y) :
    inL n d ((x.1 + y.1) % n, (x.2 + y.2) % n) := by
  have hn : (n / d) ∣ n := Nat.div_dvd_of_dvd hd
  exact ⟨(Nat.dvd_mod_iff hd).2 (Nat.dvd_add hx.1 hy.1),
         (Nat.dvd_mod_iff hn).2 (Nat.dvd_add hx.2 hy.2)⟩

/-- Different divisors give different subgroups of `ℤ/n ⊕ ℤ/n` (elements below `n`). -/
theorem Ld_distinct (n d d' : Nat) (hn : 0 < n) (hd : d ∣ n) (hd' : d' ∣ n)
    (h : ∀ x : Nat × Nat, x.1 < n → x.2 < n → (inL n d x ↔ inL n d' x)) : d = d' := by
  have dpos := Nat.pos_of_dvd_of_pos hd hn
  have d'pos := Nat.pos_of_dvd_of_pos hd' hn
  have dle := Nat.le_of_dvd hn hd
  have d'le := Nat.le_of_dvd hn hd'
  have a1 : d < n → d' ∣ d := fun hlt =>
    ((h (d, 0) hlt hn).1 ⟨Nat.dvd_refl d, Nat.dvd_zero _⟩).1
  have a2 : d' < n → d ∣ d' := fun hlt =>
    ((h (d', 0) hlt hn).2 ⟨Nat.dvd_refl d', Nat.dvd_zero _⟩).1
  rcases Nat.lt_or_ge d n with h1 | h1 <;> rcases Nat.lt_or_ge d' n with h2 | h2
  · exact Nat.dvd_antisymm (a2 h2) (a1 h1)
  · have := Nat.le_of_dvd dpos (a1 h1); omega
  · have := Nat.le_of_dvd d'pos (a2 h2); omega
  · omega

/-! ## Kernel checks, `n = 1, …, 7` -/

/-- Lagrangians: `n`-element subsets of the isotropic elements that are subgroups. -/
def lagrangians (n : Nat) : List (List (Nat × Nat)) :=
  (choose n ((allPairs n).filter (isoQ n))).filter (isSub n)

def divisors (n : Nat) : List Nat := (List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)

/-- `L_d` as a list of pairs below `n`. -/
def Ldlist (n d : Nat) : List (Nat × Nat) :=
  (allPairs n).filter (fun x => x.1 % d == 0 && x.2 % (n / d) == 0)

theorem Ld_size : [1, 2, 3, 4, 5, 6, 7].all
    (fun n => (divisors n).all (fun d => (Ldlist n d).length == n)) = true := by decide +kernel

theorem count_eq_divisors :
    [1, 2, 3, 4, 5, 6, 7].map (fun n => (lagrangians n).length) = [1, 2, 2, 3, 2, 4, 2] ∧
    [1, 2, 3, 4, 5, 6, 7].map (fun n => (divisors n).length) = [1, 2, 2, 3, 2, 4, 2] := by
  decide +kernel

/-- Every Lagrangian found is some `L_d` (as a list, both enumerated in the same order). -/
theorem all_are_Ld : [1, 2, 3, 4, 5, 6, 7].all
    (fun n => (lagrangians n).all (fun L => (divisors n).any (fun d => Ldlist n d == L))) = true := by
  decide +kernel

/-! ## Lemma 2's cases: `n = 2, 3, 4` -/

theorem count_Z2 : (lagrangians 2).length = 2 := by decide +kernel
theorem count_Z3 : (lagrangians 3).length = 2 := by decide +kernel
theorem count_Z4 : (lagrangians 4).length = 3 := by decide +kernel

/-- The two Lagrangian subgroups for `n = 2` are `{0, (0,1)}` and `{0, (1,0)}`. -/
theorem list_Z2 : lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]] := by decide +kernel

/-- Lemma 2's enumeration: all sublists of the isotropic elements, then the subgroups of order `n`. -/
def lagrangiansBySubs (n : Nat) : List (List (Nat × Nat)) :=
  ((allPairs n).filter (isoQ n)) |> subs |>.filter (isSubgroupOfOrder n)

/-- The two enumerations give the same lists, in the same order, for `n = 2, 3, 4`. -/
theorem subs_enumeration_agrees :
    [2, 3, 4].all (fun n => lagrangiansBySubs n == lagrangians n) = true := by decide +kernel

end ObeliskV6.Forms.Hyperbolic
