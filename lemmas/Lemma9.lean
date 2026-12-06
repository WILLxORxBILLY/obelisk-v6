/-!
# Lemma 9 — isotropic and Lagrangian subgroups of hyperbolic ℤ/n ⊕ ℤ/n, every n

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma9.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Lemma 2 counted the Lagrangian subgroups (ENO §2.4) of the hyperbolic metric group `ℤ/n ⊕ ℤ/n`
with `q(a,b) = ab/n` for `n = 2, 3, 4`. Here, for every `n` and every divisor `d ∣ n`:

  `L_d = { (a,b) : d ∣ a and (n/d) ∣ b }`   (i.e. `dℤ/n ⊕ (n/d)ℤ/n`).

Proved for every `n` (CORE, counting only):
1. `L_d` is isotropic: `q = 0` on it, `n ∣ a·b` (`Ld_isotropic`);
2. `L_d` contains 0 and is closed under addition mod `n` (`Ld_zero`, `Ld_closed`);
3. for divisors `d, d'` of `n`, if `L_d` and `L_{d'}` have the same elements below `n` then
   `d = d'` (`Ld_distinct`).
So for every `n` the hyperbolic metric group has **at least as many isotropic subgroups as `n` has divisors**.
That each `L_d` has exactly `n` elements (so is Lagrangian) is kernel-checked below
for `n ≤ 7` only (`Ld_size`), not proved for every `n`.

Kernel-checked for `n = 1, …, 7`: each `L_d` has exactly `n` elements, and the Lagrangian subgroups
are **exactly** the `L_d` — their number is the number of divisors of `n`: 1, 2, 2, 3, 2, 4, 2
(`count_eq_divisors`, `all_are_Ld`).

The metric group `(ℤ/p², k·x²/p²)` (`k` prime to `p`): `pℤ/p²` is isotropic for every `p` (`pZ_isotropic`),
and it is the **only** Lagrangian, kernel-checked for `p = 3, 5, 7` and every allowed `k`
(`p2_unique`); Lemma 2's ℤ/9 case is `p = 3`. The uniqueness is cheap: for `k` prime to `p` the
isotropic set is exactly `pℤ/p²` (`p² ∣ kx²` forces `p ∣ x`), so only one subset of size `p` exists.
`q` is well defined mod `p²` (it shifts by integers); likewise `k·x²/8` on ℤ/4. Contrast: ℤ/4 with `q = k·x²/8`, `k` odd, has none
(`z4_none`).

Cited, not proved for general `n`: that every Lagrangian subgroup is some `L_d`. Etingof–
Nikshych–Ostrik, arXiv:0909.3140, Prop. 10.3: "There is a natural bijection τ: C(A) → ℒ(A⊕A*, q),
where q is the standard hyperbolic quadratic form", with `C(A)` the pairs `(H, ψ)`, `H ⊂ A` a
subgroup and `ψ` a skew-symmetric bicharacter of `H`. For cyclic `H` that `ψ` is trivial (argued),
so there is one Lagrangian per subgroup `H = dℤ/n`.
-/
namespace Obelisk.Lemma9

/-- Membership in `L_d`, on representatives (well-defined mod `n` because `d ∣ n`). -/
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

/-! ## Kernel checks, n = 1..7 -/

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range n).map (fun b => (a, b)))

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def isSub (n : Nat) (L : List (Nat × Nat)) : Bool :=
  L.contains (0, 0) &&
    L.all (fun x => L.all (fun y => L.contains ((x.1 + y.1) % n, (x.2 + y.2) % n)))

/-- Lagrangians: order-`n` subsets of the isotropic elements that are subgroups. -/
def lagrangians (n : Nat) : List (List (Nat × Nat)) :=
  (choose n ((allPairs n).filter (fun x => x.1 * x.2 % n == 0))).filter (isSub n)

def divisors (n : Nat) : List Nat := (List.range (n + 1)).filter (fun d => d > 0 && n % d == 0)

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

/-! ## The metric group ℤ/p²: one Lagrangian subgroup -/

/-- `pℤ/p²` is isotropic for `q(x) = k·x²/p²`, every `k` and `p`: `q(p·i) = k·i²`. -/
theorem pZ_isotropic (p k i : Nat) : (p * p) ∣ k * ((p * i) * (p * i)) :=
  ⟨k * (i * i), by rw [Nat.mul_mul_mul_comm p i p i]; grind⟩

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subs xs).map (x :: ·) ++ subs xs

def lagrP2 (m k : Nat) : List (List Nat) :=
  ((List.range (m * m)).filter (fun x => k * x * x % (m * m) == 0)) |> subs |>.filter (fun L =>
    L.length == m && L.contains 0 && L.all (fun x => L.all (fun y => L.contains ((x + y) % (m * m)))))

/-- ℤ/9, ℤ/25, ℤ/49: exactly one Lagrangian, `pℤ/p²`, for every `k` prime to `p`. -/
theorem p2_unique :
    [1, 2, 4, 5, 7, 8].all (fun k => lagrP2 3 k == [[0, 3, 6]]) &&
    [1, 2, 3, 4].all (fun k => lagrP2 5 k == [[0, 5, 10, 15, 20]]) &&
    [1, 3].all (fun k => lagrP2 7 k == [[0, 7, 14, 21, 28, 35, 42]]) = true := by
  decide +kernel

/-- ℤ/4 with `q = k x²/8`, `k` odd: **no** Lagrangian (`q(2) = k/2` is not an integer). -/
def lagr4 (k : Nat) : List (List Nat) :=
  ((List.range 4).filter (fun x => k * x * x % 8 == 0)) |> subs |>.filter (fun L =>
    L.length == 2 && L.contains 0 && L.all (fun x => L.all (fun y => L.contains ((x + y) % 4))))

theorem z4_none : [1, 3, 5, 7].all (fun k => (lagr4 k).length == 0) = true := by decide +kernel

end Obelisk.Lemma9

#print axioms Obelisk.Lemma9.Ld_isotropic
#print axioms Obelisk.Lemma9.Ld_closed
#print axioms Obelisk.Lemma9.Ld_distinct
#print axioms Obelisk.Lemma9.Ld_size
#print axioms Obelisk.Lemma9.count_eq_divisors
#print axioms Obelisk.Lemma9.all_are_Ld
#print axioms Obelisk.Lemma9.pZ_isotropic
#print axioms Obelisk.Lemma9.p2_unique
#print axioms Obelisk.Lemma9.z4_none
