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
   `d = d'` (`Ld_distinct`);
4. every `L_d` (`d ∣ n`, `n ≥ 1`) has exact size `n` (`Ld_size_all`), so is Lagrangian;
5. every Lagrangian subgroup in `lagrangians n` equals `Ldlist n d` for some divisor `d ∣ n`
   (`all_are_Ld_all`), discharging the cyclic case of ENO Prop. 10.3 in Lean core.

Also kernel-checked directly for `n = 1, …, 7`: `Ld_size`, `count_eq_divisors`, `all_are_Ld`
(counts 1, 2, 2, 3, 2, 4, 2).

Lemma 2's counts are the cases `n = 2, 3, 4` (`count_Z2`, `count_Z3`, `count_Z4`), and `list_Z2`
gives the two for `n = 2`: `{0, (0,1)}` and `{0, (1,0)}`.

One definition: Lemma 2 enumerated all sublists of the isotropic elements and kept the subgroups
of order `n`; Lemma 9 enumerated the `n`-element sublists. `lagrangians` below is Lemma 9's.
`subs_enumeration_agrees` checks that Lemma 2's gives the same lists for `n = 2, 3, 4`.

Cited / reading (external to Lean core):
* For general finite abelian `A` (beyond cyclic `ℤ/n`), Etingof–Nikshych–Ostrik,
  arXiv:0909.3140, Prop. 10.3 gives the bijection `τ: C(A) → ℒ(A⊕A*, q)`. The cyclic case
  `A = ℤ/n` is now proved unconditionally in Lean core by `all_are_Ld_all` (see `Cited/ENO.lean`).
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

/-! ## Every `n`: exact Lagrangian size `|L_d| = n` and exhaustive classification `L = L_d` -/

theorem filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p)
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.filter_append, filter_flatMap p f xs]

theorem length_flatMap_const {α β : Type} (c : Nat) (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (List.mem_cons_self), length_flatMap_const c f xs (fun a ha => h a (List.mem_cons_of_mem _ ha)),
        Nat.succ_mul, Nat.add_comm]

theorem flatMap_ite_filter {α β : Type} (p : α → Bool) (g : α → List β) :
    ∀ l : List α, l.flatMap (fun a => if p a then g a else []) = (l.filter p).flatMap g
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.filter_cons]
    cases p a <;> simp [flatMap_ite_filter p g as]

theorem count_mult_step (q m : Nat) (hm : 0 < m) :
    ((List.range ((q + 1) * m)).filter (fun x => x % m == 0)).length =
      ((List.range (q * m)).filter (fun x => x % m == 0)).length + 1 := by
  have hsplit : List.range ((q + 1) * m) =
      List.range (q * m) ++ (List.range m).map (fun r => q * m + r) := by
    rw [Nat.add_mul, Nat.one_mul, List.range_add]
  rw [hsplit, List.filter_append, List.length_append]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨m', rfl⟩
  rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
  have h0 : (q * (m' + 1) + 0) % (m' + 1) == 0 := by simp [Nat.mul_mod_left]
  simp only [h0, ↓reduceIte]
  have hemp : (((List.range m').map Nat.succ).map (fun r => q * (m' + 1) + r)).filter
      (fun x => x % (m' + 1) == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [List.mem_map] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    have hj' : j < m' := List.mem_range.mp hj
    have hmod : (q * (m' + 1) + (j + 1)) % (m' + 1) = j + 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]
  rw [hemp]
  rfl

theorem count_mult (q m : Nat) (hm : 0 < m) :
    ((List.range (q * m)).filter (fun x => x % m == 0)).length = q := by
  induction q with
  | zero => simp
  | succ q ih => rw [count_mult_step q m hm, ih]

/-- **Every `n ≥ 1`, every divisor `d ∣ n`:** `|L_d| = n` (`L_d` is Lagrangian). -/
theorem Ld_size_all (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
    (Ldlist n d).length = n := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hqd : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hdq : (n / d) * d = n := by rw [Nat.mul_comm, hqd]
  have hq_pos : 0 < n / d := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hqd
    omega
  unfold Ldlist allPairs
  rw [filter_flatMap]
  have hinner : ∀ (l : List Nat) (a : Nat),
      ((l.map (fun b => (a, b))).filter
        (fun x => x.1 % d == 0 && x.2 % (n / d) == 0)) =
      if a % d == 0 then (l.filter (fun b => b % (n / d) == 0)).map (fun b => (a, b))
      else [] := by
    intro l a
    induction l with
    | nil => split <;> rfl
    | cons b bs ih =>
      by_cases ha : (a % d == 0) = true
      · simp only [ha, Bool.true_and, ↓reduceIte, List.map_cons, List.filter_cons]
        by_cases hb : (b % (n / d) == 0) = true
        · simp [hb, ha, ih]
        · simp [hb, ha, ih]
      · simp only [ha, Bool.false_and, List.map_cons, List.filter_cons]
        simpa [ha] using ih
  simp only [hinner (List.range n)]
  rw [flatMap_ite_filter (fun a => a % d == 0)
        (fun a => ((List.range n).filter (fun b => b % (n / d) == 0)).map (fun b => (a, b)))]
  rw [length_flatMap_const d _ _ (fun a _ => by
    rw [List.length_map]
    conv => lhs; arg 1; arg 2; rw [← hqd]
    exact count_mult d (n / d) hq_pos)]
  conv => lhs; arg 1; arg 1; arg 2; rw [← hdq]
  rw [count_mult (n / d) d hd_pos, hdq]

/-- Pure `Nat` Bézout modulo `n`: `(u * g + v * a) % n = gcd(g, a) % n`. -/
theorem nat_bezout_mod (n : Nat) (hn : 0 < n) :
    ∀ s g a : Nat, g + a ≤ s → ∃ u v : Nat, (u * g + v * a) % n = Nat.gcd g a % n
  | _, 0, a, _ => ⟨0, 1, by simp⟩
  | _, g + 1, 0, _ => ⟨1, 0, by simp⟩
  | 0, g + 1, a + 1, hs => by omega
  | s + 1, g + 1, a + 1, hs => by
    by_cases hle : g + 1 ≤ a + 1
    · obtain ⟨u', v', ih⟩ := nat_bezout_mod n hn s (g + 1) ((a + 1) - (g + 1)) (by omega)
      refine ⟨u' + v' * (n - 1), v', ?_⟩
      have hgcd : Nat.gcd (g + 1) (a + 1) = Nat.gcd (g + 1) ((a + 1) - (g + 1)) := by
        have heq : a + 1 = ((a + 1) - (g + 1)) + 1 * (g + 1) := by omega
        conv => lhs; rw [heq]
        exact Nat.gcd_add_mul_right_right (g + 1) ((a + 1) - (g + 1)) 1
      have hsum : (u' + v' * (n - 1)) * (g + 1) + v' * (a + 1) =
          (u' * (g + 1) + v' * ((a + 1) - (g + 1))) + (v' * (g + 1)) * n := by
        have hn1 : (n - 1) + 1 = n := by omega
        have hag : ((a + 1) - (g + 1)) + (g + 1) = a + 1 := by omega
        grind
      rw [hsum, Nat.add_mul_mod_self_right, hgcd, ih]
    · obtain ⟨u', v', ih⟩ := nat_bezout_mod n hn s ((g + 1) - (a + 1)) (a + 1) (by omega)
      refine ⟨u', v' + u' * (n - 1), ?_⟩
      have hgcd : Nat.gcd (g + 1) (a + 1) = Nat.gcd ((g + 1) - (a + 1)) (a + 1) := by
        have heq : g + 1 = ((g + 1) - (a + 1)) + 1 * (a + 1) := by omega
        conv => lhs; rw [heq]
        rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
      have hsum : u' * (g + 1) + (v' + u' * (n - 1)) * (a + 1) =
          (u' * ((g + 1) - (a + 1)) + v' * (a + 1)) + (u' * (a + 1)) * n := by
        have hn1 : (n - 1) + 1 = n := by omega
        have hga : ((g + 1) - (a + 1)) + (a + 1) = g + 1 := by omega
        grind
      rw [hsum, Nat.add_mul_mod_self_right, hgcd, ih]

/-- Scalar multiple `u • x` in `ℤ/n ⊕ ℤ/n`. -/
def mulP (n : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, _ => (0, 0)
  | u + 1, x => addP n x (mulP n u x)

theorem mulP_fst (n : Nat) (hn : 0 < n) (x : Nat × Nat) :
    ∀ u : Nat, (mulP n u x).1 = (u * x.1) % n
  | 0 => by simp [mulP, Nat.mod_eq_of_lt hn]
  | u + 1 => by
    simp only [mulP, addP, mulP_fst n hn x u]
    rw [Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

theorem mulP_mem (n : Nat) (L : List (Nat × Nat))
    (h0 : (0, 0) ∈ L) (hcl : ∀ x ∈ L, ∀ y ∈ L, addP n x y ∈ L)
    (x : Nat × Nat) (hx : x ∈ L) : ∀ u : Nat, mulP n u x ∈ L
  | 0 => h0
  | u + 1 => hcl x hx (mulP n u x) (mulP_mem n L h0 hcl x hx u)

theorem choose_sublist {α : Type} :
    ∀ (k : Nat) (U L : List α), L ∈ choose k U → List.Sublist L U ∧ L.length = k
  | 0, _, L, h => by
    simp only [choose, List.mem_singleton] at h
    subst h
    exact ⟨List.nil_sublist _, rfl⟩
  | _ + 1, [], _, h => by simp [choose] at h
  | k + 1, x :: xs, L, h => by
    simp only [choose, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h2
    · obtain ⟨hs, hl⟩ := choose_sublist k xs t ht
      exact ⟨List.Sublist.cons_cons x hs, by simp [hl]⟩
    · obtain ⟨hs, hl⟩ := choose_sublist (k + 1) xs L h2
      exact ⟨List.Sublist.cons x hs, hl⟩

theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.nodup_append]
    refine ⟨range_nodup n, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_⟩
    intro a ha b hb h
    simp only [List.mem_singleton] at hb
    subst hb h
    exact Nat.lt_irrefl a (List.mem_range.mp ha)

theorem nodup_pair_right (a : Nat) :
    ∀ (l : List Nat), l.Nodup → (l.map (fun b => (a, b))).Nodup
  | [], _ => List.Pairwise.nil
  | b :: bs, h => by
    rcases List.nodup_cons.mp h with ⟨hb, hbs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_pair_right a bs hbs⟩
    intro hmem
    obtain ⟨b', hb', heq⟩ := List.mem_map.mp hmem
    exact hb ((Prod.mk.inj heq).2 ▸ hb')

theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  have haux : ∀ l : List Nat, l.Nodup →
      (l.flatMap (fun a => (List.range n).map (fun b => (a, b)))).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_pair_right a (List.range n) (range_nodup n), ih has_nodup, ?_⟩
      intro p1 hp1 p2 hp2 heq
      subst heq
      obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨a2, ha2, hp2'⟩ := List.mem_flatMap.mp hp2
      obtain ⟨b2, _, hmk⟩ := List.mem_map.mp hp2'
      have ha_eq : a2 = a := (Prod.mk.inj hmk).1
      subst ha_eq
      exact ha_not ha2
  exact haux (List.range n) (range_nodup n)

theorem nodup_sublist_subset_length_le {α : Type} :
    ∀ (U L₁ L₂ : List α), U.Nodup → List.Sublist L₁ U → List.Sublist L₂ U →
      (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], L₁, L₂, _, s1, s2, _ => by
    cases s1; cases s2; exact Nat.le_refl 0
  | u :: us, L₁, L₂, hnd, s1, s2, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hus_nd⟩
    cases s1 with
    | cons _ s1' =>
      cases s2 with
      | cons _ s2' =>
        exact nodup_sublist_subset_length_le us L₁ L₂ hus_nd s1' s2' hsub
      | cons_cons _ s2' =>
        rename_i l2
        have hsub' : ∀ x ∈ L₁, x ∈ l2 := by
          intro x hx
          rcases List.mem_cons.mp (hsub x hx) with rfl | hx'
          · exact absurd (List.Sublist.subset s1' hx) hu_not
          · exact hx'
        exact Nat.le_trans (nodup_sublist_subset_length_le us L₁ l2 hus_nd s1' s2' hsub') (Nat.le_succ _)
    | cons_cons _ s1' =>
      cases s2 with
      | cons _ s2' =>
        exfalso
        exact hu_not (List.Sublist.subset s2' (hsub u List.mem_cons_self))
      | cons_cons _ s2' =>
        rename_i l1 l2
        have hsub' : ∀ x ∈ l1, x ∈ l2 := by
          intro x hx
          rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem u hx)) with rfl | hx'
          · exact absurd (List.Sublist.subset s1' hx) hu_not
          · exact hx'
        simp only [List.length_cons]
        exact Nat.succ_le_succ (nodup_sublist_subset_length_le us l1 l2 hus_nd s1' s2' hsub')

theorem sublist_eq_of_subset_of_length {α : Type} :
    ∀ (U L₁ L₂ : List α), U.Nodup → List.Sublist L₁ U → List.Sublist L₂ U →
      (∀ x ∈ L₁, x ∈ L₂) → L₂.length ≤ L₁.length → L₁ = L₂
  | [], L₁, L₂, _, s1, s2, _, _ => by
    cases s1; cases s2; rfl
  | u :: us, L₁, L₂, hnd, s1, s2, hsub, hlen => by
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hus_nd⟩
    cases s1 with
    | cons _ s1' =>
      cases s2 with
      | cons _ s2' =>
        exact sublist_eq_of_subset_of_length us L₁ L₂ hus_nd s1' s2' hsub hlen
      | cons_cons _ s2' =>
        rename_i l2
        exfalso
        have hsub' : ∀ x ∈ L₁, x ∈ l2 := by
          intro x hx
          rcases List.mem_cons.mp (hsub x hx) with rfl | hx'
          · exact absurd (List.Sublist.subset s1' hx) hu_not
          · exact hx'
        have hle := nodup_sublist_subset_length_le us L₁ l2 hus_nd s1' s2' hsub'
        simp only [List.length_cons] at hlen
        omega
    | cons_cons _ s1' =>
      cases s2 with
      | cons _ s2' =>
        exfalso
        exact hu_not (List.Sublist.subset s2' (hsub u List.mem_cons_self))
      | cons_cons _ s2' =>
        rename_i l1 l2
        have hsub' : ∀ x ∈ l1, x ∈ l2 := by
          intro x hx
          rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem u hx)) with rfl | hx'
          · exact absurd (List.Sublist.subset s1' hx) hu_not
          · exact hx'
        simp only [List.length_cons] at hlen
        rw [sublist_eq_of_subset_of_length us l1 l2 hus_nd s1' s2' hsub' (by omega)]

theorem foldl_gcd_dvd :
    ∀ (xs : List (Nat × Nat)) (g : Nat), xs.foldl (fun acc z => Nat.gcd acc z.1) g ∣ g
  | [], g => Nat.dvd_refl g
  | z :: zs, g => Nat.dvd_trans (foldl_gcd_dvd zs (Nat.gcd g z.1)) (Nat.gcd_dvd_left g z.1)

/-- Folded `gcd` of `n` with the first coordinates of `L`, together with a witness `(d mod n, b₀) ∈ L`. -/
theorem fold_gcd_witness (n : Nat) (hn : 0 < n) (L : List (Nat × Nat))
    (h0 : (0, 0) ∈ L) (hcl : ∀ x ∈ L, ∀ y ∈ L, addP n x y ∈ L) :
    ∀ (M : List (Nat × Nat)) (g : Nat),
      (∀ x ∈ M, x ∈ L) → g ∣ n → (∃ b, (g % n, b) ∈ L) →
      let d := M.foldl (fun acc x => Nat.gcd acc x.1) g
      d ∣ n ∧ (∀ x ∈ M, d ∣ x.1) ∧ (∃ b, (d % n, b) ∈ L)
  | [], g, _, hgn, hbw => ⟨hgn, fun _ h => by simp at h, hbw⟩
  | x :: xs, g, hML, hgn, ⟨bg, hbg⟩ => by
    let g' := Nat.gcd g x.1
    have hg'n : g' ∣ n := Nat.dvd_trans (Nat.gcd_dvd_left g x.1) hgn
    have hxL : x ∈ L := hML x List.mem_cons_self
    obtain ⟨u, v, huv⟩ := nat_bezout_mod n hn (g + x.1) g x.1 (Nat.le_refl _)
    let w := addP n (mulP n u (g % n, bg)) (mulP n v x)
    have hwL : w ∈ L :=
      hcl _ (mulP_mem n L h0 hcl _ hbg u) _ (mulP_mem n L h0 hcl _ hxL v)
    have hwfst : w.1 = g' % n := by
      simp only [w, addP, mulP_fst n hn]
      have h1 : (u * (g % n)) % n = (u * g) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, Nat.add_mod_mod, Nat.mod_add_mod, huv]
    have hbw' : ∃ b, (g' % n, b) ∈ L := ⟨w.2, by
      have : (w.1, w.2) = w := Prod.eta w
      rw [← hwfst, this]; exact hwL⟩
    obtain ⟨hdn, hdxs, hdb⟩ :=
      fold_gcd_witness n hn L h0 hcl xs g' (fun y hy => hML y (List.mem_cons_of_mem _ hy)) hg'n hbw'
    refine ⟨hdn, ?_, hdb⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.dvd_trans (foldl_gcd_dvd xs g') (Nat.gcd_dvd_right g y.1)
    · exact hdxs y hy'

/-- **Every `n` (including `n = 0`):** every Lagrangian subgroup of hyperbolic `ℤ/n ⊕ ℤ/n` is an `L_d`
for some divisor `d ∣ n` (discharging ENO Prop. 10.3 in the cyclic case unconditionally in Lean core). -/
theorem all_are_Ld_all (n : Nat) :
    (lagrangians n).all (fun L => (divisors n).any (fun d => Ldlist n d == L)) = true := by
  by_cases hn0 : n = 0
  · subst hn0; decide
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [List.all_eq_true]
    intro L hL
    unfold lagrangians at hL
    rcases List.mem_filter.mp hL with ⟨hchoose, hsub⟩
    obtain ⟨hsub_iso, hlenL⟩ := choose_sublist n ((allPairs n).filter (isoQ n)) L hchoose
    have hsub_all : List.Sublist L (allPairs n) :=
      List.Sublist.trans hsub_iso (List.filter_sublist)
    have hiso : ∀ x ∈ L, n ∣ x.1 * x.2 := by
      intro x hx
      have hmem := List.Sublist.subset hsub_iso hx
      have hq : isoQ n x = true := (List.mem_filter.mp hmem).2
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hq)
    have hbounds : ∀ x ∈ L, x.1 < n ∧ x.2 < n := by
      intro x hx
      have hmem := List.Sublist.subset hsub_all hx
      unfold allPairs at hmem
      obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hmem
      obtain ⟨b, hb', hmk⟩ := List.mem_map.mp hb
      subst hmk
      exact ⟨List.mem_range.mp ha, List.mem_range.mp hb'⟩
    unfold isSub at hsub
    rcases Bool.and_eq_true_iff.mp hsub with ⟨h0_b, hcl_b⟩
    have h0 : (0, 0) ∈ L := List.contains_iff_mem.mp h0_b
    have hcl : ∀ x ∈ L, ∀ y ∈ L, addP n x y ∈ L := by
      intro x hx y hy
      exact List.contains_iff_mem.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hcl_b) x hx)) y hy)
    obtain ⟨hdn, hd_fst, ⟨b0, hb0L⟩⟩ :=
      fold_gcd_witness n hn L h0 hcl L n (fun _ h => h) (Nat.dvd_refl n)
        ⟨0, by simpa [Nat.mod_self] using h0⟩
    let d := L.foldl (fun acc x => Nat.gcd acc x.1) n
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hd_le : d ≤ n := Nat.le_of_dvd hn hdn
    -- Show (n / d) ∣ b0 from isotropy of (d % n, b0) ∈ L.
    have hq_b0 : (n / d) ∣ b0 := by
      by_cases hdn_eq : d = n
      · rw [hdn_eq, Nat.div_self hn]
        exact Nat.one_dvd b0
      · have hd_lt : d < n := by omega
        have hd_mod : d % n = d := Nat.mod_eq_of_lt hd_lt
        rw [hd_mod] at hb0L
        have hiso0 := hiso (d, b0) hb0L
        have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
        rw [← hmul_eq] at hiso0
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hiso0
    -- Now every x = (a, b) ∈ L lies in Ldlist n d.
    have hL_sub_Ld : ∀ x ∈ L, x ∈ Ldlist n d := by
      intro x hx
      have hbnd := hbounds x hx
      have hda : d ∣ x.1 := hd_fst x hx
      have hqb : (n / d) ∣ x.2 := by
        by_cases hdn_eq : d = n
        · rw [hdn_eq, Nat.div_self hn]; exact Nat.one_dvd x.2
        · have hd_lt : d < n := by omega
          have hd_mod : d % n = d := Nat.mod_eq_of_lt hd_lt
          have hb0L' : (d, b0) ∈ L := by rwa [hd_mod] at hb0L
          have hsumL : addP n x (d, b0) ∈ L := hcl x hx (d, b0) hb0L'
          have hiso_sum : n ∣ ((x.1 + d) % n) * ((x.2 + b0) % n) := hiso _ hsumL
          have hiso_prod : n ∣ (x.1 + d) * (x.2 + b0) := by
            have hmod_prod : ((x.1 + d) * (x.2 + b0)) % n =
                (((x.1 + d) % n) * ((x.2 + b0) % n)) % n := Nat.mul_mod _ _ _
            exact Nat.dvd_of_mod_eq_zero (hmod_prod.trans (Nat.mod_eq_zero_of_dvd hiso_sum))
          have hexp : (x.1 + d) * (x.2 + b0) = x.1 * x.2 + x.1 * b0 + d * b0 + d * x.2 := by
            grind
          rw [hexp] at hiso_prod
          have h_xb0 : n ∣ x.1 * b0 := by
            obtain ⟨i, hi⟩ := hda
            obtain ⟨j, hj⟩ := hq_b0
            refine ⟨i * j, ?_⟩
            rw [hi, hj, Nat.mul_mul_mul_comm, Nat.mul_div_cancel' hdn]
          have h_db0 : n ∣ d * b0 := by
            obtain ⟨j, hj⟩ := hq_b0
            refine ⟨j, ?_⟩
            rw [hj, ← Nat.mul_assoc, Nat.mul_div_cancel' hdn]
          have h_three : n ∣ (x.1 * x.2 + x.1 * b0 + d * b0) :=
            Nat.dvd_add (Nat.dvd_add (hiso x hx) h_xb0) h_db0
          have h_dx2 : n ∣ d * x.2 := (Nat.dvd_add_right h_three).mp hiso_prod
          have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
          rw [← hmul_eq] at h_dx2
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h_dx2
      unfold Ldlist
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold allPairs
        exact List.mem_flatMap.mpr ⟨x.1, List.mem_range.mpr hbnd.1,
          List.mem_map.mpr ⟨x.2, List.mem_range.mpr hbnd.2, Prod.eta x⟩⟩
      · simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨Nat.mod_eq_zero_of_dvd hda, Nat.mod_eq_zero_of_dvd hqb⟩
    have hLd_eq : Ldlist n d = L := by
      symm
      apply sublist_eq_of_subset_of_length (allPairs n) L (Ldlist n d)
        (allPairs_nodup n) hsub_all List.filter_sublist hL_sub_Ld
      rw [Ld_size_all n d hn hdn, hlenL]
      exact Nat.le_refl n
    rw [List.any_eq_true]
    refine ⟨d, ?_, beq_iff_eq.mpr hLd_eq⟩
    unfold divisors
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, gt_iff_lt, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hd_pos, Nat.mod_eq_zero_of_dvd hdn⟩

end ObeliskV6.Forms.Hyperbolic
