/-!
# Lemma 8 — the label sector is the open constrained chain; what a write at one end leaves at the other

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma8.lean`.

Scope: the **label model** only. There are `L + 1` sites and `L + 1` distinct labels. Site `i`
admits the labels of ranks `i − 1, i, i + 1` (the rank condition). A configuration gives one label
to each site. Configurations are orthonormal. One step exchanges the labels of two sites if the
result is legal. No metric, no measurement (CORE).

Proved for every length:
1. **The legal configurations are tilings.** A list `p` (`p[i]` = rank at site `i`) is a
   bijection that obeys the rank condition if and only if it is in `tilings`: each site keeps its
   own rank, or two neighbours exchange (`legal_iff`). There are `fib (n + 1)` of them
   (`tilings_length`).
2. **Tilings are the chain.** `tilings k (L + 1) = (cfgs L).map (dec k)` (`tilings_eq`), where
   `cfgs L` is the list of `L` bits with no two neighbours both `true` (`mem_cfgs`), and bit `j`
   says "sites `j` and `j + 1` are exchanged". There are `fib (L + 2)` (`cfgs_length`).
   `legal_iff_chain` joins 1 and 2.
3. **Parity.** A step changes the number of `true` bits by one (`diff_parity`). So a walk of `r`
   steps from `a` reaches only configurations of parity `pop a + r` (`par_walks`), and
   `entry L k = 0` for every `L` and every even `k` (`even_orders_vanish`).

Here `a` is the chain with no exchange, `b` has only the first pair exchanged (the write), and the
receiver `P` reads "the last pair is not exchanged". `H` is the 0/1 step matrix. `entry L k` is
  `Σ_r (−1)^(k−r) · C(k, r) · Σ_c (Hʳ)[a,c] · P[c] · (H^(k−r))[b,c]`,
the binomial form of `⟨a| ad_H^k (P) |b⟩` (`H` is symmetric, so `(H^m)[c,b] = (H^m)[b,c]`).
The step of the chain is the exchange of the label model: for `L ≤ 7` two chains differ in one
bit exactly when their label lists differ at two sites (`exchange_is_flip`). The binomial form
equals the entry of the iterated commutator `[H, [H, … [H, P]]]` for `L ≤ 4`, all `k ≤ 2L + 5`
(`entry_is_commutator`).

Checked by the kernel for `L = 1, …, 7` (items 4–6) and `L = 1, …, 6` (item 7):
4. `entry L k = 0` for all `k < 2L − 1` (`below_first_order`).
5. `entry L (2L − 1) = −(2L − 1)!!` (`first_order`).
6. `entry L (2L + 1)` is `−4, −30, −350, −4914, −78804, −1414842, −28102230`
   (`second_order_values`), and these equal the closed form
   `−(2L+1)!!/12 · (3L² + 2L + 11 − 3·Σ_{r=1}^{L−1} 1/(2r−1))` (`second_order`).
7. The values at orders `2L + 3` and `2L + 5` (`third_order_values`, `fourth_order_values`).

Not proved here (derived by hand in the session of 5–6 December 2026; not formalized):
* items 4–6 for every `L`. The hand argument gives each site its own step weight `g_j`. Setting
  one `g_j` to zero cuts the write from the receiver, so each site must occur; parity then gives
  the first monomial `g_1 g_2² ⋯ g_L²`, of degree `2L − 1`. A signed interval count gives
  `E_{L+1} = (2L + 1)·E_L`;
* the all-`L` formulas at orders `2L + 3` and `2L + 5` and their split by site;
* that `ad_H^k (P)` has the binomial form for every `L` (checked for `L ≤ 4`; it is the standard
  expansion of a nested commutator);
* any reading outside the label model. The chain is the open PXP chain on the Fibonacci cube
  (Hsu, *Fibonacci cubes*, 1993; Olmos et al., arXiv:1203.0385 §III–V). Priority of the end
  response is not established.
-/
namespace Obelisk.Lemma8

abbrev Cfg := List Bool

/-! ## The chain -/

/-- All lists of `L` bits with no two neighbours both `true`. -/
def cfgs : Nat → List Cfg
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n + 2 => (cfgs (n + 1)).map (false :: ·) ++ (cfgs n).map (fun t => true :: false :: t)

/-- No two neighbours are both `true`. -/
def ok : Cfg → Bool
  | x :: y :: t => !(x && y) && ok (y :: t)
  | _ => true

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem cfgs_length : ∀ L, (cfgs L).length = fib (L + 2)
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by
      have h1 := cfgs_length (L + 1)
      have h0 := cfgs_length L
      simp only [cfgs, List.length_append, List.length_map, h1, h0]
      show fib (L + 1 + 2) + fib (L + 2) = fib (L + 2 + 2)
      simp only [fib]
      omega

theorem ok_tail : ∀ (x : Bool) (t : Cfg), ok (x :: t) = true → ok t = true
  | _, [], _ => rfl
  | x, y :: t, h => by
      simp only [ok, Bool.and_eq_true] at h
      exact h.2

theorem ok_false_cons : ∀ t : Cfg, ok t = true → ok (false :: t) = true
  | [], _ => rfl
  | y :: t, h => by simp [ok, h]

theorem mem_cfgs : ∀ (L : Nat) (c : Cfg), c ∈ cfgs L ↔ (c.length = L ∧ ok c = true)
  | 0, c => by
      cases c <;> simp [cfgs, ok]
  | 1, c => by
      match c with
      | [] => simp [cfgs]
      | [x] => cases x <;> simp [cfgs, ok]
      | x :: y :: t => simp [cfgs]
  | L + 2, c => by
      have ih1 := mem_cfgs (L + 1)
      have ih0 := mem_cfgs L
      simp only [cfgs, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · have := (ih1 t).1 ht
          exact ⟨by simp [this.1], ok_false_cons t this.2⟩
        · have := (ih0 t).1 ht
          exact ⟨by simp [this.1], by simp [ok, ok_false_cons t this.2]⟩
      · rintro ⟨hl, hok⟩
        match c, hl, hok with
        | [], hl, _ => simp at hl
        | [x], hl, _ => simp at hl
        | false :: y :: t, hl, hok =>
            left
            refine ⟨y :: t, (ih1 _).2 ⟨by simp at hl ⊢; omega, ok_tail _ _ hok⟩, rfl⟩
        | true :: true :: t, _, hok => simp [ok] at hok
        | true :: false :: t, hl, hok =>
            right
            refine ⟨t, (ih0 _).2 ⟨by simp at hl ⊢; omega, ?_⟩, rfl⟩
            exact ok_tail _ _ (ok_tail _ _ hok)

/-! ## The label model: bijections that obey the rank condition -/

/-- Each site keeps its own rank, or two neighbours exchange. `k` is the rank of the first site. -/
def tilings : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | k, 1 => [[k]]
  | k, n + 2 =>
      (tilings (k + 1) (n + 1)).map (k :: ·) ++ (tilings (k + 2) n).map (fun t => (k + 1) :: k :: t)

/-- The rank condition: the label at site `k + i` has rank within one of `k + i`. -/
def band : Nat → List Nat → Prop
  | _, [] => True
  | k, x :: t => (k ≤ x + 1 ∧ x ≤ k + 1) ∧ band (k + 1) t

/-- `p` gives the ranks `k, …, k + n − 1` to the sites `k, …, k + n − 1`, one each, and obeys the
rank condition. -/
def Legal (k : Nat) (p : List Nat) : Prop :=
  band k p ∧ p.Nodup ∧ (∀ x ∈ p, k ≤ x ∧ x < k + p.length) ∧
    (∀ j, k ≤ j → j < k + p.length → j ∈ p)

theorem band_lower : ∀ (t : List Nat) (m : Nat), band m t → ∀ z ∈ t, m ≤ z + 1
  | [], _, _, z, hz => by simp at hz
  | x :: t, m, h, z, hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h.1.1
      · have := band_lower t (m + 1) h.2 z hz
        omega

theorem tilings_len : ∀ (n k : Nat) (p : List Nat), p ∈ tilings k n → p.length = n
  | 0, k, p, h => by simp [tilings] at h; simp [h]
  | 1, k, p, h => by simp [tilings] at h; simp [h]
  | n + 2, k, p, h => by
      simp only [tilings, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simp [tilings_len (n + 1) (k + 1) t ht]
      · simp [tilings_len n (k + 2) t ht]

theorem tilings_length : ∀ (n k : Nat), (tilings k n).length = fib (n + 1)
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, k => by
      have h1 := tilings_length (n + 1) (k + 1)
      have h0 := tilings_length n (k + 2)
      simp only [tilings, List.length_append, List.length_map, h1, h0]
      show fib (n + 2) + fib (n + 1) = fib (n + 1 + 2)
      simp only [fib]
      omega

theorem legal_keep {k : Nat} {t : List Nat} (h : Legal (k + 1) t) : Legal k (k :: t) := by
  obtain ⟨hb, hn, hr, hs⟩ := h
  refine ⟨⟨⟨by omega, by omega⟩, hb⟩, ?_, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨fun hk => ?_, hn⟩
    have := (hr k hk).1
    omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have := hr x hx
      simp only [List.length_cons]
      omega
  · intro j h1 h2
    simp only [List.length_cons] at h2
    by_cases hj : j = k
    · simp [hj]
    · exact List.mem_cons_of_mem _ (hs j (by omega) (by omega))

theorem legal_swap {k : Nat} {t : List Nat} (h : Legal (k + 2) t) :
    Legal k ((k + 1) :: k :: t) := by
  obtain ⟨hb, hn, hr, hs⟩ := h
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hb⟩, ?_, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨fun hk => ?_, List.nodup_cons.2 ⟨fun hk => ?_, hn⟩⟩
    · rcases List.mem_cons.1 hk with hk | hk
      · omega
      · have := (hr _ hk).1
        omega
    · have := (hr _ hk).1
      omega
  · intro x hx
    simp only [List.length_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hr x hx
        omega
  · intro j h1 h2
    simp only [List.length_cons] at h2
    by_cases hj : j = k + 1
    · simp [hj]
    · by_cases hj' : j = k
      · simp [hj']
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs j (by omega) (by omega)))

theorem tilings_legal : ∀ (n k : Nat) (p : List Nat), p ∈ tilings k n → Legal k p
  | 0, k, p, h => by
      simp [tilings] at h
      subst h
      exact ⟨trivial, List.nodup_nil, by simp, by simp⟩
  | 1, k, p, h => by
      simp [tilings] at h
      subst h
      refine ⟨⟨⟨by omega, by omega⟩, trivial⟩, by simp, by simp, ?_⟩
      intro j h1 h2
      simp at h2 ⊢
      omega
  | n + 2, k, p, h => by
      simp only [tilings, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact legal_keep (tilings_legal (n + 1) (k + 1) t ht)
      · exact legal_swap (tilings_legal n (k + 2) t ht)

theorem legal_mem : ∀ (p : List Nat) (k : Nat), Legal k p → p ∈ tilings k p.length
  | [], k, _ => by simp [tilings]
  | [x], k, h => by
      obtain ⟨_, _, hr, _⟩ := h
      have := hr x (by simp)
      simp only [List.length_cons, List.length_nil] at this
      have hx : x = k := by omega
      simp [tilings, hx]
  | x :: y :: t, k, h => by
      obtain ⟨hb, hn, hr, hs⟩ := h
      have hx := hr x (by simp)
      have hxn := List.nodup_cons.1 hn
      have hyn := List.nodup_cons.1 hxn.2
      simp only [List.length_cons] at hr hs hx ⊢
      show x :: y :: t ∈ tilings k (t.length + 2)
      simp only [tilings, List.mem_append, List.mem_map]
      by_cases hxk : x = k
      · left
        subst hxk
        refine ⟨y :: t, ?_, rfl⟩
        have hl : Legal (x + 1) (y :: t) := by
          refine ⟨hb.2, hxn.2, ?_, ?_⟩
          · intro z hz
            have h1 := hr z (List.mem_cons_of_mem _ hz)
            have h2 : z ≠ x := fun e => hxn.1 (e ▸ hz)
            simp only [List.length_cons]
            omega
          · intro j h1 h2
            simp only [List.length_cons] at h2
            have := hs j (by omega) (by omega)
            rcases List.mem_cons.1 this with e | this
            · omega
            · exact this
        exact legal_mem (y :: t) (x + 1) hl
      · right
        have hxk1 : x = k + 1 := by
          have := hb.1
          omega
        subst hxk1
        have hk := hs k (by omega) (by omega)
        have hy : y = k := by
          rcases List.mem_cons.1 hk with e | hk
          · omega
          · rcases List.mem_cons.1 hk with e | hk
            · exact e.symm
            · have := band_lower t (k + 2) hb.2.2 k hk
              omega
        subst hy
        refine ⟨t, ?_, rfl⟩
        have hl : Legal (y + 2) t := by
          refine ⟨hb.2.2, hyn.2, ?_, ?_⟩
          · intro z hz
            have h1 := hr z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
            have h2 : z ≠ y + 1 := fun e => hxn.1 (e ▸ List.mem_cons_of_mem _ hz)
            have h3 : z ≠ y := fun e => hyn.1 (e ▸ hz)
            omega
          · intro j h1 h2
            have := hs j (by omega) (by omega)
            rcases List.mem_cons.1 this with e | this
            · omega
            · rcases List.mem_cons.1 this with e | this
              · omega
              · exact this
        exact legal_mem t (y + 2) hl

/-- **The legal configurations are exactly the tilings**, for every length and every first rank. -/
theorem legal_iff (k : Nat) (p : List Nat) : Legal k p ↔ p ∈ tilings k p.length :=
  ⟨legal_mem p k, tilings_legal p.length k p⟩

/-- The label list of a chain: bit `j` set means sites `j` and `j + 1` are exchanged. -/
def dec : Nat → Cfg → List Nat
  | k, [] => [k]
  | k, false :: t => k :: dec (k + 1) t
  | k, [true] => [k + 1, k]
  | k, true :: _ :: t => (k + 1) :: k :: dec (k + 2) t

/-- **Tilings are the chain**: the same list, in the same order. -/
theorem tilings_eq : ∀ (L k : Nat), tilings k (L + 1) = (cfgs L).map (dec k)
  | 0, _ => rfl
  | 1, _ => rfl
  | L + 2, k => by
      have h1 := tilings_eq (L + 1) (k + 1)
      have h0 := tilings_eq L (k + 2)
      show (tilings (k + 1) (L + 2)).map (k :: ·)
            ++ (tilings (k + 2) (L + 1)).map (fun t => (k + 1) :: k :: t)
          = ((cfgs (L + 1)).map (false :: ·) ++ (cfgs L).map (fun t => true :: false :: t)).map (dec k)
      rw [h1, h0, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
      rfl

/-- The legal label lists on `L + 1` sites are the images of the chains of `L` bits. -/
theorem legal_iff_chain (L : Nat) (p : List Nat) :
    (Legal 0 p ∧ p.length = L + 1) ↔ ∃ c, (c.length = L ∧ ok c = true) ∧ p = dec 0 c := by
  constructor
  · rintro ⟨hl, hlen⟩
    have := (legal_iff 0 p).1 hl
    rw [hlen, tilings_eq] at this
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
    exact ⟨c, (mem_cfgs L c).1 hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    have hm : dec 0 c ∈ tilings 0 (L + 1) := by
      rw [tilings_eq]
      exact List.mem_map.2 ⟨c, (mem_cfgs L c).2 hc, rfl⟩
    exact ⟨tilings_legal _ _ _ hm, tilings_len _ _ _ hm⟩

/-! ## Steps and parity -/

/-- The number of `true` bits. -/
def pop : Cfg → Nat
  | [] => 0
  | x :: t => (if x then 1 else 0) + pop t

/-- The number of places where two chains of the same length differ (`≥ 2` if lengths differ). -/
def diff : Cfg → Cfg → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x = y then 0 else 1) + diff xs ys
  | _, _ => 2

/-- One step: the two chains differ in exactly one bit. -/
def adj (c d : Cfg) : Bool := diff c d == 1

theorem diff_parity : ∀ c d : Cfg, 2 ≤ diff c d ∨ (pop c + pop d + diff c d) % 2 = 0
  | [], [] => by simp [diff, pop]
  | [], _ :: _ => by simp [diff]
  | _ :: _, [] => by simp [diff]
  | x :: xs, y :: ys => by
      rcases diff_parity xs ys with h | h
      · left
        simp only [diff]
        omega
      · right
        cases x <;> cases y <;> simp [diff, pop] <;> omega

theorem adj_parity {c d : Cfg} (h : adj c d = true) : pop d % 2 = (pop c + 1) % 2 := by
  have h1 : diff c d = 1 := by simpa [adj] using h
  rcases diff_parity c d with h2 | h2 <;> omega

/-! ## Walk counts and the entry -/

/-- A vector over `cfgs L`, stored with its index. -/
abbrev St := List (Cfg × Int)

def init (L : Nat) (a : Cfg) : St := (cfgs L).map fun c => (c, if c = a then 1 else 0)

/-- Multiply by the step matrix `H`. -/
def step (L : Nat) (s : St) : St :=
  (cfgs L).map fun d => (d, (s.map fun x => if adj x.1 d then x.2 else 0).sum)

/-- `walks L a r` holds `(Hʳ)[a, c]` for every `c`: the number of walks of `r` steps from `a`. -/
def walks (L : Nat) (a : Cfg) : Nat → St
  | 0 => init L a
  | r + 1 => step L (walks L a r)

/-- The receiver `P`: the last pair is not exchanged. -/
def recv (c : Cfg) : Bool := c.getLast? != some true

def pair (A B : St) : Int :=
  (List.zipWith (fun x y => if recv x.1 then x.2 * y.2 else 0) A B).sum

/-- Row `n` of Pascal's triangle. -/
def pascal : Nat → List Int
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: pascal n) (pascal n ++ [0])

/-- No pair exchanged. -/
def a (L : Nat) : Cfg := List.replicate L false

/-- Only the first pair exchanged: the write. -/
def b (L : Nat) : Cfg := true :: List.replicate (L - 1) false

/-- The binomial form of `⟨a| ad_H^k (P) |b⟩`. -/
def entry (L k : Nat) : Int :=
  ((List.range (k + 1)).map fun r =>
    (if (k - r) % 2 = 0 then 1 else -1) * (pascal k).getD r 0
      * pair (walks L (a L) r) (walks L (b L) (k - r))).sum

theorem sum_eq_zero : ∀ l : List Int, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | x :: l, h => by
      rw [List.sum_cons, h x (by simp), sum_eq_zero l (fun y hy => h y (by simp [hy]))]
      rfl

theorem exists_ne_zero {l : List Int} (h : l.sum ≠ 0) : ∃ x ∈ l, x ≠ 0 :=
  Classical.byContradiction fun hn =>
    h (sum_eq_zero l fun x hx => Classical.byContradiction fun hx0 => hn ⟨x, hx, hx0⟩)

/-- Every non-zero entry of `s` sits on a chain of parity `p`. -/
def Par (p : Nat) (s : St) : Prop := ∀ x ∈ s, x.2 ≠ 0 → pop x.1 % 2 = p % 2

theorem par_init (L : Nat) (a : Cfg) : Par (pop a) (init L a) := by
  intro x hx hne
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  by_cases hc : c = a
  · simp [hc]
  · simp [hc] at hne

theorem par_step {L p : Nat} {s : St} (h : Par p s) : Par (p + 1) (step L s) := by
  intro x hx hne
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero hne
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  by_cases hadj : adj y.1 d = true
  · simp only [hadj, ite_true] at hv0
    have h1 := h y hy hv0
    have h2 := adj_parity hadj
    show pop d % 2 = (p + 1) % 2
    omega
  · simp [hadj] at hv0

theorem par_walks (L : Nat) (a : Cfg) : ∀ r, Par (pop a + r) (walks L a r)
  | 0 => par_init L a
  | r + 1 => par_step (par_walks L a r)

theorem walks_form (L : Nat) (a : Cfg) :
    ∀ r, ∃ w : Cfg → Int, walks L a r = (cfgs L).map fun c => (c, w c)
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem zipWith_map_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun c => f (g c) (h c)
  | [] => rfl
  | x :: l => by simp [zipWith_map_same f g h l]

theorem pair_zero {L p q : Nat} {A B : St} (hA : Par p A) (hB : Par q B) (hpq : (p + q) % 2 = 1)
    (fA : ∃ w : Cfg → Int, A = (cfgs L).map fun c => (c, w c))
    (fB : ∃ w : Cfg → Int, B = (cfgs L).map fun c => (c, w c)) : pair A B = 0 := by
  obtain ⟨wA, rfl⟩ := fA
  obtain ⟨wB, rfl⟩ := fB
  unfold pair
  rw [zipWith_map_same]
  apply sum_eq_zero
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  by_cases h1 : wA c = 0
  · simp [h1]
  · by_cases h2 : wB c = 0
    · simp [h2]
    · have e1 := hA (c, wA c) (List.mem_map.2 ⟨c, hc, rfl⟩) h1
      have e2 := hB (c, wB c) (List.mem_map.2 ⟨c, hc, rfl⟩) h2
      simp only at e1 e2
      omega

theorem pop_replicate : ∀ n, pop (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, pop, pop_replicate n]

theorem pop_a (L : Nat) : pop (a L) = 0 := pop_replicate L

theorem pop_b (L : Nat) : pop (b L) = 1 := by simp [b, pop, pop_replicate]

/-- **Parity lemma, every `L`:** `a` and `b` differ by one step, so every even order vanishes. -/
theorem even_orders_vanish (L k : Nat) (hk : k % 2 = 0) : entry L k = 0 := by
  unfold entry
  apply sum_eq_zero
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  have hr' : r < k + 1 := List.mem_range.1 hr
  have hz : pair (walks L (a L) r) (walks L (b L) (k - r)) = 0 :=
    pair_zero (par_walks L (a L) r) (par_walks L (b L) (k - r))
      (by rw [pop_a, pop_b]; omega) (walks_form L (a L) r) (walks_form L (b L) (k - r))
  rw [hz]
  exact Int.mul_zero _

/-! ## Kernel checks -/

/-- `(2L − 1)!!` as `dfact (2L − 1)`. -/
def dfact : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => ((n + 2 : Nat) : Int) * dfact n

/-- Orders below `2L − 1` give zero, for `L = 1, …, 7`. -/
theorem below_first_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7], ∀ k ∈ List.range (2 * L - 1), entry L k = 0 := by
  decide +kernel

/-- The first non-zero entry is `−(2L − 1)!!`, for `L = 1, …, 7`:
`−1, −3, −15, −105, −945, −10395, −135135`. -/
theorem first_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7], entry L (2 * L - 1) = -dfact (2 * L - 1) := by
  decide +kernel

/-- The entries at order `2L + 1`, `L = 1, …, 7`. -/
def secondVals : List Int := [-4, -30, -350, -4914, -78804, -1414842, -28102230]

theorem second_order_values :
    (List.range 7).map (fun i => entry (i + 1) (2 * i + 3)) = secondVals := by
  decide +kernel

/-- `(N, Q)` with `N / Q = Σ_{r=1}^{m} 1/(2r − 1)`. -/
def oddHarm : Nat → Int × Int
  | 0 => (0, 1)
  | m + 1 =>
      let s := oddHarm m
      (s.1 * (2 * (m : Int) + 1) + s.2, s.2 * (2 * (m : Int) + 1))

/-- The closed form at order `2L + 1`, denominators cleared, for `L = 1, …, 7`:
`E = −(2L+1)!!/12 · (3L² + 2L + 11 − 3·Σ_{r=1}^{L−1} 1/(2r−1))`. -/
theorem second_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7],
      12 * (oddHarm (L - 1)).2 * secondVals.getD (L - 1) 0
        = -dfact (2 * L + 1)
            * ((3 * (L : Int) * L + 2 * L + 11) * (oddHarm (L - 1)).2 - 3 * (oddHarm (L - 1)).1) := by
  decide +kernel

/-- The entries at order `2L + 3`, `L = 1, …, 6`. -/
theorem third_order_values :
    (List.range 6).map (fun i => entry (i + 1) (2 * i + 5))
      = [-16, -252, -6615, -169290, -4516941, -125968440] := by
  decide +kernel

/-- The entries at order `2L + 5`, `L = 1, …, 6`. -/
theorem fourth_order_values :
    (List.range 6).map (fun i => entry (i + 1) (2 * i + 7))
      = [-64, -2040, -120450, -5274984, -224695276, -9404409724] := by
  decide +kernel

/-- The number of places where two label lists differ. -/
def diffN : List Nat → List Nat → Nat
  | x :: xs, y :: ys => (if x = y then 0 else 1) + diffN xs ys
  | _, _ => 0

/-- **A step of the chain is an exchange of two labels**, for `L = 0, …, 7`: two chains differ in
one bit exactly when their label lists differ at two sites. Both lists hold each rank once, so
"differ at two sites" means "the labels of two sites are exchanged". -/
theorem exchange_is_flip :
    ∀ L ∈ List.range 8, ∀ c ∈ cfgs L, ∀ d ∈ cfgs L,
      adj c d = (diffN (dec 0 c) (dec 0 d) == 2) := by
  decide +kernel

/-! ## The binomial form is the iterated commutator (small `L`) -/

abbrev Mat := List (List Int)

def Hm (L : Nat) : Mat := (cfgs L).map fun c => (cfgs L).map fun d => if adj c d then 1 else 0

def Pm (L : Nat) : Mat :=
  (cfgs L).map fun c => (cfgs L).map fun d => if c = d ∧ recv c = true then 1 else 0

/-- Row `i` of `A·B` is the sum of the rows of `B` with the weights of row `i` of `A`. -/
def mmul (A B : Mat) : Mat :=
  A.map fun row =>
    (List.zip row B).foldl (fun acc x => List.zipWith (· + ·) acc (x.2.map (x.1 * ·)))
      (List.replicate A.length 0)

def comm (H X : Mat) : Mat :=
  List.zipWith (List.zipWith (· - ·)) (mmul H X) (mmul X H)

/-- `ad_H^k (P)` as a matrix. -/
def adk (L : Nat) : Nat → Mat
  | 0 => Pm L
  | k + 1 => comm (Hm L) (adk L k)

/-- The `[a, b]` entry of `ad_H^k (P)`; `a` is the first chain in `cfgs L`. -/
def entryC (L k : Nat) : Int :=
  ((List.zip (cfgs L) ((adk L k).headD [])).map fun x => if x.1 = b L then x.2 else 0).sum

theorem a_is_first : ∀ L ∈ List.range 9, (cfgs L).head? = some (a L) := by decide +kernel

theorem entry_is_commutator :
    ∀ L ∈ [1, 2, 3, 4], ∀ k ∈ List.range (2 * L + 6), entryC L k = entry L k := by
  decide +kernel

end Obelisk.Lemma8

#print axioms Obelisk.Lemma8.cfgs_length
#print axioms Obelisk.Lemma8.mem_cfgs
#print axioms Obelisk.Lemma8.legal_iff
#print axioms Obelisk.Lemma8.tilings_length
#print axioms Obelisk.Lemma8.tilings_eq
#print axioms Obelisk.Lemma8.legal_iff_chain
#print axioms Obelisk.Lemma8.even_orders_vanish
#print axioms Obelisk.Lemma8.below_first_order
#print axioms Obelisk.Lemma8.first_order
#print axioms Obelisk.Lemma8.second_order
#print axioms Obelisk.Lemma8.second_order_values
#print axioms Obelisk.Lemma8.third_order_values
#print axioms Obelisk.Lemma8.fourth_order_values
#print axioms Obelisk.Lemma8.exchange_is_flip
#print axioms Obelisk.Lemma8.entry_is_commutator
