/-!
# Join: the maximal commuting sets on `n` cells number `∏_{i=1}^{n} (2^i + 1)`

Lean core only. Natural numbers, `xor` and finite lists; no Mathlib.

**Setting.** On `n` cells a word of the two dualities is a vector of `(ℤ/2)^{2n}`, coded as a
natural number `v < 4^n`: bits `2i` and `2i + 1` are the `X` and `Z` exponents on cell `i`. Two
words commute exactly when the symplectic form `ω n v w = Σᵢ (aᵢb'ᵢ + bᵢa'ᵢ)` vanishes
(`Bridges.ManyCells.commSign_eq_symp`). A set of words is a table `S : List Bool` of length `4^n`.
A maximal commuting set is a set equal to its own commutant: `v ∈ S` exactly when `v` commutes
with every word of `S` (`IsLag`). This is the Lagrangian condition `S = S^⊥`; no dimension is put
in.

**Theorems.**
* `card_lag`: every maximal commuting set on `n` cells has exactly `2^n` words.
* `lag_count_succ`: the number `lagCount n` of maximal commuting sets satisfies
  `lagCount (n + 1) = (2^(n+1) + 1) · lagCount n`.
* `lag_count`: `lagCount n = ∏_{i=1}^{n} (2^i + 1)`: `3` on one cell (`⟨X⟩, ⟨Z⟩, ⟨XZ⟩`), `15` on two
  (the six bosonic and nine fermionic Lagrangians of `ManyCells`), `135` on three, for every `n`.

**How.** Double counting of pairs (nonzero word, maximal commuting set containing it). The sets
containing the word `X` on the first cell are the sets of the other `n − 1` cells with that word
adjoined (`lift`, `down`). A transvection `x ↦ x + ω(u, x) u` keeps the form, and two of them carry
any nonzero word to `X` on the first cell (`transitive`), so every nonzero word lies in
`lagCount (n − 1)` of the sets; the same move gives every set `2^n` words.
-/

namespace ObeliskV6.Bridges.LagrangianCount

/-! ## Finite sums and counts over `range` -/

/-- `Σ_{v < M} f v`. -/
def sumR : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => sumR M f + f M

/-- `#{v < M | p v}`. -/
def cntR (M : Nat) (p : Nat → Bool) : Nat := sumR M fun v => if p v then 1 else 0

theorem sumR_congr (M : Nat) (f g : Nat → Nat) (h : ∀ v, v < M → f v = g v) :
    sumR M f = sumR M g := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumR]; rw [ih (fun v hv => h v (by omega)), h M (by omega)]

theorem sumR_add (M : Nat) (f g : Nat → Nat) :
    sumR M (fun v => f v + g v) = sumR M f + sumR M g := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumR, ih]; omega

theorem sumR_const (M c : Nat) : sumR M (fun _ => c) = M * c := by
  induction M with
  | zero => simp [sumR]
  | succ M ih => simp only [sumR, ih, Nat.succ_mul]

theorem sumR_mul (M c : Nat) (f : Nat → Nat) : sumR M (fun v => c * f v) = c * sumR M f := by
  induction M with
  | zero => simp [sumR]
  | succ M ih => simp only [sumR, ih, Nat.mul_add]

/-- Splitting `v < 4m` as `v = 4x + p`. -/
theorem sumR_four (m : Nat) (f : Nat → Nat) :
    sumR (4 * m) f = sumR m (fun x => f (4 * x)) + sumR m (fun x => f (4 * x + 1)) +
      sumR m (fun x => f (4 * x + 2)) + sumR m (fun x => f (4 * x + 3)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
    rw [e]; simp only [sumR]; rw [ih]; omega

/-- `Σ_{a ∈ A} f a` over a list. -/
def lsum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: A, f => f a + lsum A f

theorem lsum_swap {α : Type} (A : List α) (M : Nat) (P : α → Nat → Bool) :
    lsum A (fun a => cntR M (P a)) = sumR M (fun v => A.countP (fun a => P a v)) := by
  induction A with
  | nil =>
    simp only [lsum, List.countP_nil]
    rw [sumR_const]; simp
  | cons a A ih =>
    simp only [lsum]
    rw [ih, cntR, ← sumR_add]
    apply sumR_congr; intro v _
    simp only [List.countP_cons]
    split <;> omega

theorem lsum_ite {α : Type} (A : List α) (p : α → Bool) (f : α → Nat) (c : Nat)
    (h : ∀ a, a ∈ A → p a = true → f a = c) :
    lsum A (fun a => if p a then f a else 0) = c * A.countP p := by
  induction A with
  | nil => simp [lsum]
  | cons a A ih =>
    simp only [lsum, List.countP_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    cases hp : p a
    · simp
    · simp only [ite_true]; rw [h a (List.mem_cons_self) hp]; simp [Nat.mul_add]; omega

/-- **Counting through a bijection.** -/
theorem countP_bij {α β : Type} (A : List α) (B : List β) (hA : A.Nodup) (hB : B.Nodup)
    (p : α → Bool) (q : β → Bool) (f : α → β) (g : β → α)
    (hf : ∀ a, a ∈ A → p a = true → f a ∈ B ∧ q (f a) = true ∧ g (f a) = a)
    (hg : ∀ b, b ∈ B → q b = true → g b ∈ A ∧ p (g b) = true ∧ f (g b) = b) :
    A.countP p = B.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_map (f := f)]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup]
  · intro b
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact ⟨(hf a ha hp).1, (hf a ha hp).2.1⟩
    · rintro ⟨hb, hq⟩
      exact ⟨g b, ⟨(hg b hb hq).1, (hg b hb hq).2.1⟩, (hg b hb hq).2.2⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter p hA)
    intro x y hx hy hne hxy
    simp only [List.mem_filter] at hx hy
    apply hne
    rw [← (hf x hx.1 hx.2).2.2, ← (hf y hy.1 hy.2).2.2, hxy]
  · exact List.Pairwise.filter q hB

theorem cntR_eq_countP (M : Nat) (p : Nat → Bool) : cntR M p = (List.range M).countP p := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [cntR, sumR] at ih ⊢
    rw [ih, List.range_succ, List.countP_append]
    simp

/-- A count over `range M` is unchanged by a bijection of `range M`. -/
theorem cntR_bij (M : Nat) (p q : Nat → Bool) (f g : Nat → Nat)
    (hf : ∀ v, v < M → f v < M ∧ g (f v) = v) (hg : ∀ v, v < M → g v < M ∧ f (g v) = v)
    (hpq : ∀ v, v < M → p v = q (f v)) : cntR M p = cntR M q := by
  rw [cntR_eq_countP, cntR_eq_countP]
  apply countP_bij _ _ List.nodup_range List.nodup_range p q f g
  · intro a ha hp
    rw [List.mem_range] at ha
    exact ⟨List.mem_range.mpr (hf a ha).1, by rw [← hpq a ha]; exact hp, (hf a ha).2⟩
  · intro b hb hq
    rw [List.mem_range] at hb
    refine ⟨List.mem_range.mpr (hg b hb).1, ?_, (hg b hb).2⟩
    rw [hpq _ (hg b hb).1, (hg b hb).2]; exact hq

/-! ## Tables -/

/-- All tables of length `M`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | M + 1 => (allBits M).map (false :: ·) ++ (allBits M).map (true :: ·)

theorem allBits_length (M : Nat) (l : List Bool) (h : l ∈ allBits M) : l.length = M := by
  induction M generalizing l with
  | zero => simp [allBits] at h; subst h; rfl
  | succ M ih =>
    simp only [allBits, List.mem_append, List.mem_map] at h
    rcases h with ⟨l', h', rfl⟩ | ⟨l', h', rfl⟩ <;> simp [ih l' h']

theorem mem_allBits (M : Nat) (l : List Bool) (h : l.length = M) : l ∈ allBits M := by
  induction M generalizing l with
  | zero => simp at h; subst h; simp [allBits]
  | succ M ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.length_cons] at h
      simp only [allBits, List.mem_append, List.mem_map]
      cases b
      · exact Or.inl ⟨l, ih l (by omega), rfl⟩
      · exact Or.inr ⟨l, ih l (by omega), rfl⟩

theorem allBits_nodup (M : Nat) : (allBits M).Nodup := by
  induction M with
  | zero => simp [allBits]
  | succ M ih =>
    simp only [allBits]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h => by simpa using h) ih,
      List.Pairwise.map _ (fun _ _ h => by simpa using h) ih, ?_⟩
    intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    simp at e

/-- Membership in a table. -/
def mem (l : List Bool) (v : Nat) : Bool := l.getD v false

/-- The table of a predicate on `v < M`. -/
def ofPred (M : Nat) (P : Nat → Bool) : List Bool := (List.range M).map P

theorem ofPred_length (M : Nat) (P : Nat → Bool) : (ofPred M P).length = M := by
  simp [ofPred]

theorem mem_ofPred (M : Nat) (P : Nat → Bool) (v : Nat) :
    mem (ofPred M P) v = (decide (v < M) && P v) := by
  unfold mem ofPred
  rw [List.getD_eq_getElem?_getD]
  by_cases h : v < M
  · simp [h]
  · simp [h]

theorem mem_ge (l : List Bool) (v : Nat) (h : l.length ≤ v) : mem l v = false := by
  unfold mem; rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_none h]

theorem table_ext (l l' : List Bool) (hl : l.length = l'.length)
    (h : ∀ v, v < l.length → mem l v = mem l' v) : l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  unfold mem at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  simpa using this

theorem ofPred_mem (l : List Bool) : ofPred l.length (mem l) = l := by
  apply table_ext _ _ (ofPred_length _ _)
  intro v hv
  rw [ofPred_length] at hv
  rw [mem_ofPred]; simp [hv]

/-- Counting the words of a table: `|S|`. -/
def card (M : Nat) (l : List Bool) : Nat := cntR M (mem l)

/-! ## The symplectic form on `n` cells -/

/-- The form on the first cell, read from bits `0` (`X`) and `1` (`Z`). -/
def om1 (v w : Nat) : Bool := (v.testBit 0 && w.testBit 1) ^^ (v.testBit 1 && w.testBit 0)

/-- `ω n v w = Σ_{i < n} (aᵢ b'ᵢ + bᵢ a'ᵢ)` mod 2. -/
def om : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, w => om1 v w ^^ om n (v / 4) (w / 4)

theorem div4_xor (v w : Nat) : (v ^^^ w) / 4 = v / 4 ^^^ w / 4 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_div_two_pow, Nat.testBit_xor,
    Nat.testBit_xor, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

theorem om1_xor_left (v v' w : Nat) : om1 (v ^^^ v') w = (om1 v w ^^ om1 v' w) := by
  unfold om1; rw [Nat.testBit_xor, Nat.testBit_xor]
  cases v.testBit 0 <;> cases v.testBit 1 <;> cases v'.testBit 0 <;> cases v'.testBit 1 <;>
    cases w.testBit 0 <;> cases w.testBit 1 <;> rfl

theorem om_xor_left (n v v' w : Nat) : om n (v ^^^ v') w = (om n v w ^^ om n v' w) := by
  induction n generalizing v v' w with
  | zero => rfl
  | succ n ih =>
    simp only [om]; rw [om1_xor_left, div4_xor, ih]
    cases om1 v w <;> cases om1 v' w <;> cases om n (v / 4) (w / 4) <;>
      cases om n (v' / 4) (w / 4) <;> rfl

theorem om_symm (n v w : Nat) : om n v w = om n w v := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    simp only [om]; rw [ih]; unfold om1
    cases v.testBit 0 <;> cases v.testBit 1 <;> cases w.testBit 0 <;> cases w.testBit 1 <;> rfl

theorem om_xor_right (n v w w' : Nat) : om n v (w ^^^ w') = (om n v w ^^ om n v w') := by
  rw [om_symm, om_xor_left, om_symm n w, om_symm n w']

theorem om_self (n v : Nat) : om n v v = false := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [om]; rw [ih]; unfold om1
    cases v.testBit 0 <;> cases v.testBit 1 <;> rfl

theorem om_zero_left (n w : Nat) : om n 0 w = false := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [om]; rw [Nat.zero_div, ih]; simp [om1]

theorem om_zero_right (n v : Nat) : om n v 0 = false := by rw [om_symm, om_zero_left]

/-- On `4x + p` with `p < 4`: the first cell is `p`, the rest is `x`. -/
theorem div_four (x p : Nat) (hp : p < 4) : (4 * x + p) / 4 = x := by omega
theorem mod_four (x p : Nat) (hp : p < 4) : (4 * x + p) % 4 = p := by omega

theorem testBit_low (x p : Nat) (hp : p < 4) (i : Nat) (hi : i < 2) :
    (4 * x + p).testBit i = p.testBit i := by
  have h := Nat.testBit_mod_two_pow (4 * x + p) 2 i
  rw [show (2 : Nat) ^ 2 = 4 from rfl, mod_four x p hp] at h
  rw [h]; simp [hi]

theorem om1_four (x y p q : Nat) (hp : p < 4) (hq : q < 4) :
    om1 (4 * x + p) (4 * y + q) = om1 p q := by
  unfold om1
  rw [testBit_low x p hp 0 (by decide), testBit_low x p hp 1 (by decide),
    testBit_low y q hq 0 (by decide), testBit_low y q hq 1 (by decide)]

theorem om_four (n x y p q : Nat) (hp : p < 4) (hq : q < 4) :
    om (n + 1) (4 * x + p) (4 * y + q) = (om1 p q ^^ om n x y) := by
  simp only [om]; rw [om1_four x y p q hp hq, div_four x p hp, div_four y q hq]

theorem four_pow_succ (n : Nat) : 4 ^ (n + 1) = 4 * 4 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem four_pow_two (n : Nat) : 4 ^ n = 2 ^ (2 * n) := by
  rw [Nat.pow_mul]

theorem xor_lt (n v w : Nat) (hv : v < 4 ^ n) (hw : w < 4 ^ n) : v ^^^ w < 4 ^ n := by
  rw [four_pow_two] at *; exact Nat.xor_lt_two_pow hv hw

/-- **Nondegeneracy.** -/
theorem nondeg (n v : Nat) (hv : v < 4 ^ n) (h0 : v ≠ 0) : ∃ w, w < 4 ^ n ∧ om n v w = true := by
  induction n generalizing v with
  | zero => simp at hv; omega
  | succ n ih =>
    have hd : v = 4 * (v / 4) + v % 4 := by omega
    have hm : v % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq : v / 4 < 4 ^ n := by rw [four_pow_succ] at hv; omega
    by_cases hp : v % 4 = 0
    · have hx : v / 4 ≠ 0 := by omega
      obtain ⟨w, hw, hom⟩ := ih (v / 4) hq hx
      refine ⟨4 * w + 0, by rw [four_pow_succ]; omega, ?_⟩
      rw [hd, om_four n _ _ _ _ hm (by decide), hp, hom]; rfl
    · have h4 : 1 ≤ v % 4 ∧ v % 4 ≤ 3 := by omega
      rcases (show v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 by omega) with e | e | e
      · refine ⟨4 * 0 + 2, by rw [four_pow_succ]; have := Nat.pow_pos (n := n) (show 0 < 4 by decide); omega, ?_⟩
        rw [hd, om_four n _ _ _ _ hm (by decide), om_zero_right, e]; rfl
      · refine ⟨4 * 0 + 1, by rw [four_pow_succ]; have := Nat.pow_pos (n := n) (show 0 < 4 by decide); omega, ?_⟩
        rw [hd, om_four n _ _ _ _ hm (by decide), om_zero_right, e]; rfl
      · refine ⟨4 * 0 + 1, by rw [four_pow_succ]; have := Nat.pow_pos (n := n) (show 0 < 4 by decide); omega, ?_⟩
        rw [hd, om_four n _ _ _ _ hm (by decide), om_zero_right, e]; rfl

/-! ## Maximal commuting sets -/

/-- `S` is a maximal commuting set on `n` cells: `v ∈ S` exactly when `v` commutes with all of `S`. -/
def IsLag (n : Nat) (l : List Bool) : Prop :=
  l.length = 4 ^ n ∧
    ∀ v, v < 4 ^ n → (mem l v = true ↔ ∀ w, w < 4 ^ n → mem l w = true → om n v w = false)

instance (n : Nat) (l : List Bool) : Decidable (IsLag n l) := by
  unfold IsLag; exact inferInstance

theorem lag_zero (n : Nat) (l : List Bool) (h : IsLag n l) : mem l 0 = true :=
  (h.2 0 (Nat.pow_pos (by decide))).mpr (fun w _ _ => om_zero_left n w)

theorem lag_iso (n : Nat) (l : List Bool) (h : IsLag n l) (v w : Nat) (hv : v < 4 ^ n)
    (hw : w < 4 ^ n) (hvS : mem l v = true) (hwS : mem l w = true) : om n v w = false :=
  (h.2 v hv).mp hvS w hw hwS

theorem lag_xor (n : Nat) (l : List Bool) (h : IsLag n l) (v w : Nat) (hv : v < 4 ^ n)
    (hw : w < 4 ^ n) (hvS : mem l v = true) (hwS : mem l w = true) : mem l (v ^^^ w) = true := by
  apply (h.2 _ (xor_lt n v w hv hw)).mpr
  intro u hu huS
  rw [om_xor_left, lag_iso n l h v u hv hu hvS huS, lag_iso n l h w u hw hu hwS huS]; rfl

theorem mem_lt (n : Nat) (l : List Bool) (h : IsLag n l) (v : Nat) (hv : mem l v = true) :
    v < 4 ^ n := by
  apply Classical.byContradiction; intro hc
  rw [mem_ge l v (by rw [h.1]; omega)] at hv; exact absurd hv (by decide)

/-! ## Maps that keep the form -/

structure Symp (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  f_lt : ∀ v, v < 4 ^ n → f v < 4 ^ n
  g_lt : ∀ v, v < 4 ^ n → g v < 4 ^ n
  gf : ∀ v, v < 4 ^ n → g (f v) = v
  fg : ∀ v, v < 4 ^ n → f (g v) = v
  om_f : ∀ v w, v < 4 ^ n → w < 4 ^ n → om n (f v) (f w) = om n v w

theorem Symp.om_g {n : Nat} (σ : Symp n) (v w : Nat) (hv : v < 4 ^ n) (hw : w < 4 ^ n) :
    om n (σ.g v) (σ.g w) = om n v w := by
  rw [← σ.om_f _ _ (σ.g_lt v hv) (σ.g_lt w hw), σ.fg v hv, σ.fg w hw]

def Symp.comp {n : Nat} (σ τ : Symp n) : Symp n where
  f := fun v => σ.f (τ.f v)
  g := fun v => τ.g (σ.g v)
  f_lt := fun v hv => σ.f_lt _ (τ.f_lt v hv)
  g_lt := fun v hv => τ.g_lt _ (σ.g_lt v hv)
  gf := fun v hv => by rw [σ.gf _ (τ.f_lt v hv), τ.gf v hv]
  fg := fun v hv => by rw [τ.fg _ (σ.g_lt v hv), σ.fg v hv]
  om_f := fun v w hv hw => by
    rw [σ.om_f _ _ (τ.f_lt v hv) (τ.f_lt w hw), τ.om_f v w hv hw]

def Symp.id (n : Nat) : Symp n where
  f := fun v => v
  g := fun v => v
  f_lt := fun _ h => h
  g_lt := fun _ h => h
  gf := fun _ _ => rfl
  fg := fun _ _ => rfl
  om_f := fun _ _ _ _ => rfl

/-- The transvection `x ↦ x + ω(u, x) u`. -/
def tv (n u x : Nat) : Nat := if om n u x then x ^^^ u else x

theorem om_tv_u (n u x : Nat) : om n u (tv n u x) = om n u x := by
  unfold tv; split
  · rw [om_xor_right, om_self]; simp
  · rfl

theorem tv_tv (n u x : Nat) : tv n u (tv n u x) = x := by
  have h := om_tv_u n u x
  unfold tv at h ⊢
  by_cases hx : om n u x = true
  · simp only [hx, ite_true] at h ⊢
    rw [h]; simp only [ite_true]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · simp only [hx] at h ⊢
    simp [hx]

theorem tv_lt (n u x : Nat) (hu : u < 4 ^ n) (hx : x < 4 ^ n) : tv n u x < 4 ^ n := by
  unfold tv; split
  · exact xor_lt n x u hx hu
  · exact hx

theorem tv_om (n u x y : Nat) : om n (tv n u x) (tv n u y) = om n x y := by
  unfold tv
  have hux := om_symm n x u
  cases hx : om n u x <;> cases hy : om n u y <;>
    simp only [Bool.false_eq_true, ↓reduceIte, om_xor_left, om_xor_right, om_self, hux, hx, hy] <;>
    cases om n x y <;> rfl

def tvS (n u : Nat) (hu : u < 4 ^ n) : Symp n where
  f := tv n u
  g := tv n u
  f_lt := fun x hx => tv_lt n u x hu hx
  g_lt := fun x hx => tv_lt n u x hu hx
  gf := fun x _ => tv_tv n u x
  fg := fun x _ => tv_tv n u x
  om_f := fun x y _ _ => tv_om n u x y

theorem tv_moves (n u x : Nat) (h : om n (u) x = true) : tv n u x = x ^^^ u := by
  unfold tv; simp [h]

/-- **Two transvections carry any nonzero word to `X` on the first cell.** -/
theorem transitive (n v : Nat) (hv : v < 4 ^ (n + 1)) (h0 : v ≠ 0) :
    ∃ σ : Symp (n + 1), σ.f v = 1 := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have h1 : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  have h2 : (2 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  -- one step: from `x` to `y` when `ω(x, y) = 1`
  have step : ∀ x y, x < 4 ^ (n + 1) → y < 4 ^ (n + 1) → om (n + 1) x y = true →
      ∃ σ : Symp (n + 1), σ.f x = y := by
    intro x y hx hy hxy
    refine ⟨tvS (n + 1) (x ^^^ y) (xor_lt _ x y hx hy), ?_⟩
    show tv (n + 1) (x ^^^ y) x = y
    have : om (n + 1) (x ^^^ y) x = true := by
      rw [om_xor_left, om_self, om_symm]; simpa using hxy
    rw [tv_moves _ _ _ this, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  by_cases hv1 : v = 1
  · exact ⟨Symp.id _, hv1⟩
  by_cases hom : om (n + 1) v 1 = true
  · exact step v 1 hv h1 hom
  -- find `w` with `ω(v, w) = ω(w, 1) = 1`
  have h12 : om (n + 1) 1 2 = true := by
    have e : om (n + 1) 1 2 = (om1 1 2 ^^ om n 0 0) := rfl
    rw [e, om_zero_left]; rfl
  obtain ⟨w2, hw2, hvw2⟩ := nondeg (n + 1) v hv h0
  have : ∃ w, w < 4 ^ (n + 1) ∧ om (n + 1) v w = true ∧ om (n + 1) w 1 = true := by
    by_cases a : om (n + 1) v 2 = true
    · exact ⟨2, h2, a, by rw [om_symm]; exact h12⟩
    by_cases b : om (n + 1) w2 1 = true
    · exact ⟨w2, hw2, hvw2, b⟩
    refine ⟨2 ^^^ w2, xor_lt _ 2 w2 h2 hw2, ?_, ?_⟩
    · rw [om_xor_right]; simp_all
    · have : om (n + 1) 2 1 = true := by rw [om_symm]; exact h12
      rw [om_xor_left, this]; simp_all
  obtain ⟨w, hw, hvw, hw1⟩ := this
  obtain ⟨σ, hσ⟩ := step v w hv hw hvw
  obtain ⟨τ, hτ⟩ := step w 1 hw h1 hw1
  exact ⟨τ.comp σ, by show τ.f (σ.f v) = 1; rw [hσ, hτ]⟩

/-! ## Moving a set by a map that keeps the form -/

/-- The image of the set `l` under `σ`. -/
def act {n : Nat} (σ : Symp n) (l : List Bool) : List Bool :=
  ofPred (4 ^ n) (fun w => mem l (σ.g w))

theorem mem_act {n : Nat} (σ : Symp n) (l : List Bool) (w : Nat) (hw : w < 4 ^ n) :
    mem (act σ l) w = mem l (σ.g w) := by
  unfold act; rw [mem_ofPred]; simp [hw]

theorem act_lag {n : Nat} (σ : Symp n) (l : List Bool) (h : IsLag n l) : IsLag n (act σ l) := by
  refine ⟨ofPred_length _ _, fun v hv => ?_⟩
  rw [mem_act σ l v hv, h.2 _ (σ.g_lt v hv)]
  constructor
  · intro H w hw hwS
    rw [mem_act σ l w hw] at hwS
    rw [← σ.om_g v w hv hw]
    exact H _ (σ.g_lt w hw) hwS
  · intro H w hw hwS
    have h1 := H (σ.f w) (σ.f_lt w hw) (by rw [mem_act σ l _ (σ.f_lt w hw), σ.gf w hw]; exact hwS)
    rw [← σ.gf w hw, σ.om_g v _ hv (σ.f_lt w hw)]
    exact h1

theorem card_act {n : Nat} (σ : Symp n) (l : List Bool) : card (4 ^ n) (act σ l) = card (4 ^ n) l := by
  unfold card
  symm
  apply cntR_bij _ _ _ σ.f σ.g (fun v hv => ⟨σ.f_lt v hv, σ.gf v hv⟩)
    (fun v hv => ⟨σ.g_lt v hv, σ.fg v hv⟩)
  intro v hv
  rw [mem_act σ l _ (σ.f_lt v hv), σ.gf v hv]

def Symp.inv {n : Nat} (σ : Symp n) : Symp n where
  f := σ.g
  g := σ.f
  f_lt := σ.g_lt
  g_lt := σ.f_lt
  gf := σ.fg
  fg := σ.gf
  om_f := σ.om_g

theorem act_inv {n : Nat} (σ : Symp n) (l : List Bool) (hl : l.length = 4 ^ n) :
    act σ.inv (act σ l) = l := by
  apply table_ext _ _ (by rw [hl]; exact ofPred_length _ _)
  intro v hv
  rw [show (act σ.inv (act σ l)).length = 4 ^ n from ofPred_length _ _] at hv
  rw [mem_act _ _ v hv]
  show mem (act σ l) (σ.f v) = mem l v
  rw [mem_act σ l _ (σ.f_lt v hv), σ.gf v hv]

/-! ## The sets containing `X` on the first cell -/

theorem four_xor (x p q : Nat) (hp : p < 4) (hq : q < 4) : (4 * x + p) ^^^ q = 4 * x + (p ^^^ q) := by
  have hpq : p ^^^ q < 2 ^ 2 := Nat.xor_lt_two_pow hp hq
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor]
  have e1 := Nat.testBit_two_pow_mul_add x (i := 2) (show p < 2 ^ 2 from hp) j
  have e2 := Nat.testBit_two_pow_mul_add 0 (i := 2) (show q < 2 ^ 2 from hq) j
  have e3 := Nat.testBit_two_pow_mul_add x (i := 2) hpq j
  simp only [show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_zero, Nat.zero_add] at e1 e2 e3
  rw [e1, e2, e3]
  split
  · rw [Nat.testBit_xor]
  · simp [Nat.zero_testBit]

theorem om1_small (p q : Nat) (hp : p < 2) (hq : q < 2) : om1 p q = false := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> rfl

theorem om1_one (p : Nat) (hp : p < 4) : om1 p 1 = decide (2 ≤ p) := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem decomp (v : Nat) : v = 4 * (v / 4) + v % 4 := by omega

/-- Adjoin `X` on the first cell to a set of the other cells. -/
def lift (n : Nat) (l : List Bool) : List Bool :=
  ofPred (4 ^ (n + 1)) (fun v => mem l (v / 4) && decide (v % 4 < 2))

/-- The other cells' part of a set containing `X` on the first cell. -/
def down (n : Nat) (l : List Bool) : List Bool := ofPred (4 ^ n) (fun x => mem l (4 * x))

theorem mem_lift (n : Nat) (l : List Bool) (hl : l.length = 4 ^ n) (x p : Nat) (hp : p < 4) :
    mem (lift n l) (4 * x + p) = (mem l x && decide (p < 2)) := by
  unfold lift; rw [mem_ofPred, div_four x p hp, mod_four x p hp]
  by_cases hx : x < 4 ^ n
  · have : 4 * x + p < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    simp [this]
  · have : ¬ 4 * x + p < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    rw [mem_ge l x (by omega)]; simp [this]

theorem mem_down (n : Nat) (l : List Bool) (x : Nat) (hx : x < 4 ^ n) :
    mem (down n l) x = mem l (4 * x) := by
  unfold down; rw [mem_ofPred]; simp [hx]

/-- A maximal set containing `X` on the first cell is made of `X`'s multiples and the other cells. -/
theorem lag_one_struct (n : Nat) (l : List Bool) (h : IsLag (n + 1) l) (h1 : mem l 1 = true)
    (x p : Nat) (hp : p < 4) : mem l (4 * x + p) = (mem l (4 * x) && decide (p < 2)) := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have hone : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  by_cases hx : x < 4 ^ n
  · have hv : 4 * x + p < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    have h0 : 4 * x < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
    · simp
    · simp only [show decide (1 < 2) = true from rfl, Bool.and_true]
      have e : 4 * x + 1 = (4 * x + 0) ^^^ 1 := by rw [four_xor x 0 1 (by decide) (by decide)]; rfl
      cases hm : mem l (4 * x)
      · cases hm' : mem l (4 * x + 1)
        · rfl
        · have := lag_xor (n + 1) l h _ 1 hv hone hm' h1
          rw [e, Nat.add_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
          rw [hm] at this; exact this.symm
      · rw [e, Nat.add_zero]; exact lag_xor (n + 1) l h _ 1 h0 hone hm h1
    all_goals
      simp only [show decide (2 < 2) = false from rfl, show decide (3 < 2) = false from rfl,
        Bool.and_false]
      cases hm : mem l (4 * x + _)
      · rfl
      · have := lag_iso (n + 1) l h _ 1 hv hone hm h1
        rw [show (1 : Nat) = 4 * 0 + 1 from rfl, om_four n _ _ _ _ (by decide) (by decide),
          om_zero_right] at this
        exact absurd this (by decide)
  · rw [mem_ge l _ (by rw [h.1, four_pow_succ]; omega), mem_ge l _ (by rw [h.1, four_pow_succ]; omega)]
    rfl

theorem lift_lag (n : Nat) (l : List Bool) (h : IsLag n l) :
    IsLag (n + 1) (lift n l) ∧ mem (lift n l) 1 = true := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  refine ⟨⟨ofPred_length _ _, fun v hv => ?_⟩, ?_⟩
  · have hx : v / 4 < 4 ^ n := by rw [four_pow_succ] at hv; omega
    have hm : v % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [decomp v, mem_lift n l h.1 _ _ hm]
    constructor
    · intro H w hw hwS
      rw [decomp w] at hwS ⊢
      have hwm : w % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [mem_lift n l h.1 _ _ hwm] at hwS
      simp only [Bool.and_eq_true, decide_eq_true_eq] at H hwS
      rw [om_four n _ _ _ _ hm hwm, om1_small _ _ H.2 hwS.2]
      have hw4 : w / 4 < 4 ^ n := by rw [four_pow_succ] at hw; omega
      simpa using lag_iso n l h _ _ hx hw4 H.1 hwS.1
    · intro H
      have H1 := H (4 * 0 + 1) (by rw [four_pow_succ]; omega)
        (by rw [mem_lift n l h.1 0 1 (by decide), lag_zero n l h]; rfl)
      rw [om_four n _ _ _ _ hm (by decide), om_zero_right, om1_one _ hm] at H1
      have hp2 : v % 4 < 2 := by simp at H1; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(h.2 _ hx).mpr (fun y hy hyS => ?_), hp2⟩
      have := H (4 * y + 0) (by rw [four_pow_succ]; omega)
        (by rw [mem_lift n l h.1 y 0 (by decide), hyS]; rfl)
      rw [om_four n _ _ _ _ hm (by decide), om1_small _ _ hp2 (by decide)] at this
      simpa using this
  · rw [show (1 : Nat) = 4 * 0 + 1 from rfl, mem_lift n l h.1 0 1 (by decide), lag_zero n l h]; rfl

theorem down_lag (n : Nat) (l : List Bool) (h : IsLag (n + 1) l) (h1 : mem l 1 = true) :
    IsLag n (down n l) := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  refine ⟨ofPred_length _ _, fun x hx => ?_⟩
  have hx4 : 4 * x + 0 < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  rw [mem_down n l x hx]
  have := h.2 _ hx4
  rw [Nat.add_zero] at this
  rw [this]
  constructor
  · intro H y hy hyS
    rw [mem_down n l y hy] at hyS
    have := H (4 * y + 0) (by rw [four_pow_succ]; omega) (by rw [Nat.add_zero]; exact hyS)
    rw [show 4 * x = 4 * x + 0 from rfl, om_four n _ _ _ _ (by decide) (by decide)] at this
    simpa [om1] using this
  · intro H w hw hwS
    have hwm : w % 4 < 4 := Nat.mod_lt _ (by decide)
    have hw4 : w / 4 < 4 ^ n := by rw [four_pow_succ] at hw; omega
    rw [decomp w] at hwS ⊢
    rw [lag_one_struct n l h h1 _ _ hwm] at hwS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwS
    rw [show 4 * x = 4 * x + 0 from rfl, om_four n _ _ _ _ (by decide) hwm,
      om1_small _ _ (by decide) hwS.2]
    have := H _ hw4 (by rw [mem_down n l _ hw4]; exact hwS.1)
    simpa using this

theorem lift_down (n : Nat) (l : List Bool) (h : IsLag (n + 1) l) (h1 : mem l 1 = true) :
    lift n (down n l) = l := by
  apply table_ext _ _ (by rw [h.1]; exact ofPred_length _ _)
  intro v hv
  rw [show (lift n (down n l)).length = 4 ^ (n + 1) from ofPred_length _ _] at hv
  have hm : v % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [decomp v, mem_lift n (down n l) (ofPred_length _ _) _ _ hm, lag_one_struct n l h h1 _ _ hm]
  have hx : v / 4 < 4 ^ n := by rw [four_pow_succ] at hv; omega
  rw [mem_down n l _ hx]

theorem down_lift (n : Nat) (l : List Bool) (hl : l.length = 4 ^ n) : down n (lift n l) = l := by
  apply table_ext _ _ (by rw [hl]; exact ofPred_length _ _)
  intro x hx
  rw [show (down n (lift n l)).length = 4 ^ n from ofPred_length _ _] at hx
  rw [mem_down n _ x hx, show 4 * x = 4 * x + 0 from rfl, mem_lift n l hl x 0 (by decide)]
  simp

theorem card_lift (n : Nat) (l : List Bool) (hl : l.length = 4 ^ n) :
    card (4 ^ (n + 1)) (lift n l) = 2 * card (4 ^ n) l := by
  unfold card cntR
  rw [four_pow_succ, sumR_four]
  have e : ∀ p, p < 4 → (sumR (4 ^ n) fun x => if mem (lift n l) (4 * x + p) = true then 1 else 0) =
      if p < 2 then sumR (4 ^ n) (fun x => if mem l x = true then 1 else 0) else 0 := by
    intro p hp
    split
    · apply sumR_congr; intro x _; rw [mem_lift n l hl x p hp]; simp [*]
    · refine (sumR_congr _ _ (fun _ => 0) ?_).trans (by rw [sumR_const, Nat.mul_zero])
      intro x _; rw [mem_lift n l hl x p hp]; simp [*]
  have e0 := e 0 (by decide)
  simp only [Nat.add_zero] at e0
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  simp; omega

/-! ## Every maximal set has `2^n` words -/

/-- A maximal set on at least one cell has a nonzero word. -/
theorem lag_nonzero (n : Nat) (l : List Bool) (h : IsLag (n + 1) l) :
    ∃ v, v < 4 ^ (n + 1) ∧ v ≠ 0 ∧ mem l v = true := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have hone : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  by_cases h1 : mem l 1 = true
  · exact ⟨1, hone, by decide, h1⟩
  · have : ¬ ∀ w, w < 4 ^ (n + 1) → mem l w = true → om (n + 1) 1 w = false :=
      fun H => h1 ((h.2 1 hone).mpr H)
    apply Classical.byContradiction; intro hno
    apply this
    intro w hw hwS
    by_cases hw0 : w = 0
    · rw [hw0, om_zero_right]
    · exact absurd ⟨w, hw, hw0, hwS⟩ hno

/-- **Every maximal commuting set on `n` cells has `2^n` words.** -/
theorem card_lag (n : Nat) (l : List Bool) (h : IsLag n l) : card (4 ^ n) l = 2 ^ n := by
  induction n generalizing l with
  | zero =>
    unfold card cntR; simp only [Nat.pow_zero, sumR]
    rw [lag_zero 0 l h]; rfl
  | succ n ih =>
    obtain ⟨v, hv, hv0, hvS⟩ := lag_nonzero n l h
    obtain ⟨σ, hσ⟩ := transitive n v hv hv0
    have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
    have hone : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    have h2 := act_lag σ l h
    have hg : σ.g 1 = v := by have := σ.gf v hv; rwa [hσ] at this
    have h21 : mem (act σ l) 1 = true := by
      rw [mem_act σ l 1 hone, hg]; exact hvS
    rw [← card_act σ l, ← lift_down n _ h2 h21, card_lift n (down n (act σ l)) (ofPred_length _ _),
      ih _ (down_lag n _ h2 h21), Nat.pow_succ, Nat.mul_comm]

/-! ## The count -/

/-- The number of maximal commuting sets on `n` cells. -/
def lagCount (n : Nat) : Nat := (allBits (4 ^ n)).countP (fun l => decide (IsLag n l))

/-- The sets containing `X` on the first cell are counted by the other cells. -/
theorem count_one (n : Nat) :
    (allBits (4 ^ (n + 1))).countP (fun l => decide (IsLag (n + 1) l) && mem l 1) = lagCount n := by
  unfold lagCount
  apply countP_bij _ _ (allBits_nodup _) (allBits_nodup _) _ _ (down n) (lift n)
  · intro l hl hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨mem_allBits _ _ (ofPred_length _ _), by simpa using down_lag n l hp.1 hp.2,
      lift_down n l hp.1 hp.2⟩
  · intro l hl hq
    simp only [decide_eq_true_eq] at hq
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, down_lift n l hq.1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact lift_lag n l hq

/-- Every nonzero word lies in `lagCount n` of the maximal sets on `n + 1` cells. -/
theorem count_word (n v : Nat) (hv : v < 4 ^ (n + 1)) (hv0 : v ≠ 0) :
    (allBits (4 ^ (n + 1))).countP (fun l => decide (IsLag (n + 1) l) && mem l v) = lagCount n := by
  rw [← count_one]
  obtain ⟨σ, hσ⟩ := transitive n v hv hv0
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have hone : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  have hg : σ.g 1 = v := by have := σ.gf v hv; rwa [hσ] at this
  apply countP_bij _ _ (allBits_nodup _) (allBits_nodup _) _ _ (act σ) (act σ.inv)
  · intro l hl hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, act_inv σ l (allBits_length _ l hl)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨act_lag σ l hp.1, ?_⟩
    rw [mem_act σ l 1 hone, hg]; exact hp.2
  · intro l hl hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨act_lag σ.inv l hq.1, ?_⟩
      rw [mem_act σ.inv l v hv]; show mem l (σ.f v) = true; rw [hσ]; exact hq.2
    · have := act_inv σ.inv l (allBits_length _ l hl)
      exact this

theorem cntR_peel (M : Nat) (p : Nat → Bool) :
    cntR (M + 1) p = cntR (M + 1) (fun v => p v && decide (v ≠ 0)) + (if p 0 then 1 else 0) := by
  induction M with
  | zero => simp [cntR, sumR]
  | succ M ih =>
    unfold cntR at ih ⊢
    simp only [show ∀ f, sumR (M + 1 + 1) f = sumR (M + 1) f + f (M + 1) from fun _ => rfl]
    rw [ih]
    have : (M + 1 ≠ 0) = True := by simp
    simp only [this, decide_true, Bool.and_true]
    omega

/-- **The count of maximal commuting sets grows by `2^(n+1) + 1`.** -/
theorem lag_count_succ (n : Nat) : lagCount (n + 1) = (2 ^ (n + 1) + 1) * lagCount n := by
  have hpos := Nat.pow_pos (n := n + 1) (show 0 < 2 by decide)
  have hM : 4 ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  -- double count `lsum` over sets of the nonzero words they contain
  have key := lsum_swap (allBits (4 ^ (n + 1))) (4 ^ (n + 1))
    (fun l v => decide (IsLag (n + 1) l) && mem l v && decide (v ≠ 0))
  -- left side
  have hL : lsum (allBits (4 ^ (n + 1)))
      (fun l => cntR (4 ^ (n + 1)) (fun v => decide (IsLag (n + 1) l) && mem l v && decide (v ≠ 0))) =
      (2 ^ (n + 1) - 1) * lagCount (n + 1) := by
    unfold lagCount
    rw [← lsum_ite _ _ (fun l => cntR (4 ^ (n + 1)) (fun v => mem l v && decide (v ≠ 0)))
      (2 ^ (n + 1) - 1)]
    · congr 1; funext l
      cases hl : decide (IsLag (n + 1) l)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold cntR; rw [sumR_const]; simp
      · simp only [Bool.true_and, ↓reduceIte]
    · intro l _ hl
      simp only [decide_eq_true_eq] at hl
      have hc := card_lag (n + 1) l hl
      have h0 := lag_zero (n + 1) l hl
      unfold card at hc
      obtain ⟨M, hM'⟩ : ∃ M, 4 ^ (n + 1) = M + 1 := ⟨4 ^ (n + 1) - 1, by
        have := Nat.pow_pos (n := n + 1) (show 0 < 4 by decide); omega⟩
      rw [hM'] at hc ⊢
      rw [cntR_peel, h0] at hc
      simp only [ite_true] at hc
      omega
  -- right side
  have hR : sumR (4 ^ (n + 1)) (fun v => (allBits (4 ^ (n + 1))).countP
      (fun l => decide (IsLag (n + 1) l) && mem l v && decide (v ≠ 0))) =
      (4 ^ (n + 1) - 1) * lagCount n := by
    obtain ⟨M, hM'⟩ : ∃ M, 4 ^ (n + 1) = M + 1 := ⟨4 ^ (n + 1) - 1, by
      have := Nat.pow_pos (n := n + 1) (show 0 < 4 by decide); omega⟩
    have e : ∀ v, v < 4 ^ (n + 1) → (allBits (4 ^ (n + 1))).countP
        (fun l => decide (IsLag (n + 1) l) && mem l v && decide (v ≠ 0)) =
        if v = 0 then 0 else lagCount n := by
      intro v hv
      by_cases h0 : v = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [← count_word n v hv h0]
        congr 1; funext l; simp [h0]
    rw [sumR_congr _ _ _ e, hM']
    clear e
    have : ∀ K, sumR (K + 1) (fun v => if v = 0 then 0 else lagCount n) = K * lagCount n := by
      intro K
      induction K with
      | zero => simp [sumR]
      | succ K ih => rw [sumR, ih]; simp [Nat.succ_mul]
    rw [this]; simp
  rw [hL, hR] at key
  -- cancel `2^(n+1) − 1`
  have hfac : 4 ^ (n + 1) - 1 = (2 ^ (n + 1) - 1) * (2 ^ (n + 1) + 1) := by
    rw [hM]
    generalize 2 ^ (n + 1) = t at hpos ⊢
    rcases t with _ | t
    · omega
    · simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
      omega
  rw [hfac, Nat.mul_assoc] at key
  have hp : 0 < 2 ^ (n + 1) - 1 := by
    have : 2 ≤ 2 ^ (n + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  exact Nat.eq_of_mul_eq_mul_left hp key

theorem lag_count_zero : lagCount 0 = 1 := by decide

/-- `∏_{i=1}^{n} (2^i + 1)`. -/
def prodTerm : Nat → Nat
  | 0 => 1
  | n + 1 => prodTerm n * (2 ^ (n + 1) + 1)

/-- **The maximal commuting sets on `n` cells number `∏_{i=1}^{n} (2^i + 1)`.** -/
theorem lag_count (n : Nat) : lagCount n = prodTerm n := by
  induction n with
  | zero => exact lag_count_zero
  | succ n ih => rw [lag_count_succ, ih, prodTerm, Nat.mul_comm]

theorem small_counts : prodTerm 1 = 3 ∧ prodTerm 2 = 15 ∧ prodTerm 3 = 135 := by decide

end ObeliskV6.Bridges.LagrangianCount
