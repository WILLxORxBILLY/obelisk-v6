import ObeliskV6.Bridges.FlowShadow
import ObeliskV6.Bridges.FusionShadow
import ObeliskV6.Bridges.DefectShadow

/-!
# Join: only a permutation returns, on any number of readings

Lean core only, rational arithmetic. One law under the shadow modules. `Bridges.FlowShadow`,
`Bridges.FusionShadow`, `Bridges.DefectShadow` and `Bridges.UnitaryShadow` each take the stochastic
shadow `|V|²` of an operator (Barandes's `Γ = |Θ|²`, the stated choice of those modules) and show
that a process through it cannot be divided. Each does it with its own device: the `2 × 2` case
analysis of `FlowShadow.return_only_permutation`, the kernel vector of
`FusionShadow.no_return_of_kernel`, the equal columns of `DefectShadow`. Here the reason is one
statement on `n` readings, for every `n`.

**The return law** (`return_support`, `return_column`, `return_injective`). If stochastic tables
`G` and `K` on `n` readings have `K G = 1`, then:
* wherever `G j k > 0`, column `j` of `K` is the unit vector at `k` (`return_support`): the later
  table must send `j` back to `k` with certainty;
* every column of `G` is a unit vector: `G j k = 1` at one `j` and `0` elsewhere
  (`return_column`);
* two columns of `G` never share their `1` (`return_injective`).
So `G` is a permutation table. The proof is the support argument plus a pigeonhole on `n` columns
(core's `List.Nodup.length_le_of_subset`): if a column of `G` had two positive entries, the `n`
columns would need `n` distinct readings among `n − 1`.

**The consequences.**
* `no_return`: a stochastic table with one entry strictly between `0` and `1` is joined back to
  the identity by no stochastic table.
* `return_indivisible`: any process that passes such a table and later stands at the identity is
  indivisible. This is the one shape of every indivisibility result of the shadow modules that
  returns to the identity: the interior flow passing `−I`, whose shadow is the identity
  (`FlowShadow.interior_indivisible`); the character transform followed by its inverse
  (`FusionShadow.repS3_shadow_indivisible`, `tyKlein_shadow_indivisible`); the off-port readings of
  `UnitaryShadow` reaching the half turn.

**The instances.**
* `flow_return_only_permutation`: `FlowShadow.return_only_permutation` (`n = 2`) is the law's
  first column, read with `return_injective`.
* `repS3_no_return`, `tyKlein_no_return`: the character transforms of `Rep(S₃)` and `Rep(D₄)`
  have an entry strictly between `0` and `1` (`1/6`, `1/8`), so no stochastic table undoes them.
  This is a second proof of their indivisibility, with no kernel vector.
* `defect_no_return_three`, `defect_no_return_four`: the Kramers–Wannier shadow, the uniform
  table `1/2^N`, is undone by no stochastic table.

What the law isolates: a shadow process can return to the identity divisibly only through
permutation tables, that is, through operators whose shadow is a relabelling. The invertible
symmetries do this (`DefectShadow.eta_shadow_divides_three`, `FlowShadow.words_shadow_perm`);
anything that spreads one reading over two cannot.
-/

namespace ObeliskV6.Bridges.ShadowReturn

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics

/-! ## Sums of non-negative terms -/

theorem sum_nonneg (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    have := ih (fun i hi => h i (by omega)); have := h n (by omega); grind

theorem term_le_sum (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) (j : Nat) (hj : j < n) :
    f j ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hjn : j = n
    · subst hjn; have := sum_nonneg j f (fun i hi => h i (by omega)); grind
    · have := ih (fun i hi => h i (by omega)) (by omega); have := h n (by omega); grind

theorem sum_eq_zero_term (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i)
    (hs : sumTo n f = 0) (j : Nat) (hj : j < n) : f j = 0 := by
  have := term_le_sum n f h j hj; have := h j hj; grind

theorem sum_le_sum (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    have := ih (fun i hi => h i (by omega)); have := h n (by omega); grind

/-- A column of a stochastic table has a positive entry. -/
theorem exists_pos (n : Nat) (A : ChanceTable) (hA : Stochastic n A) (k : Nat) (hk : k < n) :
    ∃ j, j < n ∧ 0 < A j k := by
  refine Classical.byContradiction fun hn => ?_
  have hz : sumTo n (fun i => A i k) = 0 :=
    sumTo_zero n _ (fun i hi => by
      have := hA.1 i k hi hk
      have : ¬ 0 < A i k := fun hp => hn ⟨i, hi, hp⟩
      grind)
  have := hA.2 k hk; grind

/-- An entry of a stochastic table is at most `1`. -/
theorem entry_le_one (n : Nat) (A : ChanceTable) (hA : Stochastic n A) (i j : Nat) (hi : i < n)
    (hj : j < n) : A i j ≤ 1 := by
  have := term_le_sum n (fun i => A i j) (fun i hi => hA.1 i j hi hj) i hi
  have := hA.2 j hj; grind

/-- No `n` distinct readings fit among the readings other than `a`. -/
theorem pigeon (n : Nat) (m : Nat → Nat) (a : Nat) (ha : a < n)
    (hrange : ∀ k, k < n → m k < n ∧ m k ≠ a)
    (hinj : ∀ k k', k < n → k' < n → m k = m k' → k = k') : False := by
  have hnd : ((List.range n).map m).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro x y hx hy hxy he
    exact hxy (hinj x y (List.mem_range.1 hx) (List.mem_range.1 hy) he)
  have hsub : (List.range n).map m ⊆ (List.range n).erase a := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := hrange k (List.mem_range.1 hk)
    exact (List.mem_erase_of_ne this.2).2 (List.mem_range.2 this.1)
  have hl := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.2 ha), List.length_range] at hl
  omega

/-! ## The return law -/

section Return

variable (n : Nat) (G K : ChanceTable) (hG : Stochastic n G) (hK : Stochastic n K)
  (hJ : Joins n K G idT)
include hG hK hJ

/-- **The support.** If `K G = 1` and `G j k > 0`, column `j` of `K` is the unit vector at `k`. -/
theorem return_support (j k : Nat) (hj : j < n) (hk : k < n) (hp : 0 < G j k) :
    ∀ i, i < n → K i j = if i = k then 1 else 0 := by
  -- row `k`: `Σ_m K k m G m k = 1 = Σ_m G m k`, with `K k m ≤ 1`: so `K k m = 1` on the support
  have ekk := hJ k k hk hk
  simp only [tmul, idT, ite_true] at ekk
  have hsum := hG.2 k hk
  have hdiff : sumTo n (fun m => G m k - K k m * G m k) = 0 := by
    rw [← sumTo_sub]; grind
  have hnn : ∀ m, m < n → 0 ≤ G m k - K k m * G m k := fun m hm => by
    have := entry_le_one n K hK k m hk hm
    have := hG.1 m k hm hk
    have : 0 ≤ (1 - K k m) * G m k := Rat.mul_nonneg (by grind) this
    grind
  have hz := sum_eq_zero_term n _ hnn hdiff j hj
  have hKkj : K k j = 1 := by
    have : (1 - K k j) * G j k = 0 := by grind
    rcases Rat.mul_eq_zero.1 this with h | h
    · grind
    · grind
  -- column `j` of `K` sums to one and has `1` at `k`, so the rest is zero
  intro i hi
  by_cases hik : i = k
  · subst hik; simp [hKkj]
  · simp only [hik, ite_false]
    have hcol := hK.2 j hj
    have hrest : sumTo n (fun m => if m = k then 0 else K m j) = 0 := by
      have e : sumTo n (fun m => K m j) =
          sumTo n (fun m => if m = k then 0 else K m j) + K k j := by
        have h1 : sumTo n (fun m => K m j) - sumTo n (fun m => if m = k then 0 else K m j) =
            sumTo n (fun m => if m = k then K m j else 0) := by
          rw [sumTo_sub]; apply sumTo_congr; intro m _; by_cases h : m = k <;> simp [h]
        have h2 : sumTo n (fun m => if m = k then K m j else 0) = K k j := by
          rw [sumTo_single n k _ hk (fun m _ hne => by simp [hne])]; simp
        grind
      grind
    have := sum_eq_zero_term n _ (fun m hm => by
      by_cases h : m = k
      · simp [h]
      · simp only [h, ite_false]; exact hK.1 m j hm hj) hrest i hi
    simpa [hik] using this

/-- **Two columns never share a positive reading.** -/
theorem return_injective (j k k' : Nat) (hj : j < n) (hk : k < n) (hk' : k' < n)
    (hp : 0 < G j k) (hp' : 0 < G j k') : k = k' := by
  have a := return_support n G K hG hK hJ j k hj hk hp k hk
  have b := return_support n G K hG hK hJ j k' hj hk' hp' k hk
  simp only [ite_true] at a
  rw [a] at b
  by_cases h : k = k'
  · exact h
  · simp [h] at b

/-- **Every column of `G` has one positive reading.** -/
theorem return_unique (k : Nat) (hk : k < n) (j j' : Nat) (hj : j < n) (hj' : j' < n)
    (hp : 0 < G j k) (hp' : 0 < G j' k) : j = j' := by
  refine Classical.byContradiction fun hne => ?_
  -- choose a positive reading in every column, `j` in column `k`
  have hex := fun k (hk : k < n) => exists_pos n G hG k hk
  let pick : Nat → Nat := fun k' =>
    if k' = k then j else if h : k' < n then Classical.choose (hex k' h) else 0
  have pick_spec : ∀ k', k' < n → pick k' < n ∧ 0 < G (pick k') k' := by
    intro k' hk'
    by_cases h : k' = k
    · subst h; simp [pick, hj, hp]
    · simp only [pick, h, ite_false, hk', dite_true]
      exact Classical.choose_spec (hex k' hk')
  apply pigeon n pick j' hj'
  · intro k' hk'
    refine ⟨(pick_spec k' hk').1, fun he => ?_⟩
    -- reading `j'` is positive in column `k'` and in column `k`: so `k' = k`, then `pick k = j`
    have hpk := (pick_spec k' hk').2
    rw [he] at hpk
    have := return_injective n G K hG hK hJ j' k' k hj' hk' hk hpk hp'
    subst this
    simp [pick] at he
    exact hne he
  · intro x y hx hy hxy
    have px := (pick_spec x hx).2
    have py := (pick_spec y hy).2
    rw [hxy] at px
    exact return_injective n G K hG hK hJ (pick y) x y (pick_spec y hy).1 hx hy px py

/-- **Only a permutation returns.** Every column of `G` is a unit vector. -/
theorem return_column (k : Nat) (hk : k < n) :
    ∃ j, j < n ∧ G j k = 1 ∧ ∀ j', j' < n → j' ≠ j → G j' k = 0 := by
  obtain ⟨j, hj, hp⟩ := exists_pos n G hG k hk
  have hzero : ∀ j', j' < n → j' ≠ j → G j' k = 0 := by
    intro j' hj' hne
    have := hG.1 j' k hj' hk
    refine Classical.byContradiction fun hn => ?_
    exact hne (return_unique n G K hG hK hJ k hk j' j hj' hj (by grind) hp)
  refine ⟨j, hj, ?_, hzero⟩
  have := hG.2 k hk
  rw [sumTo_single n j _ hj hzero] at this
  exact this

end Return

/-! ## The consequences -/

/-- **A spread table has no stochastic return.** -/
theorem no_return (n : Nat) (G : ChanceTable) (hG : Stochastic n G) (j k : Nat) (hj : j < n)
    (hk : k < n) (h0 : 0 < G j k) (h1 : G j k < 1) : ¬ DividesFrom n G idT := by
  rintro ⟨K, hK, hJ⟩
  obtain ⟨j₀, hj₀, h₁, hz⟩ := return_column n G K hG hK hJ k hk
  by_cases h : j = j₀
  · subst h; grind
  · have := hz j hj h; grind

/-- **A process through a spread table that returns to the identity is indivisible.** -/
theorem return_indivisible {τ : Type} [LE τ] (n : Nat) (Γ : τ → ChanceTable) (s t : τ)
    (hst : s ≤ t) (hG : Stochastic n (Γ s)) (hret : TEq n (Γ t) idT) (j k : Nat) (hj : j < n)
    (hk : k < n) (h0 : 0 < Γ s j k) (h1 : Γ s j k < 1) : Indivisible n Γ := by
  intro hd
  obtain ⟨K, hK, hJ⟩ := hd s t hst
  apply no_return n (Γ s) hG j k hj hk h0 h1
  exact ⟨K, hK, fun i l hi hl => by rw [← hret i l hi hl]; exact hJ i l hi hl⟩

/-! ## The instances -/

/-- `FlowShadow.return_only_permutation`, from the law at `n = 2`. -/
theorem flow_return_only_permutation (G : ChanceTable) (hG : Stochastic 2 G)
    (h : DividesFrom 2 G idT) : (G 0 0 = 1 ∧ G 0 1 = 0) ∨ (G 0 0 = 0 ∧ G 0 1 = 1) := by
  obtain ⟨K, hK, hJ⟩ := h
  obtain ⟨j, hj, h1, hz⟩ := return_column 2 G K hG hK hJ 0 (by omega)
  obtain ⟨j', hj', h1', hz'⟩ := return_column 2 G K hG hK hJ 1 (by omega)
  have hne : j ≠ j' := fun e => by
    subst e
    have := return_injective 2 G K hG hK hJ j 0 1 hj (by omega) (by omega) (by grind) (by grind)
    omega
  have hcases : ∀ x, x < 2 → x = 0 ∨ x = 1 := fun x hx => by omega
  rcases hcases j hj with rfl | rfl
  · left; refine ⟨h1, hz' 0 (by omega) (by omega)⟩
  · right
    refine ⟨hz 0 (by omega) (by omega), ?_⟩
    rcases hcases j' hj' with rfl | rfl
    · exact h1'
    · omega

/-- The character transform of `Rep(S₃)` is undone by no stochastic table. -/
theorem repS3_no_return : ¬ DividesFrom 3 (FusionShadow.shadow 3 FusionShadow.repS3Chi) idT :=
  no_return 3 _ FusionShadow.repS3_shadow_stochastic 0 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel)

/-- The character transform of `Rep(D₄)` is undone by no stochastic table. -/
theorem tyKlein_no_return :
    ¬ DividesFrom 5 (FusionShadow.shadow 5 FusionShadow.tyKleinChi) idT :=
  no_return 5 _ FusionShadow.tyKlein_shadow_stochastic 0 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel)

/-- The Kramers–Wannier shadow on three sites, the uniform table, is undone by no stochastic
table. -/
theorem defect_no_return_three : ¬ DividesFrom 8 (DefectShadow.shadow 3) idT :=
  no_return 8 _ DefectShadow.shadow_stochastic_three 0 0 (by omega) (by omega)
    (by rw [DefectShadow.shadow_uniform_three 0 0 (by omega) (by omega)]; decide +kernel)
    (by rw [DefectShadow.shadow_uniform_three 0 0 (by omega) (by omega)]; decide +kernel)

/-- The same on four sites. -/
theorem defect_no_return_four : ¬ DividesFrom 16 (DefectShadow.shadow 4) idT :=
  no_return 16 _ DefectShadow.shadow_stochastic_four 0 0 (by omega) (by omega)
    (by rw [DefectShadow.shadow_uniform_four 0 0 (by omega) (by omega)]; decide +kernel)
    (by rw [DefectShadow.shadow_uniform_four 0 0 (by omega) (by omega)]; decide +kernel)

end ObeliskV6.Bridges.ShadowReturn
