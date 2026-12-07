import Obelisk.Research

/-!
# F8 = Wave 3 finalist C11: composing readings across windows

Status: PROPOSED research results. **Nothing here is Obelisk theory.** Every condition that no
ruling supplies is a hypothesis of the theorem that uses it, and is labelled ADDED in the dossier
`deep-pass/W3/C11.md`. No existing file is changed. No axiom is declared.

Contents.
1. The local Cauchy equation on a range `[−R, R]`: additive there and monotone there ⇔ linear there
   (`locAdd_iff_linear`). This closes the W1/W2 target `additive_on_container_iff`.
2. Four ways of asking readings to compose inside a container of room `R` (chain additivity over
   records, net zero over every cycle whatever the cuts, return neutrality, additivity) are one
   condition, and it holds exactly for `n x = x / K` on `[−R, R]`.
   * Under A11 as approved (on all of ℝ) the scale is forced to satisfy `K > R` **strictly**
     (`compose_tfae`), every such `K` is realized (`exists_extension`), and no composing reading
     ever reaches ±1 inside the container (`composing_never_full`).
   * `K = R` (the full scale) is never the restriction of an admissible normalization
     (`no_saturated_extension`); Will's cylinder candidate is exactly this boundary case
     (`cylinder_not_admissible`), and it is the unique saturated composing reading once A11 is read
     on the range only (`cylinder_unique`).
3. The n-sum (L3 glue rule) and its algebra; no admissible n makes it ordinary addition.
4. The verdict class glues; two chained windows glue into a window (A4) iff their classes agree;
   given reading pieces, the whole is a reading iff its own L2 is known positive (L2 is the only
   datum that does not glue).
5. L2 betweenness (ADDED): the V bracket, mean-type values satisfy it, reach-type values can fail.
6. Models: a chained triple of readings that composes under a linear n and not under a curved n,
   and a cycle whose net L3 under a curved n depends on the cuts.
-/

namespace Obelisk.Deep.F8

open Obelisk Set Real MeasureTheory

noncomputable section

/-! ## 1. The local Cauchy equation on `[−R, R]` -/

/-- Additivity on `[−R, R]`, asked only of pairs whose sum stays in range. -/
def LocAdd (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b, a ∈ Icc (-R) R → b ∈ Icc (-R) R → a + b ∈ Icc (-R) R → f (a + b) = f a + f b

namespace LocAdd

variable {R : ℝ} {f : ℝ → ℝ}

theorem map_zero (hR : 0 ≤ R) (h : LocAdd R f) : f 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  have := h 0 0 h0 h0 (by rw [add_zero]; exact h0)
  rw [add_zero] at this
  linarith

theorem map_neg (hR : 0 ≤ R) (h : LocAdd R f) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    f (-x) = -f x := by
  have hnx : -x ∈ Icc (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h0 : x + -x ∈ Icc (-R) R := by rw [add_neg_cancel]; exact ⟨by linarith, hR⟩
  have := h x (-x) hx hnx h0
  rw [add_neg_cancel, h.map_zero hR] at this
  linarith

theorem map_nat_mul (hR : 0 ≤ R) (h : LocAdd R f) :
    ∀ j : ℕ, ∀ y, 0 ≤ y → (j : ℝ) * y ≤ R → f (j * y) = j * f y := by
  intro j
  induction j with
  | zero => intro y _ _; simp [h.map_zero hR]
  | succ j ih =>
    intro y hy hjy
    push_cast at hjy ⊢
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjy0 : 0 ≤ (j : ℝ) * y := mul_nonneg hj0 hy
    have e : ((j : ℝ) + 1) * y = j * y + y := by ring
    have hsum : (j : ℝ) * y + y ≤ R := by rw [← e]; exact hjy
    have h1 : (j : ℝ) * y ≤ R := by linarith
    rw [e, h (j * y) y ⟨by linarith, h1⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, hsum⟩,
      ih y hy h1]
    ring

theorem map_frac (hR : 0 < R) (h : LocAdd R f) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    f (j * (R / m)) = j * f R / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hy : 0 ≤ R / m := div_nonneg hR.le hm'.le
  have e : (m : ℝ) * (R / m) = R := by field_simp
  have hfull := h.map_nat_mul hR.le m (R / m) hy (by rw [e])
  rw [e] at hfull
  have hjR : (j : ℝ) * (R / m) ≤ R := by
    have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
    calc (j : ℝ) * (R / m) ≤ m * (R / m) := mul_le_mul_of_nonneg_right hjm hy
      _ = R := e
  rw [h.map_nat_mul hR.le j (R / m) hy hjR, hfull, eq_div_iff hm'.ne']
  ring

/-- The squeeze: on `[0, R]`, `f` is within `f R / m` of the line through 0 and `(R, f R)`. -/
theorem squeeze (hR : 0 < R) (h : LocAdd R f) (hmono : MonotoneOn f (Icc (-R) R))
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) {m : ℕ} (hm : 0 < m) :
    |f x - x / R * f R| ≤ f R / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hRmem : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hxmem : x ∈ Icc (-R) R := ⟨by linarith, hxR⟩
  have hfR : 0 ≤ f R := by
    have := hmono h0mem hRmem hR.le
    rwa [h.map_zero hR.le] at this
  have hq : 0 ≤ (m : ℝ) * x / R := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(m : ℝ) * x / R⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ m * x / R := by rw [hk]; exact Nat.floor_le hq
  have hk2 : (m : ℝ) * x / R < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ hR] at hk1
  rw [div_lt_iff₀ hR] at hk2
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by
      by_contra hc
      have hc' : (m : ℝ) < k := not_le.mp hc
      have p1 := mul_le_mul_of_nonneg_left hxR hm'.le
      have p2 := mul_lt_mul_of_pos_right hc' hR
      linarith
    exact_mod_cast this
  have hy : 0 ≤ R / m := div_nonneg hR.le hm'.le
  have hlo : (k : ℝ) * (R / m) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hm']; linarith
  have hlo0 : 0 ≤ (k : ℝ) * (R / m) := mul_nonneg (Nat.cast_nonneg k) hy
  have flo := h.map_frac hR hm hkm
  have mlo := hmono ⟨by linarith, by linarith⟩ hxmem hlo
  rw [flo] at mlo
  have plo : (k : ℝ) * f R / m ≤ x / R * f R := by
    have : (k : ℝ) / m ≤ x / R := by rw [div_le_div_iff₀ hm' hR]; linarith
    calc (k : ℝ) * f R / m = (k / m) * f R := by ring
      _ ≤ x / R * f R := mul_le_mul_of_nonneg_right this hfR
  rcases lt_or_eq_of_le hkm with hlt | heq
  · have hk1m : k + 1 ≤ m := hlt
    have hhi : x ≤ ((k + 1 : ℕ) : ℝ) * (R / m) := by
      push_cast; rw [← mul_div_assoc, le_div_iff₀ hm']; linarith
    have hhiR : ((k + 1 : ℕ) : ℝ) * (R / m) ≤ R := by
      have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk1m
      calc ((k + 1 : ℕ) : ℝ) * (R / m) ≤ m * (R / m) := mul_le_mul_of_nonneg_right this hy
        _ = R := by field_simp
    have fhi := h.map_frac hR hm hk1m
    have mhi := hmono hxmem ⟨by linarith, hhiR⟩ hhi
    rw [fhi] at mhi
    push_cast at mhi
    have phi : x / R * f R ≤ ((k : ℝ) + 1) * f R / m := by
      have : x / R ≤ ((k : ℝ) + 1) / m := by rw [div_le_div_iff₀ hR hm']; linarith
      calc x / R * f R ≤ ((k : ℝ) + 1) / m * f R := mul_le_mul_of_nonneg_right this hfR
        _ = ((k : ℝ) + 1) * f R / m := by ring
    have e : ((k : ℝ) + 1) * f R / m = (k : ℝ) * f R / m + f R / m := by ring
    rw [abs_le]; constructor <;> linarith
  · have hxeq : x = R := by
      have h3 : (m : ℝ) * R ≤ m * x := by rw [heq] at hk1; linarith
      have : R ≤ x := le_of_mul_le_mul_left h3 hm'
      linarith
    rw [hxeq, div_self hR.ne', one_mul, sub_self, abs_zero]
    exact div_nonneg hfR hm'.le

theorem eq_linear_nonneg (hR : 0 < R) (h : LocAdd R f) (hmono : MonotoneOn f (Icc (-R) R))
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) : f x = f R / R * x := by
  have hfR : 0 ≤ f R := by
    have := hmono (⟨by linarith, hR.le⟩ : (0 : ℝ) ∈ Icc (-R) R)
      (⟨by linarith, le_rfl⟩ : R ∈ Icc (-R) R) hR.le
    rwa [h.map_zero hR.le] at this
  have e : f R / R * x = x / R * f R := by ring
  rw [e]
  by_contra hne
  have hpos : 0 < |f x - x / R * f R| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (f R / |f x - x / R * f R|)
  have hm' : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hfR hpos.le) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have key := h.squeeze hR hmono hx0 hxR hm0
  rw [div_lt_iff₀ hpos] at hm
  rw [le_div_iff₀ hm'] at key
  linarith

end LocAdd

/-- **Monotone local Cauchy (the W1/W2 target `additive_on_container_iff`, now proved).**
A function strictly increasing on `[−R, R]` is additive there (for pairs whose sum stays in range)
exactly when it is a positive multiple of the identity there. -/
theorem locAdd_iff_linear {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Icc (-R) R)) :
    LocAdd R f ↔ ∃ c > 0, ∀ x ∈ Icc (-R) R, f x = c * x := by
  constructor
  · intro h
    have hm := hmono.monotoneOn
    have h0mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
    have hRmem : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
    refine ⟨f R / R, ?_, ?_⟩
    · have := hmono h0mem hRmem hR
      rw [h.map_zero hR.le] at this
      exact div_pos this hR
    · intro x hx
      rcases le_total 0 x with h0 | h0
      · exact h.eq_linear_nonneg hR hm h0 hx.2
      · have := h.eq_linear_nonneg hR hm (x := -x) (by linarith) (by linarith [hx.1])
        rw [h.map_neg hR.le hx] at this
        have e : f R / R * -x = -(f R / R * x) := by ring
        rw [e] at this
        linarith
  · rintro ⟨c, -, hc⟩ a b ha hb hab
    rw [hc a ha, hc b hb, hc (a + b) hab]; ring

/-! ## 2. Four ways of asking readings to compose, and the forced scale -/

/-- Return neutrality on `[−R, R]` (W1 L03-c): lists of changes within range that sum to zero
read L3 values that sum to zero. ADDED as a property asked of readings. -/
def ReturnNeutralOn (R : ℝ) (n : ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, (∀ x ∈ l, |x| ≤ R) → l.sum = 0 → (l.map n).sum = 0

/-- Composition over chains of records inside a container whose gaps range over `[0, R]`:
the reading of `(t₀, t₂]` is the sum of the readings of `(t₀, t₁]` and `(t₁, t₂]`. ADDED. -/
def ChainAdditive (R : ℝ) (n : ℝ → ℝ) : Prop :=
  ∀ g₀ g₁ g₂, g₀ ∈ Icc 0 R → g₁ ∈ Icc 0 R → g₂ ∈ Icc 0 R →
    n (g₀ - g₂) = n (g₀ - g₁) + n (g₁ - g₂)

/-- Cycle neutrality: every record trajectory inside the container that returns to its starting
gap reads net zero over its windows, whatever the cuts. ADDED. -/
def CycleNeutral (R : ℝ) (n : ℝ → ℝ) : Prop :=
  ∀ (g : ℕ → ℝ) (k : ℕ), (∀ i, g i ∈ Icc 0 R) → g k = g 0 →
    ∑ i ∈ Finset.range k, n (g i - g (i + 1)) = 0

/-- The linear form with scale `K` on the range `[−R, R]`. -/
def LinearOn (R K : ℝ) (n : ℝ → ℝ) : Prop := ∀ x, |x| ≤ R → n x = x / K

theorem abs_sub_le_of_mem {R a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) : |a - b| ≤ R := by
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Under a linear form, the readings of any chain of records inside the container sum to the
reading of the whole run, whatever the cuts. -/
theorem chain_compose {R K : ℝ} {n : ℝ → ℝ} (hn : LinearOn R K n) (g : ℕ → ℝ)
    (hg : ∀ i, g i ∈ Icc 0 R) (k : ℕ) :
    ∑ i ∈ Finset.range k, n (g i - g (i + 1)) = n (g 0 - g k) := by
  rw [Finset.sum_congr rfl (fun i _ => hn _ (abs_sub_le_of_mem (hg i) (hg (i + 1)))),
    ← Finset.sum_div, Finset.sum_range_sub', hn _ (abs_sub_le_of_mem (hg 0) (hg k))]

theorem locAdd_of_linear {R K : ℝ} {n : ℝ → ℝ} (hn : LinearOn R K n) : LocAdd R n := by
  intro a b ha hb hab
  rw [hn a (abs_le.mpr ⟨ha.1, ha.2⟩), hn b (abs_le.mpr ⟨hb.1, hb.2⟩),
    hn (a + b) (abs_le.mpr ⟨hab.1, hab.2⟩), add_div]

theorem chainAdditive_of_locAdd {R : ℝ} {n : ℝ → ℝ} (h : LocAdd R n) : ChainAdditive R n := by
  intro g₀ g₁ g₂ h₀ h₁ h₂
  have e : g₀ - g₂ = (g₀ - g₁) + (g₁ - g₂) := by ring
  rw [e]
  exact h _ _ (abs_le.mp (abs_sub_le_of_mem h₀ h₁)) (abs_le.mp (abs_sub_le_of_mem h₁ h₂))
    (by rw [← e]; exact abs_le.mp (abs_sub_le_of_mem h₀ h₂))

/-- Every admissible pair of changes is realized by three gap values inside the container. -/
theorem locAdd_of_chainAdditive {R : ℝ} (hR : 0 ≤ R) {n : ℝ → ℝ} (h : ChainAdditive R n) :
    LocAdd R n := by
  intro a b ha hb hab
  obtain ⟨g₂, hg⟩ : ∃ g : ℝ, g = max 0 (max (-b) (-(a + b))) := ⟨_, rfl⟩
  have l0 : 0 ≤ g₂ := by rw [hg]; exact le_max_left _ _
  have l1 : -b ≤ g₂ := by rw [hg]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have l2 : -(a + b) ≤ g₂ := by rw [hg]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have u : ∀ c, 0 ≤ c → -b ≤ c → -(a + b) ≤ c → g₂ ≤ c := fun c h0 h1 h2 => by
    rw [hg]; exact max_le h0 (max_le h1 h2)
  have u0 : g₂ ≤ R := u R hR (by linarith [hb.1]) (by linarith [hab.1])
  have u1 : g₂ ≤ R - b := u (R - b) (by linarith [hb.2]) (by linarith) (by linarith [ha.1])
  have u2 : g₂ ≤ R - (a + b) := u _ (by linarith [hab.2]) (by linarith [ha.2]) (by linarith)
  have := h (g₂ + (a + b)) (g₂ + b) g₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨l0, u0⟩
  have e1 : g₂ + (a + b) - g₂ = a + b := by ring
  have e2 : g₂ + (a + b) - (g₂ + b) = a := by ring
  have e3 : g₂ + b - g₂ = b := by ring
  rw [e1, e2, e3] at this
  exact this

theorem cycleNeutral_of_linear {R K : ℝ} {n : ℝ → ℝ} (hn : LinearOn R K n) (hR : 0 ≤ R) :
    CycleNeutral R n := by
  intro g k hg hk
  rw [chain_compose hn g hg k, hk, sub_self, hn 0 (by rw [abs_zero]; exact hR), zero_div]

theorem chainAdditive_of_cycleNeutral {R : ℝ} {n : ℝ → ℝ} (h : CycleNeutral R n) :
    ChainAdditive R n := by
  intro g₀ g₁ g₂ h₀ h₁ h₂
  obtain ⟨c3, hc3⟩ : ∃ c : ℕ → ℝ, c = fun i => if i = 1 then g₁ else if i = 2 then g₂ else g₀ :=
    ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℕ → ℝ, c = fun i => if i = 1 then g₂ else g₀ := ⟨_, rfl⟩
  have m3 : ∀ i, c3 i ∈ Icc 0 R := by
    intro i; rw [hc3]; dsimp only; split_ifs <;> assumption
  have m2 : ∀ i, c2 i ∈ Icc 0 R := by
    intro i; rw [hc2]; dsimp only; split_ifs <;> assumption
  have e3 := h c3 3 m3 (by rw [hc3]; simp)
  have e2 := h c2 2 m2 (by rw [hc2]; simp)
  rw [hc3] at e3
  rw [hc2] at e2
  simp [Finset.sum_range_succ] at e3 e2
  linarith

theorem locAdd_of_returnNeutralOn {R : ℝ} {n : ℝ → ℝ} (h : ReturnNeutralOn R n) :
    LocAdd R n := by
  intro a b ha hb hab
  have ha' : |a| ≤ R := abs_le.mpr ⟨ha.1, ha.2⟩
  have hb' : |b| ≤ R := abs_le.mpr ⟨hb.1, hb.2⟩
  have hab' : |a + b| ≤ R := abs_le.mpr ⟨hab.1, hab.2⟩
  have hnab : |-(a + b)| ≤ R := by rw [abs_neg]; exact hab'
  have h3 := h [a, b, -(a + b)] (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnab
    · simp at hx) (by simp only [List.sum_cons, List.sum_nil]; ring)
  have h2 := h [a + b, -(a + b)] (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnab
    · simp at hx) (by simp only [List.sum_cons, List.sum_nil]; ring)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2 h3
  linarith

theorem returnNeutralOn_of_linear {R K : ℝ} {n : ℝ → ℝ} (hn : LinearOn R K n) :
    ReturnNeutralOn R n := by
  intro l hl hs
  have : l.map n = l.map (fun x => x / K) := List.map_congr_left (fun x hx => hn x (hl x hx))
  have hsum : ∀ l' : List ℝ, (l'.map (fun x => x / K)).sum = l'.sum / K := by
    intro l'
    induction l' with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [this, hsum l, hs, zero_div]

/-- For any function strictly increasing on the range with `n R ≤ 1`: additive on the range ⇔
linear there with a scale `K ≥ R`. -/
theorem locAdd_iff_scale {R : ℝ} (hR : 0 < R) {n : ℝ → ℝ}
    (hmono : StrictMonoOn n (Icc (-R) R)) (hb : n R ≤ 1) :
    LocAdd R n ↔ ∃ K, R ≤ K ∧ LinearOn R K n := by
  constructor
  · intro h
    obtain ⟨c, hc0, hc⟩ := (locAdd_iff_linear hR hmono).mp h
    refine ⟨1 / c, ?_, ?_⟩
    · have := hc R ⟨by linarith, le_rfl⟩
      rw [this] at hb
      rw [le_div_iff₀ hc0]; linarith [mul_comm c R]
    · intro x hx
      rw [hc x (abs_le.mp hx), one_div, div_inv_eq_mul]; ring
  · rintro ⟨K, -, hK⟩
    exact locAdd_of_linear hK

/-- **The full-scale linear form is never admissible.** No normalization meeting A11 on all of ℝ
equals `x / R` on `[−R, R]`: it would reach 1 at `R` and exceed 1 beyond. -/
theorem no_saturated_extension {R : ℝ} (hR : 0 < R) (n : Normalization) :
    ¬ LinearOn R R n.toFun := by
  intro h
  have h1 : n.toFun R = 1 := by rw [h R (by rw [abs_of_pos hR])]; exact div_self hR.ne'
  have h2 := n.strictMono (show R < R + 1 by linarith)
  have h3 := (n.bounded (R + 1)).2
  linarith

/-! ### A bounded strictly increasing squash, and the extension for every `K > R` -/

/-- `x / (1 + |x|)`: an admissible normalization (used as the curved example). -/
def squash (x : ℝ) : ℝ := x / (1 + |x|)

theorem squash_zero : squash 0 = 0 := by simp [squash]

theorem squash_strictMono : StrictMono squash := by
  intro a b hab
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  unfold squash
  rw [div_lt_div_iff₀ ha hb]
  rcases le_total 0 a with h0a | ha0 <;> rcases le_total 0 b with h0b | hb0
  · rw [abs_of_nonneg h0a, abs_of_nonneg h0b]; nlinarith
  · linarith
  · rw [abs_of_nonpos ha0, abs_of_nonneg h0b]; nlinarith
  · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]; nlinarith

theorem squash_abs_lt (x : ℝ) : |squash x| < 1 := by
  have h : 0 < 1 + |x| := by positivity
  unfold squash
  rw [abs_div, abs_of_pos h, div_lt_one h]
  linarith

/-- The curved example as a `Normalization` (A11 on all of ℝ). -/
def squashN : Normalization where
  toFun := squash
  map_zero := squash_zero
  strictMono := squash_strictMono
  bounded := fun x => by
    have := abs_lt.mp (squash_abs_lt x); exact ⟨this.1.le, this.2.le⟩

/-- Projection of a change onto the range `[−R, R]`. -/
def clamp (R x : ℝ) : ℝ := max (-R) (min x R)

theorem clamp_mono (R : ℝ) : Monotone (clamp R) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp_of_abs_le {R x : ℝ} (h : |x| ≤ R) : clamp R x = x := by
  rw [abs_le] at h
  unfold clamp
  rw [min_eq_left h.2, max_eq_right h.1]

theorem clamp_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : -R ≤ clamp R x ∧ clamp R x ≤ R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem sub_clamp_mono (R : ℝ) : Monotone (fun x => x - clamp R x) := by
  intro a b hab
  simp only [clamp, max_def, min_def]
  split_ifs <;> linarith

/-- **Every sub-saturated scale is admissible.** For every `K > R > 0` there is a normalization
meeting A11 on all of ℝ that equals `x / K` on `[−R, R]`. -/
theorem exists_extension {R K : ℝ} (hR : 0 < R) (hRK : R < K) :
    ∃ n : Normalization, LinearOn R K n.toFun := by
  have hK : 0 < K := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / K := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcR : c * R < 1 := by rw [hc, one_div_mul_eq_div, div_lt_one hK]; exact hRK
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - c * R := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => c * clamp R x + ε * squash (x - clamp R x) :=
    ⟨_, rfl⟩
  have F0 : F 0 = 0 := by
    have h0 : |(0 : ℝ)| ≤ R := by rw [abs_zero]; exact hR.le
    simp only [hF, clamp_of_abs_le h0, sub_self, squash_zero, mul_zero, add_zero]
  have Fmono : StrictMono F := by
    intro a b hab
    have hcl := clamp_mono R hab.le
    have hv := sub_clamp_mono R hab.le
    simp only [hF]
    rcases lt_or_eq_of_le hcl with hlt | heq
    · have p1 := mul_lt_mul_of_pos_left hlt hc0
      have p2 := mul_le_mul_of_nonneg_left (squash_strictMono.monotone hv) hε0.le
      linarith
    · have hv' : a - clamp R a < b - clamp R b := by rw [heq]; linarith
      have p2 := mul_lt_mul_of_pos_left (squash_strictMono hv') hε0
      have e1 : c * clamp R a = c * clamp R b := by rw [heq]
      linarith
  have Fbdd : ∀ x, -1 ≤ F x ∧ F x ≤ 1 := by
    intro x
    obtain ⟨l, u⟩ := clamp_mem hR.le x
    have hs := abs_lt.mp (squash_abs_lt (x - clamp R x))
    have p1 := mul_le_mul_of_nonneg_left u hc0.le
    have p2 := mul_le_mul_of_nonneg_left l hc0.le
    have p3 := mul_le_mul_of_nonneg_left hs.2.le hε0.le
    have p4 := mul_le_mul_of_nonneg_left hs.1.le hε0.le
    simp only [hF]
    constructor <;> nlinarith
  refine ⟨⟨F, F0, Fmono, Fbdd⟩, ?_⟩
  intro x hx
  show F x = x / K
  simp only [hF, clamp_of_abs_le hx, sub_self, squash_zero, mul_zero, add_zero]
  rw [hc]; ring

/-- **Main theorem (C11).** For an admissible normalization (A11 on all of ℝ) and a container of
room `R > 0`, four ways of asking readings to compose are one condition, and it holds exactly
for the linear form `x / K` on `[−R, R]` with `K > R` strictly. -/
theorem compose_tfae {R : ℝ} (hR : 0 < R) (n : Normalization) :
    (ChainAdditive R n.toFun ↔ LocAdd R n.toFun) ∧
    (CycleNeutral R n.toFun ↔ LocAdd R n.toFun) ∧
    (ReturnNeutralOn R n.toFun ↔ LocAdd R n.toFun) ∧
    (LocAdd R n.toFun ↔ ∃ K, R < K ∧ LinearOn R K n.toFun) := by
  have hmono : StrictMonoOn n.toFun (Icc (-R) R) := n.strictMono.strictMonoOn _
  have hscale := locAdd_iff_scale hR hmono (n.bounded R).2
  have last : LocAdd R n.toFun ↔ ∃ K, R < K ∧ LinearOn R K n.toFun := by
    constructor
    · intro h
      obtain ⟨K, hRK, hK⟩ := hscale.mp h
      refine ⟨K, lt_of_le_of_ne hRK ?_, hK⟩
      intro e
      subst e
      exact no_saturated_extension hR n hK
    · rintro ⟨K, hRK, hK⟩
      exact hscale.mpr ⟨K, hRK.le, hK⟩
  refine ⟨⟨locAdd_of_chainAdditive hR.le, chainAdditive_of_locAdd⟩, ⟨?_, ?_⟩,
    ⟨locAdd_of_returnNeutralOn, ?_⟩, last⟩
  · intro h; exact locAdd_of_chainAdditive hR.le (chainAdditive_of_cycleNeutral h)
  · intro h
    obtain ⟨K, -, hK⟩ := last.mp h
    exact cycleNeutral_of_linear hK hR.le
  · intro h
    obtain ⟨K, -, hK⟩ := last.mp h
    exact returnNeutralOn_of_linear hK

/-- The price of composing under A11 as approved: no reading inside the container reaches ±1. -/
theorem composing_never_full {R K : ℝ} (hR : 0 < R) (hRK : R < K) {n : ℝ → ℝ}
    (hn : LinearOn R K n) : ∀ x, |x| ≤ R → |n x| < 1 := by
  intro x hx
  have hK : 0 < K := by linarith
  rw [hn x hx, abs_div, abs_of_pos hK, div_lt_one hK]
  linarith

/-! ### A11 read on the range only (ADDED, full-scale form) and the cylinder -/

/-- A normalization whose A11 conditions are read on the container's range only (ADDED). -/
structure RangeNorm (R : ℝ) where
  toFun : ℝ → ℝ
  map_zero : toFun 0 = 0
  strictMonoOn : StrictMonoOn toFun (Icc (-R) R)
  bounded : ∀ x ∈ Icc (-R) R, -1 ≤ toFun x ∧ toFun x ≤ 1

theorem rangeNorm_compose_iff {R : ℝ} (hR : 0 < R) (n : RangeNorm R) :
    LocAdd R n.toFun ↔ ∃ K, R ≤ K ∧ LinearOn R K n.toFun :=
  locAdd_iff_scale hR n.strictMonoOn (n.bounded R ⟨by linarith, le_rfl⟩).2

/-- Saturation (`n R = 1`, full closure of the room reads 1) picks `K = R`. -/
theorem saturated_iff {R K : ℝ} (hR : 0 < R) (hRK : R ≤ K) {n : ℝ → ℝ} (hn : LinearOn R K n) :
    n R = 1 ↔ K = R := by
  have hK : 0 < K := by linarith
  rw [hn R (by rw [abs_of_pos hR]), div_eq_one_iff_eq hK.ne']
  exact eq_comm

/-- Will's cylinder candidate meets A11 on the room. -/
def cylinderRange : RangeNorm (2 * π / 3) where
  toFun := cylinderNorm
  map_zero := cylinderNorm_props.1
  strictMonoOn := cylinderNorm_props.2.1.strictMonoOn _
  bounded := fun x hx => cylinderNorm_props.2.2 x (abs_le.mpr ⟨hx.1, hx.2⟩)

/-- The cylinder candidate composes over every chain of records inside the cylinder. -/
theorem cylinder_composes : LinearOn (2 * π / 3) (2 * π / 3) cylinderNorm := fun _ _ => rfl

/-- **Uniqueness.** With A11 read on the room only, the cylinder candidate is the only composing
reading that is saturated (full closure of the room reads exactly 1). -/
theorem cylinder_unique (n : RangeNorm (2 * π / 3)) (h : LocAdd (2 * π / 3) n.toFun)
    (hsat : n.toFun (2 * π / 3) = 1) :
    ∀ x, |x| ≤ 2 * π / 3 → n.toFun x = cylinderNorm x := by
  have hR : (0 : ℝ) < 2 * π / 3 := by positivity
  obtain ⟨K, hRK, hK⟩ := (rangeNorm_compose_iff hR n).mp h
  have hKR := (saturated_iff hR hRK hK).mp hsat
  intro x hx
  rw [hK x hx, hKR]
  rfl

/-- **The cylinder is a boundary case.** It is not the restriction of any normalization meeting
A11 on all of ℝ (so T10's wording, "on gaps within the cylinder", is exact and cannot be widened). -/
theorem cylinder_not_admissible :
    ¬ ∃ n : Normalization, ∀ x, |x| ≤ 2 * π / 3 → n.toFun x = cylinderNorm x := by
  rintro ⟨n, hn⟩
  exact no_saturated_extension (by positivity) n hn

/-- A container: any region of finite volume holding a state space bounds its gap by the room
`vol K − π/3`; with T9 every recorded gap lies in `[0, R]`. -/
theorem gap_mem_container (K : Set Point) (hK : volume K ≠ ⊤) (S : StateSpace)
    (h : S.carrier ⊆ K) : S.residualVolume ∈ Icc 0 ((volume K).toReal - π / 3) := by
  refine ⟨S.residualVolume_eq.2, ?_⟩
  have hmono : volume S.carrier ≤ volume K := measure_mono h
  have := ENNReal.toReal_mono hK hmono
  unfold StateSpace.residualVolume; linarith

/-! ## 3. The n-sum: how L3 glues for every admissible n -/

/-- The n-sum: undo n on each part, add, apply n again. -/
def nsum (n : Normalization) (x y : ℝ) : ℝ :=
  n.toFun (Function.invFun n.toFun x + Function.invFun n.toFun y)

theorem nsum_apply (n : Normalization) (a b : ℝ) :
    nsum n (n.toFun a) (n.toFun b) = n.toFun (a + b) := by
  unfold nsum
  rw [Function.leftInverse_invFun n.strictMono.injective a,
    Function.leftInverse_invFun n.strictMono.injective b]

theorem nsum_comm (n : Normalization) (x y : ℝ) : nsum n x y = nsum n y x := by
  unfold nsum; rw [add_comm]

theorem nsum_assoc (n : Normalization) (a b c : ℝ) :
    nsum n (nsum n (n.toFun a) (n.toFun b)) (n.toFun c) =
      nsum n (n.toFun a) (nsum n (n.toFun b) (n.toFun c)) := by
  rw [nsum_apply, nsum_apply, nsum_apply, nsum_apply, add_assoc]

theorem nsum_zero (n : Normalization) (a : ℝ) : nsum n (n.toFun a) 0 = n.toFun a := by
  have h := nsum_apply n a 0
  rw [n.map_zero, add_zero] at h
  exact h

/-- No admissible normalization is additive (W1 `no_additive_normalization`, restated). -/
theorem no_additive (n : Normalization) : ¬ ∀ a b, n.toFun (a + b) = n.toFun a + n.toFun b := by
  intro hadd
  have h1 : 0 < n.toFun 1 := (n.pos_iff 1).mpr one_pos
  have hk : ∀ k : ℕ, n.toFun (k : ℝ) = k * n.toFun 1 := by
    intro k
    induction k with
    | zero => simp [n.map_zero]
    | succ k ih => push_cast; rw [hadd, ih]; ring
  obtain ⟨k, hk'⟩ := exists_nat_gt (1 / n.toFun 1)
  have hb := (n.bounded (k : ℝ)).2
  rw [hk k] at hb
  rw [div_lt_iff₀ h1] at hk'
  linarith

/-- The n-sum is never ordinary addition on the whole range of n. -/
theorem nsum_not_add (n : Normalization) :
    ¬ ∀ a b, nsum n (n.toFun a) (n.toFun b) = n.toFun a + n.toFun b := by
  intro h; apply no_additive n; intro a b; rw [← nsum_apply]; exact h a b

/-- L3 glues through the n-sum for chained windows whose records agree at the shared moment. -/
theorem L3_glue {M Ax : Type*} [LinearOrder M] (n : Normalization) (D D₁ D₂ : WindowData M Ax)
    (g₀ g₁ g₂ : ℝ) (h₁ : D₁.gapStart = some g₀) (h₁' : D₁.gapStop = some g₁)
    (h₂ : D₂.gapStart = some g₁) (h₂' : D₂.gapStop = some g₂)
    (h : D.gapStart = some g₀) (h' : D.gapStop = some g₂) :
    D₁.L3 n = some (n.toFun (g₀ - g₁)) ∧ D₂.L3 n = some (n.toFun (g₁ - g₂)) ∧
      D.L3 n = some (nsum n (n.toFun (g₀ - g₁)) (n.toFun (g₁ - g₂))) := by
  refine ⟨by simp [WindowData.L3, WindowData.rawChange, h₁, h₁'],
    by simp [WindowData.L3, WindowData.rawChange, h₂, h₂'], ?_⟩
  have e : g₀ - g₁ + (g₁ - g₂) = g₀ - g₂ := by ring
  rw [nsum_apply, e]
  simp [WindowData.L3, WindowData.rawChange, h, h']

/-! ## 4. The verdict class glues; L2 is the only datum that does not -/

section Glue

variable {M Ax : Type*} [LinearOrder M]

/-- Two pieces chained through a shared moment cover a window, inside one invocation (A3) with
the same A and the same L1. -/
structure Chained (D D₁ D₂ : WindowData M Ax) : Prop where
  start₁ : D₁.W.start = D.W.start
  mid : D₁.W.stop = D₂.W.start
  stop₂ : D₂.W.stop = D.W.stop
  ax₁ : D₁.axiomA = D.axiomA
  ax₂ : D₂.axiomA = D.axiomA
  l1₁ : D₁.L1 = D.L1
  l1₂ : D₂.L1 = D.L1

variable {D D₁ D₂ : WindowData M Ax}

theorem Chained.mem₁ (h : Chained D D₁ D₂) {s : M} (hs : D₁.W.Mem s) : D.W.Mem s := by
  obtain ⟨a, b⟩ := hs
  refine ⟨by rw [← h.start₁]; exact a, ?_⟩
  calc s ≤ D₁.W.stop := b
    _ = D₂.W.start := h.mid
    _ ≤ D₂.W.stop := D₂.W.lt.le
    _ = D.W.stop := h.stop₂

theorem Chained.mem₂ (h : Chained D D₁ D₂) {s : M} (hs : D₂.W.Mem s) : D.W.Mem s := by
  obtain ⟨a, b⟩ := hs
  refine ⟨?_, by rw [← h.stop₂]; exact b⟩
  calc D.W.start = D₁.W.start := h.start₁.symm
    _ < D₁.W.stop := D₁.W.lt
    _ = D₂.W.start := h.mid
    _ < s := a

theorem Chained.cover (h : Chained D D₁ D₂) {s : M} (hs : D.W.Mem s) :
    D₁.W.Mem s ∨ D₂.W.Mem s := by
  obtain ⟨a, b⟩ := hs
  rcases le_or_gt s D₁.W.stop with c | c
  · exact Or.inl ⟨by rw [h.start₁]; exact a, c⟩
  · exact Or.inr ⟨by rw [← h.mid]; exact c, by rw [h.stop₂]; exact b⟩

/-- "L1 = 1 throughout" glues. -/
theorem Chained.op_iff (h : Chained D D₁ D₂) :
    D.OpThroughout ↔ D₁.OpThroughout ∧ D₂.OpThroughout := by
  constructor
  · rintro ⟨a, ha, hall⟩
    exact ⟨⟨a, by rw [h.ax₁]; exact ha, fun s hs => by rw [h.l1₁]; exact hall s (h.mem₁ hs)⟩,
      ⟨a, by rw [h.ax₂]; exact ha, fun s hs => by rw [h.l1₂]; exact hall s (h.mem₂ hs)⟩⟩
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    rw [h.ax₁] at ha
    rw [h.ax₂, ha] at hb
    have hab : a = b := Option.some.inj hb
    refine ⟨a, ha, fun s hs => ?_⟩
    rcases h.cover hs with c | c
    · have := h1 s c; rwa [h.l1₁] at this
    · have := h2 s c; rw [h.l1₂, ← hab] at this; exact this

/-- The verdict class: Absent, Inoperative, or operative (Reading or Unsigned). -/
inductive VClass
  | absent
  | inoperative
  | operative

open Classical in
/-- The verdict class of a window's data. -/
def vclass (D : WindowData M Ax) : VClass :=
  match D.axiomA with
  | none => .absent
  | some _ => if D.OpThroughout then .operative else .inoperative

theorem vclass_none (h : D.axiomA = none) : vclass D = .absent := by
  unfold vclass; rw [h]

theorem vclass_op {a : Ax} (h : D.axiomA = some a) (hop : D.OpThroughout) :
    vclass D = .operative := by
  unfold vclass; rw [h]; simp [hop]

theorem vclass_inop {a : Ax} (h : D.axiomA = some a) (hop : ¬ D.OpThroughout) :
    vclass D = .inoperative := by
  unfold vclass; rw [h]; simp [hop]

theorem op_all {a : Ax} (hA : D.axiomA = some a) (hop : D.OpThroughout) :
    ∀ s, D.W.Mem s → D.L1 a s = true := by
  obtain ⟨b, hb, hall⟩ := hop
  rw [hA] at hb
  rw [← Option.some.inj hb] at hall
  exact hall

theorem off_all {a : Ax} (hA : D.axiomA = some a) (hop : ¬ D.OpThroughout) :
    ∀ s, D.W.Mem s → D.L1 a s = false := by
  apply (D.off_iff_all_off a hA).mp
  by_contra hno
  exact hop ((D.opThroughout_iff_not_off a hA).mpr hno)

/-- **The verdict class is locally constant**: over a cover of a window by two chained pieces,
both pieces have the window's class. -/
theorem Chained.class_eq (h : Chained D D₁ D₂) : vclass D₁ = vclass D ∧ vclass D₂ = vclass D := by
  rcases hA : D.axiomA with _ | a
  · have h1 : D₁.axiomA = none := by rw [h.ax₁, hA]
    have h2 : D₂.axiomA = none := by rw [h.ax₂, hA]
    rw [vclass_none hA, vclass_none h1, vclass_none h2]; exact ⟨rfl, rfl⟩
  · have h1 : D₁.axiomA = some a := by rw [h.ax₁, hA]
    have h2 : D₂.axiomA = some a := by rw [h.ax₂, hA]
    by_cases hop : D.OpThroughout
    · obtain ⟨o1, o2⟩ := h.op_iff.mp hop
      rw [vclass_op hA hop, vclass_op h1 o1, vclass_op h2 o2]; exact ⟨rfl, rfl⟩
    · have hall := off_all hA hop
      have n1 : ¬ D₁.OpThroughout := by
        intro o1
        have t := op_all h1 o1 D₁.W.stop D₁.mem_stop
        rw [h.l1₁, hall _ (h.mem₁ D₁.mem_stop)] at t
        simp at t
      have n2 : ¬ D₂.OpThroughout := by
        intro o2
        have t := op_all h2 o2 D₂.W.stop D₂.mem_stop
        rw [h.l1₂, hall _ (h.mem₂ D₂.mem_stop)] at t
        simp at t
      rw [vclass_inop hA hop, vclass_inop h1 n1, vclass_inop h2 n2]; exact ⟨rfl, rfl⟩

/-- **Gluability is the class.** Two chained windows with the same A and L1 satisfy the cut rule
(A4) on their union exactly when their verdict classes agree. -/
theorem cut_union_iff (D₁ D₂ : WindowData M Ax) (hmid : D₁.W.stop = D₂.W.start)
    (hax : D₂.axiomA = D₁.axiomA) (hl1 : D₂.L1 = D₁.L1) :
    (∀ a, D₁.axiomA = some a → ∀ s u, (D₁.W.start < s ∧ s ≤ D₂.W.stop) →
        (D₁.W.start < u ∧ u ≤ D₂.W.stop) → D₁.L1 a s = D₁.L1 a u) ↔
      vclass D₁ = vclass D₂ := by
  have split : ∀ s, (D₁.W.start < s ∧ s ≤ D₂.W.stop) → D₁.W.Mem s ∨ D₂.W.Mem s := by
    rintro s ⟨a, b⟩
    rcases le_or_gt s D₁.W.stop with c | c
    · exact Or.inl ⟨a, c⟩
    · exact Or.inr ⟨by rw [← hmid]; exact c, b⟩
  have in₁ : D₁.W.start < D₁.W.stop ∧ D₁.W.stop ≤ D₂.W.stop :=
    ⟨D₁.W.lt, by rw [hmid]; exact D₂.W.lt.le⟩
  have in₂ : D₁.W.start < D₂.W.stop ∧ D₂.W.stop ≤ D₂.W.stop :=
    ⟨lt_trans D₁.W.lt (by rw [hmid]; exact D₂.W.lt), le_rfl⟩
  rcases hA : D₁.axiomA with _ | a
  · have hA2 : D₂.axiomA = none := by rw [hax, hA]
    rw [vclass_none hA, vclass_none hA2]
    simp
  · have hA2 : D₂.axiomA = some a := by rw [hax, hA]
    have key : ∀ β : Bool, (∀ s, D₁.W.Mem s → D₁.L1 a s = β) →
        (∀ s, D₂.W.Mem s → D₂.L1 a s = β) →
        ∀ v, (D₁.W.start < v ∧ v ≤ D₂.W.stop) → D₁.L1 a v = β := by
      intro β h1 h2 v hv
      rcases split v hv with c | c
      · exact h1 v c
      · have := h2 v c; rwa [hl1] at this
    have cutOf : ∀ β : Bool, (∀ s, D₁.W.Mem s → D₁.L1 a s = β) →
        (∀ s, D₂.W.Mem s → D₂.L1 a s = β) →
        ∀ b, some a = some b → ∀ s u, (D₁.W.start < s ∧ s ≤ D₂.W.stop) →
          (D₁.W.start < u ∧ u ≤ D₂.W.stop) → D₁.L1 b s = D₁.L1 b u := by
      intro β h1 h2 b hb s u hs hu
      rw [← Option.some.inj hb, key β h1 h2 s hs, key β h1 h2 u hu]
    by_cases o₁ : D₁.OpThroughout <;> by_cases o₂ : D₂.OpThroughout
    · rw [vclass_op hA o₁, vclass_op hA2 o₂]
      exact iff_of_true (cutOf true (op_all hA o₁) (op_all hA2 o₂)) rfl
    · rw [vclass_op hA o₁, vclass_inop hA2 o₂]
      refine iff_of_false ?_ (by intro h; cases h)
      intro hcut
      have e := hcut a rfl D₁.W.stop D₂.W.stop in₁ in₂
      have f1 := op_all hA o₁ _ D₁.mem_stop
      have f2 := off_all hA2 o₂ D₂.W.stop D₂.mem_stop
      rw [hl1] at f2
      rw [f1, f2] at e
      simp at e
    · rw [vclass_inop hA o₁, vclass_op hA2 o₂]
      refine iff_of_false ?_ (by intro h; cases h)
      intro hcut
      have e := hcut a rfl D₁.W.stop D₂.W.stop in₁ in₂
      have f1 := off_all hA o₁ _ D₁.mem_stop
      have f2 := op_all hA2 o₂ D₂.W.stop D₂.mem_stop
      rw [hl1] at f2
      rw [f1, f2] at e
      simp at e
    · rw [vclass_inop hA o₁, vclass_inop hA2 o₂]
      exact iff_of_true (cutOf false (off_all hA o₁) (off_all hA2 o₂)) rfl

/-- **L2 is the only datum that does not glue.** If both pieces are readings and the whole's end
records are the pieces' outer records, the whole is a reading exactly when its own L2 is known and
positive. -/
theorem Chained.reading_iff (h : Chained D D₁ D₂) (r₁ : D₁.ReadingDefined)
    (r₂ : D₂.ReadingDefined) (hs : D.gapStart = D₁.gapStart) (ht : D.gapStop = D₂.gapStop) :
    D.ReadingDefined ↔ D.L2Pos := by
  constructor
  · exact fun r => r.2.2.1
  · intro hpos
    have hrec : D.L3Readable := by
      obtain ⟨g₀, g₁, e₀, -⟩ := (D₁.l3Readable_iff).mp r₁.2.2.2
      obtain ⟨g₁', g₂, -, e₂⟩ := (D₂.l3Readable_iff).mp r₂.2.2.2
      exact (D.l3Readable_iff).mpr ⟨g₀, g₂, by rw [hs, e₀], by rw [ht, e₂]⟩
    refine ⟨?_, h.op_iff.mpr ⟨r₁.2.1, r₂.2.1⟩, hpos, hrec⟩
    rw [← h.ax₁]; exact r₁.1

/-! ## 5. L2 betweenness (ADDED) -/

/-- L2 betweenness across a cover by two pieces (ADDED). -/
def Between (x x₁ x₂ : ℝ) : Prop := min x₁ x₂ ≤ x ∧ x ≤ max x₁ x₂

/-- Cross-scale contradictory data: all three L2 values known and the whole's outside the pieces'
range. A flag on received values; it computes no L2. -/
def CrossIncompatible (D D₁ D₂ : WindowData M Ax) : Prop :=
  ∃ x x₁ x₂ : L2Val, D.L2 = some x ∧ D₁.L2 = some x₁ ∧ D₂.L2 = some x₂ ∧
    ¬ Between (x : ℝ) x₁ x₂

/-- With betweenness, V's magnitude on the whole is bracketed by the pieces' L2 values. -/
theorem V_bracket {x x₁ x₂ y : ℝ} (hb : Between x x₁ x₂) :
    (0 ≤ y → min x₁ x₂ * y ≤ x * y ∧ x * y ≤ max x₁ x₂ * y) ∧
    (y ≤ 0 → max x₁ x₂ * y ≤ x * y ∧ x * y ≤ min x₁ x₂ * y) :=
  ⟨fun hy => ⟨mul_le_mul_of_nonneg_right hb.1 hy, mul_le_mul_of_nonneg_right hb.2 hy⟩,
   fun hy => ⟨mul_le_mul_of_nonpos_right hb.2 hy, mul_le_mul_of_nonpos_right hb.1 hy⟩⟩

/-- On well-formed compatible data, the bracket applies to the whole window's received L2. -/
theorem V_bracket_of_compatible (hc : ¬ CrossIncompatible D D₁ D₂) {x x₁ x₂ : L2Val}
    (h : D.L2 = some x) (h₁ : D₁.L2 = some x₁) (h₂ : D₂.L2 = some x₂) :
    Between (x : ℝ) x₁ x₂ := by
  by_contra hb
  exact hc ⟨x, x₁, x₂, h, h₁, h₂, hb⟩

/-- Mean-type L2 (a weighted mean of the pieces' values) always satisfies betweenness. -/
theorem mean_between {x₁ x₂ w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Between (w * x₁ + (1 - w) * x₂) x₁ x₂ := by
  have hw' : 0 ≤ 1 - w := by linarith
  constructor
  · have p1 := mul_le_mul_of_nonneg_left (min_le_left x₁ x₂) hw0
    have p2 := mul_le_mul_of_nonneg_left (min_le_right x₁ x₂) hw'
    nlinarith
  · have p1 := mul_le_mul_of_nonneg_left (le_max_left x₁ x₂) hw0
    have p2 := mul_le_mul_of_nonneg_left (le_max_right x₁ x₂) hw'
    nlinarith

/-- Reach-type L2 can fail it: two sites, each active in one half only, read 1/2 on each half and
1 on the whole (the fraction of sites active at some moment of the window). -/
theorem reach_not_between : ¬ Between 1 (1 / 2) (1 / 2) := by
  unfold Between; norm_num

end Glue

/-! ## 6. Models: the definitions are satisfiable, and the dichotomy is real -/

/-- The L2 value 1/2. -/
def half : L2Val := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Window data on moments ℕ with one A, operative throughout. -/
def mkD (a b : ℕ) (hab : a < b) (l2 : Option L2Val) (g₀ g₁ : Option ℝ) : WindowData ℕ Unit where
  W := ⟨a, b, hab⟩
  axiomA := some ()
  L1 := fun _ _ => true
  L2 := l2
  gapStart := g₀
  gapStop := g₁
  cut := fun _ _ _ _ _ _ => rfl

/-- Pieces (0,1], (1,2] and the whole (0,2]; gaps 2 → 1 → 1/2 (all inside a room R = 2). -/
def D01 : WindowData ℕ Unit := mkD 0 1 (by norm_num) (some half) (some 2) (some 1)
def D12 : WindowData ℕ Unit := mkD 1 2 (by norm_num) (some half) (some 1) (some (1 / 2))
def D02 : WindowData ℕ Unit := mkD 0 2 (by norm_num) (some half) (some 2) (some (1 / 2))
/-- The same whole with its L2 missing. -/
def D02m : WindowData ℕ Unit := mkD 0 2 (by norm_num) none (some 2) (some (1 / 2))

theorem model_chained : Chained D02 D01 D12 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mkD_reading (a b : ℕ) (hab : a < b) (g₀ g₁ : ℝ) :
    (mkD a b hab (some half) (some g₀) (some g₁)).ReadingDefined := by
  refine ⟨by simp [mkD], ⟨(), rfl, fun _ _ => rfl⟩, ⟨half, rfl, ?_⟩, ?_⟩
  · show (0 : ℝ) < 1 / 2; norm_num
  · simp [WindowData.L3Readable, WindowData.rawChange, mkD]

/-- All three windows of the model are readings, and the model is cross-compatible. -/
theorem model_readings :
    D01.ReadingDefined ∧ D12.ReadingDefined ∧ D02.ReadingDefined ∧
      ¬ CrossIncompatible D02 D01 D12 := by
  refine ⟨mkD_reading _ _ _ _ _, mkD_reading _ _ _ _ _, mkD_reading _ _ _ _ _, ?_⟩
  rintro ⟨x, x₁, x₂, h, h₁, h₂, hb⟩
  simp only [D02, D01, D12, mkD, Option.some.injEq] at h h₁ h₂
  subst h; subst h₁; subst h₂
  exact hb ⟨min_le_left _ _, le_max_left _ _⟩

/-- With its own L2 missing, the whole is not a reading although both pieces are (L2 does not
glue). -/
theorem model_whole_unsigned : ¬ D02m.ReadingDefined := by
  rintro ⟨-, -, ⟨x, hx, -⟩, -⟩
  simp [D02m, mkD] at hx

/-- Under an admissible linear-on-range n (R = 2, K = 3) the model's readings add; under the
curved `squashN` they do not. -/
theorem model_dichotomy :
    (∃ n : Normalization, D02.L3 n = some (nsum n (n.toFun 1) (n.toFun (1 / 2))) ∧
      n.toFun 1 + n.toFun (1 / 2) = n.toFun (3 / 2)) ∧
    squashN.toFun 1 + squashN.toFun (1 / 2) ≠ squashN.toFun (3 / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_extension (R := 2) (K := 3) (by norm_num) (by norm_num)
    refine ⟨n, ?_, ?_⟩
    · rw [nsum_apply]; norm_num [WindowData.L3, WindowData.rawChange, D02, mkD]
    · rw [hn 1 (by norm_num), hn (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num),
        hn (3 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)]
      norm_num
  · show squash 1 + squash (1 / 2) ≠ squash (3 / 2)
    unfold squash
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num

/-- **Cut dependence under a curved n.** The gap trajectory 1 → 0 → 1/2 → 1 returns to its start.
Cut at the record showing 0 only, its windows read squash 1 + squash (−1) = 0; cut at every
record, they read −1/6. Under any linear-on-range n both cuts read 0 (`cycleNeutral_of_linear`). -/
theorem cut_dependence :
    squash 1 + squash (-1) = 0 ∧ squash 1 + squash (-1 / 2) + squash (-1 / 2) = -1 / 6 := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h2 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h3 : |(-1 / 2 : ℝ)| = 1 / 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  unfold squash
  rw [h1, h2, h3]
  constructor <;> norm_num

end

end Obelisk.Deep.F8

#print axioms Obelisk.Deep.F8.locAdd_iff_linear
#print axioms Obelisk.Deep.F8.compose_tfae
#print axioms Obelisk.Deep.F8.exists_extension
#print axioms Obelisk.Deep.F8.no_saturated_extension
#print axioms Obelisk.Deep.F8.composing_never_full
#print axioms Obelisk.Deep.F8.cylinder_unique
#print axioms Obelisk.Deep.F8.cylinder_not_admissible
#print axioms Obelisk.Deep.F8.chain_compose
#print axioms Obelisk.Deep.F8.gap_mem_container
#print axioms Obelisk.Deep.F8.nsum_not_add
#print axioms Obelisk.Deep.F8.L3_glue
#print axioms Obelisk.Deep.F8.Chained.class_eq
#print axioms Obelisk.Deep.F8.cut_union_iff
#print axioms Obelisk.Deep.F8.Chained.reading_iff
#print axioms Obelisk.Deep.F8.V_bracket
#print axioms Obelisk.Deep.F8.mean_between
#print axioms Obelisk.Deep.F8.reach_not_between
#print axioms Obelisk.Deep.F8.model_readings
#print axioms Obelisk.Deep.F8.model_whole_unsigned
#print axioms Obelisk.Deep.F8.model_dichotomy
#print axioms Obelisk.Deep.F8.cut_dependence
