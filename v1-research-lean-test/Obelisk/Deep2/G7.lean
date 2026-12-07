import Obelisk.Deep.Breakthrough

/-!
# Pass 2, wave 3, finalist D09: the cross-axiom frame. PROPOSED, NOT Obelisk theory.

Dossier: `deep-pass-2/W3/D09.md`. Nothing here is a ruling. The approved modules and the ruled
pass-1 interior file are imported unchanged; no existing file is edited.

ADDED items, as they appear below:
* ADDED: one content may be expressed in several A's spaces, with an independent place in each
  (`pl : ι → C → Point`, one place per space index and content).
* ADDED definition: `JointOpp` = opposed in at least one of the spaces.
* ADDED: `sector`, a labelling of directions by the sign pattern of their two horizontal
  coordinates (any fixed choice of 0° works; only the quarter-turn spacing is used).
* ADDED: a record shows one place per shared content (`Realizes`); "accurate" = realised by one
  placement (T11 sense).
* ADDED: meaningfulness across A for readings = invariance under independent admissible
  normalizations (A11), the hypothesis `hRel` of `cross_L3_sign_only`.

The orders N(m) = (2·4^m+1)/3 and Θ = 4 of the dossier are proved there on paper; here the
Lean file proves the pieces listed in section 0 of the dossier's Lean table.
-/

namespace Obelisk.Deep2.G7

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-! ## 1. The opposition law, read in coordinates -/

/-- The horizontal dot product in coordinates. -/
lemma inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Opposition, unfolded: dot product at A of the horizontal parts plus the product of depths. -/
theorem opp_iff (p q : Point) :
    Opp p q ↔ inner ℝ p.1 q.1 + (1 - p.2) * (1 - q.2) < 0 := by
  change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) < 0 ↔ _
  rw [real_inner_comm, mul_comm]

/-- (a1) Two opposed places in the slab have directions more than a quarter-turn apart. -/
theorem opp_needs_obtuse {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) (h : Opp p q) :
    inner ℝ p.1 q.1 < 0 := by
  rw [opp_iff] at h
  have : 0 ≤ (1 - p.2) * (1 - q.2) := mul_nonneg (by linarith [hp.2]) (by linarith [hq.2])
  linarith

/-- (a3) Places of the cone (in particular surface places, departure 0) never oppose. -/
theorem cone_not_opp {p q : Point} (hp : p ∈ cone) (hq : q ∈ cone) : ¬ Opp p q :=
  not_lt.2 (cone_accepts hq hp)

/-! ## 2. The four quarter-sectors are opposition-free (a4) -/

/-- ADDED labelling: the sign pattern of the two horizontal coordinates. Each class lies in one
closed quarter-turn between adjacent poles. -/
def sector (x : Plane) : Bool × Bool := (decide (0 ≤ x 0), decide (0 ≤ x 1))

lemma mul_nonneg_of_sign {a b : ℝ} (h : (0 ≤ a ↔ 0 ≤ b)) : 0 ≤ a * b := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg ha (h.1 ha)
  · have hb : ¬ 0 ≤ b := fun hb => ha (h.2 hb)
    push Not at ha hb
    exact (mul_pos_of_neg_of_neg ha hb).le

lemma inner_nonneg_of_sector {x y : Plane} (h : sector x = sector y) : 0 ≤ inner ℝ x y := by
  rw [inner_plane]
  simp only [sector, Prod.mk.injEq, decide_eq_decide] at h
  exact add_nonneg (mul_nonneg_of_sign h.1) (mul_nonneg_of_sign h.2)

/-- (a4) Two places of the slab in one quarter-sector never oppose. -/
theorem sector_not_opp {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (h : sector p.1 = sector q.1) : ¬ Opp p q := by
  rw [opp_iff, not_lt]
  have : 0 ≤ (1 - p.2) * (1 - q.2) := mul_nonneg (by linarith [hp.2]) (by linarith [hq.2])
  linarith [inner_nonneg_of_sector h]

/-! ## 3. Joint opposition across a family of spaces, and the pigeonhole bound -/

/-- ADDED definition. Contents `c, d` are jointly opposed across the family of spaces indexed by
`ι` when they oppose in at least one of them. `pl k c` is the place of content `c` in space `k`
(ADDED: one content placed independently in each space). -/
def JointOpp {ι C : Type*} (pl : ι → C → Point) (c d : C) : Prop := ∃ k, Opp (pl k c) (pl k d)

/-- A jointly opposed family: every two distinct contents oppose in some space. -/
def JointlyOpposed {ι C : Type*} (pl : ι → C → Point) : Prop :=
  ∀ c d, c ≠ d → JointOpp pl c d

/-- **(a7, upper) Pigeonhole bound.** m spaces hold at most 4^m jointly opposed contents. -/
theorem joint_capacity_le {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
    (pl : ι → C → Point) (hs : ∀ k c, pl k c ∈ slab) (h : JointlyOpposed pl) :
    Fintype.card C ≤ 4 ^ Fintype.card ι := by
  let f : C → (ι → Bool × Bool) := fun c k => sector (pl k c).1
  have hf : Function.Injective f := by
    intro c d hcd
    by_contra hne
    obtain ⟨k, hk⟩ := h c d hne
    exact sector_not_opp (hs k c) (hs k d) (congrFun hcd k) hk
  have h1 := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool] at h1
  simpa using h1

/-! ## 4. One space holds at most three mutually opposed contents (a5) -/

lemma lagrange2 (a b p q r s : ℝ) :
    (a ^ 2 + b ^ 2) * (p * r + q * s) =
      (a * p + b * q) * (a * r + b * s) + (a * q - b * p) * (a * s - b * r) := by ring

lemma same_side_contra {a b p q r s : ℝ} (h1 : a * p + b * q < 0) (h2 : a * r + b * s < 0)
    (h3 : 0 ≤ (a * q - b * p) * (a * s - b * r)) (h4 : p * r + q * s < 0) : False := by
  have hpos : 0 < (a * p + b * q) * (a * r + b * s) := mul_pos_of_neg_of_neg h1 h2
  have hneg : (a ^ 2 + b ^ 2) * (p * r + q * s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg a) (sq_nonneg b)) h4.le
  have := lagrange2 a b p q r s
  linarith

/-- No four pairwise strictly obtuse vectors in the plane. -/
theorem no_four_obtuse_plane (x y : Fin 4 → ℝ)
    (h : ∀ i j, i ≠ j → x i * x j + y i * y j < 0) : False := by
  have h1 := h 0 1 (by decide)
  have h2 := h 0 2 (by decide)
  have h3 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  set a := x 0
  set b := y 0
  set c1 := a * y 1 - b * x 1 with hc1
  set c2 := a * y 2 - b * x 2 with hc2
  set c3 := a * y 3 - b * x 3 with hc3
  by_cases hA : 0 ≤ c1 * c2
  · exact same_side_contra h1 h2 hA h12
  by_cases hB : 0 ≤ c1 * c3
  · exact same_side_contra h1 h3 hB h13
  have hC : 0 ≤ c2 * c3 := by
    push Not at hA hB
    have hp : 0 < (c1 * c2) * (c1 * c3) := mul_pos_of_neg_of_neg hA hB
    by_contra hn
    push Not at hn
    have : (c1 * c2) * (c1 * c3) = c1 ^ 2 * (c2 * c3) := by ring
    nlinarith [sq_nonneg c1]
  exact same_side_contra h2 h3 hC h23

/-- **(a5) One space: no four pairwise opposed places in the slab.** -/
theorem no_four_opposed (f : Fin 4 → Point) (hs : ∀ i, f i ∈ slab) :
    ¬ ∀ i j, i ≠ j → Opp (f i) (f j) := by
  intro h
  apply no_four_obtuse_plane (fun i => (f i).1 0) (fun i => (f i).1 1)
  intro i j hij
  have := opp_needs_obtuse (hs i) (hs j) (h i j hij)
  rwa [inner_plane] at this

/-- **N(1) ≤ 3.** In one space at most three contents are pairwise opposed. -/
theorem one_space_capacity {C : Type*} [Fintype C] (pl : C → Point) (hs : ∀ c, pl c ∈ slab)
    (h : ∀ c d, c ≠ d → Opp (pl c) (pl d)) : Fintype.card C ≤ 3 := by
  by_contra hc
  push Not at hc
  have h4 : 4 ≤ Fintype.card C := hc
  let emb : Fin 4 ↪ C := (Fin.castLEEmb h4).trans (Fintype.equivFin C).symm.toEmbedding
  apply no_four_opposed (fun i => pl (emb i)) (fun i => hs _)
  intro i j hij
  exact h _ _ (fun he => hij (emb.injective he))

/-! ## 5. Models: three opposed contents in one space; products; 3^m; 11 in two spaces -/

/-- A place given by two horizontal coordinates and a height. -/
def mk (x y h : ℝ) : Point := (!₂[x, y], h)

@[simp] lemma mk_fst0 (x y h : ℝ) : (mk x y h).1 0 = x := by simp [mk]
@[simp] lemma mk_fst1 (x y h : ℝ) : (mk x y h).1 1 = y := by simp [mk]
@[simp] lemma mk_snd (x y h : ℝ) : (mk x y h).2 = h := rfl

lemma opp_mk (x y h x' y' h' : ℝ) :
    Opp (mk x y h) (mk x' y' h') ↔ x * x' + y * y' + (1 - h) * (1 - h') < 0 := by
  rw [opp_iff, inner_plane]; simp

lemma norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- A point of the slab whose horizontal reach exceeds the cone radius is outside the cone. -/
lemma not_mem_cone_of {p : Point} (h : (1 - p.2) ^ 2 < p.1 0 ^ 2 + p.1 1 ^ 2) : p ∉ cone := by
  rintro ⟨_, h1, hn⟩
  have := norm_sq_plane p.1
  have h0 := norm_nonneg p.1
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (add_nonneg h0 (sub_nonneg.2 hn))]

lemma mem_cylinder_of {p : Point} (h0 : 0 ≤ p.2) (h1 : p.2 ≤ 1)
    (h : p.1 0 ^ 2 + p.1 1 ^ 2 ≤ 1) : p ∈ cylinder := by
  refine ⟨h0, h1, ?_⟩
  have := norm_sq_plane p.1
  have hn := norm_nonneg p.1
  nlinarith

/-- **N(1) = 3, model at the material end (height 0).** Three places outside the cone, pairwise
opposed: horizontal positions (2,0), (−1,2), (−1,−2) at height 0. -/
def tri : Fin 3 → Point := ![mk 2 0 0, mk (-1) 2 0, mk (-1) (-2) 0]

theorem tri_slab (i : Fin 3) : tri i ∈ slab := by
  fin_cases i <;> simp [tri, slab, mk]

theorem tri_out (i : Fin 3) : tri i ∉ cone := by
  fin_cases i <;> (apply not_mem_cone_of; norm_num [tri])

theorem tri_opp (i j : Fin 3) (h : i ≠ j) : Opp (tri i) (tri j) := by
  fin_cases i <;> fin_cases j <;> simp_all [tri, opp_mk] <;> norm_num

/-- **Supermultiplicativity.** Jointly opposed families on two families of spaces combine on the
disjoint union of the spaces: N(m₁ + m₂) ≥ N(m₁) · N(m₂). -/
def prodPl {ι₁ ι₂ C₁ C₂ : Type*} (pl₁ : ι₁ → C₁ → Point) (pl₂ : ι₂ → C₂ → Point) :
    ι₁ ⊕ ι₂ → C₁ × C₂ → Point
  | Sum.inl k, c => pl₁ k c.1
  | Sum.inr k, c => pl₂ k c.2

theorem jointlyOpposed_prod {ι₁ ι₂ C₁ C₂ : Type*} (pl₁ : ι₁ → C₁ → Point)
    (pl₂ : ι₂ → C₂ → Point) (h₁ : JointlyOpposed pl₁) (h₂ : JointlyOpposed pl₂) :
    JointlyOpposed (prodPl pl₁ pl₂) := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ hne
  by_cases h : c₁ = d₁
  · subst h
    have : c₂ ≠ d₂ := fun h' => hne (by rw [h'])
    obtain ⟨k, hk⟩ := h₂ c₂ d₂ this
    exact ⟨Sum.inr k, hk⟩
  · obtain ⟨k, hk⟩ := h₁ c₁ d₁ h
    exact ⟨Sum.inl k, hk⟩

/-- **(a7, lower) 3^m.** m spaces hold 3^m jointly opposed contents, all outside the cone. -/
theorem joint_capacity_pow3 (m : ℕ) :
    ∃ pl : Fin m → (Fin m → Fin 3) → Point,
      (∀ k c, pl k c ∈ slab ∧ pl k c ∉ cone) ∧ JointlyOpposed pl ∧
      Fintype.card (Fin m → Fin 3) = 3 ^ m := by
  refine ⟨fun k v => tri (v k), fun k v => ⟨tri_slab _, tri_out _⟩, ?_, by simp⟩
  intro v w hvw
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hvw
  exact ⟨k, tri_opp _ _ hk⟩

/-- Integer tables: rounded 100·(cos, sin) of the eleven directions j·(360°/11). -/
def X11 : Fin 11 → ℤ := ![100, 84, 42, -14, -65, -96, -96, -65, -14, 42, 84]
def Y11 : Fin 11 → ℤ := ![0, 54, 91, 99, 76, 28, -28, -76, -99, -91, -54]

/-- The cyclic code (1, 4) mod 11, checked on the integer tables: every two distinct contents
are more than a quarter-turn apart in space 1 or in space 2. -/
theorem check11 : ∀ a b : Fin 11, a ≠ b →
    X11 a * X11 b + Y11 a * Y11 b < 0 ∨
    X11 (4 * a) * X11 (4 * b) + Y11 (4 * a) * Y11 (4 * b) < 0 := by
  decide +kernel

/-- Place of a table entry: horizontal position (X/101, Y/101) at A's level (height 1), inside
Will's candidate cylinder. -/
def P11 (k : Fin 2) (a : Fin 11) : Point :=
  mk ((X11 (4 ^ (k : ℕ) * a) : ℝ) / 101) ((Y11 (4 ^ (k : ℕ) * a) : ℝ) / 101) 1

lemma X11_sq (a : Fin 11) : X11 a ^ 2 + Y11 a ^ 2 ≤ 101 ^ 2 ∧ 0 < X11 a ^ 2 + Y11 a ^ 2 := by
  fin_cases a <;> simp [X11, Y11]

/-- **N(2) ≥ 11 > 3 × 3.** Two spaces hold eleven jointly opposed contents, every place outside
the cone and inside the candidate cylinder. -/
theorem joint_capacity_two :
    (∀ k a, P11 k a ∈ slab ∧ P11 k a ∉ cone ∧ P11 k a ∈ cylinder) ∧ JointlyOpposed P11 := by
  constructor
  · intro k a
    obtain ⟨hle, hpos⟩ := X11_sq (4 ^ (k : ℕ) * a)
    have hle' : ((X11 (4 ^ (k : ℕ) * a) : ℝ)) ^ 2 + ((Y11 (4 ^ (k : ℕ) * a) : ℝ)) ^ 2 ≤ 101 ^ 2 := by
      exact_mod_cast hle
    have hpos' : (0 : ℝ) < ((X11 (4 ^ (k : ℕ) * a) : ℝ)) ^ 2 + ((Y11 (4 ^ (k : ℕ) * a) : ℝ)) ^ 2 := by
      exact_mod_cast hpos
    refine ⟨⟨by simp [P11], by simp [P11]⟩, ?_, ?_⟩
    · apply not_mem_cone_of
      simp only [P11, mk_fst0, mk_fst1, mk_snd, div_pow]
      have : (0 : ℝ) < (X11 (4 ^ (k : ℕ) * a) : ℝ) ^ 2 / 101 ^ 2 +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) ^ 2 / 101 ^ 2 := by
        rw [← add_div]; positivity
      simpa using this
    · apply mem_cylinder_of (by simp [P11]) (by simp [P11])
      simp only [P11, mk_fst0, mk_fst1, div_pow]
      rw [← add_div, div_le_one (by norm_num)]
      exact hle'
  · intro a b hab
    have key : ∀ k : Fin 2, (X11 (4 ^ (k : ℕ) * a) * X11 (4 ^ (k : ℕ) * b) +
        Y11 (4 ^ (k : ℕ) * a) * Y11 (4 ^ (k : ℕ) * b) < 0) → Opp (P11 k a) (P11 k b) := by
      intro k hk
      rw [P11, P11, opp_mk]
      have hk' : ((X11 (4 ^ (k : ℕ) * a) : ℝ) * X11 (4 ^ (k : ℕ) * b) +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) * Y11 (4 ^ (k : ℕ) * b)) < 0 := by exact_mod_cast hk
      have : (X11 (4 ^ (k : ℕ) * a) : ℝ) / 101 * ((X11 (4 ^ (k : ℕ) * b) : ℝ) / 101) +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) / 101 * ((Y11 (4 ^ (k : ℕ) * b) : ℝ) / 101) =
          ((X11 (4 ^ (k : ℕ) * a) : ℝ) * X11 (4 ^ (k : ℕ) * b) +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) * Y11 (4 ^ (k : ℕ) * b)) / 101 ^ 2 := by ring
      rw [this]
      have : ((X11 (4 ^ (k : ℕ) * a) : ℝ) * X11 (4 ^ (k : ℕ) * b) +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) * Y11 (4 ^ (k : ℕ) * b)) / 101 ^ 2 < 0 :=
        div_neg_of_neg_of_pos hk' (by norm_num)
      linarith
    rcases check11 a b hab with h0 | h1
    · refine ⟨0, key 0 ?_⟩
      simpa using h0
    · refine ⟨1, key 1 ?_⟩
      simpa using h1

/-- A general realisation lemma: integer direction tables and a cyclic code `a ↦ (g k · a)_k`
that is checked on the tables give a jointly opposed family at A's level inside the cylinder. -/
theorem realise {n m : ℕ} (X Y : Fin n → ℤ) (g : Fin m → Fin n)
    (hb : ∀ a, X a ^ 2 + Y a ^ 2 ≤ 101 ^ 2 ∧ 0 < X a ^ 2 + Y a ^ 2)
    (hc : ∀ a b : Fin n, a ≠ b →
      ∃ k, X (g k * a) * X (g k * b) + Y (g k * a) * Y (g k * b) < 0) :
    (∀ k a, mk ((X (g k * a) : ℝ) / 101) ((Y (g k * a) : ℝ) / 101) 1 ∈ slab ∧
      mk ((X (g k * a) : ℝ) / 101) ((Y (g k * a) : ℝ) / 101) 1 ∉ cone ∧
      mk ((X (g k * a) : ℝ) / 101) ((Y (g k * a) : ℝ) / 101) 1 ∈ cylinder) ∧
    JointlyOpposed (fun k a => mk ((X (g k * a) : ℝ) / 101) ((Y (g k * a) : ℝ) / 101) 1) := by
  constructor
  · intro k a
    obtain ⟨hle, hpos⟩ := hb (g k * a)
    have hle' : ((X (g k * a) : ℝ)) ^ 2 + ((Y (g k * a) : ℝ)) ^ 2 ≤ 101 ^ 2 := by
      exact_mod_cast hle
    have hpos' : (0 : ℝ) < ((X (g k * a) : ℝ)) ^ 2 + ((Y (g k * a) : ℝ)) ^ 2 := by
      exact_mod_cast hpos
    refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
    · apply not_mem_cone_of
      simp only [mk_fst0, mk_fst1, mk_snd, div_pow]
      have : (0 : ℝ) < (X (g k * a) : ℝ) ^ 2 / 101 ^ 2 + (Y (g k * a) : ℝ) ^ 2 / 101 ^ 2 := by
        rw [← add_div]; positivity
      simpa using this
    · apply mem_cylinder_of (by simp) (by simp)
      simp only [mk_fst0, mk_fst1, div_pow]
      rw [← add_div, div_le_one (by norm_num)]
      exact hle'
  · intro a b hab
    obtain ⟨k, hk⟩ := hc a b hab
    refine ⟨k, ?_⟩
    rw [opp_mk]
    have hk' : ((X (g k * a) : ℝ) * X (g k * b) + (Y (g k * a) : ℝ) * Y (g k * b)) < 0 := by
      exact_mod_cast hk
    have e : (X (g k * a) : ℝ) / 101 * ((X (g k * b) : ℝ) / 101) +
        (Y (g k * a) : ℝ) / 101 * ((Y (g k * b) : ℝ) / 101) =
        ((X (g k * a) : ℝ) * X (g k * b) + (Y (g k * a) : ℝ) * Y (g k * b)) / 101 ^ 2 := by ring
    rw [e]
    have : ((X (g k * a) : ℝ) * X (g k * b) + (Y (g k * a) : ℝ) * Y (g k * b)) / 101 ^ 2 < 0 :=
      div_neg_of_neg_of_pos hk' (by norm_num)
    linarith

/-- Integer tables for the 43 directions j·(360°/43). -/
def X43 : Fin 43 → ℤ := ![100, 99, 96, 91, 83, 74, 64, 52, 39, 25, 11, -4, -18, -32, -46, -58,
  -69, -79, -87, -93, -98, -100, -100, -98, -93, -87, -79, -69, -58, -46, -32, -18, -4, 11, 25,
  39, 52, 64, 74, 83, 91, 96, 99]
def Y43 : Fin 43 → ℤ := ![0, 15, 29, 42, 55, 67, 77, 85, 92, 97, 99, 100, 98, 95, 89, 81, 72, 61,
  49, 36, 22, 7, -7, -22, -36, -49, -61, -72, -81, -89, -95, -98, -100, -99, -97, -92, -85, -77,
  -67, -55, -42, -29, -15]

/-- The generators (1, 4, 16) of the cyclic code mod 43. -/
def g43 : Fin 3 → Fin 43 := ![1, 4, 16]

theorem check43 : ∀ a b : Fin 43, a ≠ b →
    ∃ k, X43 (g43 k * a) * X43 (g43 k * b) + Y43 (g43 k * a) * Y43 (g43 k * b) < 0 := by
  decide +kernel

theorem bound43 : ∀ a, X43 a ^ 2 + Y43 a ^ 2 ≤ 101 ^ 2 ∧ 0 < X43 a ^ 2 + Y43 a ^ 2 := by
  decide +kernel

/-- **N(3) ≥ 43 = 4 · 11 − 1.** Three spaces hold 43 jointly opposed contents (the cyclic code
(1, 4, 16) mod 43), every place outside the cone and inside the candidate cylinder. -/
theorem joint_capacity_three :
    (∀ k a, mk ((X43 (g43 k * a) : ℝ) / 101) ((Y43 (g43 k * a) : ℝ) / 101) 1 ∈ slab ∧
      mk ((X43 (g43 k * a) : ℝ) / 101) ((Y43 (g43 k * a) : ℝ) / 101) 1 ∉ cone ∧
      mk ((X43 (g43 k * a) : ℝ) / 101) ((Y43 (g43 k * a) : ℝ) / 101) 1 ∈ cylinder) ∧
    JointlyOpposed
      (fun k a => mk ((X43 (g43 k * a) : ℝ) / 101) ((Y43 (g43 k * a) : ℝ) / 101) 1) :=
  realise X43 Y43 g43 bound43 check43

/-! ## 6. Within one space: opposition is an up-set in departure on locked rays (b3) -/

section within
variable {Ct Ex : Type*}

lemma rayDom_of_dep (P : Placement Ct Ex) {x x' : Ex} (hx : P.expresses x = P.expresses x')
    (hdep : (P.place x).departure ≤ (P.place x').departure) : RayDom (pt P x) (pt P x') := by
  obtain ⟨hh, hdir⟩ := no_migration P hx
  apply rayDom_toPoint hh hdir (axisDist_pos_of_outside _ (P.outside x))
  unfold Place.departure at hdep
  rw [hh] at hdep
  linarith

/-- **(b3) Opposition persists outward.** If two contents each stay put or move out along their
locked rays, an opposition between them persists. -/
theorem opp_persists_outward (P : Placement Ct Ex) {e e' f f' : Ex}
    (hc : P.expresses e = P.expresses e') (hd : P.expresses f = P.expresses f')
    (he : (P.place e).departure ≤ (P.place e').departure)
    (hf : (P.place f).departure ≤ (P.place f').departure)
    (h : Opp (pt P e) (pt P f)) : Opp (pt P e') (pt P f') := by
  have hslab : ∀ x, (pt P x).2 ≤ 1 := fun x => (P.place x).height_mem.2
  have s1 : Opp (pt P e') (pt P f) := by
    unfold Opp at h ⊢
    by_contra hn
    push Not at hn
    exact absurd (pair_rayDom (hslab f) (hslab e) (rayDom_of_dep P hc he) hn) (not_le.2 h)
  have s2 : Opp (pt P f) (pt P e') := (opp_symm _ _).1 s1
  have s3 : Opp (pt P f') (pt P e') := by
    unfold Opp at s2 ⊢
    by_contra hn
    push Not at hn
    exact absurd (pair_rayDom (hslab e') (hslab f) (rayDom_of_dep P hd hf) hn) (not_le.2 s2)
  exact (opp_symm _ _).1 s3

/-- **Two routes for a pair.** Between two persisting contents, an opposition can end only if one
of them moved inward. -/
theorem opp_lost_needs_inward (P : Placement Ct Ex) {e e' f f' : Ex}
    (hc : P.expresses e = P.expresses e') (hd : P.expresses f = P.expresses f')
    (h : Opp (pt P e) (pt P f)) (hlost : ¬ Opp (pt P e') (pt P f')) :
    (P.place e').departure < (P.place e).departure ∨
      (P.place f').departure < (P.place f).departure := by
  by_contra hn
  push Not at hn
  exact hlost (opp_persists_outward P hc hd hn.1 hn.2 h)

/-! ## 7. The one-way record test (b4, b5) -/

/-- ADDED: a record shows one place for each shared content, and an accurate pair of records of
one A's space is realised by one placement. -/
def Realizes (P : Placement Ct Ex) (r : Ct → Place) : Prop :=
  ∀ c, ∃ e, P.expresses e = c ∧ P.place e = r c

/-- The ray fingerprint is fixed: realised records agree on every content's height and
direction. -/
theorem realizes_same_rays (P : Placement Ct Ex) {r₀ r₁ : Ct → Place} (h₀ : Realizes P r₀)
    (h₁ : Realizes P r₁) (c : Ct) :
    (r₀ c).height = (r₁ c).height ∧ (r₀ c).direction = (r₁ c).direction := by
  obtain ⟨e₀, he₀, hp₀⟩ := h₀ c
  obtain ⟨e₁, he₁, hp₁⟩ := h₁ c
  have := no_migration P (he₀.trans he₁.symm)
  rw [hp₀, hp₁] at this
  exact this

/-- ADDED: the witness. Either some content's ray differs between the records, or an opposition
was lost while neither content moved inward. -/
def Witness (r₀ r₁ : Ct → Place) : Prop :=
  (∃ c, (r₀ c).height ≠ (r₁ c).height ∨ (r₀ c).direction ≠ (r₁ c).direction) ∨
  ∃ c d, Opp (toPoint (r₀ c)) (toPoint (r₀ d)) ∧ ¬ Opp (toPoint (r₁ c)) (toPoint (r₁ d)) ∧
    (r₀ c).departure ≤ (r₁ c).departure ∧ (r₀ d).departure ≤ (r₁ d).departure

/-- **(b5) A witness refutes "one A's space".** No single placement realises both records. -/
theorem witness_refutes (r₀ r₁ : Ct → Place) (hW : Witness r₀ r₁) :
    ¬ ∃ P : Placement Ct Ex, Realizes P r₀ ∧ Realizes P r₁ := by
  rintro ⟨P, h₀, h₁⟩
  rcases hW with ⟨c, hc⟩ | ⟨c, d, hopp, hlost, hdc, hdd⟩
  · have := realizes_same_rays P h₀ h₁ c
    rcases hc with h | h
    · exact h this.1
    · exact h this.2
  · obtain ⟨e, he, hpe⟩ := h₀ c
    obtain ⟨e', he', hpe'⟩ := h₁ c
    obtain ⟨f, hf, hpf⟩ := h₀ d
    obtain ⟨f', hf', hpf'⟩ := h₁ d
    have hO : Opp (pt P e) (pt P f) := by simpa [pt, hpe, hpf] using hopp
    have hO' := opp_persists_outward P (he.trans he'.symm) (hf.trans hf'.symm)
      (by rw [hpe, hpe']; exact hdc) (by rw [hpf, hpf']; exact hdd) hO
    apply hlost
    simpa [pt, hpe', hpf'] using hO'

/-- **(b6) Non-confirmation, as encoded.** A placement carries no A: whatever pair of records one
placement realises is realised, unchanged, by an A-indexed family in which the two records sit
in two different spaces. Near-tautological; it records that the encoding gives records no field
through which they could carry A (S41). -/
theorem sameA_not_determined {Ax Sp : Type*} (space : Ax → Sp) (hA1 : Function.Injective space)
    {a b : Ax} (hab : a ≠ b)
    (P : Placement Ct Ex) {r₀ r₁ : Ct → Place} (h₀ : Realizes P r₀) (h₁ : Realizes P r₁) :
    ∃ Pl : Ax → Placement Ct Ex, Realizes (Pl a) r₀ ∧ Realizes (Pl b) r₁ ∧
      space a ≠ space b :=
  ⟨fun _ => P, h₀, h₁, fun h => hab (hA1 h)⟩

end within

/-! ## 8. Frame-freeness: what the opposition pattern does not depend on -/

/-- Relabelling the horizontal plane by any linear isometry (rotation = moving 0°; reflection =
mirror labelling) keeps every opposition. -/
def relabel (g : Plane ≃ₗᵢ[ℝ] Plane) (p : Point) : Point := (g p.1, p.2)

theorem opp_relabel (g : Plane ≃ₗᵢ[ℝ] Plane) (p q : Point) :
    Opp (relabel g p) (relabel g q) ↔ Opp p q := by
  rw [opp_iff, opp_iff]
  simp [relabel, LinearIsometryEquiv.inner_map_map]

/-- Sliding places along their rays from A (any positive factors) keeps every opposition:
opposition depends only on the two rays from A. -/
theorem opp_towardA {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p q : Point) :
    Opp (towardA s p) (towardA t q) ↔ Opp p q := by
  unfold Opp
  rw [fromA_towardA, fromA_towardA, pair_smul_left, pair_smul_right]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : 0 ≤ t * (s * pair (fromA q) (fromA p)) :=
      mul_nonneg ht.le (mul_nonneg hs.le hn)
    linarith
  · intro h
    have : 0 < t * s := mul_pos ht hs
    nlinarith

/-! ## 9. The sign-only floor for readings across A (c4) -/

/-- The squashing map x ↦ x/(1+|x|). -/
lemma squash_strictMono : StrictMono (fun x : ℝ => x / (1 + |x|)) := by
  intro a b hab
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  simp only
  rw [div_lt_div_iff₀ ha hb]
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> nlinarith

lemma squash_bound (x : ℝ) : -1 ≤ x / (1 + |x|) ∧ x / (1 + |x|) ≤ 1 := by
  have h : 0 < 1 + |x| := by positivity
  have : |x / (1 + |x|)| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h]; linarith
  exact abs_le.1 this

/-- An admissible normalization (A11): x ↦ c·x/(1+|c·x|), c > 0. -/
def squashN (c : ℝ) (hc : 0 < c) : Normalization where
  toFun x := c * x / (1 + |c * x|)
  map_zero := by simp
  strictMono := fun a b hab =>
    squash_strictMono (show c * a < c * b from mul_lt_mul_of_pos_left hab hc)
  bounded := fun x => squash_bound (c * x)

/-- Every normalization stays strictly inside (−1, 1). -/
lemma norm_lt_one (n : Normalization) (x : ℝ) : n.toFun x < 1 :=
  lt_of_lt_of_le (n.strictMono (lt_add_one x)) (n.bounded (x + 1)).2

lemma norm_neg_one_lt (n : Normalization) (x : ℝ) : -1 < n.toFun x :=
  lt_of_le_of_lt (n.bounded (x - 1)).1 (n.strictMono (sub_one_lt x))

/-- Same sign (positive, zero or negative). -/
def SameSign (r r' : ℝ) : Prop := (0 < r ↔ 0 < r') ∧ (r < 0 ↔ r' < 0)

lemma norm_sameSign (n : Normalization) (x : ℝ) : SameSign x (n.toFun x) := by
  constructor
  · constructor
    · intro h; have := n.strictMono h; rwa [n.map_zero] at this
    · intro h; by_contra hx; push Not at hx
      have := n.strictMono.monotone hx; rw [n.map_zero] at this; linarith
  · constructor
    · intro h; have := n.strictMono h; rwa [n.map_zero] at this
    · intro h; by_contra hx; push Not at hx
      have := n.strictMono.monotone hx; rw [n.map_zero] at this; linarith

/-- Any target value of the right sign strictly inside (−1,1) is the L3 of a given raw change
under some admissible normalization. -/
theorem exists_norm_hitting {r y : ℝ} (hs : SameSign r y) (hy1 : -1 < y) (hy2 : y < 1) :
    ∃ n : Normalization, n.toFun r = y := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hy : y < 0 := hs.2.1 hr
    have hc : 0 < y / ((1 + y) * r) := div_pos_of_neg_of_neg hy (mul_neg_of_pos_of_neg (by linarith) hr)
    have hr0 : r ≠ 0 := hr.ne
    have hy0 : 1 + y ≠ 0 := by linarith
    refine ⟨squashN _ hc, ?_⟩
    show y / ((1 + y) * r) * r / (1 + |y / ((1 + y) * r) * r|) = y
    have h1 : y / ((1 + y) * r) * r = y / (1 + y) := by
      rw [div_mul_eq_mul_div, mul_comm (1 + y) r, mul_comm y r, mul_div_mul_left _ _ hr0]
    rw [h1, abs_of_neg (div_neg_of_neg_of_pos hy (by linarith))]
    have h2 : 1 + -(y / (1 + y)) = 1 / (1 + y) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [h2, div_div_eq_mul_div, div_mul_cancel₀ _ hy0, div_one]
  · subst hr
    have : y = 0 := by
      rcases lt_trichotomy y 0 with h | h | h
      · exact absurd (hs.2.2 h) (lt_irrefl 0)
      · exact h
      · exact absurd (hs.1.2 h) (lt_irrefl 0)
    exact ⟨squashN 1 one_pos, by simp [squashN, this]⟩
  · have hy : 0 < y := hs.1.1 hr
    have hc : 0 < y / ((1 - y) * r) := div_pos hy (mul_pos (by linarith) hr)
    have hr0 : r ≠ 0 := hr.ne'
    have hy0 : 1 - y ≠ 0 := by linarith
    refine ⟨squashN _ hc, ?_⟩
    show y / ((1 - y) * r) * r / (1 + |y / ((1 - y) * r) * r|) = y
    have h1 : y / ((1 - y) * r) * r = y / (1 - y) := by
      rw [div_mul_eq_mul_div, mul_comm (1 - y) r, mul_comm y r, mul_div_mul_left _ _ hr0]
    rw [h1, abs_of_pos (div_pos hy (by linarith))]
    have h2 : 1 + y / (1 - y) = 1 / (1 - y) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [h2, div_div_eq_mul_div, div_mul_cancel₀ _ hy0, div_one]

/-- **(c4) The sign-only floor.** Suppose a relation between the L3 values of two invocations is
meaningful across A, that is, its truth does not change when the two normalizations are
re-declared independently (ADDED, `hRel`). Then it depends only on the signs of the two raw
changes. -/
theorem cross_L3_sign_only (Rel : ℝ → ℝ → Prop)
    (hRel : ∀ (n₁ n₂ n₁' n₂' : Normalization) (r₁ r₂ : ℝ),
      Rel (n₁.toFun r₁) (n₂.toFun r₂) ↔ Rel (n₁'.toFun r₁) (n₂'.toFun r₂))
    {r₁ r₂ r₁' r₂' : ℝ} (h1 : SameSign r₁ r₁') (h2 : SameSign r₂ r₂')
    (n₁ n₂ : Normalization) :
    Rel (n₁.toFun r₁) (n₂.toFun r₂) ↔ Rel (n₁.toFun r₁') (n₂.toFun r₂') := by
  have s1 : SameSign r₁ (n₁.toFun r₁') := by
    have := norm_sameSign n₁ r₁'
    exact ⟨h1.1.trans this.1, h1.2.trans this.2⟩
  have s2 : SameSign r₂ (n₂.toFun r₂') := by
    have := norm_sameSign n₂ r₂'
    exact ⟨h2.1.trans this.1, h2.2.trans this.2⟩
  obtain ⟨m₁, hm₁⟩ := exists_norm_hitting s1 (norm_neg_one_lt n₁ _) (norm_lt_one n₁ _)
  obtain ⟨m₂, hm₂⟩ := exists_norm_hitting s2 (norm_neg_one_lt n₂ _) (norm_lt_one n₂ _)
  rw [hRel n₁ n₂ m₁ m₂ r₁ r₂, hm₁, hm₂]

/-- The floor is attained: a relation that reads only signs is meaningful across A. -/
theorem sign_rel_meaningful (R : Prop → Prop → Prop → Prop → Prop)
    (n₁ n₂ n₁' n₂' : Normalization) (r₁ r₂ : ℝ) :
    R (0 < n₁.toFun r₁) (n₁.toFun r₁ < 0) (0 < n₂.toFun r₂) (n₂.toFun r₂ < 0) ↔
    R (0 < n₁'.toFun r₁) (n₁'.toFun r₁ < 0) (0 < n₂'.toFun r₂) (n₂'.toFun r₂ < 0) := by
  have a := norm_sameSign n₁ r₁
  have b := norm_sameSign n₁' r₁
  have c := norm_sameSign n₂ r₂
  have d := norm_sameSign n₂' r₂
  rw [propext (a.1.symm.trans b.1), propext (a.2.symm.trans b.2),
    propext (c.1.symm.trans d.1), propext (c.2.symm.trans d.2)]

/-- (c6) With one shared normalization, L3 order across A is raw-change order. -/
theorem common_n_order (n : Normalization) (r₁ r₂ : ℝ) :
    n.toFun r₁ < n.toFun r₂ ↔ r₁ < r₂ :=
  n.strictMono.lt_iff_lt

end

#print axioms opp_needs_obtuse
#print axioms sector_not_opp
#print axioms joint_capacity_le
#print axioms no_four_opposed
#print axioms one_space_capacity
#print axioms tri_opp
#print axioms jointlyOpposed_prod
#print axioms joint_capacity_pow3
#print axioms check11
#print axioms joint_capacity_two
#print axioms opp_persists_outward
#print axioms opp_lost_needs_inward
#print axioms witness_refutes
#print axioms sameA_not_determined
#print axioms opp_relabel
#print axioms opp_towardA
#print axioms cross_L3_sign_only
#print axioms sign_rel_meaningful
#print axioms realise
#print axioms check43
#print axioms joint_capacity_three

end Obelisk.Deep2.G7
