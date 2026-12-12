import Mathlib

/-!
# The first-order duality at an extremal invariant polygon

Mathlib. A reading, on the plane geometry of `Analysis.Information.MemoryPolygon` and the extremal
carrier of `Analysis.Information.MemoryExtremal`. Response means are complex numbers; a family of
real-linear gates `σ g` (for the memory pair, `v ↦ v̄` and `v ↦ ω·v̄`) is damped by `a`. A polygon
with vertices `v i`, `i : ZMod k`, has edge `l` from `v l` to `v (l + 1)`. The **contact**
`c = (g, j, l)` is the image `a·σ_g(v j)` against edge `l`, with value

  `G c = cr(v (l+1) − v l, a·σ_g(v j) − v l)`,  `cr(z, w) = Re z · Im w − Im z · Re w`.

For a counter-clockwise polygon `G c ≥ 0` says the image is on the inner side of edge `l`; all
`G c ≥ 0` (`Feasible`) is invariance of the polygon under every damped gate. A contact is
**active** when `G c = 0`: the image lies on the line of edge `l`. `IsLocalMaxA` says the damping
`a` cannot be raised by any small joint move of the vertices and the damping.

Proved:
* `gordan`: **Gordan's alternative.** For finitely many linear functionals `fᵢ`, either one vector
  makes all of them positive, or a nonnegative combination with positive total weight vanishes.
  From the separation of the open positive orthant from the range of `d ↦ (fᵢ d)`.
* `G_line`: along a line `(v + t·u, a + t·b)` each contact value is a cubic in `t` whose linear
  coefficient is the explicit first variation `DG c u b`.
* `kkt`: **the first-order duality.** At a local maximum of the damping there are multipliers
  `λ_c ≥ 0`, positive in total and zero off the active contacts, with
  `Σ λ_c · DG c u 0 = 0` for every vertex move `u` (and `Σ λ_c · DG c 0 1 ≤ 0`). Otherwise some
  joint move of the vertices and `a` raises `a` and keeps every contact: the active ones to first
  order, the slack ones by continuity.
* `DG_scale`, `flow`: **the multipliers are a stationary mass flow.** Testing the duality with the
  vertex moves `u i = w i · v i` gives, for every weight `w`,
  `Σ_c λ_c ((C_l − s_c) w_l + s_c w_{l+1} − C_l w_j) = 0`, with `C_l = cr(v l, v (l+1))` and
  `s_c = cr(v l, a·σ_g(v j) − v l)`. An active contact sits at `x = (1 − t) v l + t v (l+1)` with
  `s_c = t·C_l`: mass `λ_c C_l` leaves vertex `j` and arrives at the ends of edge `l` in the
  barycentric shares `1 − t`, `t`. This is the stochastic table of the carrier, read on the dual
  side.
* `segment_bounds`: on a strictly convex counter-clockwise polygon (`C_l > 0`, every turn
  `cr(eₗ, eₗ₊₁) > 0`), feasibility puts every active contact inside its closed edge:
  `0 ≤ s_c ≤ C_l`.
* `no_source`: **the support of the multipliers is closed.** If no image of vertex `i` carries
  multiplier, then no supported contact on edge `i` sits off its far end and no supported
  contact on edge `i − 1` sits off its near end: every supported contact interior to an edge has
  both ends of that edge among the vertices with supported images (`closed_support`).

Numerically (`m = 4, 5` with `k = 3`; `m = 6, 10` with `k = 4`; `m = 7` with `k = 5`) the optimum has
exactly the `2k` contacts of the order-reversing pairing active and the multipliers of `kkt` are
uniform, `λ_c = 1/(2k)`, with the active gradients of rank `2k − 1` (the scale is the kernel).
-/

namespace ObeliskV6.Analysis.Information.MemoryDuality

open Filter Topology Complex

noncomputable section

/-! ## Gordan's alternative -/

/-- **Gordan's alternative.** Either some vector makes every `fᵢ` positive, or a nonnegative
combination of the `fᵢ` with positive total weight is zero. -/
theorem gordan {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] (f : ι → V →ₗ[ℝ] ℝ) :
    (∃ d, ∀ i, 0 < f i d) ∨
      ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ 0 < ∑ i, y i ∧ ∀ d, ∑ i, y i * f i d = 0 := by
  classical
  by_cases h : ∃ d, ∀ i, 0 < f i d
  · exact Or.inl h
  right
  push Not at h
  let F : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi f
  let s : Set (ι → ℝ) := {x | ∀ i, 0 < x i}
  have hs : Convex ℝ s := by
    intro x hx y hy p q hp hq hpq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hp.lt_or_eq with hp' | rfl
    · nlinarith [hx i, hy i, mul_pos hp' (hx i), mul_nonneg hq (hy i).le]
    · simp only [zero_add] at hpq; subst hpq; simpa using hy i
  have hso : IsOpen s := by
    have : s = ⋂ i, {x : ι → ℝ | 0 < x i} := by ext x; simp [s]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ht : Convex ℝ (LinearMap.range F : Set (ι → ℝ)) := (LinearMap.range F).convex
  have disj : Disjoint s (LinearMap.range F : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨d, rfl⟩
    obtain ⟨i, hi⟩ := h d
    exact absurd (hx i) (not_lt.mpr (by simpa [F] using hi))
  obtain ⟨g, u, hgs, hgt⟩ := geometric_hahn_banach_open hs hso ht disj
  have hu : u ≤ 0 := by simpa using hgt 0 (LinearMap.range F).zero_mem
  have hzero : ∀ d, g (F d) = 0 := by
    intro d
    by_contra hne
    have := hgt (F (((u - 1) / g (F d)) • d)) (LinearMap.mem_range_self F _)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have h1 : g (fun _ => 1) < 0 := lt_of_lt_of_le (hgs _ fun _ => one_pos) hu
  have hlin : ∀ x : ι → ℝ, g x = ∑ i, x i * g (Pi.single i 1) := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  refine ⟨fun i => -g (Pi.single i 1), fun i => ?_, ?_, fun d => ?_⟩
  · by_contra hneg
    push Not at hneg
    set ε := g (Pi.single i 1) / (-g fun _ => 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem : (Pi.single i 1 + ε • fun _ => (1 : ℝ)) ∈ s := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have : (0 : ℝ) ≤ Pi.single (M := fun _ => ℝ) i 1 j := by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      linarith
    have := hgs _ hmem
    rw [map_add, map_smul, smul_eq_mul] at this
    have he : ε * g (fun _ => 1) = -g (Pi.single i 1) := by
      rw [hε, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self h1.ne]; ring
    linarith
  · have := hlin fun _ => 1
    simp only [one_mul] at this
    rw [Finset.sum_neg_distrib, ← this]
    linarith
  · have := hzero d
    rw [hlin] at this
    simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [F, mul_comm]

/-! ## Contacts -/

/-- The cross product of two plane vectors. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

variable {k : ℕ} {ι : Type*}

/-- A contact: a gate, a vertex whose image is tested, and an edge it is tested against. -/
abbrev Contact (k : ℕ) (ι : Type*) := ι × ZMod k × ZMod k

/-- The contact value: the image `a·σ_g(v j)` against edge `l` (nonnegative on the inner side). -/
def G (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) (c : Contact k ι) : ℝ :=
  cr (v (c.2.2 + 1) - v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)

/-- Every damped gate keeps the polygon: every image is on the inner side of every edge. -/
def Feasible (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) : Prop :=
  ∀ c, 0 ≤ G σ v a c

/-- The damping `a` is locally largest among invariant polygons near `v`. -/
def IsLocalMaxA (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) : Prop :=
  Feasible σ v a ∧ ∀ᶠ p in 𝓝 (v, a), Feasible σ p.1 p.2 → p.2 ≤ a

/-- The first variation of a contact value under the move `(u, b)`. -/
def DG (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) (c : Contact k ι) (u : ZMod k → ℂ)
    (b : ℝ) : ℝ :=
  cr (v (c.2.2 + 1) - v c.2.2) (b • σ c.1 (v c.2.1) + a • σ c.1 (u c.2.1) - u c.2.2) +
    cr (u (c.2.2 + 1) - u c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)

/-- The first variation as a linear functional of the move. -/
def DGL (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) (c : Contact k ι) :
    ((ZMod k → ℂ) × ℝ) →ₗ[ℝ] ℝ where
  toFun p := DG σ v a c p.1 p.2
  map_add' p q := by
    simp only [DG, cr, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul, add_re, add_im,
      sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
    ring
  map_smul' r p := by
    simp only [DG, cr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul,
      add_re, add_im, sub_re, sub_im, smul_re, smul_im, RingHom.id_apply, mul_smul]
    ring

/-- **Each contact value is a cubic along a line**, with linear coefficient `DG`. -/
theorem G_line (σ : ι → ℂ →ₗ[ℝ] ℂ) (v u : ZMod k → ℂ) (a b t : ℝ) (c : Contact k ι) :
    G σ (v + t • u) (a + t * b) c =
      G σ v a c + t * DG σ v a c u b +
        t ^ 2 * (cr (v (c.2.2 + 1) - v c.2.2) (b • σ c.1 (u c.2.1)) +
          cr (u (c.2.2 + 1) - u c.2.2) (b • σ c.1 (v c.2.1) + a • σ c.1 (u c.2.1) - u c.2.2)) +
        t ^ 3 * cr (u (c.2.2 + 1) - u c.2.2) (b • σ c.1 (u c.2.1)) := by
  simp only [G, DG, cr, Pi.add_apply, Pi.smul_apply, map_add, map_smul, add_smul, add_re, add_im,
    sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- A cubic `c₀ + c₁t + c₂t² + c₃t³` with `c₀ > 0`, or `c₀ = 0 < c₁`, is positive for small
`t > 0`. -/
theorem cubic_pos (c0 c1 c2 c3 : ℝ) (h0 : 0 ≤ c0) (h : 0 < c0 ∨ 0 < c1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c0 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 := by
  rcases h0.lt_or_eq with hc0 | hc0
  · have hc : Continuous fun t : ℝ => c0 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 := by fun_prop
    have := (hc.tendsto 0).eventually_const_lt (by simpa using hc0)
    exact nhdsWithin_le_nhds this
  · have hc1 : 0 < c1 := h.resolve_left (by rw [← hc0]; exact lt_irrefl 0)
    subst hc0
    have hq : Continuous fun t : ℝ => c1 + t * c2 + t ^ 2 * c3 := by fun_prop
    have hq' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c1 + t * c2 + t ^ 2 * c3 :=
      nhdsWithin_le_nhds ((hq.tendsto 0).eventually_const_lt (by simpa using hc1))
    filter_upwards [hq', self_mem_nhdsWithin] with t ht (htp : 0 < t)
    have : 0 < t * (c1 + t * c2 + t ^ 2 * c3) := mul_pos htp ht
    nlinarith [this]

/-- A dependent `if` with `0` off the predicate sums over the subtype. -/
theorem sum_dite_zero {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : ∀ a, p a → ℝ) :
    ∑ c, (if h : p c then f c h else 0) = ∑ c : {a // p a}, f c.1 c.2 := by
  rw [← Finset.sum_filter_of_ne (p := p) fun c _ hc => by by_contra h; simp [h] at hc]
  rw [Finset.sum_subtype (Finset.univ.filter p) (p := p) fun x => by simp]
  exact Finset.sum_congr rfl fun c _ => by simp [c.2]

/-- **The first-order duality at a local maximum of the damping.** There are multipliers `λ ≥ 0`
on the contacts, positive in total, zero off the active contacts, such that the first variation
`Σ λ_c DG c u 0` vanishes for every vertex move `u`, and `Σ λ_c DG c 0 1 ≤ 0`. -/
theorem kkt [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ)
    (hmax : IsLocalMaxA σ v a) :
    ∃ lam : Contact k ι → ℝ, (∀ c, 0 ≤ lam c) ∧ (∀ c, lam c ≠ 0 → G σ v a c = 0) ∧
      0 < ∑ c, lam c ∧ (∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) ∧
      ∑ c, lam c * DG σ v a c 0 1 ≤ 0 := by
  classical
  let A := {c : Contact k ι // G σ v a c = 0}
  let f : Option A → ((ZMod k → ℂ) × ℝ) →ₗ[ℝ] ℝ := fun o =>
    match o with
    | none => LinearMap.snd ℝ (ZMod k → ℂ) ℝ
    | some c => DGL σ v a c.1
  rcases gordan f with ⟨⟨u, b⟩, hd⟩ | ⟨y, hy0, hysum, hy⟩
  · -- a joint move raises `a` and keeps every contact
    exfalso
    have hb : 0 < b := hd none
    have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), Feasible σ (v + t • u) (a + t * b) := by
      refine Filter.eventually_all.mpr fun c => ?_
      have hc0 := hmax.1 c
      have key : 0 < G σ v a c ∨ 0 < DG σ v a c u b := by
        rcases hc0.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr (hd (some ⟨c, h.symm⟩))
      filter_upwards [cubic_pos _ _ _ _ hc0 key] with t ht
      rw [G_line]
      exact ht.le
    have hlim : Tendsto (fun t : ℝ => (v + t • u, a + t * b)) (𝓝[>] 0) (𝓝 (v, a)) := by
      have hc : Continuous fun t : ℝ => (v + t • u, a + t * b) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_smul, add_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2, ht3⟩ :=
      ((hlim.eventually hmax.2).and (hfeas.and self_mem_nhdsWithin)).exists
    have := ht1 ht2
    have : 0 < t * b := mul_pos ht3 hb
    simp only at *
    linarith
  · -- the dual certificate
    let lam : Contact k ι → ℝ := fun c => if h : G σ v a c = 0 then y (some ⟨c, h⟩) else 0
    have hlam0 : ∀ c, 0 ≤ lam c := fun c => by
      simp only [lam]; split_ifs <;> simp [hy0]
    have hsupp : ∀ c, lam c ≠ 0 → G σ v a c = 0 := fun c hc => by
      by_contra h; simp [lam, h] at hc
    have hsum : ∀ X : Contact k ι → ℝ, ∑ c, lam c * X c = ∑ c : A, y (some c) * X c.1 := by
      intro X
      have e : ∀ c, lam c * X c =
          if h : G σ v a c = 0 then y (some ⟨c, h⟩) * X c else 0 := by
        intro c; simp only [lam]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun c _ => e c]
      exact sum_dite_zero _ (fun c h => y (some ⟨c, h⟩) * X c)
    have hy' : ∀ u b, y none * b + ∑ c, lam c * DG σ v a c u b = 0 := by
      intro u b
      have := hy (u, b)
      rw [Fintype.sum_option] at this
      rw [hsum]
      simpa [f, DGL] using this
    have hpos : 0 < ∑ c, lam c := by
      have hs1 : ∑ c, lam c = ∑ c : A, y (some c) := by simpa using hsum fun _ => 1
      rw [hs1]
      rw [Fintype.sum_option] at hysum
      by_contra hle
      push Not at hle
      have hz : ∀ c : A, y (some c) = 0 := fun c =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hy0 (some c))).mp
          (le_antisymm hle (Finset.sum_nonneg fun c _ => hy0 (some c))) c (Finset.mem_univ _)
      have h1 := hy' 0 1
      rw [hsum] at h1
      simp only [hz, zero_mul, Finset.sum_const_zero, add_zero, mul_one] at h1
      have : ∑ c : A, y (some c) = 0 := by simp [hz]
      linarith
    refine ⟨lam, hlam0, hsupp, hpos, fun u => ?_, ?_⟩
    · simpa using hy' u 0
    · have := hy' 0 1
      have := hy0 none
      linarith

/-! ## The multipliers as a mass flow -/

/-- **The radial first variation at an active contact.** Under the vertex move `u i = w i · v i`,
an active contact `(g, j, l)` varies by `(C_l − s) w_l + s w_{l+1} − C_l w_j`, with
`C_l = cr(v l, v (l+1))` and `s = cr(v l, a·σ_g(v j) − v l)`. -/
theorem DG_scale (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) (c : Contact k ι)
    (w : ZMod k → ℝ) (hc : G σ v a c = 0) :
    DG σ v a c (fun i => w i • v i) 0 =
      (cr (v c.2.2) (v (c.2.2 + 1)) - cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) * w c.2.2 +
        cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) * w (c.2.2 + 1) -
          cr (v c.2.2) (v (c.2.2 + 1)) * w c.2.1 := by
  simp only [G, DG, cr, map_smul, zero_smul, zero_add, sub_re, sub_im, smul_re, smul_im,
    smul_eq_mul] at hc ⊢
  linear_combination (w c.2.1 + w (c.2.2 + 1)) * hc

/-- **The multipliers are a stationary flow.** For every weight `w` on the vertices,
`Σ_c λ_c ((C_l − s_c) w_l + s_c w_{l+1} − C_l w_j) = 0`. -/
theorem flow (σ : ι → ℂ →ₗ[ℝ] ℂ) [Fintype ι] [NeZero k] (v : ZMod k → ℂ) (a : ℝ)
    (lam : Contact k ι → ℝ) (hsupp : ∀ c, lam c ≠ 0 → G σ v a c = 0)
    (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (w : ZMod k → ℝ) :
    ∑ c, lam c * ((cr (v c.2.2) (v (c.2.2 + 1)) - cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) *
        w c.2.2 + cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) * w (c.2.2 + 1) -
          cr (v c.2.2) (v (c.2.2 + 1)) * w c.2.1) = 0 := by
  rw [← hu fun i => w i • v i]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : lam c = 0
  · simp [h]
  · rw [DG_scale σ v a c w (hsupp c h)]

/-- **An active contact lies in its closed edge.** On a counter-clockwise polygon with convex turns
at both ends of edge `l`, a feasible active contact has `0 ≤ s ≤ C_l`. -/
theorem segment_bounds (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ) (hF : Feasible σ v a)
    (c : Contact k ι) (hc : G σ v a c = 0)
    (hC : 0 < cr (v c.2.2) (v (c.2.2 + 1)))
    (hturn₁ : 0 < cr (v (c.2.2 + 1) - v c.2.2) (v (c.2.2 + 1 + 1) - v (c.2.2 + 1)))
    (hturn₀ : 0 < cr (v c.2.2 - v (c.2.2 - 1)) (v (c.2.2 + 1) - v c.2.2)) :
    0 ≤ cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) ∧
      cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) ≤ cr (v c.2.2) (v (c.2.2 + 1)) := by
  obtain ⟨g, j, l⟩ := c
  have h1 := hF (g, j, l + 1)
  have h0 := hF (g, j, l - 1)
  simp only [G, sub_add_cancel] at h1 h0 hc
  simp only at hC hturn₁ hturn₀ ⊢
  set x := a • σ g (v j)
  simp only [cr, sub_re, sub_im] at h1 h0 hc hC hturn₁ hturn₀ ⊢
  constructor
  · -- `s · cr(e_{l−1}, e_l) = C · G(l−1) + (cr(v l, v (l−1))) · G(l)`
    have key : ((v l).re * (x.im - (v l).im) - (v l).im * (x.re - (v l).re)) *
        (((v l).re - (v (l - 1)).re) * ((v (l + 1)).im - (v l).im) -
          ((v l).im - (v (l - 1)).im) * ((v (l + 1)).re - (v l).re)) =
        ((v l).re * (v (l + 1)).im - (v l).im * (v (l + 1)).re) *
          (((v l).re - (v (l - 1)).re) * (x.im - (v (l - 1)).im) -
            ((v l).im - (v (l - 1)).im) * (x.re - (v (l - 1)).re)) +
        ((v l).re * (v (l - 1)).im - (v l).im * (v (l - 1)).re) *
          (((v (l + 1)).re - (v l).re) * (x.im - (v l).im) -
            ((v (l + 1)).im - (v l).im) * (x.re - (v l).re)) := by ring
    rw [hc, mul_zero, add_zero] at key
    by_contra hneg
    push Not at hneg
    have : ((v l).re * (x.im - (v l).im) - (v l).im * (x.re - (v l).re)) *
        (((v l).re - (v (l - 1)).re) * ((v (l + 1)).im - (v l).im) -
          ((v l).im - (v (l - 1)).im) * ((v (l + 1)).re - (v l).re)) < 0 :=
      mul_neg_of_neg_of_pos hneg hturn₀
    nlinarith [mul_nonneg hC.le h0]
  · -- `(C − s) · cr(e_l, e_{l+1}) = C · G(l+1) − cr(v l, e_{l+1}) · G(l)`
    have key : (((v l).re * (v (l + 1)).im - (v l).im * (v (l + 1)).re) -
          ((v l).re * (x.im - (v l).im) - (v l).im * (x.re - (v l).re))) *
        (((v (l + 1)).re - (v l).re) * ((v (l + 1 + 1)).im - (v (l + 1)).im) -
          ((v (l + 1)).im - (v l).im) * ((v (l + 1 + 1)).re - (v (l + 1)).re)) =
        ((v l).re * (v (l + 1)).im - (v l).im * (v (l + 1)).re) *
          (((v (l + 1 + 1)).re - (v (l + 1)).re) * (x.im - (v (l + 1)).im) -
            ((v (l + 1 + 1)).im - (v (l + 1)).im) * (x.re - (v (l + 1)).re)) -
        ((v l).re * ((v (l + 1 + 1)).im - (v (l + 1)).im) -
            (v l).im * ((v (l + 1 + 1)).re - (v (l + 1)).re)) *
          (((v (l + 1)).re - (v l).re) * (x.im - (v l).im) -
            ((v (l + 1)).im - (v l).im) * (x.re - (v l).re)) := by ring
    rw [hc, mul_zero, sub_zero] at key
    by_contra hneg
    push Not at hneg
    have : (((v l).re * (v (l + 1)).im - (v l).im * (v (l + 1)).re) -
          ((v l).re * (x.im - (v l).im) - (v l).im * (x.re - (v l).re))) *
        (((v (l + 1)).re - (v l).re) * ((v (l + 1 + 1)).im - (v (l + 1)).im) -
          ((v (l + 1)).im - (v l).im) * ((v (l + 1 + 1)).re - (v (l + 1)).re)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hturn₁
    nlinarith [mul_nonneg hC.le h1]

/-- A strictly convex counter-clockwise polygon around `0`. -/
structure StrictCcw (v : ZMod k → ℂ) : Prop where
  ccw : ∀ l, 0 < cr (v l) (v (l + 1))
  turn : ∀ l, 0 < cr (v (l + 1) - v l) (v (l + 1 + 1) - v (l + 1))

/-- **No source, no sink: the support of the multipliers is closed.** At a dual certificate on a
feasible strictly convex polygon, if no image of vertex `i` carries multiplier, then every
supported contact on edge `i` sits at its far end (`s = C`) and every supported contact on edge
`i − 1` sits at its near end (`s = 0`). -/
theorem no_source [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ)
    (hF : Feasible σ v a) (hv : StrictCcw v)
    (lam : Contact k ι → ℝ) (hlam0 : ∀ c, 0 ≤ lam c) (hsupp : ∀ c, lam c ≠ 0 → G σ v a c = 0)
    (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (i : ZMod k)
    (hi : ∀ c : Contact k ι, c.2.1 = i → lam c = 0) (c : Contact k ι) :
    (c.2.2 = i → lam c * (cr (v c.2.2) (v (c.2.2 + 1)) -
        cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) = 0) ∧
      (c.2.2 + 1 = i → lam c * cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) = 0) := by
  classical
  have hfl := flow σ v a lam hsupp hu (fun l => if l = i then 1 else 0)
  -- each term is nonnegative once the source term vanishes
  set T : Contact k ι → ℝ := fun c =>
    lam c * ((cr (v c.2.2) (v (c.2.2 + 1)) - cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) *
      (if c.2.2 = i then 1 else 0)) +
    lam c * (cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) * (if c.2.2 + 1 = i then 1 else 0))
    with hT
  have hseg : ∀ c, lam c ≠ 0 → 0 ≤ cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) ∧
      cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) ≤ cr (v c.2.2) (v (c.2.2 + 1)) := by
    intro c hc
    refine segment_bounds σ v a hF c (hsupp c hc) (hv.ccw _) (hv.turn _) ?_
    have := hv.turn (c.2.2 - 1)
    simpa [sub_add_cancel] using this
  have hTnn : ∀ c, 0 ≤ T c := by
    intro c
    by_cases h0 : lam c = 0
    · simp [hT, h0]
    obtain ⟨hs0, hs1⟩ := hseg c h0
    have := hlam0 c
    refine add_nonneg (mul_nonneg this (mul_nonneg (by linarith) ?_))
      (mul_nonneg this (mul_nonneg hs0 ?_)) <;> split_ifs <;> norm_num
  have hTsum : ∑ c, T c = 0 := by
    rw [← hfl]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsrc : lam c * (cr (v c.2.2) (v (c.2.2 + 1)) * (if c.2.1 = i then 1 else 0)) = 0 := by
      by_cases h : c.2.1 = i
      · simp [hi c h]
      · simp [h]
    simp only [hT]
    linear_combination hsrc
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hTnn c).mp hTsum c (Finset.mem_univ _)
  by_cases h0 : lam c = 0
  · simp [h0]
  obtain ⟨hs0, hs1⟩ := hseg c h0
  have hl := hlam0 c
  have hA : 0 ≤ lam c * ((cr (v c.2.2) (v (c.2.2 + 1)) -
      cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) * (if c.2.2 = i then 1 else 0)) :=
    mul_nonneg hl (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
  have hB : 0 ≤ lam c * (cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) *
      (if c.2.2 + 1 = i then 1 else 0)) :=
    mul_nonneg hl (mul_nonneg hs0 (by split_ifs <;> norm_num))
  have eA : lam c * ((cr (v c.2.2) (v (c.2.2 + 1)) -
      cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2)) * (if c.2.2 = i then 1 else 0)) = 0 := by
    simp only [hT] at hz; linarith
  have eB : lam c * (cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) *
      (if c.2.2 + 1 = i then 1 else 0)) = 0 := by
    simp only [hT] at hz; linarith
  constructor
  · intro hl'
    simpa [hl'] using eA
  · intro hl'
    simpa [hl'] using eB

/-- **The supported vertices are closed under the flow.** At a dual certificate on a feasible
strictly convex polygon, a supported contact strictly inside edge `l` (`0 < s < C_l`) has both
ends `l`, `l + 1` among the vertices that send a supported image. -/
theorem closed_support [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ)
    (hF : Feasible σ v a) (hv : StrictCcw v)
    (lam : Contact k ι → ℝ) (hlam0 : ∀ c, 0 ≤ lam c) (hsupp : ∀ c, lam c ≠ 0 → G σ v a c = 0)
    (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (c : Contact k ι) (hc : lam c ≠ 0)
    (hs0 : 0 < cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2))
    (hs1 : cr (v c.2.2) (a • σ c.1 (v c.2.1) - v c.2.2) < cr (v c.2.2) (v (c.2.2 + 1))) :
    (∃ c' : Contact k ι, c'.2.1 = c.2.2 ∧ lam c' ≠ 0) ∧
      (∃ c' : Contact k ι, c'.2.1 = c.2.2 + 1 ∧ lam c' ≠ 0) := by
  constructor
  · by_contra h
    push Not at h
    have := (no_source σ v a hF hv lam hlam0 hsupp hu c.2.2 h c).1 rfl
    rcases mul_eq_zero.mp this with h' | h'
    · exact hc h'
    · linarith
  · by_contra h
    push Not at h
    have := (no_source σ v a hF hv lam hlam0 hsupp hu (c.2.2 + 1) h c).2 rfl
    rcases mul_eq_zero.mp this with h' | h'
    · exact hc h'
    · linarith

/-! ## Two more test moves -/

theorem cr_eq_im (z w : ℂ) : cr z w = (starRingEnd ℂ z * w).im := by
  simp [cr, mul_im]; ring

theorem abs_cr_le (z w : ℂ) : |cr z w| ≤ ‖z‖ * ‖w‖ := by
  rw [cr_eq_im]
  calc |(starRingEnd ℂ z * w).im| ≤ ‖starRingEnd ℂ z * w‖ := abs_im_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, RCLike.norm_conj]

/-- **The translation identity.** Translating every vertex by `w` moves each image by `a·σ w`:
`Σ_c λ_c · cr(e_l, a·σ_g w − w) = 0` for every `w`. -/
theorem translate [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ)
    (lam : Contact k ι → ℝ) (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (w : ℂ) :
    ∑ c, lam c * cr (v (c.2.2 + 1) - v c.2.2) (a • σ c.1 w - w) = 0 := by
  rw [← hu fun _ => w]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [DG, cr]

/-- **The support is not on one edge.** With length-keeping gates and `0 ≤ a < 1`, the supported
contacts of a dual certificate do not all lie on one edge `l₀`: translating that edge outward along
its normal frees every contact on it, the image moving by at most `a` times as much. -/
theorem not_one_edge [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ)
    (hiso : ∀ g z, ‖σ g z‖ = ‖z‖) (v : ZMod k → ℂ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (lam : Contact k ι → ℝ) (hlam0 : ∀ c, 0 ≤ lam c) (hpos : 0 < ∑ c, lam c)
    (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (l₀ : ZMod k) (he : v (l₀ + 1) ≠ v l₀)
    (hone : ∀ c, lam c ≠ 0 → c.2.2 = l₀) : False := by
  classical
  set e := v (l₀ + 1) - v l₀ with he_def
  have he0 : 0 < ‖e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  set n : ℂ := e * (-Complex.I) with hn
  have hnorm : ‖n‖ = ‖e‖ := by simp [hn]
  have hcrn : cr e n = -‖e‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [cr, hn]; ring
  set u : ZMod k → ℂ := fun i => if i = l₀ ∨ i = l₀ + 1 then n else 0 with hu_def
  have hterm : ∀ c, 0 ≤ lam c * DG σ v a c u 0 ∧ (lam c ≠ 0 → 0 < lam c * DG σ v a c u 0) := by
    intro c
    by_cases h0 : lam c = 0
    · simp [h0]
    have hl := hone c h0
    obtain ⟨g, j, l⟩ := c
    simp only at hl
    subst hl
    have hu1 : u (l + 1) - u l = 0 := by simp [hu_def]
    have hy : ‖u j‖ ≤ ‖e‖ := by
      simp only [hu_def]; split_ifs <;> simp [hnorm]
    have hDG : DG σ v a (g, j, l) u 0 = a * cr e (σ g (u j)) + ‖e‖ ^ 2 := by
      simp only [DG, hu1, zero_smul, zero_add]
      have : u l = n := by simp [hu_def]
      rw [this]
      simp only [cr, he_def, sub_re, sub_im, smul_re, smul_im, smul_eq_mul, zero_re, zero_im] at hcrn ⊢
      linarith
    have hb : |cr e (σ g (u j))| ≤ ‖e‖ ^ 2 := by
      calc |cr e (σ g (u j))| ≤ ‖e‖ * ‖σ g (u j)‖ := abs_cr_le _ _
        _ ≤ ‖e‖ * ‖e‖ := by rw [hiso]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = ‖e‖ ^ 2 := by ring
    have hpos' : 0 < DG σ v a (g, j, l) u 0 := by
      rw [hDG]
      have := neg_abs_le (cr e (σ g (u j)))
      nlinarith [sq_pos_of_pos he0]
    have hl0 := lt_of_le_of_ne (hlam0 (g, j, l)) (Ne.symm h0)
    exact ⟨(mul_pos hl0 hpos').le, fun _ => mul_pos hl0 hpos'⟩
  obtain ⟨c₀, -, hc₀⟩ : ∃ c ∈ Finset.univ, lam c ≠ 0 := by
    by_contra h; push Not at h; simp [Finset.sum_eq_zero fun c hc => h c hc] at hpos
  have : 0 < ∑ c, lam c * DG σ v a c u 0 :=
    Finset.sum_pos' (fun c _ => (hterm c).1) ⟨c₀, Finset.mem_univ _, (hterm c₀).2 hc₀⟩
  rw [hu u] at this
  exact lt_irrefl 0 this

/-- **The homothety identity at a vertex.** Scaling the polygon about vertex `i` (a translation by
`−v i` up to the null scaling): with `h_l(x) = cr(e_l, x − v l)` the height over edge `l`,
`Σ_c λ_c (h_l(v i) − h_l(a·σ_g(v i))) = 0`. On edges through `v i` the term is `−G ≤ 0`; on a
triangle the opposite edge has `v i` as its unique farthest point, so its terms are positive. -/
theorem homothety [Fintype ι] [NeZero k] (σ : ι → ℂ →ₗ[ℝ] ℂ) (v : ZMod k → ℂ) (a : ℝ)
    (lam : Contact k ι → ℝ) (hu : ∀ u, ∑ c, lam c * DG σ v a c u 0 = 0) (i : ZMod k) :
    ∑ c, lam c * (cr (v (c.2.2 + 1) - v c.2.2) (v i - v c.2.2) - G σ v a (c.1, i, c.2.2)) = 0 := by
  have := translate σ v a lam hu (v i)
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at this
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [G, cr, sub_re, sub_im]
  ring

end

end ObeliskV6.Analysis.Information.MemoryDuality
