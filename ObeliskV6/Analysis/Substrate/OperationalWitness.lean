import ObeliskV6.Analysis.Substrate.OperationalAffineModel
import ObeliskV6.Analysis.Substrate.AutDimension

/-!
# The operational axioms have models: the segment and the rebit disk

Mathlib, over `ℝ`. `OperationalAffineModel.exists_quadraticLaw_geometry` reconstructs the quadratic
law from any `AffineReciprocalModel`. This module exhibits two models so both the reconstruction
and its dimension-forcing theorem (`AutDimension.finrank_eq_three_of_autOne_nontrivial_abelian`)
are non-vacuous:
1. `segmentModel`: the 1D classical segment `[−1, 1]` (`dim E = 2`, trivial `Aut₁`).
2. `diskModel`: the 2D rebit closed unit disk `{(x, y) | x² + y² ≤ 1}` with pure states on `S¹`
   and reciprocal response `(1 + p₁ x₁ + p₂ x₂)/2` (`dim E = 3`, `Aut₁ ≃ SO(2)` nontrivial and
   abelian).

**Proved.**
* `segmentModel`, `model_exists`, `segment_reconstructs`: the 1D segment satisfies every field of
  `AffineReciprocalModel`.
* `diskModel`: the 2D closed unit disk satisfies every field of `AffineReciprocalModel`.
* `disk_reconstructs_with_autOne`: the reconstructed `QuadraticLaw` on `ℝ × (ℝ × ℝ)` is formally
  real and has a nontrivial abelian special automorphism group `Aut₁`, jointly witnessing
  `OperationalAffineModel.exists_quadraticLaw_geometry` and
  `AutDimension.finrank_eq_three_of_autOne_nontrivial_abelian`.

Scope note: the binary `spectral` decomposition and global `reciprocal` axioms of
`AffineReciprocalModel` restrict models to Jordan rank 2 (spin factors / balls). Combining with
`Aut₁` abelian (`AutDimension`) further selects the 2D real rebit disk (`dim E = 3`, `SO(2)`),
excluding the 3D complex qubit Bloch ball (`dim E = 4`, non-abelian `SO(3)`).
-/

namespace Obelisk.Substrate.Operational

open Set

theorem segment_pure {p : ℝ} (hp : p ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ) : p = -1 ∨ p = 1 := by
  rw [Set.extremePoints_Icc (by norm_num)] at hp
  simpa using hp

theorem one_pure : (1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
  rw [Set.extremePoints_Icc (by norm_num)]; simp

theorem neg_one_pure : (-1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
  rw [Set.extremePoints_Icc (by norm_num)]; simp

/-- The reciprocal response of the pure state `p` to the point `x`: `(1 + p x)/2`. -/
noncomputable def segmentEffect (p : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := (1 + p * x) / 2
  linear := (p / 2) • LinearMap.id
  map_vadd' x v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

theorem segmentEffect_apply (p x : ℝ) : segmentEffect p x = (1 + p * x) / 2 := rfl

/-- **The segment is a model of the operational axioms.** -/
noncomputable def segmentModel : AffineReciprocalModel ℝ where
  state := Icc (-1) 1
  nonempty := ⟨0, by norm_num⟩
  convex := convex_Icc _ _
  spans := affineSpan_eq_top_of_nonempty_interior (by
    rw [(convex_Icc (-1 : ℝ) 1).convexHull_eq, interior_Icc]; exact ⟨0, by norm_num⟩)
  effect p := segmentEffect p
  calibrated p := by
    rw [segmentEffect_apply]
    rcases segment_pure p.2 with h | h <;> rw [h] <;> norm_num
  effect_range p x hx := by
    rw [segmentEffect_apply]
    obtain ⟨h1, h2⟩ := hx
    rcases segment_pure p.2 with h | h <;> rw [h] <;> constructor <;> linarith
  reciprocal p q := by
    rw [segmentEffect_apply, segmentEffect_apply, mul_comm]
  spectral x hx := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨⟨1, one_pure⟩, ⟨-1, neg_one_pure⟩, (1 + x) / 2, by linarith, by linarith, ?_, ?_⟩
    · show segmentEffect 1 (-1) = 0
      rw [segmentEffect_apply]; norm_num
    · simp only [smul_eq_mul]; ring

/-- The operational axioms are consistent: the structure is inhabited. -/
theorem model_exists : Nonempty (AffineReciprocalModel ℝ) := ⟨segmentModel⟩

/-- The reconstruction theorem applies to the segment. -/
theorem segment_reconstructs :
    ∃ c : ℝ, ∃ J : QuadraticLaw (ℝ × ℝ),
      c ∈ segmentModel.state ∧ J.e = prepare c :=
  let ⟨c, J, hc, he, _⟩ := segmentModel.exists_quadraticLaw_geometry
  ⟨c, J, hc, he⟩

/-! ### The 2D rebit closed unit disk witness (`dim E = 3`, `Aut₁ ≃ SO(2)` nontrivial abelian) -/

/-- The closed unit disk `{(x, y) | x² + y² ≤ 1}` in `ℝ × ℝ`. -/
def unitDisk : Set (ℝ × ℝ) := {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1}

lemma disk_convex : Convex ℝ unitDisk := by
  intro x hx y hy a b ha hb hab
  change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤ 1
  have h1 : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
  have h2 : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := hy
  have hid : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 =
      a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
    rw [show a = 1 - b by linarith]; ring
  have ha1 : a * (x.1 ^ 2 + x.2 ^ 2) ≤ a := by nlinarith
  have hb1 : b * (y.1 ^ 2 + y.2 ^ 2) ≤ b := by nlinarith
  have hnn : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
    positivity
  linarith

lemma disk_extreme_iff {p : ℝ × ℝ} :
    p ∈ unitDisk.extremePoints ℝ ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := by
  constructor
  · intro hp
    have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
    by_contra hne
    have hlt : p.1 ^ 2 + p.2 ^ 2 < 1 := lt_of_le_of_ne hle hne
    by_cases hp0 : p = (0, 0)
    · have hmem : p ∈ openSegment ℝ ((1 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hp0]; ext <;> norm_num
      have h1 : ((1 : ℝ), (0 : ℝ)) ∈ unitDisk := by show (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num
      have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ unitDisk := by show (-1 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num
      have heq := hp.2 h1 h2 hmem
      rw [hp0] at heq
      have := congrArg Prod.fst heq
      norm_num at this
    · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        rcases lt_or_eq_of_le (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2) with h | h
        · exact h
        · exfalso; apply hp0; ext <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      let r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr1 : r < 1 := by
        have hsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
        nlinarith
      let u : ℝ × ℝ := (p.1 / r, p.2 / r)
      let v : ℝ × ℝ := (-(p.1 / r), -(p.2 / r))
      have hu : u ∈ unitDisk := by
        show (p.1 / r) ^ 2 + (p.2 / r) ^ 2 ≤ 1
        have hsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
        have : (p.1 / r) ^ 2 + (p.2 / r) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / r ^ 2 := by ring
        rw [this, ← hsq, div_self (sq_pos_of_pos hr0).ne']
      have hv : v ∈ unitDisk := by
        show (-(p.1 / r)) ^ 2 + (-(p.2 / r)) ^ 2 ≤ 1
        simpa [u, unitDisk] using hu
      have hseg : p ∈ openSegment ℝ u v := by
        refine ⟨(1 + r) / 2, (1 - r) / 2, by linarith, by linarith, by ring, ?_⟩
        ext <;> simp [u, v] <;> field_simp [hr0.ne'] <;> ring
      have heq := hp.2 hu hv hseg
      have hsq : u.1 ^ 2 + u.2 ^ 2 = 1 := by
        have hsq' : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
        simp only [u]
        have : (p.1 / r) ^ 2 + (p.2 / r) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / r ^ 2 := by ring
        rw [this, ← hsq', div_self (sq_pos_of_pos hr0).ne']
      rw [heq] at hsq
      linarith
  · intro hp
    refine ⟨by exact hp.le, ?_⟩
    intro x hx y hy hseg
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
    have h1 : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
    have h2 : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := hy
    have hp1 : p.1 = a * x.1 + b * y.1 := by simpa using congrArg Prod.fst heq.symm
    have hp2 : p.2 = a * x.2 + b * y.2 := by simpa using congrArg Prod.snd heq.symm
    have hid : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 =
        a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
          a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      rw [show a = 1 - b by linarith]; ring
    have ha1 : a * (x.1 ^ 2 + x.2 ^ 2) ≤ a := by nlinarith
    have hb1 : b * (y.1 ^ 2 + y.2 ^ 2) ≤ b := by nlinarith
    have hzero : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = 0 := by
      have hle : a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ≤ 0 := by
        have hsq : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 = 1 := by
          rw [← hp1, ← hp2]; exact hp
        linarith
      have hge : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
      have hmul : a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) = 0 := le_antisymm hle hge
      rcases mul_eq_zero.mp hmul with hab0 | hxy0
      · exfalso; linarith [mul_pos ha hb]
      · exact hxy0
    have hx1 : x.1 = y.1 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have hx2 : x.2 = y.2 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    ext
    · rw [hp1, hx1]; rw [show a * y.1 + b * y.1 = (a + b) * y.1 by ring, hab, one_mul]
    · rw [hp2, hx2]; rw [show a * y.2 + b * y.2 = (a + b) * y.2 by ring, hab, one_mul]

/-- The reciprocal response of a pure disk state `p` to a point `x`: `(1 + p₁ x₁ + p₂ x₂)/2`. -/
noncomputable def diskEffect (p : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (1 + p.1 * x.1 + p.2 * x.2) / 2
  linear :=
    { toFun := fun v => (p.1 * v.1 + p.2 * v.2) / 2
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' x v := by
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk]
    ring

theorem diskEffect_apply (p x : ℝ × ℝ) : diskEffect p x = (1 + p.1 * x.1 + p.2 * x.2) / 2 := rfl

/-- **The 2D rebit closed unit disk is a model of the operational axioms.** -/
noncomputable def diskModel : AffineReciprocalModel (ℝ × ℝ) where
  state := unitDisk
  nonempty := ⟨(0, 0), by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num⟩
  convex := disk_convex
  spans := by
    rw [eq_top_iff]
    intro v _
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ unitDisk := by show (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num
    have h2 : ((0 : ℝ), (1 : ℝ)) ∈ unitDisk := by show (0 : ℝ) ^ 2 + 1 ^ 2 ≤ 1; norm_num
    have hcomb : v = (v.1 • (((1 : ℝ), (0 : ℝ)) -ᵥ ((0 : ℝ), (0 : ℝ))) +
        v.2 • (((0 : ℝ), (1 : ℝ)) -ᵥ ((0 : ℝ), (0 : ℝ)))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hcomb]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ unitDisk h0)
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ unitDisk h1) (subset_affineSpan ℝ unitDisk h0))
    · exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ unitDisk h2) (subset_affineSpan ℝ unitDisk h0))
  effect p := diskEffect p.1
  calibrated p := by
    rw [diskEffect_apply]
    have hp := disk_extreme_iff.mp p.2
    linarith
  effect_range p x hx := by
    rw [diskEffect_apply]
    have hp : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := disk_extreme_iff.mp p.2
    have hcs : (p.1.1 * x.1 + p.1.2 * x.2) ^ 2 ≤ (p.1.1 ^ 2 + p.1.2 ^ 2) * (x.1 ^ 2 + x.2 ^ 2) := by
      nlinarith [sq_nonneg (p.1.1 * x.2 - p.1.2 * x.1)]
    have hle : (p.1.1 * x.1 + p.1.2 * x.2) ^ 2 ≤ 1 := by
      have : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
      nlinarith
    constructor <;> nlinarith [sq_nonneg (p.1.1 * x.1 + p.1.2 * x.2 + 1),
      sq_nonneg (p.1.1 * x.1 + p.1.2 * x.2 - 1)]
  reciprocal p q := by
    rw [diskEffect_apply, diskEffect_apply]; ring
  spectral x hx := by
    by_cases hx0 : x = (0, 0)
    · have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ unitDisk.extremePoints ℝ :=
        disk_extreme_iff.mpr (by norm_num)
      have hp2 : ((-1 : ℝ), (0 : ℝ)) ∈ unitDisk.extremePoints ℝ :=
        disk_extreme_iff.mpr (by norm_num)
      refine ⟨⟨(1, 0), hp1⟩, ⟨(-1, 0), hp2⟩, 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
      · show diskEffect (1, 0) (-1, 0) = 0; rw [diskEffect_apply]; norm_num
      · rw [hx0]; ext <;> norm_num
    · have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
        rcases lt_or_eq_of_le (by positivity : 0 ≤ x.1 ^ 2 + x.2 ^ 2) with h | h
        · exact h
        · exfalso; apply hx0; ext <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      let r : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr1 : r ≤ 1 := by
        have hsq : r ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt hpos.le
        have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
        nlinarith
      let u : ℝ × ℝ := (x.1 / r, x.2 / r)
      let v : ℝ × ℝ := (-(x.1 / r), -(x.2 / r))
      have hu : u ∈ unitDisk.extremePoints ℝ := by
        rw [disk_extreme_iff]
        have hsq : r ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt hpos.le
        have : (x.1 / r) ^ 2 + (x.2 / r) ^ 2 = (x.1 ^ 2 + x.2 ^ 2) / r ^ 2 := by ring
        simpa [u] using this.trans (by rw [← hsq, div_self (sq_pos_of_pos hr0).ne'])
      have hv : v ∈ unitDisk.extremePoints ℝ := by
        rw [disk_extreme_iff]
        have hu' := disk_extreme_iff.mp hu
        simpa [u, v] using hu'
      refine ⟨⟨u, hu⟩, ⟨v, hv⟩, (1 + r) / 2, by linarith, by linarith, ?_, ?_⟩
      · show diskEffect u v = 0
        rw [diskEffect_apply]
        have hu' := disk_extreme_iff.mp hu
        simp only [u, v] at hu' ⊢
        nlinarith
      · ext <;> simp [u, v] <;> field_simp [hr0.ne'] <;> ring

/-- Every `IsSpecialOrth` equivalence on a 2-dimensional trace kernel has matrix `[[a, -b], [b, a]]`
in an orthonormal basis, so `SO(2)` is abelian. -/
private lemma specialOrth_comm_of_finrank_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (J : QuadraticLaw E)
    (b : Module.Basis (Fin 2) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0)
    {g₁ g₂ : traceKer J ≃ₗ[ℝ] traceKer J}
    (hg₁ : IsSpecialOrth J g₁) (hg₂ : IsSpecialOrth J g₂) :
    g₁ * g₂ = g₂ * g₁ := by
  let M₁ := LinearMap.toMatrix b b (g₁ : traceKer J →ₗ[ℝ] traceKer J)
  let M₂ := LinearMap.toMatrix b b (g₂ : traceKer J →ₗ[ℝ] traceKer J)
  have hshape : ∀ {g : traceKer J ≃ₗ[ℝ] traceKer J} (_ : IsSpecialOrth J g),
      let M := LinearMap.toMatrix b b (g : traceKer J →ₗ[ℝ] traceKer J)
      M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0 := by
    intro g hg M
    have hform : ∀ j : Fin 2, M 0 j ^ 2 + M 1 j ^ 2 = 1 := by
      intro j
      have hgj : form J (g (b j) : E) (g (b j) : E) = 1 := by
        rw [hg.1 (b j) (b j), hb j j]; simp
      have hexp : g (b j) = M 0 j • b 0 + M 1 j • b 1 := by
        have h := b.sum_repr (g (b j))
        rw [Fin.sum_univ_two] at h
        simpa [M, LinearMap.toMatrix_apply] using h.symm
      rw [hexp, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        form_add_left, form_add_right, form_add_right,
        form_smul_left, form_smul_right, form_smul_left, form_smul_right,
        form_smul_left, form_smul_right, form_smul_left, form_smul_right,
        hb 0 0, hb 0 1, hb 1 0, hb 1 1] at hgj
      simp only [ite_true, Fin.reduceEq, ite_false] at hgj
      nlinarith
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have hd : Matrix.det M = 1 := by
        rw [LinearMap.det_toMatrix]
        exact hg.2
      simpa [Matrix.det_fin_two] using hd
    have h0 := hform 0
    have h1 := hform 1
    constructor <;> nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 0 + M 0 1)]
  obtain ⟨h11, h12⟩ := hshape hg₁
  obtain ⟨h21, h22⟩ := hshape hg₂
  have hM : M₁ * M₂ = M₂ * M₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, M₁, M₂,
        h11, h12, h21, h22] <;> ring
  have hlin : (g₁ * g₂ : traceKer J ≃ₗ[ℝ] traceKer J).toLinearMap =
      (g₂ * g₁ : traceKer J ≃ₗ[ℝ] traceKer J).toLinearMap := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearEquiv.coe_toLinearMap_mul, LinearEquiv.coe_toLinearMap_mul,
      LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
    exact hM
  exact LinearEquiv.toLinearMap_injective hlin

/-- **Joint witness for T5 (`OperationalAffineModel`) and `AutDimension`:** the 2D rebit disk
reconstructs a formally real `QuadraticLaw` on `ℝ × (ℝ × ℝ)` whose special automorphism group
`Aut₁(J)` is nontrivial and abelian, satisfying every hypothesis of
`AutDimension.finrank_eq_three_of_autOne_nontrivial_abelian`. -/
theorem disk_reconstructs_with_autOne :
    ∃ c : ℝ × ℝ, ∃ J : QuadraticLaw (ℝ × (ℝ × ℝ)),
      c ∈ diskModel.state ∧ J.e = prepare c ∧ FormallyReal J ∧
      (∃ f : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), IsAutOne J f ∧ f ≠ 1) ∧
      (∀ f g : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)),
        IsAutOne J f → IsAutOne J g → f * g = g * f) ∧
      Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3 := by
  obtain ⟨c, J, hc, he, _, hfr, _⟩ := diskModel.exists_quadraticLaw_geometry
  have hdimE : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3 := by
    simp [Module.finrank_prod]
  have hdimK : Module.finrank ℝ (traceKer J) = 2 := by
    have := finrank_eq_traceKer_add_one J
    omega
  obtain ⟨b0, hb0⟩ := exists_form_orthonormal_basis J hfr
  let b : Module.Basis (Fin 2) ℝ (traceKer J) := b0.reindex (finCongr hdimK)
  have hb : ∀ i j, form J (b i : ℝ × (ℝ × ℝ)) (b j : ℝ × (ℝ × ℝ)) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa [b, Module.Basis.reindex_apply, Equiv.symm_apply_eq] using
      hb0 ((finCongr hdimK).symm i) ((finCongr hdimK).symm j)
  have hnon : ∃ f : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), IsAutOne J f ∧ f ≠ 1 := by
    refine ⟨extendKerEquiv J (basisRot J b), extend_isAutOne J (basisRot_isSpecialOrth J b hb), ?_⟩
    intro h1
    have happ := congrArg (fun e : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) => e (b 0 : ℝ × (ℝ × ℝ))) h1
    simp only [extendKerEquiv_on_ker, basisRot_zero, FunLike.coe_one_eq_id, id_eq] at happ
    have h01 : b 1 = b 0 := Subtype.ext happ
    exact (by decide : (1 : Fin 2) ≠ 0) (b.injective h01)
  have hab : ∀ f g : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)),
      IsAutOne J f → IsAutOne J g → f * g = g * f := by
    intro f g hf hg
    have hrg : restrictKer J hf.1 * restrictKer J hg.1 =
        restrictKer J hg.1 * restrictKer J hf.1 :=
      specialOrth_comm_of_finrank_two J b hb (restrict_isSpecialOrth J hf) (restrict_isSpecialOrth J hg)
    have hf' : f = extendKerEquiv J (restrictKer J hf.1) := by
      apply LinearEquiv.ext; intro x; exact (extend_restrict J hf.1 x).symm
    have hg' : g = extendKerEquiv J (restrictKer J hg.1) := by
      apply LinearEquiv.ext; intro x; exact (extend_restrict J hg.1 x).symm
    rw [hf', hg', ← extendKerEquiv_mul, ← extendKerEquiv_mul, hrg]
  exact ⟨c, J, hc, he, hfr, hnon, hab,
    finrank_eq_three_of_autOne_nontrivial_abelian J hfr hnon hab⟩

end Obelisk.Substrate.Operational
