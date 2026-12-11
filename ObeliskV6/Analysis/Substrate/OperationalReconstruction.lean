import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Common center and positive pairing from binary spectral preparations

This is the algebraic reconstruction stage after reciprocal effects have descended to a
symmetric bilinear form. The inputs are a normalized convex state set, its distinguished
midpoint-extreme pure preparations, nonnegative transition pairings, binary spectral
preparations using zero transition, and one algebraically interior state. No center,
inner product, or tomographic quotient is an input. The finite-dimensional affine adapter
supplies the interior witness; it is kept separate from this algebraic theorem.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-sided access to every tangent direction, with a direction-dependent positive step.
This is algebraic relative interior; it does not choose a norm or metric. -/
def ThickAt (K : Set E) (mass : E →ₗ[ℝ] ℝ) (x : E) : Prop :=
  ∀ v : E, mass v = 0 → ∃ t : ℝ, 0 < t ∧ x + t • v ∈ K ∧ x - t • v ∈ K

/-- The post-descent operational data. `B` is the reciprocal pairing constructed from tests;
`pair_nonneg` is its inherited probability positivity, not positive definiteness. -/
structure SpectralBody (B : LinearMap.BilinForm ℝ E) where
  state : Set E
  pure : Set E
  mass : E →ₗ[ℝ] ℝ
  pure_state : pure ⊆ state
  normalized : ∀ x ∈ state, mass x = 1
  convex : Convex ℝ state
  symmetric : ∀ x y, B x y = B y x
  pure_diag : ∀ p ∈ pure, B p p = 1
  pair_nonneg : ∀ x ∈ state, ∀ y ∈ state, 0 ≤ B x y
  midpoint_extreme : ∀ p ∈ pure, ∀ q ∈ pure,
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ pure → p = q
  spectral : ∀ x ∈ state, ∃ p ∈ pure, ∃ q ∈ pure, ∃ a : ℝ,
    0 ≤ a ∧ a ≤ 1 ∧ B p q = 0 ∧ x = a • p + (1 - a) • q
  interior : ∃ x ∈ state, ThickAt state mass x

variable {B : LinearMap.BilinForm ℝ E}

lemma form_mix (x y : E) (a b : ℝ) (hs : B y x = B x y) :
    B (a • x + b • y) (a • x + b • y) =
      a ^ 2 * B x x + 2 * a * b * B x y + b ^ 2 * B y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hs]
  ring

lemma form_add_smul (x v : E) (t : ℝ) (hs : B v x = B x v) :
    B (x + t • v) (x + t • v) = B x x + 2 * t * B x v + t ^ 2 * B v v := by
  simpa using (form_mix (B := B) x v 1 t hs)

lemma thick_convex_mix {K : Set E} {mass : E →ₗ[ℝ] ℝ} (hK : Convex ℝ K)
    {x y : E} (hx : ThickAt K mass x) (hy : y ∈ K) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) : ThickAt K mass (a • x + (1 - a) • y) := by
  intro v hv
  obtain ⟨t, ht, hp, hm⟩ := hx v hv
  refine ⟨a * t, mul_pos ha ht, ?_, ?_⟩
  · have hh := hK hp hy ha.le (sub_nonneg.mpr ha1) (by ring : a + (1 - a) = 1)
    convert hh using 1; module
  · have hh := hK hm hy ha.le (sub_nonneg.mpr ha1) (by ring : a + (1 - a) = 1)
    convert hh using 1; module

namespace SpectralBody

variable (D : SpectralBody B)

lemma diag_bounds {x : E} (hx : x ∈ D.state) : (1 / 2 : ℝ) ≤ B x x ∧ B x x ≤ 1 := by
  obtain ⟨p, hp, q, hq, a, ha, ha1, hpq, rfl⟩ := D.spectral x hx
  rw [form_mix p q a (1 - a) (D.symmetric q p), D.pure_diag p hp,
    D.pure_diag q hq, hpq]
  constructor
  · nlinarith [sq_nonneg (a - 1 / 2)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]

lemma diag_eq_one_iff {x : E} (hx : x ∈ D.state) : B x x = 1 ↔ x ∈ D.pure := by
  constructor
  · intro hxx
    obtain ⟨p, hp, q, hq, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
    have hdiag := form_mix (B := B) p q a (1 - a) (D.symmetric q p)
    rw [← heq, D.pure_diag p hp, D.pure_diag q hq, hpq, hxx] at hdiag
    have ha0or : a = 0 ∨ a = 1 := by
      have hz : a * (a - 1) = 0 := by nlinarith [hdiag]
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases ha0or with rfl | rfl
    · simpa [heq] using hq
    · simpa [heq] using hp
  · exact D.pure_diag x

lemma midpoint_state {p q : E} (hp : p ∈ D.pure) (hq : q ∈ D.pure) :
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ D.state :=
  D.convex (D.pure_state hp) (D.pure_state hq) (by norm_num) (by norm_num) (by norm_num)

lemma midpoint_diag {p q : E} (hp : p ∈ D.pure) (hq : q ∈ D.pure) (hpq : B p q = 0) :
    B ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
      ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = 1 / 2 := by
  rw [form_mix p q (1 / 2) (1 / 2) (D.symmetric q p), D.pure_diag p hp,
    D.pure_diag q hq, hpq]
  norm_num

lemma transition_one_eq {p q : E} (hp : p ∈ D.pure) (hq : q ∈ D.pure)
    (hpq : B p q = 1) : p = q := by
  apply D.midpoint_extreme p hp q hq
  apply (D.diag_eq_one_iff (D.midpoint_state hp hq)).mp
  rw [form_mix p q (1 / 2) (1 / 2) (D.symmetric q p), D.pure_diag p hp,
    D.pure_diag q hq, hpq]
  norm_num

/-- A minimum-diagonal state pairs at least one half with every normalized state.
The small perturbation is explicit, so no differentiation theorem is used. -/
lemma minimum_pair_lower {c x : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hx : x ∈ D.state) : (1 / 2 : ℝ) ≤ B c x := by
  by_contra hn
  have hcx : B c x < 1 / 2 := lt_of_not_ge hn
  have hcx0 := D.pair_nonneg c hc x hx
  let t : ℝ := 1 / 2 - B c x
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hy : (1 - t) • c + t • x ∈ D.state :=
    D.convex hc hx (sub_nonneg.mpr ht1) ht.le (by ring)
  have hymin := (D.diag_bounds hy).1
  have hxx := (D.diag_bounds hx).2
  have hex : B ((1 - t) • c + t • x) ((1 - t) • c + t • x) - 1 / 2 =
      t ^ 2 * (B x x - 2 * B c x - 3 / 2) := by
    rw [form_mix c x (1 - t) t (D.symmetric x c), hcc]
    dsimp [t]
    ring
  have hneg : B x x - 2 * B c x - 3 / 2 < 0 := by linarith
  have hprod := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hneg
  linarith

/-- The midpoint of any spectral decomposition of an algebraically interior state is
again algebraically interior, including endpoint spectral weights. -/
lemma thick_midpoint {x p q : E} (hx : ThickAt D.state D.mass x)
    (hp : p ∈ D.pure) (hq : q ∈ D.pure) {a : ℝ}
    (_ha : 0 ≤ a) (_ha1 : a ≤ 1) (heq : x = a • p + (1 - a) • q) :
    ThickAt D.state D.mass ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) := by
  by_cases hhalf : a ≤ 1 / 2
  · have hden : 0 < 2 * (1 - a) := by linarith
    have hcoef : 0 < (2 * (1 - a))⁻¹ := inv_pos.mpr hden
    have hcoef1 : (2 * (1 - a))⁻¹ ≤ 1 := by
      apply (inv_le_one₀ hden).mpr
      linarith
    have hh := thick_convex_mix D.convex hx (D.pure_state hp) hcoef hcoef1
    have hna : 1 - a ≠ 0 := by linarith
    have hid : (2 * (1 - a))⁻¹ * (1 - a) = 1 / 2 := by field_simp [hna]
    have hid' : (2 * (1 - a))⁻¹ * a + (1 - (2 * (1 - a))⁻¹) = 1 / 2 := by
      nlinarith [hid]
    have hc : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q =
        (2 * (1 - a))⁻¹ • x + (1 - (2 * (1 - a))⁻¹) • p := by
      rw [heq]
      calc
        (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q =
            ((2 * (1 - a))⁻¹ * a + (1 - (2 * (1 - a))⁻¹)) • p +
              ((2 * (1 - a))⁻¹ * (1 - a)) • q := by rw [hid, hid']
        _ = _ := by module
    rw [hc]
    exact hh
  · have hden : 0 < 2 * a := by linarith
    have hcoef : 0 < (2 * a)⁻¹ := inv_pos.mpr hden
    have hcoef1 : (2 * a)⁻¹ ≤ 1 := by
      apply (inv_le_one₀ hden).mpr
      linarith
    have hh := thick_convex_mix D.convex hx (D.pure_state hq) hcoef hcoef1
    have hna : a ≠ 0 := by linarith
    have hid : (2 * a)⁻¹ * a = 1 / 2 := by field_simp [hna]
    have hid' : (2 * a)⁻¹ * (1 - a) + (1 - (2 * a)⁻¹) = 1 / 2 := by
      nlinarith [hid]
    have hc : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q =
        (2 * a)⁻¹ • x + (1 - (2 * a)⁻¹) • q := by
      rw [heq]
      calc
        (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q =
            ((2 * a)⁻¹ * a) • p + ((2 * a)⁻¹ * (1 - a) + (1 - (2 * a)⁻¹)) • q := by
              rw [hid, hid']
        _ = _ := by module
    rw [hc]
    exact hh

lemma exists_thick_frame_midpoint : ∃ p ∈ D.pure, ∃ q ∈ D.pure,
    B p q = 0 ∧ ThickAt D.state D.mass ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) := by
  obtain ⟨x, hx, hth⟩ := D.interior
  obtain ⟨p, hp, q, hq, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
  exact ⟨p, hp, q, hq, hpq, D.thick_midpoint hth hp hq ha ha1 heq⟩

/-- At an interior minimum, the reciprocal functional vanishes on every tangent vector. -/
lemma center_tangent_zero {c : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) {v : E} (hv : D.mass v = 0) : B c v = 0 := by
  obtain ⟨t, ht, hp, hm⟩ := hth v hv
  have hplus := D.minimum_pair_lower hc hcc hp
  have hminus := D.minimum_pair_lower hc hcc hm
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hcc] at hplus hminus
  nlinarith

/-- Semidefiniteness is proved before actual midpoints are identified. -/
lemma tangent_nonneg {c : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) {v : E} (hv : D.mass v = 0) : 0 ≤ B v v := by
  obtain ⟨t, ht, hp, _⟩ := hth v hv
  have hdiag := (D.diag_bounds hp).1
  rw [form_add_smul c v t (D.symmetric v c), hcc,
    D.center_tangent_zero hc hcc hth hv] at hdiag
  have htt : 0 < t ^ 2 := sq_pos_of_pos ht
  nlinarith

/-- The center functional is exactly half the normalization functional. -/
lemma center_pair {c : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) (x : E) : B c x = D.mass x / 2 := by
  have hv : D.mass (x - D.mass x • c) = 0 := by
    simp [D.normalized c hc]
  have hz := D.center_tangent_zero hc hcc hth hv
  simp only [map_sub, map_smul, smul_eq_mul, hcc] at hz
  linarith

/-- Positivity of the homogeneous form; strict positivity is established after the actual
midpoints have been identified, without quotienting the state space. -/
lemma form_nonneg {c : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) (x : E) : 0 ≤ B x x := by
  have hv : D.mass (x - D.mass x • c) = 0 := by simp [D.normalized c hc]
  have hnn := D.tangent_nonneg hc hcc hth hv
  have hcx := D.center_pair hc hcc hth x
  have hxc := D.symmetric x c
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hcc] at hnn
  rw [hxc, hcx] at hnn
  nlinarith [sq_nonneg (D.mass x)]

/-- A null vector of the positive-semidefinite homogeneous pairing pairs to zero with
all vectors. This result is used before strict positivity and before tomography. -/
lemma null_pair_zero {c : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) {z : E} (hz : B z z = 0) (x : E) : B z x = 0 := by
  have hh := B.apply_mul_apply_le_of_forall_zero_le (D.form_nonneg hc hcc hth) z x
  rw [D.symmetric x z, hz] at hh
  nlinarith [sq_nonneg (B z x)]

/-- All zero-transition midpoints have the same reciprocal functional, even before
we prove they are the same actual state. -/
lemma midpoint_pair {c p q : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) (hp : p ∈ D.pure) (hq : q ∈ D.pure)
    (hpq : B p q = 0) (x : E) :
    B ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) x = D.mass x / 2 := by
  let m := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ D.state := D.midpoint_state hp hq
  have hmm : B m m = 1 / 2 := D.midpoint_diag hp hq hpq
  have hcm : B c m = 1 / 2 := by rw [D.center_pair hc hcc hth m, D.normalized m hm]
  have hmc : B m c = 1 / 2 := by rw [D.symmetric m c, hcm]
  have hz : B (m - c) (m - c) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hmm, hcm, hmc, hcc]
    ring
  have hzx := D.null_pair_zero hc hcc hth hz x
  simp only [map_sub, LinearMap.sub_apply] at hzx
  rw [D.center_pair hc hcc hth x] at hzx
  change B m x = D.mass x / 2
  linarith

/-- Every pure preparation has at most one zero-transition pure partner. -/
lemma zero_partner_unique {c p q r : E} (hc : c ∈ D.state) (hcc : B c c = 1 / 2)
    (hth : ThickAt D.state D.mass c) (hp : p ∈ D.pure)
    (hq : q ∈ D.pure) (hr : r ∈ D.pure) (hpq : B p q = 0) (hpr : B p r = 0) : q = r := by
  have hpair := D.midpoint_pair hc hcc hth hp hq hpq r
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hpr, D.normalized r (D.pure_state hr)] at hpair
  apply D.transition_one_eq hq hr
  linarith

lemma biased_spectral {y : E} (hy : y ∈ D.state) (hyy : B y y = 5 / 8) :
    ∃ r ∈ D.pure, ∃ s ∈ D.pure, B r s = 0 ∧
      y = (3 / 4 : ℝ) • r + (1 / 4 : ℝ) • s := by
  obtain ⟨r, hr, s, hs, a, ha, ha1, hrs, heq⟩ := D.spectral y hy
  have hdiag := form_mix (B := B) r s a (1 - a) (D.symmetric s r)
  rw [← heq, D.pure_diag r hr, D.pure_diag s hs, hrs, hyy] at hdiag
  have hz : (a - 1 / 4) * (a - 3 / 4) = 0 := by nlinarith [hdiag]
  rcases mul_eq_zero.mp hz with h | h
  · have haeq : a = 1 / 4 := by linarith
    refine ⟨s, hs, r, hr, ?_, ?_⟩
    · rw [D.symmetric s r, hrs]
    · rw [heq, haeq]
      module
  · have haeq : a = 3 / 4 := by linarith
    refine ⟨r, hr, s, hs, hrs, ?_⟩
    rw [heq, haeq]
    module

/-- The operational midpoint is identified in the original carrier; no quotient by
indistinguishable states is taken. -/
lemma frame_midpoints_eq {c p₀ q₀ p q : E}
    (hp₀ : p₀ ∈ D.pure) (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : B p₀ q₀ = 0)
    (hcdef : c = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀)
    (hth : ThickAt D.state D.mass c)
    (hp : p ∈ D.pure) (hq : q ∈ D.pure) (hpq : B p q = 0) :
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = c := by
  have hc : c ∈ D.state := hcdef ▸ D.midpoint_state hp₀ hq₀
  have hcc : B c c = 1 / 2 := hcdef ▸ D.midpoint_diag hp₀ hq₀ hp₀q₀
  let m := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ D.state := D.midpoint_state hp hq
  have hmm : B m m = 1 / 2 := D.midpoint_diag hp hq hpq
  have hmp₀ : B m p₀ = 1 / 2 := by
    rw [D.midpoint_pair hc hcc hth hp hq hpq p₀, D.normalized p₀ (D.pure_state hp₀)]
  have hp₀m : B p₀ m = 1 / 2 := (D.symmetric p₀ m).trans hmp₀
  let y := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • m
  have hy : y ∈ D.state :=
    D.convex (D.pure_state hp₀) hm (by norm_num) (by norm_num) (by norm_num)
  have hyy : B y y = 5 / 8 := by
    dsimp [y]
    rw [form_mix p₀ m (1 / 2) (1 / 2) (D.symmetric m p₀), D.pure_diag p₀ hp₀, hp₀m, hmm]
    norm_num
  obtain ⟨r, hr, s, hs, hrs, hyrep⟩ := D.biased_spectral hy hyy
  have hp₀y : B p₀ y = 3 / 4 := by
    dsimp [y]
    simp only [map_add, map_smul, smul_eq_mul, D.pure_diag p₀ hp₀, hp₀m]
    norm_num
  have hsum := D.midpoint_pair hc hcc hth hr hs hrs p₀
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, D.normalized p₀ (D.pure_state hp₀)] at hsum
  rw [D.symmetric r p₀, D.symmetric s p₀] at hsum
  have hweighted := hp₀y
  rw [hyrep] at hweighted
  simp only [map_add, map_smul, smul_eq_mul] at hweighted
  have hp₀r : B p₀ r = 1 := by linarith
  have hrp₀ : r = p₀ := (D.transition_one_eq hp₀ hr hp₀r).symm
  subst r
  have hsq₀ : s = q₀ := D.zero_partner_unique hc hcc hth hp₀ hs hq₀ hrs hp₀q₀
  subst s
  change m = c
  dsimp [y] at hyrep
  have hmid : (1 / 2 : ℝ) • m = (1 / 2 : ℝ) • c := by
    apply add_left_cancel (a := (1 / 2 : ℝ) • p₀)
    rw [hyrep, hcdef]
    module
  exact (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hmid

/-- Tangent positivity after the common center has been proved. -/
lemma tangent_pos {c p₀ q₀ : E}
    (hp₀ : p₀ ∈ D.pure) (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : B p₀ q₀ = 0)
    (hcdef : c = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀)
    (hth : ThickAt D.state D.mass c)
    {v : E} (hv : D.mass v = 0) (hv0 : v ≠ 0) : 0 < B v v := by
  have hc : c ∈ D.state := hcdef ▸ D.midpoint_state hp₀ hq₀
  have hcc : B c c = 1 / 2 := hcdef ▸ D.midpoint_diag hp₀ hq₀ hp₀q₀
  have hnn := D.tangent_nonneg hc hcc hth hv
  apply lt_of_le_of_ne hnn
  intro hz
  obtain ⟨t, ht, hstate, _⟩ := hth v hv
  obtain ⟨p, hp, q, hq, a, ha, ha1, hpq, heq⟩ := D.spectral (c + t • v) hstate
  have hdiag : B (c + t • v) (c + t • v) = 1 / 2 := by
    rw [form_add_smul c v t (D.symmetric v c), hcc,
      D.center_tangent_zero hc hcc hth hv, ← hz]
    ring
  have hpoly := form_mix (B := B) p q a (1 - a) (D.symmetric q p)
  rw [← heq, hdiag, D.pure_diag p hp, D.pure_diag q hq, hpq] at hpoly
  have haeq : a = 1 / 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hmid := D.frame_midpoints_eq hp₀ hq₀ hp₀q₀ hcdef hth hp hq hpq
  have heqc : c + t • v = c := by
    have heq' : c + t • v = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
      convert heq using 1; norm_num [haeq]
    exact heq'.trans hmid
  have hzv : t • v = 0 := by exact add_left_cancel (heqc.trans (add_zero c).symm)
  exact hv0 ((smul_eq_zero.mp hzv).resolve_left (ne_of_gt ht))

/-- The complete homogeneous pairing is positive definite. -/
lemma form_pos {c p₀ q₀ : E}
    (hp₀ : p₀ ∈ D.pure) (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : B p₀ q₀ = 0)
    (hcdef : c = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀)
    (hth : ThickAt D.state D.mass c) {x : E} (hx : x ≠ 0) : 0 < B x x := by
  have hc : c ∈ D.state := hcdef ▸ D.midpoint_state hp₀ hq₀
  have hcc : B c c = 1 / 2 := hcdef ▸ D.midpoint_diag hp₀ hq₀ hp₀q₀
  apply lt_of_le_of_ne (D.form_nonneg hc hcc hth x)
  intro hz
  have hxc := D.null_pair_zero hc hcc hth hz.symm c
  rw [D.symmetric x c, D.center_pair hc hcc hth x] at hxc
  have hmass : D.mass x = 0 := by linarith
  have hpos := D.tangent_pos hp₀ hq₀ hp₀q₀ hcdef hth hmass hx
  linarith

/-- The operational assumptions force a common center and a positive pairing on the
actual state carrier. This is the endpoint consumed by the `QuadraticLaw` construction. -/
theorem exists_center_positive : ∃ c : E, c ∈ D.state ∧ D.mass c = 1 ∧
    (∀ x, B c x = D.mass x / 2) ∧
    (∀ p ∈ D.pure, ∀ q ∈ D.pure, B p q = 0 →
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = c) ∧
    (∀ x, x ≠ 0 → 0 < B x x) := by
  obtain ⟨p, hp, q, hq, hpq, hth⟩ := D.exists_thick_frame_midpoint
  let c := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hc : c ∈ D.state := D.midpoint_state hp hq
  have hcc : B c c = 1 / 2 := D.midpoint_diag hp hq hpq
  refine ⟨c, hc, D.normalized c hc, D.center_pair hc hcc hth,
    ?_, fun x hx => D.form_pos hp hq hpq rfl hth hx⟩
  intro r hr s hs hrs
  exact D.frame_midpoints_eq hp hq hpq rfl hth hr hs hrs

/-- The complete normalized state body is recovered from the derived pairing.
The reverse inclusion is a radial spectral argument and uses no ambient norm. -/
theorem state_iff (x : E) : x ∈ D.state ↔ D.mass x = 1 ∧ B x x ≤ 1 := by
  constructor
  · intro hx
    exact ⟨D.normalized x hx, (D.diag_bounds hx).2⟩
  · rintro ⟨hmass, hdiag⟩
    obtain ⟨p₀, hp₀, q₀, hq₀, hp₀q₀, hth⟩ := D.exists_thick_frame_midpoint
    let c := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀
    have hc : c ∈ D.state := D.midpoint_state hp₀ hq₀
    have hv : D.mass (x - c) = 0 := by simp [hmass, D.normalized c hc]
    obtain ⟨t, ht, hstate, _⟩ := hth (x - c) hv
    obtain ⟨p, hp, q, hq, a, ha, ha1, hpq, heq⟩ := D.spectral (c + t • (x - c)) hstate
    have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = c :=
      D.frame_midpoints_eq hp₀ hq₀ hp₀q₀ rfl hth hp hq hpq
    let b : ℝ := (a - (1 - t) / 2) / t
    have htb : t * b = a - (1 - t) / 2 := by
      dsimp [b]
      field_simp
    have ht1b : t * (1 - b) = (1 - a) - (1 - t) / 2 := by linarith [htb]
    have hxrep : x = b • p + (1 - b) • q := by
      apply smul_right_injective E (ne_of_gt ht)
      calc
        t • x = (c + t • (x - c)) - (1 - t) • c := by module
        _ = (a • p + (1 - a) • q) - (1 - t) • c := by rw [heq]
        _ = (a - (1 - t) / 2) • p + ((1 - a) - (1 - t) / 2) • q := by
          rw [← hmid]
          module
        _ = t • (b • p + (1 - b) • q) := by
          simp only [smul_add, smul_smul, htb, ht1b]
    have hpoly := form_mix (B := B) p q b (1 - b) (D.symmetric q p)
    rw [← hxrep, D.pure_diag p hp, D.pure_diag q hq, hpq] at hpoly
    have hbb : b ^ 2 ≤ b := by nlinarith
    have hb : 0 ≤ b := (sq_nonneg b).trans hbb
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (b - 1)]
    rw [hxrep]
    exact D.convex (D.pure_state hp) (D.pure_state hq) hb (sub_nonneg.mpr hb1) (by ring)

/-- The pure preparations are exactly the normalized boundary of the recovered body. -/
theorem pure_iff (x : E) : x ∈ D.pure ↔ D.mass x = 1 ∧ B x x = 1 := by
  constructor
  · intro hx
    exact ⟨D.normalized x (D.pure_state hx), D.pure_diag x hx⟩
  · rintro ⟨hm, hd⟩
    exact (D.diag_eq_one_iff ((D.state_iff x).mpr ⟨hm, hd.le⟩)).mp hd

lemma centered_diag {c : E} (hc : D.mass c = 1)
    (hcenter : ∀ z, B c z = D.mass z / 2) {x : E} (hx : D.mass x = 1) :
    B (x - c) (x - c) = B x x - 1 / 2 := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [D.symmetric x c, hcenter x, hcenter c, hx, hc]
  ring

/-- With the center supplied by `exists_center_positive`, the derived squared radius is
`2 * B (x-c) (x-c)`. Its unit sublevel set is exactly the operational state space. -/
theorem centered_state_iff {c : E} (hc : D.mass c = 1)
    (hcenter : ∀ z, B c z = D.mass z / 2) (x : E) :
    x ∈ D.state ↔ D.mass x = 1 ∧ B (x - c) (x - c) ≤ 1 / 2 := by
  rw [D.state_iff x]
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    rw [D.centered_diag hc hcenter hm]
    linarith
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    rw [D.centered_diag hc hcenter hm] at hd
    linarith

/-- Pure preparations lie exactly on the unit sphere of the recovered tangent pairing. -/
theorem centered_pure_iff {c : E} (hc : D.mass c = 1)
    (hcenter : ∀ z, B c z = D.mass z / 2) (x : E) :
    x ∈ D.pure ↔ D.mass x = 1 ∧ B (x - c) (x - c) = 1 / 2 := by
  rw [D.pure_iff x]
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    rw [D.centered_diag hc hcenter hm, hd]
    norm_num
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_⟩
    rw [D.centered_diag hc hcenter hm] at hd
    linarith

/-- Tomographic separation follows after strict positivity. It is not a hypothesis of
bilinear descent or center identification. -/
theorem tests_separate {x y : E} (hx : x ∈ D.state) (hy : y ∈ D.state)
    (h : ∀ p ∈ D.pure, B p x = B p y) : x = y := by
  obtain ⟨c, _, _, _, _, hpos⟩ := D.exists_center_positive
  have hpure : ∀ p ∈ D.pure, B p (x - y) = 0 := by
    intro p hp
    rw [map_sub, h p hp, sub_self]
  have hstate : ∀ z ∈ D.state, B z (x - y) = 0 := by
    intro z hz
    obtain ⟨p, hp, q, hq, a, _, _, _, rfl⟩ := D.spectral z hz
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hpure p hp, hpure q hq, mul_zero, add_zero]
  have hz : B (x - y) (x - y) = 0 := by
    rw [map_sub B x y, LinearMap.sub_apply, hstate x hx, hstate y hy, sub_self]
  by_contra hxy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  exact (ne_of_gt (hpos (x - y) hne)) hz

/-- The metric form on contrasts is obtained by restriction and the forced factor two. -/
def tangentForm : LinearMap.BilinForm ℝ D.mass.ker :=
  (2 : ℝ) • B.compl₁₂ D.mass.ker.subtype D.mass.ker.subtype

lemma tangentForm_apply (v w : D.mass.ker) : D.tangentForm v w = 2 * B v w := rfl

lemma tangentForm_symm (v w : D.mass.ker) : D.tangentForm v w = D.tangentForm w v := by
  rw [D.tangentForm_apply, D.tangentForm_apply, D.symmetric]

lemma tangentForm_pos (v : D.mass.ker) (hv : v ≠ 0) : 0 < D.tangentForm v v := by
  obtain ⟨_, _, _, _, _, hpos⟩ := D.exists_center_positive
  rw [D.tangentForm_apply]
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  apply hpos
  intro hzero
  apply hv
  exact Subtype.ext hzero

end SpectralBody

end

end Obelisk.Substrate.Operational
