import ObeliskV6.Analysis.Substrate.OperationalReconstruction

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalReconstruction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalReconstruction — `ObeliskV6/Analysis/Substrate/OperationalReconstruction.lean` -/

/--
info: def Obelisk.Substrate.Operational.ThickAt.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Set E → (E →ₗ[ℝ] ℝ) → E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (K : Set E) (mass : E →ₗ[ℝ] ℝ) (x : E) =>
  ∀ (v : E), (mass : E → ℝ) v = 0 → ∃ (t : ℝ), 0 < t ∧ x + t • v ∈ K ∧ x - t • v ∈ K
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.ThickAt

/--
info: structure Obelisk.Substrate.Operational.SpectralBody.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (B : LinearMap.BilinForm ℝ E) : Type u_1
number of parameters: 4
fields:
  Obelisk.Substrate.Operational.SpectralBody.state : Set E
  Obelisk.Substrate.Operational.SpectralBody.pure : Set E
  Obelisk.Substrate.Operational.SpectralBody.mass : E →ₗ[ℝ] ℝ
  Obelisk.Substrate.Operational.SpectralBody.pure_state : self.pure ⊆ self.state
  Obelisk.Substrate.Operational.SpectralBody.normalized : ∀ x ∈ self.state, (self.mass : E → ℝ) x = 1
  Obelisk.Substrate.Operational.SpectralBody.convex : Convex ℝ self.state
  Obelisk.Substrate.Operational.SpectralBody.symmetric : ∀ (x y : E),
      ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x
  Obelisk.Substrate.Operational.SpectralBody.pure_diag : ∀ p ∈ self.pure, ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) p = 1
  Obelisk.Substrate.Operational.SpectralBody.pair_nonneg : ∀ x ∈ self.state,
      ∀ y ∈ self.state, 0 ≤ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y
  Obelisk.Substrate.Operational.SpectralBody.midpoint_extreme : ∀ p ∈ self.pure,
      ∀ q ∈ self.pure, (1 / 2) • p + (1 / 2) • q ∈ self.pure → p = q
  Obelisk.Substrate.Operational.SpectralBody.spectral : ∀ x ∈ self.state,
      ∃ p ∈ self.pure,
        ∃ q ∈ self.pure, ∃ (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0 ∧ x = a • p + (1 - a) • q
  Obelisk.Substrate.Operational.SpectralBody.interior : ∃ x ∈ self.state,
      Obelisk.Substrate.Operational.ThickAt self.state self.mass x
constructor:
  Obelisk.Substrate.Operational.SpectralBody.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    {B : LinearMap.BilinForm ℝ E} (state pure : Set E) (mass : E →ₗ[ℝ] ℝ) (pure_state : pure ⊆ state)
    (normalized : ∀ x ∈ state, (mass : E → ℝ) x = 1) (convex : Convex ℝ state)
    (symmetric : ∀ (x y : E), ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x)
    (pure_diag : ∀ p ∈ pure, ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) p = 1)
    (pair_nonneg : ∀ x ∈ state, ∀ y ∈ state, 0 ≤ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y)
    (midpoint_extreme : ∀ p ∈ pure, ∀ q ∈ pure, (1 / 2) • p + (1 / 2) • q ∈ pure → p = q)
    (spectral :
      ∀ x ∈ state,
        ∃ p ∈ pure,
          ∃ q ∈ pure, ∃ (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0 ∧ x = a • p + (1 - a) • q)
    (interior : ∃ x ∈ state, Obelisk.Substrate.Operational.ThickAt state mass x) :
    Obelisk.Substrate.Operational.SpectralBody B
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody

/--
info: 'Obelisk.Substrate.Operational.form_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.form_mix

/--
info: Obelisk.Substrate.Operational.form_mix.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
  (x y : E) (a b : ℝ) (hs : ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x = ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y) :
  ((B : E → E →ₗ[ℝ] ℝ) (a • x + b • y) : E → ℝ) (a • x + b • y) =
    a ^ 2 * ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x + 2 * a * b * ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y +
      b ^ 2 * ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.form_mix

/--
info: 'Obelisk.Substrate.Operational.form_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.form_add_smul

/--
info: Obelisk.Substrate.Operational.form_add_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (x v : E) (t : ℝ)
  (hs : ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) x = ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) v) :
  ((B : E → E →ₗ[ℝ] ℝ) (x + t • v) : E → ℝ) (x + t • v) =
    ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x + 2 * t * ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) v +
      t ^ 2 * ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.form_add_smul

/--
info: 'Obelisk.Substrate.Operational.thick_convex_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.thick_convex_mix

/--
info: Obelisk.Substrate.Operational.thick_convex_mix.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {K : Set E}
  {mass : E →ₗ[ℝ] ℝ} (hK : Convex ℝ K) {x y : E} (hx : Obelisk.Substrate.Operational.ThickAt K mass x) (hy : y ∈ K)
  {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : Obelisk.Substrate.Operational.ThickAt K mass (a • x + (1 - a) • y)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.thick_convex_mix

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.diag_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.diag_bounds

/--
info: Obelisk.Substrate.Operational.SpectralBody.diag_bounds.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {x : E} (hx : x ∈ D.state) :
  1 / 2 ≤ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x ∧ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.diag_bounds

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.diag_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.diag_eq_one_iff

/--
info: Obelisk.Substrate.Operational.SpectralBody.diag_eq_one_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {x : E} (hx : x ∈ D.state) :
  ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x = 1 ↔ x ∈ D.pure
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.diag_eq_one_iff

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.midpoint_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.midpoint_state

/--
info: Obelisk.Substrate.Operational.SpectralBody.midpoint_state.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {p q : E} (hp : p ∈ D.pure)
  (hq : q ∈ D.pure) : (1 / 2) • p + (1 / 2) • q ∈ D.state
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.midpoint_state

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.midpoint_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.midpoint_diag

/--
info: Obelisk.Substrate.Operational.SpectralBody.midpoint_diag.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {p q : E} (hp : p ∈ D.pure)
  (hq : q ∈ D.pure) (hpq : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0) :
  ((B : E → E →ₗ[ℝ] ℝ) ((1 / 2) • p + (1 / 2) • q) : E → ℝ) ((1 / 2) • p + (1 / 2) • q) = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.midpoint_diag

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.transition_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.transition_one_eq

/--
info: Obelisk.Substrate.Operational.SpectralBody.transition_one_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {p q : E} (hp : p ∈ D.pure)
  (hq : q ∈ D.pure) (hpq : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 1) : p = q
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.transition_one_eq

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.minimum_pair_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.minimum_pair_lower

/--
info: Obelisk.Substrate.Operational.SpectralBody.minimum_pair_lower.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c x : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hx : x ∈ D.state) : 1 / 2 ≤ ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.minimum_pair_lower

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.thick_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.thick_midpoint

/--
info: Obelisk.Substrate.Operational.SpectralBody.thick_midpoint.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {x p q : E}
  (hx : Obelisk.Substrate.Operational.ThickAt D.state D.mass x) (hp : p ∈ D.pure) (hq : q ∈ D.pure) {a : ℝ}
  (_ha : 0 ≤ a) (_ha1 : a ≤ 1) (heq : x = a • p + (1 - a) • q) :
  Obelisk.Substrate.Operational.ThickAt D.state D.mass ((1 / 2) • p + (1 / 2) • q)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.thick_midpoint

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.exists_thick_frame_midpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.exists_thick_frame_midpoint

/--
info: Obelisk.Substrate.Operational.SpectralBody.exists_thick_frame_midpoint.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) :
  ∃ p ∈ D.pure,
    ∃ q ∈ D.pure,
      ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0 ∧
        Obelisk.Substrate.Operational.ThickAt D.state D.mass ((1 / 2) • p + (1 / 2) • q)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.exists_thick_frame_midpoint

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.center_tangent_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.center_tangent_zero

/--
info: Obelisk.Substrate.Operational.SpectralBody.center_tangent_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  {v : E} (hv : (D.mass : E → ℝ) v = 0) : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) v = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.center_tangent_zero

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tangent_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tangent_nonneg

/--
info: Obelisk.Substrate.Operational.SpectralBody.tangent_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  {v : E} (hv : (D.mass : E → ℝ) v = 0) : 0 ≤ ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tangent_nonneg

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.center_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.center_pair

/--
info: Obelisk.Substrate.Operational.SpectralBody.center_pair.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  (x : E) : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (D.mass : E → ℝ) x / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.center_pair

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.form_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.form_nonneg

/--
info: Obelisk.Substrate.Operational.SpectralBody.form_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  (x : E) : 0 ≤ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.form_nonneg

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.null_pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.null_pair_zero

/--
info: Obelisk.Substrate.Operational.SpectralBody.null_pair_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  {z : E} (hz : ((B : E → E →ₗ[ℝ] ℝ) z : E → ℝ) z = 0) (x : E) : ((B : E → E →ₗ[ℝ] ℝ) z : E → ℝ) x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.null_pair_zero

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.midpoint_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.midpoint_pair

/--
info: Obelisk.Substrate.Operational.SpectralBody.midpoint_pair.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c p q : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  (hp : p ∈ D.pure) (hq : q ∈ D.pure) (hpq : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0) (x : E) :
  ((B : E → E →ₗ[ℝ] ℝ) ((1 / 2) • p + (1 / 2) • q) : E → ℝ) x = (D.mass : E → ℝ) x / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.midpoint_pair

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.zero_partner_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.zero_partner_unique

/--
info: Obelisk.Substrate.Operational.SpectralBody.zero_partner_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c p q r : E} (hc : c ∈ D.state)
  (hcc : ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) c = 1 / 2) (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c)
  (hp : p ∈ D.pure) (hq : q ∈ D.pure) (hr : r ∈ D.pure) (hpq : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0)
  (hpr : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) r = 0) : q = r
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.zero_partner_unique

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.biased_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.biased_spectral

/--
info: Obelisk.Substrate.Operational.SpectralBody.biased_spectral.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {y : E} (hy : y ∈ D.state)
  (hyy : ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) y = 5 / 8) :
  ∃ r ∈ D.pure, ∃ s ∈ D.pure, ((B : E → E →ₗ[ℝ] ℝ) r : E → ℝ) s = 0 ∧ y = (3 / 4) • r + (1 / 4) • s
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.biased_spectral

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.frame_midpoints_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.frame_midpoints_eq

/--
info: Obelisk.Substrate.Operational.SpectralBody.frame_midpoints_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c p₀ q₀ p q : E} (hp₀ : p₀ ∈ D.pure)
  (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : ((B : E → E →ₗ[ℝ] ℝ) p₀ : E → ℝ) q₀ = 0) (hcdef : c = (1 / 2) • p₀ + (1 / 2) • q₀)
  (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c) (hp : p ∈ D.pure) (hq : q ∈ D.pure)
  (hpq : ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0) : (1 / 2) • p + (1 / 2) • q = c
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.frame_midpoints_eq

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tangent_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tangent_pos

/--
info: Obelisk.Substrate.Operational.SpectralBody.tangent_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c p₀ q₀ : E} (hp₀ : p₀ ∈ D.pure)
  (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : ((B : E → E →ₗ[ℝ] ℝ) p₀ : E → ℝ) q₀ = 0) (hcdef : c = (1 / 2) • p₀ + (1 / 2) • q₀)
  (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c) {v : E} (hv : (D.mass : E → ℝ) v = 0) (hv0 : v ≠ 0) :
  0 < ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tangent_pos

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.form_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.form_pos

/--
info: Obelisk.Substrate.Operational.SpectralBody.form_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c p₀ q₀ : E} (hp₀ : p₀ ∈ D.pure)
  (hq₀ : q₀ ∈ D.pure) (hp₀q₀ : ((B : E → E →ₗ[ℝ] ℝ) p₀ : E → ℝ) q₀ = 0) (hcdef : c = (1 / 2) • p₀ + (1 / 2) • q₀)
  (hth : Obelisk.Substrate.Operational.ThickAt D.state D.mass c) {x : E} (hx : x ≠ 0) :
  0 < ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.form_pos

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.exists_center_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.exists_center_positive

/--
info: Obelisk.Substrate.Operational.SpectralBody.exists_center_positive.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) :
  ∃ c ∈ D.state,
    (D.mass : E → ℝ) c = 1 ∧
      (∀ (x : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (D.mass : E → ℝ) x / 2) ∧
        (∀ p ∈ D.pure, ∀ q ∈ D.pure, ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0 → (1 / 2) • p + (1 / 2) • q = c) ∧
          ∀ (x : E), x ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.exists_center_positive

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.state_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.state_iff

/--
info: Obelisk.Substrate.Operational.SpectralBody.state_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (x : E) :
  x ∈ D.state ↔ (D.mass : E → ℝ) x = 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.state_iff

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.pure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.pure_iff

/--
info: Obelisk.Substrate.Operational.SpectralBody.pure_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (x : E) :
  x ∈ D.pure ↔ (D.mass : E → ℝ) x = 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.pure_iff

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.centered_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.centered_diag

/--
info: Obelisk.Substrate.Operational.SpectralBody.centered_diag.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) {x : E}
  (hx : (D.mass : E → ℝ) x = 1) :
  ((B : E → E →ₗ[ℝ] ℝ) (x - c) : E → ℝ) (x - c) = ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x - 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.centered_diag

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.centered_state_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.centered_state_iff

/--
info: Obelisk.Substrate.Operational.SpectralBody.centered_state_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (x : E) :
  x ∈ D.state ↔ (D.mass : E → ℝ) x = 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) (x - c) : E → ℝ) (x - c) ≤ 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.centered_state_iff

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.centered_pure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.centered_pure_iff

/--
info: Obelisk.Substrate.Operational.SpectralBody.centered_pure_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {c : E} (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (x : E) :
  x ∈ D.pure ↔ (D.mass : E → ℝ) x = 1 ∧ ((B : E → E →ₗ[ℝ] ℝ) (x - c) : E → ℝ) (x - c) = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.centered_pure_iff

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tests_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tests_separate

/--
info: Obelisk.Substrate.Operational.SpectralBody.tests_separate.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {x y : E} (hx : x ∈ D.state)
  (hy : y ∈ D.state) (h : ∀ p ∈ D.pure, ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) x = ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) y) : x = y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tests_separate

/--
info: def Obelisk.Substrate.Operational.SpectralBody.tangentForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) → LinearMap.BilinForm ℝ ↥D.mass.ker :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) =>
  2 • LinearMap.compl₁₂ B D.mass.ker.subtype D.mass.ker.subtype
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.tangentForm

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tangentForm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tangentForm_apply

/--
info: Obelisk.Substrate.Operational.SpectralBody.tangentForm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (v w : ↥D.mass.ker) :
  ((D.tangentForm : ↥D.mass.ker → ↥D.mass.ker →ₗ[ℝ] ℝ) v : ↥D.mass.ker → ℝ) w =
    2 * ((B : E → E →ₗ[ℝ] ℝ) (↑v : E) : E → ℝ) (↑w : E)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tangentForm_apply

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tangentForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tangentForm_symm

/--
info: Obelisk.Substrate.Operational.SpectralBody.tangentForm_symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (v w : ↥D.mass.ker) :
  ((D.tangentForm : ↥D.mass.ker → ↥D.mass.ker →ₗ[ℝ] ℝ) v : ↥D.mass.ker → ℝ) w =
    ((D.tangentForm : ↥D.mass.ker → ↥D.mass.ker →ₗ[ℝ] ℝ) w : ↥D.mass.ker → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tangentForm_symm

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.tangentForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.tangentForm_pos

/--
info: Obelisk.Substrate.Operational.SpectralBody.tangentForm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (v : ↥D.mass.ker) (hv : v ≠ 0) :
  0 < ((D.tangentForm : ↥D.mass.ker → ↥D.mass.ker →ₗ[ℝ] ℝ) v : ↥D.mass.ker → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.tangentForm_pos
