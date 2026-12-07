import Mathlib
import ObeliskV6.Analysis.V1.SurfaceBook

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/SurfaceLoop.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The surface split, the loop and its switching-on, and the price of a return

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-11),
**tracker #160** (`records/runs/20261111-formal-edition/`). In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.SurfaceLoop`; axioms in `check/SurfaceLoopAxioms.lean`. It imports Mathlib and
`Obelisk.SurfaceBook` (tracker #158, itself Mathlib-only) and nothing else. Nothing here is theory
text and nothing here is Will's: every definition is an agent's encoding of the scratch statements
S5, S6 (section 2.3 E), F3, F4 (section 2.3 F) and H1 (section 2.3 G) of
`records/runs/20261111-surface-rule-change/input/handover/swarm/assemble/THEORY-CANDIDATE.md`.

The only words of Will's these statements touch are his surface sentence ([the owner's words; kept in the source repository]). The share `ρ` sent back, the inside's field `Ψ` and its transmission `τ`, the loop
`e = g(T e + f)` and the overlap operator `M = Ks W R Ksᵀ` are other agents' forms (p01, p06, p07,
p13, j3, j4), not Will's, and none is adopted by being encoded here.

## What is proved (plain words)

* **S5, the pressure states** (`pressure_tau_one_iff`, `pressure_tau_one_shifted`,
  `pressure_tau_one_full`, `pressure_reciprocal`). The net flow in at a patch is
  `J = (1 − ρ) I − τ Ψ`. If the inside's field passes whole (`τ = 1`) and is positive, the sign of
  `J` is the sign of `I − Ψ` for every arrival exactly when nothing is sent back (`ρ = 0`); for
  `0 ≤ ρ < 1` the true comparison is against `Ψ / (1 − ρ)`; at `ρ = 1` the outside never pushes in.
  If the surface is reciprocal (`τ = 1 − ρ`), `J = (1 − ρ)(I − Ψ)`, so the three states are the
  three signs of `I − Ψ` for every `ρ < 1`. Proved as stated (the computed 80.685% is not encoded).
* **S6** (`share_parts_le`, `parts_le_of_arriving_le`, `parts_need_nonneg`). Any upper bound on
  what arrives bounds what is sent back and what is taken in, **provided both are non-negative**
  (automatic in the share form with `0 ≤ ρ ≤ 1` and non-negative arrival). Without that proviso it
  is false (`parts_need_nonneg`); the surface line alone does not give it.
* **H1** (`return_price`, `no_return_at_zero_share`). With a share `ρ > 0` sent back, a return `R`
  needs exactly the arrival `R / ρ`, and the surplus `R / ρ − R = R (1 − ρ) / ρ` is exactly what is
  taken in. At `ρ = 0` no arrival gives a non-zero return. Proved as stated.
* **F3, switching on** (`no_switch`, `no_switch_quad`, `switch_on`, `switch_on_iff`,
  `switch_on_iff_symm`, `fixed_pos`, `fixed_unique`, `attracting`, `forced_exists`,
  `forced_unique_pos`). For the loop `e = g(T e + f)` with `T ≥ 0`, `f ≥ 0`, and a response `g`
  that is non-decreasing, zero at zero, bounded above, with `g(y)/y` strictly decreasing on
  `y > 0` and tending to `γ` as `y → 0⁺` (`Response`):
  - no non-zero non-negative state if `γ λ ≤ 1`, where `λ` is any value with a positive left
    vector `w T ≤ λ w`, or any upper bound of the quadratic form `uᵀ T u ≤ λ |u|²`;
  - a non-zero non-negative state if `γ λ > 1` for a non-negative non-zero `v` with `T v ≥ λ v`
    (no continuity of `g` needed: the state is a fixed point of a monotone map on a box);
  - hence, given a positive Perron vector (`T v = λ v`, `v > 0`) for a symmetric `T`, a non-zero
    state exists **iff** `γ λ > 1`, and this `λ` is the top characteristic value
    (`rayleighBound_of_pos_eigen`, `eigenvalue_le_of_bound`);
  - with irreducible `T` every non-zero non-negative state is positive everywhere, and two
    positive states coincide (rows lit), so the state is unique;
  - with `g` continuous, the positive state attracts every positive start;
  - with `f ≥ 0`, `f ≠ 0`: a non-zero state exists at every gain, positive and unique under
    irreducibility.
  **Weaker than stated:** the existence of the Perron vector itself (Perron–Frobenius) is a
  hypothesis, not proved; [the owner's words; kept in the source repository] is proved with `λ₁` supplied as the value of
  a positive eigenvector (or, separately, for each direction, as a left-vector bound or a
  quadratic-form bound and a right sub-eigenvector). [the owner's words; kept in the source repository] is not encoded (only existence, positivity
  and uniqueness in the forced case are).
* **F4, taking in raises the threshold** (`loopM_quad`, `loopM_quad_mono`, `rayleighBound_mono`,
  `eigen_le_of_absorb`, `top_mono`, `top_strict`, `top_strict_of_pos`, `strict_fails_across`).
  With `M_ρ = Ks diag(w ρ) Ksᵀ`, `uᵀ M_ρ u = Σ_s w_s ρ_s (Σ_x Ks x s u_x)²`, monotone in `ρ`; every
  characteristic value of `M_ρ` is at most every quadratic-form bound of `M_ρ'` when `ρ ≤ ρ'`, in
  particular at most the top value of `M_ρ'`. **Weaker than stated:** only the top value is
  compared; [the owner's words; kept in the source repository] (Courant–Fischer) is not proved. **Corrected:**
  the strict claim [the owner's words; kept in the source repository] is false as stated
  (`strict_fails_across`: two patches each seen by its own place, the change made where the top
  value does not sit; this is exactly the block-by-direction case of F1). It holds when the top
  eigenvector of `M_ρ` sees a patch where `ρ < ρ'` (`top_strict`), for instance when that
  eigenvector is positive and the patch is seen by some place (`top_strict_of_pos`).
-/

namespace ObeliskV1.SurfaceLoop

open Finset Filter Topology

noncomputable section

/-! ## S5. The pressure states -/

/-- ADDED candidate encoding, adopts nothing. Net flow into the store at a patch: what is taken
in, `(1 − ρ) I`, minus the inside's field leaving, `τ Ψ` (D4 of the candidate, another agent's
form). -/
def netIn (ρ τ I Ψ : ℝ) : ℝ := (1 - ρ) * I - τ * Ψ

/-- **S5, `τ = 1`.** With the inside's field positive and passing whole, the sign of the net flow in
equals the sign of `I − Ψ` for every non-negative arrival exactly when nothing is sent back. -/
theorem pressure_tau_one_iff (ρ Ψ : ℝ) (hΨ : 0 < Ψ) :
    (∀ I, 0 ≤ I → SignType.sign (netIn ρ 1 I Ψ) = SignType.sign (I - Ψ)) ↔ ρ = 0 := by
  constructor
  · intro h
    have h1 := h Ψ hΨ.le
    rw [sub_self, sign_zero, sign_eq_zero_iff] at h1
    have h2 : ρ * Ψ = 0 := by unfold netIn at h1; linear_combination -h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hΨ.ne'
  · rintro rfl I _
    simp [netIn]

/-- **S5, `τ = 1`, corrected comparison.** For `ρ < 1` the net flow in is `(1 − ρ)` times
`I − Ψ/(1 − ρ)`. -/
theorem pressure_tau_one_shifted (ρ I Ψ : ℝ) (hρ : ρ < 1) :
    netIn ρ 1 I Ψ = (1 - ρ) * (I - Ψ / (1 - ρ)) := by
  have : (1 - ρ) ≠ 0 := by linarith
  unfold netIn
  field_simp

/-- **S5, `τ = 1`, the three states for `ρ < 1`:** the sign of the net flow in is the sign of
`I − Ψ/(1 − ρ)`; at `ρ = 1` and positive `Ψ` the net flow is negative for every arrival. -/
theorem pressure_tau_one_full (ρ I Ψ : ℝ) :
    (ρ < 1 → SignType.sign (netIn ρ 1 I Ψ) = SignType.sign (I - Ψ / (1 - ρ))) ∧
      (ρ = 1 → 0 < Ψ → netIn ρ 1 I Ψ < 0) := by
  refine ⟨fun hρ => ?_, fun hρ hΨ => ?_⟩
  · rw [pressure_tau_one_shifted ρ I Ψ hρ, sign_mul, sign_pos (by linarith : (0 : ℝ) < 1 - ρ),
      one_mul]
  · subst hρ
    simp [netIn, hΨ]

/-- The reciprocal surface: `τ = 1 − ρ` factors the net flow. -/
theorem netIn_reciprocal (ρ I Ψ : ℝ) : netIn ρ (1 - ρ) I Ψ = (1 - ρ) * (I - Ψ) := by
  unfold netIn; ring

/-- **S5, `τ = 1 − ρ`.** On a reciprocal surface the three pressure states are exactly the three
signs of `I − Ψ`, for every `ρ < 1`, whatever the hardness. -/
theorem pressure_reciprocal (ρ I Ψ : ℝ) (hρ : ρ < 1) :
    SignType.sign (netIn ρ (1 - ρ) I Ψ) = SignType.sign (I - Ψ) := by
  rw [netIn_reciprocal, sign_mul, sign_pos (by linarith : (0 : ℝ) < 1 - ρ), one_mul]

/-! ## S6. Both kinds of work bounded by arrival -/

/-- **S6, share form.** With `0 ≤ ρ ≤ 1` and arrival `0 ≤ I ≤ B`, what is sent back and what is
taken in both lie between `0` and `B`. -/
theorem share_parts_le (ρ I B : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hI : 0 ≤ I) (hB : I ≤ B) :
    (0 ≤ ρ * I ∧ ρ * I ≤ B) ∧ (0 ≤ (1 - ρ) * I ∧ (1 - ρ) * I ≤ B) := by
  refine ⟨⟨mul_nonneg h0 hI, ?_⟩, ⟨mul_nonneg (by linarith) hI, ?_⟩⟩ <;> nlinarith

/-- **S6, surface-line form** (on `SurfaceBook.Book`): where the surface line holds and both parts
are non-negative, any bound on what arrives at a patch bounds what it sends back and what it takes
in. -/
theorem parts_le_of_arriving_le {X S : Type*} [Fintype X] (B : ObeliskV1.SurfaceBook.Book X S)
    (h : B.SurfaceLine) (s : S) (b : ℝ) (hback : 0 ≤ B.back s) (htaken : 0 ≤ B.taken s)
    (hb : B.arriving s ≤ b) : B.back s ≤ b ∧ B.taken s ≤ b := by
  have := h s
  constructor <;> linarith

/-- **S6 needs both parts non-negative.** The surface line alone allows a part above the arrival
(a negative return of `−5` with `15` taken in, against an arrival of `10`). -/
theorem parts_need_nonneg :
    ∃ back taken arriving : ℝ, back + taken = arriving ∧ arriving ≤ 10 ∧ ¬ taken ≤ 10 :=
  ⟨-5, 15, 10, by norm_num, le_rfl, by norm_num⟩

/-! ## H1. The price of a return -/

/-- **H1, return price.** With a share `ρ > 0` sent back, the arrivals giving return `R` are
exactly `R / ρ`; the surplus paid beyond the return is `R (1 − ρ)/ρ`, which is exactly what is
taken in. -/
theorem return_price (ρ R : ℝ) (hρ : 0 < ρ) :
    (∀ I, ρ * I = R ↔ I = R / ρ) ∧ R / ρ - R = R * (1 - ρ) / ρ ∧
      (1 - ρ) * (R / ρ) = R / ρ - R := by
  have hρ' : ρ ≠ 0 := hρ.ne'
  refine ⟨fun I => ?_, by field_simp, by field_simp⟩
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- At `ρ = 0` no arrival gives a non-zero return. -/
theorem no_return_at_zero_share (R : ℝ) (hR : R ≠ 0) (I : ℝ) : (0 : ℝ) * I ≠ R := by
  rw [zero_mul]; exact fun h => hR h.symm

/-! ## F3. The loop and its switching-on -/

/-- ADDED candidate encoding, adopts nothing. The response assumptions of F3: non-decreasing,
zero at zero, bounded above, `g(y)/y` strictly decreasing on `y > 0`, tending to `γ` (the slope at
zero from the right, "g'(0)") as `y → 0⁺`. -/
structure Response (g : ℝ → ℝ) (γ : ℝ) : Prop where
  mono : Monotone g
  zero : g 0 = 0
  bdd : BddAbove (Set.range g)
  sub : StrictAntiOn (fun y => g y / y) (Set.Ioi 0)
  slope : Tendsto (fun y => g y / y) (𝓝[>] 0) (𝓝 γ)

namespace Response

variable {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
include hg

theorem nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ g y := hg.zero ▸ hg.mono hy

theorem pos {y : ℝ} (hy : 0 < y) : 0 < g y := by
  rcases (hg.nonneg hy.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hy2 : 0 < y / 2 := by linarith
    have h2 : g y / y < g (y / 2) / (y / 2) := hg.sub (Set.mem_Ioi.mpr hy2) (Set.mem_Ioi.mpr hy) (by linarith)
    rw [← h, zero_div] at h2
    have h3 : 0 < g (y / 2) := by
      have : g (y / 2) = g (y / 2) / (y / 2) * (y / 2) := by field_simp
      rw [this]; exact mul_pos h2 hy2
    have h4 : g (y / 2) ≤ g y := hg.mono (by linarith)
    linarith

theorem slope_nonneg : 0 ≤ γ := by
  refine ge_of_tendsto hg.slope ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact div_nonneg (hg.nonneg (le_of_lt hy)) (le_of_lt hy)

theorem lt_slope {y : ℝ} (hy : 0 < y) : g y < γ * y := by
  have hy2 : 0 < y / 2 := by linarith
  have h1 : g y / y < g (y / 2) / (y / 2) := hg.sub (Set.mem_Ioi.mpr hy2) (Set.mem_Ioi.mpr hy) (by linarith)
  have h2 : g (y / 2) / (y / 2) ≤ γ := by
    refine ge_of_tendsto hg.slope ?_
    filter_upwards [Ioo_mem_nhdsGT hy2] with z hz
    exact (hg.sub hz.1 hy2 hz.2).le
  have : g y / y < γ := lt_of_lt_of_le h1 h2
  rw [div_lt_iff₀ hy] at this
  linarith [mul_comm y γ]

theorem le_slope {y : ℝ} (hy : 0 ≤ y) : g y ≤ γ * y := by
  rcases hy.lt_or_eq with h | h
  · exact (hg.lt_slope h).le
  · subst h; simp [hg.zero]

theorem subhom_strict {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) :
    t * g y < g (t * y) := by
  have hty : 0 < t * y := mul_pos ht0 hy
  have h : g y / y < g (t * y) / (t * y) := hg.sub (Set.mem_Ioi.mpr hty) (Set.mem_Ioi.mpr hy) (by nlinarith)
  have hy' : y ≠ 0 := hy.ne'
  have hty' : t * y ≠ 0 := hty.ne'
  have e1 : t * g y = (t * y) * (g y / y) := by field_simp
  have e2 : g (t * y) = (t * y) * (g (t * y) / (t * y)) := by field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left h hty

theorem subhom {t y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hy : 0 ≤ y) : t * g y ≤ g (t * y) := by
  rcases ht1.lt_or_eq with h1 | h1
  · rcases hy.lt_or_eq with h2 | h2
    · exact (hg.subhom_strict ht0 h1 h2).le
    · subst h2; simp [hg.zero]
  · subst h1; simp

theorem superhom {S y : ℝ} (hS : 1 ≤ S) (hy : 0 ≤ y) : g (S * y) ≤ S * g y := by
  have hS0 : 0 < S := by linarith
  have h := hg.subhom (t := 1 / S) (y := S * y) (by positivity) (by rw [div_le_one hS0]; exact hS)
    (by positivity)
  have e : 1 / S * (S * y) = y := by field_simp
  rw [e] at h
  have : S * (1 / S * g (S * y)) = g (S * y) := by field_simp
  nlinarith

theorem exists_small (lam : ℝ) (hl : 1 < γ * lam) :
    0 < lam ∧ ∃ δ > 0, ∀ y, 0 < y → y < δ → y ≤ lam * g y := by
  have hγ0 := hg.slope_nonneg
  have hlam : 0 < lam := by
    by_contra hc; push Not at hc; nlinarith
  refine ⟨hlam, ?_⟩
  have hγ : 1 / lam < γ := by rw [div_lt_iff₀ hlam]; linarith
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 / lam < g y / y := hg.slope.eventually (lt_mem_nhds hγ)
  rcases (mem_nhdsGT_iff_exists_Ioo_subset).mp hev with ⟨u, hu, hsub⟩
  refine ⟨u, hu, fun y hy hyu => ?_⟩
  have h : 1 / lam < g y / y := hsub ⟨hy, hyu⟩
  rw [lt_div_iff₀ hy, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hlam] at h
  linarith [mul_comm (g y) lam]

end Response

variable {X : Type*} [Fintype X]

/-- ADDED candidate encoding, adopts nothing. One step of the loop (L5 of the candidate, an
agent's form): place `x` emits `g` of what its strip returns, `Σ_y T x y e_y`, plus the inside's
drive `f x`. A state of the loop is a fixed point. -/
def loopMap (T : X → X → ℝ) (f : X → ℝ) (g : ℝ → ℝ) (e : X → ℝ) : X → ℝ :=
  fun x => g (∑ y, T x y * e y + f x)

theorem loopMap_mono {T : X → X → ℝ} (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) {g : ℝ → ℝ}
    (hg : Monotone g) : Monotone (loopMap T f g) := by
  intro a b hab x
  apply hg
  have : ∑ y, T x y * a y ≤ ∑ y, T x y * b y :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hab y) (hT x y)
  linarith

theorem loopMap_continuous (T : X → X → ℝ) (f : X → ℝ) {g : ℝ → ℝ} (hgc : Continuous g) :
    Continuous (loopMap T f g) := by
  unfold loopMap
  refine continuous_pi fun x => hgc.comp ?_
  exact (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply y)).add
    continuous_const

/-- Knaster–Tarski on a box, by hand: a monotone map that pushes `lo` up and `hi` down has a fixed
point between them. -/
theorem exists_fixed_between {α : Type*} [ConditionallyCompleteLattice α] (Φ : α → α)
    (hΦ : Monotone Φ) (lo hi : α) (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    ∃ e, lo ≤ e ∧ e ≤ hi ∧ Φ e = e := by
  set P := {x | lo ≤ x ∧ x ≤ hi ∧ x ≤ Φ x}
  have hne : P.Nonempty := ⟨lo, le_rfl, hle, hlo⟩
  have hbdd : BddAbove P := ⟨hi, fun x hx => hx.2.1⟩
  have hle_e : ∀ x ∈ P, x ≤ sSup P := fun x hx => le_csSup hbdd hx
  have he_hi : sSup P ≤ hi := csSup_le hne fun x hx => hx.2.1
  have hlo_e : lo ≤ sSup P := hle_e lo ⟨le_rfl, hle, hlo⟩
  have h1 : sSup P ≤ Φ (sSup P) := csSup_le hne fun x hx => hx.2.2.trans (hΦ (hle_e x hx))
  have hΦe : Φ (sSup P) ∈ P := ⟨hlo_e.trans h1, (hΦ he_hi).trans hhi, hΦ h1⟩
  exact ⟨sSup P, hlo_e, he_hi, le_antisymm (hle_e _ hΦe) h1⟩

variable {g : ℝ → ℝ} {γ : ℝ}

theorem fixed_apply {T : X → X → ℝ} {f e : X → ℝ} (hfix : loopMap T f g e = e) (x : X) :
    e x = g (∑ y, T x y * e y + f x) := (congrFun hfix x).symm

/-- **F3, no switching-on (left-vector form).** If a positive vector `w` has `w T ≤ λ w` and
`γ λ ≤ 1`, the undriven loop has no non-negative state other than zero. -/
theorem no_switch (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ) (w : X → ℝ)
    (hw : ∀ x, 0 < w x) (lam : ℝ) (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y)
    (hgl : γ * lam ≤ 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (hfix : loopMap T 0 g e = e) :
    e = 0 := by
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x0, e x0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hx0p : 0 < e x0 := lt_of_le_of_ne (he x0) (Ne.symm hx0)
  set a : X → ℝ := fun x => ∑ y, T x y * e y with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y)
  have hea : ∀ x, e x = g (a x) := fun x => by
    have := fixed_apply hfix x; simpa using this
  have hax0 : 0 < a x0 := by
    rcases (ha0 x0).lt_or_eq with h | h
    · exact h
    · exfalso; have := hea x0; rw [← h, hg.zero] at this; exact hx0 this
  have hγ0 := hg.slope_nonneg
  have hlt : ∑ x, w x * e x < ∑ x, w x * (γ * a x) := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ _, ?_⟩
    · rw [hea x]; exact mul_le_mul_of_nonneg_left (hg.le_slope (ha0 x)) (hw x).le
    · rw [hea x0]; exact mul_lt_mul_of_pos_left (hg.lt_slope hax0) (hw x0)
  have hswap : ∑ x, w x * a x = ∑ y, (∑ x, w x * T x y) * e y := by
    simp only [ha, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hle : ∑ x, w x * a x ≤ lam * ∑ y, w y * e y := by
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      have := mul_le_mul_of_nonneg_right (hleft y) (he y); linarith
  have hS : 0 ≤ ∑ x, w x * e x := Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (he x)
  have h1 : ∑ x, w x * (γ * a x) = γ * ∑ x, w x * a x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1] at hlt
  have h2 : γ * ∑ x, w x * a x ≤ γ * (lam * ∑ y, w y * e y) := mul_le_mul_of_nonneg_left hle hγ0
  nlinarith

/-- ADDED candidate encoding, adopts nothing. The quadratic form `uᵀ M u`. -/
def quad (M : X → X → ℝ) (u : X → ℝ) : ℝ := ∑ x, ∑ y, u x * M x y * u y

/-- The squared length `|u|²`. -/
def normSq (u : X → ℝ) : ℝ := ∑ x, u x ^ 2

/-- `λ` bounds the quadratic form of `M` on the unit sphere (`uᵀ M u ≤ λ |u|²` for all `u`). For a
symmetric `M` the least such `λ` is its top characteristic value. -/
def IsRayleighBound (M : X → X → ℝ) (lam : ℝ) : Prop := ∀ u, quad M u ≤ lam * normSq u

/-- `u ≠ 0` is a (real) characteristic vector of `M` for the value `μ`. -/
def HasEigen (M : X → X → ℝ) (μ : ℝ) (u : X → ℝ) : Prop :=
  u ≠ 0 ∧ ∀ x, ∑ y, M x y * u y = μ * u x

theorem normSq_nonneg (u : X → ℝ) : 0 ≤ normSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_pos {u : X → ℝ} (hu : u ≠ 0) : 0 < normSq u := by
  obtain ⟨x0, hx0⟩ : ∃ x0, u x0 ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have h1 : u x0 ^ 2 ≤ normSq u :=
    Finset.single_le_sum (f := fun x => u x ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x0)
  have h2 : 0 < u x0 ^ 2 := by positivity
  linarith

theorem quad_of_eigen {M : X → X → ℝ} {μ : ℝ} {u : X → ℝ} (h : HasEigen M μ u) :
    quad M u = μ * normSq u := by
  unfold quad normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∑ y, u x * M x y * u y = u x * ∑ y, M x y * u y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [this, h.2 x]; ring

/-- Every characteristic value lies at or below every quadratic-form bound. -/
theorem eigenvalue_le_of_bound {M : X → X → ℝ} {μ lam : ℝ} {u : X → ℝ} (h : HasEigen M μ u)
    (hb : IsRayleighBound M lam) : μ ≤ lam := by
  have h1 := hb u
  rw [quad_of_eigen h] at h1
  exact le_of_mul_le_mul_right h1 (normSq_pos h.1)

/-- **F3, no switching-on (quadratic-form form).** If `uᵀ T u ≤ λ |u|²` for all `u` and
`γ λ ≤ 1`, the undriven loop has no non-negative state other than zero. -/
theorem no_switch_quad (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ) (lam : ℝ)
    (hR : IsRayleighBound T lam) (hgl : γ * lam ≤ 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap T 0 g e = e) : e = 0 := by
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x0, e x0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hx0p : 0 < e x0 := lt_of_le_of_ne (he x0) (Ne.symm hx0)
  set a : X → ℝ := fun x => ∑ y, T x y * e y with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y)
  have hea : ∀ x, e x = g (a x) := fun x => by
    have := fixed_apply hfix x; simpa using this
  have hax0 : 0 < a x0 := by
    rcases (ha0 x0).lt_or_eq with h | h
    · exact h
    · exfalso; have := hea x0; rw [← h, hg.zero] at this; exact hx0 this
  have hγ0 := hg.slope_nonneg
  have hlt : ∑ x, e x * e x < ∑ x, e x * (γ * a x) := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ _, ?_⟩
    · nth_rewrite 2 [hea x]; exact mul_le_mul_of_nonneg_left (hg.le_slope (ha0 x)) (he x)
    · nth_rewrite 2 [hea x0]; exact mul_lt_mul_of_pos_left (hg.lt_slope hax0) hx0p
  have hq : ∑ x, e x * (γ * a x) = γ * quad T e := by
    unfold quad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hn : ∑ x, e x * e x = normSq e := by
    unfold normSq; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hq, hn] at hlt
  have h2 : γ * quad T e ≤ γ * (lam * normSq e) := mul_le_mul_of_nonneg_left (hR e) hγ0
  have := normSq_nonneg e
  nlinarith

/-- **F3, switching on.** If a non-negative `v` has `T v ≥ λ v` and `γ λ > 1`, the loop (with any
non-negative drive `f`) has a state at or above a positive multiple of `v`. No continuity of `g`
is used. -/
theorem switch_on (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (lam : ℝ)
    (hsub : ∀ x, lam * v x ≤ ∑ y, T x y * v y) (hgl : 1 < γ * lam) :
    ∃ e : X → ℝ, loopMap T f g e = e ∧ ∃ s > 0, ∀ x, s * v x ≤ e x := by
  obtain ⟨hlam, δ, hδ, hsmall⟩ := hg.exists_small lam hgl
  set V : ℝ := ∑ x, v x + 1 with hV
  have hV0 : 0 < V := by
    have : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
    linarith
  have hvV : ∀ x, v x ≤ V := fun x => by
    have : v x ≤ ∑ y, v y := Finset.single_le_sum (fun y _ => hv y) (Finset.mem_univ x)
    linarith
  set s : ℝ := δ / (2 * lam * V) with hs
  have hs0 : 0 < s := by positivity
  set lo : X → ℝ := fun x => s * v x with hlo
  obtain ⟨G, hG⟩ := hg.bdd
  have hGle : ∀ y, g y ≤ G := fun y => hG ⟨y, rfl⟩
  set hi : X → ℝ := fun _ => G with hhi
  have hΦ := loopMap_mono hT f hg.mono
  have hlo_le : lo ≤ loopMap T f g lo := by
    intro x
    show s * v x ≤ g (∑ y, T x y * (s * v y) + f x)
    have hsum : ∑ y, T x y * (s * v y) = s * ∑ y, T x y * v y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]
    have harg : s * lam * v x ≤ s * ∑ y, T x y * v y + f x := by
      have := mul_le_mul_of_nonneg_left (hsub x) hs0.le
      nlinarith [hf x]
    rcases (hv x).lt_or_eq with hvx | hvx
    · have hy0 : 0 < s * lam * v x := by positivity
      have hyδ : s * lam * v x < δ := by
        have h1 : s * lam * v x ≤ s * lam * V :=
          mul_le_mul_of_nonneg_left (hvV x) (by positivity)
        have h2 : s * lam * V = δ / 2 := by rw [hs]; field_simp
        linarith
      have h3 := hsmall _ hy0 hyδ
      have h4 : s * v x ≤ g (s * lam * v x) := by
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hlam
        nlinarith
      exact h4.trans (hg.mono harg)
    · rw [← hvx, mul_zero]
      apply hg.nonneg
      have : 0 ≤ ∑ y, T x y * v y := Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (hv y)
      nlinarith [hf x]
  have hhi_le : loopMap T f g hi ≤ hi := fun x => hGle _
  have hle : lo ≤ hi := fun x => (hlo_le x).trans (hGle _)
  obtain ⟨e, hloe, -, hfix⟩ := exists_fixed_between _ hΦ lo hi hlo_le hhi_le hle
  exact ⟨e, hfix, s, hs0, fun x => hloe x⟩

/-- **F3, the switching-on condition, two-vector form.** With a positive left vector `w T ≤ λ w`
and a non-negative non-zero right vector `T v ≥ λ v` for the same `λ`, the undriven loop has a
non-zero non-negative state exactly when `γ λ > 1`. -/
theorem switch_on_iff (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (hv0 : v ≠ 0) (lam : ℝ)
    (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y) (hright : ∀ x, lam * v x ≤ ∑ y, T x y * v y) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap T 0 g e = e) ↔ 1 < γ * lam := by
  constructor
  · rintro ⟨e, he, hne, hfix⟩
    by_contra hc; push Not at hc
    exact hne (no_switch T hT hg w hw lam hleft hc e he hfix)
  · intro hgl
    obtain ⟨e, hfix, s, hs, hse⟩ := switch_on T hT 0 (fun _ => le_rfl) hg v hv lam hright hgl
    obtain ⟨x0, hx0⟩ : ∃ x0, v x0 ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hvx0 : 0 < v x0 := lt_of_le_of_ne (hv x0) (Ne.symm hx0)
    refine ⟨e, fun x => le_trans (mul_nonneg hs.le (hv x)) (hse x), ?_, hfix⟩
    intro he0
    have h := hse x0
    rw [he0] at h
    simp only [Pi.zero_apply] at h
    linarith [mul_pos hs hvx0]

/-- A positive characteristic vector of a symmetric non-negative `M` makes its value a bound of
the quadratic form; so that value is the top characteristic value (with
`eigenvalue_le_of_bound`). Elementary: `2ab ≤ a² q/p + b² p/q`. -/
theorem rayleighBound_of_pos_eigen (M : X → X → ℝ) (hM : ∀ x y, 0 ≤ M x y)
    (hsymm : ∀ x y, M x y = M y x) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam : ℝ)
    (heig : ∀ x, ∑ y, M x y * v y = lam * v x) : IsRayleighBound M lam := by
  intro u
  have amgm : ∀ a b p q : ℝ, 0 < p → 0 < q → 2 * (a * b) ≤ a ^ 2 * q / p + b ^ 2 * p / q := by
    intro a b p q hp hq
    have key : a ^ 2 * q / p + b ^ 2 * p / q - 2 * (a * b) = (a * q - b * p) ^ 2 / (p * q) := by
      field_simp; ring
    have : 0 ≤ (a * q - b * p) ^ 2 / (p * q) := div_nonneg (sq_nonneg _) (mul_pos hp hq).le
    linarith
  have hA : ∑ x, ∑ y, M x y * (u x ^ 2 * v y / v x) = lam * normSq u := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y, M x y * (u x ^ 2 * v y / v x) = u x ^ 2 / v x * ∑ y, M x y * v y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, heig x]
    have := (hv x).ne'
    field_simp
  have hB : ∑ x, ∑ y, M x y * (u y ^ 2 * v x / v y) = lam * normSq u := by
    rw [Finset.sum_comm]
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ x, M x y * (u y ^ 2 * v x / v y) = u y ^ 2 / v y * ∑ x, M y x * v x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hsymm x y]; ring
    rw [this, heig y]
    have := (hv y).ne'
    field_simp
  have h2 : 2 * quad M u ≤ ∑ x, ∑ y, M x y * (u x ^ 2 * v y / v x) +
      ∑ x, ∑ y, M x y * (u y ^ 2 * v x / v y) := by
    unfold quad
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (amgm (u x) (u y) (v x) (v y) (hv x) (hv y)) (hM x y)
    have e1 : 2 * (u x * M x y * u y) = M x y * (2 * (u x * u y)) := by ring
    have e2 : M x y * (u x ^ 2 * v y / v x) + M x y * (u y ^ 2 * v x / v y) =
        M x y * (u x ^ 2 * v y / v x + u y ^ 2 * v x / v y) := by ring
    rw [e1, e2]; exact this
  rw [hA, hB] at h2
  linarith

/-- **F3, the switching-on condition, symmetric form.** For a symmetric non-negative `T` with a
positive characteristic vector `v` (`T v = λ v`; Perron–Frobenius supplies one for an irreducible
`T`, but that is a hypothesis here), the undriven loop has a non-zero non-negative state exactly
when `γ λ > 1`, and `λ` is the top characteristic value of `T`. -/
theorem switch_on_iff_symm (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y)
    (hsymm : ∀ x y, T x y = T y x) (hg : Response g γ) (v : X → ℝ) (hv : ∀ x, 0 < v x)
    [Nonempty X] (lam : ℝ) (heig : ∀ x, ∑ y, T x y * v y = lam * v x) :
    ((∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap T 0 g e = e) ↔ 1 < γ * lam) ∧
      (∀ μ u, HasEigen T μ u → μ ≤ lam) := by
  refine ⟨?_, fun μ u h => eigenvalue_le_of_bound h
    (rayleighBound_of_pos_eigen T hT hsymm v hv lam heig)⟩
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    have := hv x; rw [h] at this; simp at this
  refine switch_on_iff T hT hg v hv v (fun x => (hv x).le) hv0 lam (fun y => ?_)
    (fun x => (heig x).ge)
  have : ∑ x, v x * T x y = ∑ x, T y x * v x :=
    Finset.sum_congr rfl fun x _ => by rw [hsymm x y]; ring
  rw [this, heig y]

/-- ADDED candidate encoding, adopts nothing. `T` is irreducible: every non-empty proper set of
places is reached from some place outside it (`T x y > 0` with `x` outside, `y` inside). -/
def Irreducible (T : X → X → ℝ) : Prop :=
  ∀ S : Finset X, S.Nonempty → S ≠ Finset.univ → ∃ x ∉ S, ∃ y ∈ S, 0 < T x y

/-- **F3, positivity.** Under irreducibility every non-zero non-negative state is positive at every
place. -/
theorem fixed_pos (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (hirr : Irreducible T) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (hne : e ≠ 0)
    (hfix : loopMap T f g e = e) : ∀ x, 0 < e x := by
  classical
  set S := Finset.univ.filter (fun x => 0 < e x) with hS
  have hSne : S.Nonempty := by
    obtain ⟨x0, hx0⟩ : ∃ x0, e x0 ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact ⟨x0, by simp [hS, lt_of_le_of_ne (he x0) (Ne.symm hx0)]⟩
  by_contra hc
  push Not at hc
  obtain ⟨x1, hx1⟩ := hc
  have hSu : S ≠ Finset.univ := by
    intro h
    have : x1 ∈ S := h ▸ Finset.mem_univ x1
    simp [hS] at this
    linarith
  obtain ⟨x, hxS, y, hyS, hTxy⟩ := hirr S hSne hSu
  have hex : e x = 0 := by
    simp [hS] at hxS
    linarith [he x]
  have hey : 0 < e y := by simpa [hS] using hyS
  have harg : 0 < ∑ z, T x z * e z + f x := by
    have h1 : T x y * e y ≤ ∑ z, T x z * e z :=
      Finset.single_le_sum (f := fun z => T x z * e z) (fun z _ => mul_nonneg (hT x z) (he z))
        (Finset.mem_univ y)
    have h2 : 0 < T x y * e y := mul_pos hTxy hey
    linarith [hf x]
  have := hg.pos harg
  rw [← fixed_apply hfix x, hex] at this
  exact lt_irrefl _ this

/-- Two positive states, with every row lit (`T x y > 0` for some `y`, or `f x > 0`): the first is
at or below the second. -/
theorem fixed_le (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < f x) (e e' : X → ℝ)
    (he : ∀ x, 0 < e x) (he' : ∀ x, 0 < e' x) (hfe : loopMap T f g e = e)
    (hfe' : loopMap T f g e' = e') : e ≤ e' := by
  rcases isEmpty_or_nonempty X with hX | hX
  · intro x; exact (IsEmpty.false x).elim
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun x => e' x / e x)
  set t := e' i0 / e i0 with ht
  have ht0 : 0 < t := div_pos (he' i0) (he i0)
  have hte : ∀ x, t * e x ≤ e' x := fun x => by
    have := hi0 x
    rwa [le_div_iff₀ (he x)] at this
  have hA : ∀ x, 0 < ∑ y, T x y * e y + f x := fun x => by
    have hs0 : 0 ≤ ∑ y, T x y * e y := Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y).le
    rcases hrow x with ⟨y, hy⟩ | hfx
    · have h1 : T x y * e y ≤ ∑ z, T x z * e z :=
        Finset.single_le_sum (f := fun z => T x z * e z)
          (fun z _ => mul_nonneg (hT x z) (he z).le) (Finset.mem_univ y)
      have h2 : 0 < T x y * e y := mul_pos hy (he y)
      linarith [hf x]
    · linarith
  have ht1 : 1 ≤ t := by
    by_contra hlt
    push Not at hlt
    set A := ∑ y, T i0 y * e y + f i0
    have h1 : t * A ≤ ∑ y, T i0 y * e' y + f i0 := by
      have hs : t * ∑ y, T i0 y * e y ≤ ∑ y, T i0 y * e' y := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => by
          have := mul_le_mul_of_nonneg_left (hte y) (hT i0 y); linarith
      have : t * f i0 ≤ f i0 := by nlinarith [hf i0]
      show t * (∑ y, T i0 y * e y + f i0) ≤ _
      linarith
    have h2 : t * g A < g (t * A) := hg.subhom_strict ht0 hlt (hA i0)
    have h3 : g (t * A) ≤ e' i0 := by
      rw [fixed_apply hfe' i0]; exact hg.mono h1
    have h4 : g A = e i0 := (fixed_apply hfe i0).symm
    have h5 : t * e i0 = e' i0 := by rw [ht]; field_simp [(he i0).ne']
    rw [h4] at h2
    linarith
  intro x
  have := hte x
  nlinarith [he x]

/-- **F3, uniqueness.** Two positive states coincide (every row lit). -/
theorem fixed_unique (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < f x) (e e' : X → ℝ)
    (he : ∀ x, 0 < e x) (he' : ∀ x, 0 < e' x) (hfe : loopMap T f g e = e)
    (hfe' : loopMap T f g e' = e') : e = e' :=
  le_antisymm (fixed_le T hT f hf hg hrow e e' he he' hfe hfe')
    (fixed_le T hT f hf hg hrow e' e he' he hfe' hfe)

/-- **F3, unique switched-on state.** Under irreducibility with every row lit, any two non-zero
non-negative states are equal (and each is positive by `fixed_pos`). -/
theorem state_unique (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (hirr : Irreducible T) (hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < f x)
    (e e' : X → ℝ) (he : ∀ x, 0 ≤ e x) (he' : ∀ x, 0 ≤ e' x) (hne : e ≠ 0) (hne' : e' ≠ 0)
    (hfe : loopMap T f g e = e) (hfe' : loopMap T f g e' = e') : e = e' :=
  fixed_unique T hT f hf hg hrow e e' (fixed_pos T hT f hf hg hirr e he hne hfe)
    (fixed_pos T hT f hf hg hirr e' he' hne' hfe') hfe hfe'

/-- **F3, global attraction from positive starts.** With `g` continuous and every row lit, the
iterates of the loop from any positive start converge to the positive state. -/
theorem attracting (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : Response g γ) (hgc : Continuous g) (hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < f x)
    (e : X → ℝ) (he : ∀ x, 0 < e x) (hfix : loopMap T f g e = e) (x0 : X → ℝ)
    (hx0 : ∀ x, 0 < x0 x) :
    Tendsto (fun n => (loopMap T f g)^[n] x0) atTop (𝓝 e) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : ∀ n, (loopMap T f g)^[n] x0 = e := fun n => Subsingleton.elim _ _
    simp only [this]; exact tendsto_const_nhds
  set Φ := loopMap T f g with hΦdef
  have hΦ : Monotone Φ := loopMap_mono hT f hg.mono
  have hΦc : Continuous Φ := loopMap_continuous T f hgc
  have hsum_smul : ∀ (c : ℝ) x, ∑ y, T x y * (c * e y) = c * ∑ y, T x y * e y := fun c x => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  have hA0 : ∀ x, 0 ≤ ∑ y, T x y * e y + f x := fun x => by
    have : 0 ≤ ∑ y, T x y * e y := Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y).le
    linarith [hf x]
  -- a lower multiple `s e` pushed up, an upper multiple `S e` pushed down
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun x => x0 x / e x)
  obtain ⟨i1, hi1⟩ := Finite.exists_max (fun x => x0 x / e x)
  set s := min 1 (x0 i0 / e i0) with hs
  set S := max 1 (x0 i1 / e i1) with hS
  have hs0 : 0 < s := lt_min one_pos (div_pos (hx0 i0) (he i0))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hS1 : 1 ≤ S := le_max_left _ _
  have hlo_x0 : (fun x => s * e x) ≤ x0 := fun x => by
    have h1 : s ≤ x0 x / e x := (min_le_right _ _).trans (hi0 x)
    show s * e x ≤ x0 x
    rwa [le_div_iff₀ (he x)] at h1
  have hx0_hi : x0 ≤ (fun x => S * e x) := fun x => by
    have h1 : x0 x / e x ≤ S := (hi1 x).trans (le_max_right _ _)
    show x0 x ≤ S * e x
    rw [div_le_iff₀ (he x)] at h1
    linarith [mul_comm (e x) S]
  have hlo_up : (fun x => s * e x) ≤ Φ (fun x => s * e x) := fun x => by
    show s * e x ≤ g (∑ y, T x y * (s * e y) + f x)
    rw [hsum_smul]
    have h1 : s * (∑ y, T x y * e y + f x) ≤ s * ∑ y, T x y * e y + f x := by
      nlinarith [hf x]
    calc s * e x = s * g (∑ y, T x y * e y + f x) := by rw [← fixed_apply hfix x]
      _ ≤ g (s * (∑ y, T x y * e y + f x)) := hg.subhom hs0 hs1 (hA0 x)
      _ ≤ _ := hg.mono h1
  have hhi_down : Φ (fun x => S * e x) ≤ (fun x => S * e x) := fun x => by
    show g (∑ y, T x y * (S * e y) + f x) ≤ S * e x
    rw [hsum_smul]
    have h1 : S * ∑ y, T x y * e y + f x ≤ S * (∑ y, T x y * e y + f x) := by
      nlinarith [hf x]
    calc g (S * ∑ y, T x y * e y + f x) ≤ g (S * (∑ y, T x y * e y + f x)) := hg.mono h1
      _ ≤ S * g (∑ y, T x y * e y + f x) := hg.superhom hS1 (hA0 x)
      _ = S * e x := by rw [← fixed_apply hfix x]
  have hlo_e : (fun x => s * e x) ≤ e := fun x => by
    show s * e x ≤ e x; nlinarith [he x]
  have he_hi : e ≤ (fun x => S * e x) := fun x => by
    show e x ≤ S * e x; nlinarith [he x]
  set low : ℕ → X → ℝ := fun n => Φ^[n] (fun x => s * e x) with hlow
  set high : ℕ → X → ℝ := fun n => Φ^[n] (fun x => S * e x) with hhigh
  have hlow_mono : Monotone low := hΦ.monotone_iterate_of_le_map hlo_up
  have hhigh_anti : Antitone high := hΦ.antitone_iterate_of_map_le hhi_down
  have hlow_e : ∀ n, low n ≤ e := fun n => by
    have := (hΦ.iterate n) hlo_e
    rwa [Function.iterate_fixed hfix n] at this
  have he_high : ∀ n, e ≤ high n := fun n => by
    have := (hΦ.iterate n) he_hi
    rwa [Function.iterate_fixed hfix n] at this
  have hsand : ∀ n, low n ≤ Φ^[n] x0 ∧ Φ^[n] x0 ≤ high n := fun n =>
    ⟨(hΦ.iterate n) hlo_x0, (hΦ.iterate n) hx0_hi⟩
  -- limits of the two monotone sequences
  set L : X → ℝ := fun i => ⨆ n, low n i with hL
  set U : X → ℝ := fun i => ⨅ n, high n i with hU
  have hlowL : Tendsto low atTop (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_atTop_ciSup (fun a b hab => hlow_mono hab i) ⟨e i, ?_⟩
    rintro _ ⟨n, rfl⟩; exact hlow_e n i
  have hhighU : Tendsto high atTop (𝓝 U) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_atTop_ciInf (fun a b hab => hhigh_anti hab i) ⟨e i, ?_⟩
    rintro _ ⟨n, rfl⟩; exact he_high n i
  have hfixL : Φ L = L := by
    have h1 : Tendsto (fun n => Φ (low n)) atTop (𝓝 (Φ L)) := (hΦc.tendsto L).comp hlowL
    have h2 : Tendsto (fun n => Φ (low n)) atTop (𝓝 L) := by
      have : (fun n => Φ (low n)) = fun n => low (n + 1) := by
        funext n; simp only [hlow]; rw [Function.iterate_succ_apply']
      rw [this]; exact hlowL.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hfixU : Φ U = U := by
    have h1 : Tendsto (fun n => Φ (high n)) atTop (𝓝 (Φ U)) := (hΦc.tendsto U).comp hhighU
    have h2 : Tendsto (fun n => Φ (high n)) atTop (𝓝 U) := by
      have : (fun n => Φ (high n)) = fun n => high (n + 1) := by
        funext n; simp only [hhigh]; rw [Function.iterate_succ_apply']
      rw [this]; exact hhighU.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hLpos : ∀ i, 0 < L i := fun i => by
    have h1 : low 0 i ≤ L i := by
      refine le_ciSup (f := fun n => low n i) ⟨e i, ?_⟩ 0
      rintro _ ⟨n, rfl⟩; exact hlow_e n i
    have h2 : low 0 i = s * e i := rfl
    have := mul_pos hs0 (he i)
    linarith
  have hUpos : ∀ i, 0 < U i := fun i => by
    have h1 : e i ≤ U i := le_ciInf fun n => he_high n i
    linarith [he i]
  have hLe : L = e := fixed_unique T hT f hf hg hrow L e hLpos he hfixL hfix
  have hUe : U = e := fixed_unique T hT f hf hg hrow U e hUpos he hfixU hfix
  rw [hLe] at hlowL
  rw [hUe] at hhighU
  refine tendsto_pi_nhds.2 fun i => ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((continuous_apply i).tendsto e |>.comp hlowL)
    ((continuous_apply i).tendsto e |>.comp hhighU) (fun n => (hsand n).1 i)
    (fun n => (hsand n).2 i)

/-- **F3, driven loop.** With a non-negative drive that is positive somewhere, a non-zero
non-negative state exists at every gain (no threshold). -/
theorem forced_exists (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf0 : ∃ x, 0 < f x) (hg : Response g γ) :
    ∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap T f g e = e := by
  obtain ⟨G, hG⟩ := hg.bdd
  have hGle : ∀ y, g y ≤ G := fun y => hG ⟨y, rfl⟩
  have hΦ := loopMap_mono hT f hg.mono
  have hlo : (0 : X → ℝ) ≤ loopMap T f g 0 := fun x => by
    show 0 ≤ g (∑ y, T x y * (0 : X → ℝ) y + f x)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact hg.nonneg (hf x)
  have hhi : loopMap T f g (fun _ => G) ≤ fun _ => G := fun x => hGle _
  have hle : (0 : X → ℝ) ≤ fun _ => G := fun x => (hlo x).trans (hGle _)
  obtain ⟨e, he0, -, hfix⟩ := exists_fixed_between _ hΦ 0 (fun _ => G) hlo hhi hle
  refine ⟨e, fun x => he0 x, ?_, hfix⟩
  intro hez
  obtain ⟨x, hx⟩ := hf0
  have h1 := fixed_apply hfix x
  rw [hez] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h1
  have := hg.pos hx
  linarith

/-- **F3, driven loop under irreducibility:** the state is positive and unique. -/
theorem forced_unique_pos (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hf0 : ∃ x, 0 < f x) (hg : Response g γ) (hirr : Irreducible T)
    (hrow : ∀ x, (∃ y, 0 < T x y) ∨ 0 < f x) :
    ∃ e : X → ℝ, (∀ x, 0 < e x) ∧ loopMap T f g e = e ∧
      ∀ e' : X → ℝ, (∀ x, 0 ≤ e' x) → e' ≠ 0 → loopMap T f g e' = e' → e' = e := by
  obtain ⟨e, he, hne, hfix⟩ := forced_exists T hT f hf hf0 hg
  refine ⟨e, fixed_pos T hT f hf hg hirr e he hne hfix, hfix, fun e' he' hne' hfix' => ?_⟩
  exact state_unique T hT f hf hg hirr hrow e' e he' he hne' hne hfix' hfix

/-! ## F4. Taking in raises the threshold -/

variable {S : Type*} [Fintype S]

/-- ADDED candidate encoding, adopts nothing. The overlap operator `M_ρ = Ks diag(w ρ) Ksᵀ` (F1 of
the candidate, p06's form): `Ks x s` the inward kernel from place `x` to patch `s`, `w s` a
weight, `ρ s` the share sent back at `s`. -/
def loopM (K : X → S → ℝ) (w ρ : S → ℝ) (x y : X) : ℝ := ∑ s, K x s * w s * ρ s * K y s

omit [Fintype X] in
theorem loopM_symm (K : X → S → ℝ) (w ρ : S → ℝ) (x y : X) :
    loopM K w ρ x y = loopM K w ρ y x := by
  unfold loopM; exact Finset.sum_congr rfl fun s _ => by ring

omit [Fintype X] in
theorem loopM_nonneg (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (w ρ : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hρ : ∀ s, 0 ≤ ρ s) (x y : X) : 0 ≤ loopM K w ρ x y :=
  Finset.sum_nonneg fun s _ => by
    have := mul_nonneg (mul_nonneg (mul_nonneg (hK x s) (hw s)) (hρ s)) (hK y s); exact this

/-- The quadratic form of the overlap operator. -/
theorem loopM_quad (K : X → S → ℝ) (w ρ : S → ℝ) (u : X → ℝ) :
    quad (loopM K w ρ) u = ∑ s, w s * ρ s * (∑ x, K x s * u x) ^ 2 := by
  unfold quad loopM
  have lhs : ∀ x y, u x * (∑ s, K x s * w s * ρ s * K y s) * u y =
      ∑ s, w s * ρ s * ((K x s * u x) * (K y s * u y)) := fun x y => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp_rw [lhs]
  have rhs : ∀ s, w s * ρ s * (∑ x, K x s * u x) ^ 2 =
      ∑ x, ∑ y, w s * ρ s * ((K x s * u x) * (K y s * u y)) := fun s => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  simp_rw [rhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

/-- The gap between the two forms. -/
theorem loopM_quad_gap (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (u : X → ℝ) :
    quad (loopM K w ρ') u - quad (loopM K w ρ) u =
      ∑ s, w s * (ρ' s - ρ s) * (∑ x, K x s * u x) ^ 2 := by
  rw [loopM_quad, loopM_quad, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **F4, quadratic-form order.** Sending back less at every patch (`ρ ≤ ρ'`) lowers the form. -/
theorem loopM_quad_mono (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) (u : X → ℝ) : quad (loopM K w ρ) u ≤ quad (loopM K w ρ') u := by
  have h := loopM_quad_gap K w ρ ρ' u
  have : 0 ≤ ∑ s, w s * (ρ' s - ρ s) * (∑ x, K x s * u x) ^ 2 :=
    Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (hw s) (by linarith [hρ s])) (sq_nonneg _)
  linarith

/-- **F4, the top value.** A bound of the form for `M_ρ'` bounds the form for `M_ρ`. -/
theorem rayleighBound_mono (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) (lam : ℝ) (h : IsRayleighBound (loopM K w ρ') lam) :
    IsRayleighBound (loopM K w ρ) lam := fun u =>
  (loopM_quad_mono K w ρ ρ' hw hρ u).trans (h u)

/-- **F4.** Every characteristic value of `M_ρ` is at most every form bound of `M_ρ'`. -/
theorem eigen_le_of_absorb (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) (lam : ℝ) (h : IsRayleighBound (loopM K w ρ') lam) (μ : ℝ)
    (u : X → ℝ) (hu : HasEigen (loopM K w ρ) μ u) : μ ≤ lam :=
  eigenvalue_le_of_bound hu (rayleighBound_mono K w ρ ρ' hw hρ lam h)

/-- **F4, top value against top value.** If `M_ρ'` has a positive characteristic vector with value
`λ'` (its top value; Perron–Frobenius is not proved here, the vector is a hypothesis), every
characteristic value of `M_ρ` is at most `λ'`. -/
theorem top_mono (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ : ∀ s, ρ s ≤ ρ' s) (v : X → ℝ) (hv : ∀ x, 0 < v x) (lam' : ℝ)
    (heig : ∀ x, ∑ y, loopM K w ρ' x y * v y = lam' * v x) (μ : ℝ) (u : X → ℝ)
    (hu : HasEigen (loopM K w ρ) μ u) : μ ≤ lam' := by
  have hρ'0 : ∀ s, 0 ≤ ρ' s := fun s => (hρ0 s).trans (hρ s)
  exact eigen_le_of_absorb K w ρ ρ' hw hρ lam'
    (rayleighBound_of_pos_eigen _ (loopM_nonneg K hK w ρ' hw hρ'0) (loopM_symm K w ρ') v hv lam'
      heig) μ u hu

/-- **F4, strict (corrected).** If a characteristic vector `u` of `M_ρ` sees, with positive
weight, a patch where `ρ < ρ'`, its value is strictly below every form bound of `M_ρ'`. -/
theorem top_strict (K : X → S → ℝ) (w ρ ρ' : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hρ : ∀ s, ρ s ≤ ρ' s) (lam : ℝ) (h : IsRayleighBound (loopM K w ρ') lam) (μ : ℝ)
    (u : X → ℝ) (hu : HasEigen (loopM K w ρ) μ u)
    (hs : ∃ s, ρ s < ρ' s ∧ 0 < w s ∧ ∑ x, K x s * u x ≠ 0) : μ < lam := by
  obtain ⟨s0, hρs, hws, hKs⟩ := hs
  have hgap := loopM_quad_gap K w ρ ρ' u
  have hpos : 0 < ∑ s, w s * (ρ' s - ρ s) * (∑ x, K x s * u x) ^ 2 := by
    refine Finset.sum_pos' (fun s _ =>
      mul_nonneg (mul_nonneg (hw s) (by linarith [hρ s])) (sq_nonneg _)) ⟨s0, mem_univ _, ?_⟩
    have : 0 < ρ' s0 - ρ s0 := by linarith
    positivity
  have h1 := h u
  rw [quad_of_eigen hu] at hgap
  have hn := normSq_pos hu.1
  have : μ * normSq u < lam * normSq u := by linarith
  exact lt_of_mul_lt_mul_right this hn.le

/-- **F4, strict, a sufficient form:** a positive characteristic vector of `M_ρ`, and a patch where
`ρ < ρ'` that has positive weight and is seen by some place. -/
theorem top_strict_of_pos (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (w ρ ρ' : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hρ : ∀ s, ρ s ≤ ρ' s) (lam : ℝ)
    (h : IsRayleighBound (loopM K w ρ') lam) (μ : ℝ) (u : X → ℝ)
    (hu : HasEigen (loopM K w ρ) μ u) (hupos : ∀ x, 0 < u x)
    (hs : ∃ s, ρ s < ρ' s ∧ 0 < w s ∧ ∃ x, 0 < K x s) : μ < lam := by
  obtain ⟨s0, hρs, hws, x0, hx0⟩ := hs
  refine top_strict K w ρ ρ' hw hρ lam h μ u hu ⟨s0, hρs, hws, ?_⟩
  have : 0 < ∑ x, K x s0 * u x :=
    Finset.sum_pos' (fun x _ => mul_nonneg (hK x s0) (hupos x).le)
      ⟨x0, mem_univ _, mul_pos hx0 (hupos x0)⟩
  exact this.ne'

/-- **F4, the strict claim as stated fails.** Two places, two patches, each place seeing only its
own patch (a block-by-direction overlap, as F1 has across directions); `ρ' > 0` everywhere,
`ρ ≤ ρ'`, `ρ ≠ ρ'`; yet `1` is a characteristic value of `M_ρ` and `1` bounds the form of
`M_ρ'`, so the two top values are both `1`. -/
theorem strict_fails_across :
    let K : Fin 2 → Fin 2 → ℝ := fun x s => if x = s then 1 else 0
    let w : Fin 2 → ℝ := fun _ => 1
    let ρ : Fin 2 → ℝ := ![1, 1 / 2]
    let ρ' : Fin 2 → ℝ := ![1, 3 / 5]
    (∀ s, 0 < ρ' s) ∧ (∀ s, ρ s ≤ ρ' s) ∧ ρ ≠ ρ' ∧ HasEigen (loopM K w ρ) 1 ![1, 0] ∧
      IsRayleighBound (loopM K w ρ') 1 := by
  intro K w ρ ρ'
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s; fin_cases s <;> norm_num [ρ']
  · intro s; fin_cases s <;> norm_num [ρ, ρ']
  · intro h
    have := congrFun h 1
    simp [ρ, ρ'] at this
    norm_num at this
  · intro h
    have := congrFun h 0
    simp at this
  · intro x
    fin_cases x <;> simp [loopM, K, w, ρ]
  · intro u
    rw [loopM_quad]
    simp [K, w, ρ', normSq, Fin.sum_univ_two]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- The onset gain `1/λ` rises when the top value falls: taking in raises the threshold. -/
theorem onset_rises (lam lam' : ℝ) (h0 : 0 < lam) (h : lam ≤ lam') : 1 / lam' ≤ 1 / lam :=
  one_div_le_one_div_of_le h0 h

end

end ObeliskV1.SurfaceLoop
