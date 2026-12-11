import Mathlib
import Obelisk.Readings.Dynamics.Closure
import Obelisk.Readings.Dynamics.Interface
import ObeliskV6.Analysis.TransportRobustness

/-!
# Finite-history closure telescoping and tightness of history-length dependence

Mathlib (`ObeliskV6.Analysis.Information`). Proves the quantitative perturbative closure bound
around an exact retained-summary quotient (`Obelisk.Readings.Dynamics.Closure`,
`Obelisk.Readings.Dynamics.Interface`, `ObeliskV6.Analysis.TransportRobustness`) together with the
planar rotation-and-dephasing witness showing linear growth in the history length `L` is
unavoidable without an additional contraction hypothesis:

1. `idempotent_history_telescope`: for a contractive additive idempotent `E : V →+ V`
   (`E (E v) = E v`, `‖E v‖ ≤ ‖v‖`, `E 0 = 0`) on any `SeminormedAddCommGroup V` and any finite
   list of contractive steps `(Φ_j, ε_j)` (`‖Φ_j v‖ ≤ ‖v‖`,
   `‖E (Φ_j v) − E (Φ_j (E v))‖ ≤ ε_j * ‖v‖`), applying the full history and then `E` differs from
   inserting `E` after every step by at most `(∑_j ε_j) * ‖x‖`.
2. `same_summary_trace_dist_le`: applying `idempotent_history_telescope` to the difference
   `x − x'` of two states with the same retained input (`E x = E x'`, so `E (x − x') = 0` and
   every projected step vanishes!) proves
   `(1 / 2) * ‖E (Φ_L ⋯ Φ_1 x) − E (Φ_L ⋯ Φ_1 x')‖ ≤ (∑_j ε_j) * ((1 / 2) * ‖x − x'‖)`
   — hence `≤ min 1 (∑_j ε_j)` whenever `(1 / 2) * ‖x‖ ≤ 1 / 2` and `(1 / 2) * ‖x'‖ ≤ 1 / 2`
   (matching trace distance `(1 / 2) ‖ρ − σ‖₁ ≤ 1` with constant `1`, and collapsing to `0` when
   every `ε_j = 0`).
3. `planarRot_iter` and `rotation_dephasing_tightness`: for planar rotation `R_θ` and projection
   `E_Z (u, v) = (u, 0)` on `ℝ × ℝ`, the one-step closure defect `(E_Z ∘ R_θ − E_Z ∘ R_θ ∘ E_Z)`
   has Euclidean operator bound `|sin θ|`, yet on `x_± = (0, ±1)` (`E_Z x_+ = E_Z x_- = (0, 0)`)
   the `L`-step half-difference `(1 / 2) * |(E_Z (R_θ^[L] x_-)).1 − (E_Z (R_θ^[L] x_+)).1|` equals
   `|sin (L * θ)|`. At `θ = π / (2 * L)` (`L ≥ 1`), that half-difference reaches `1` while the
   one-step defect satisfies `0 < sin (π / (2 * L)) ≤ π / (2 * L)`.

**Reading:** `SeminormedAddCommGroup V` contraction defect `ε_j` and planar rotation `R_θ` on
`ℝ × ℝ`.
-/

namespace ObeliskV6.Analysis.Information.HistoryTelescoping

open scoped BigOperators

/-! ## 1. Connection to `Dynamics.Interface` and `TransportRobustness` -/

/-- When an action-indexed deterministic map `step : A → S → S` commutes with a summary map
`q : S → Q` (`∀ a s, q (step a s) = stepQ a (q s)`), any total `Dynamics.Interface.Component` built
from `(step, obs ∘ q)` treats every two states with `q s = q t` as `Component.Equiv`. -/
theorem total_component_equiv_of_summary {S Q A O : Type}
    (q : S → Q) (step : A → S → S) (stepQ : A → Q → Q) (obs : Q → O)
    (hcomm : ∀ a s, q (step a s) = stepQ a (q s)) :
    let C : Obelisk.Readings.Dynamics.Interface.Component S A O :=
      { allowed := fun _ _ => true
        upd := fun s a => step a s
        out := fun s => obs (q s) }
    ∀ s t : S, q s = q t → C.Equiv s t := by
  intro C s t hq w
  induction w generalizing s t with
  | nil =>
      simp [Obelisk.Readings.Dynamics.Interface.Component.run,
        Obelisk.Readings.Dynamics.Interface.Component.view, C, hq]
  | cons a rest ih =>
      simp only [Obelisk.Readings.Dynamics.Interface.Component.run,
        Obelisk.Readings.Dynamics.Interface.Component.next, C, ↓reduceIte]
      apply ih
      rw [hcomm, hcomm, hq]

/-- Specializing `TransportRobustness.telescope` to scalar factors in `ℝ` bounds the difference of
products in `[-1, 1]`. -/
theorem real_factor_product_telescope (xs ys : List ℝ) (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, |x| ≤ 1) (hy : ∀ y ∈ ys, |y| ≤ 1) :
    |ys.prod - xs.prod| ≤ (List.zipWith (fun x y => |y - x|) xs ys).sum := by
  simpa [Real.norm_eq_abs] using
    (ObeliskV6.Analysis.TransportRobustness.telescope xs ys hlen
      (by intro x h; simpa [Real.norm_eq_abs] using hx x h)
      (by intro y h; simpa [Real.norm_eq_abs] using hy y h))

/-! ## 2. Finite-history closure telescoping on any seminormed additive group -/

/-- A single contractive additive step together with its closure defect bound `ε ≥ 0` relative to
`E : V →+ V`. -/
structure DefectStep (V : Type*) [SeminormedAddCommGroup V] (E : V →+ V) where
  step : V →+ V
  eps : ℝ
  eps_nonneg : 0 ≤ eps
  step_contractive : ∀ v : V, ‖step v‖ ≤ ‖v‖
  closure_defect : ∀ v : V, ‖E (step v) - E (step (E v))‖ ≤ eps * ‖v‖

/-- Unprojected composition `Φ_L ⋯ Φ_1 x` (`head` applied outermost). -/
def applyRaw {V : Type*} [SeminormedAddCommGroup V] {E : V →+ V} :
    List (DefectStep V E) → V →+ V
  | [] => AddMonoidHom.id V
  | s :: rest => s.step.comp (applyRaw rest)

/-- Stepwise-projected composition `E Φ_L E ⋯ E Φ_1 E x`. -/
def applyProj {V : Type*} [SeminormedAddCommGroup V] (E : V →+ V) :
    List (DefectStep V E) → V →+ V
  | [] => E
  | s :: rest => E.comp (s.step.comp (applyProj E rest))

theorem applyRaw_norm_le {V : Type*} [SeminormedAddCommGroup V] {E : V →+ V}
    (steps : List (DefectStep V E)) (x : V) :
    ‖applyRaw steps x‖ ≤ ‖x‖ := by
  induction steps with
  | nil => simp [applyRaw]
  | cons s rest ih =>
      simp only [applyRaw, AddMonoidHom.comp_apply]
      exact (s.step_contractive _).trans ih

theorem applyProj_eq_zero_of_proj_zero {V : Type*} [SeminormedAddCommGroup V] (E : V →+ V)
    (steps : List (DefectStep V E)) {z : V} (hz : E z = 0) :
    applyProj E steps z = 0 := by
  induction steps with
  | nil => simpa [applyProj] using hz
  | cons s rest ih =>
      simp [applyProj, ih]

/-- **Finite-history closure telescoping.**
If `E` is contractive (`‖E v‖ ≤ ‖v‖`), then for every finite history `steps` and input `x`,
`‖E (applyRaw steps x) − applyProj E steps x‖ ≤ (∑_j ε_j) * ‖x‖`. -/
theorem idempotent_history_telescope {V : Type*} [SeminormedAddCommGroup V]
    (E : V →+ V) (hE : ∀ v : V, ‖E v‖ ≤ ‖v‖)
    (steps : List (DefectStep V E)) (x : V) :
    ‖E (applyRaw steps x) - applyProj E steps x‖ ≤
      (steps.map DefectStep.eps).sum * ‖x‖ := by
  induction steps with
  | nil =>
      simp [applyRaw, applyProj]
  | cons s rest ih =>
      simp only [applyRaw, applyProj, AddMonoidHom.comp_apply, List.map_cons, List.sum_cons]
      set u := applyRaw rest x
      set w := applyProj E rest x
      have htri :
          ‖E (s.step u) - E (s.step w)‖ ≤
            ‖E (s.step u) - E (s.step (E u))‖ + ‖E (s.step (E u)) - E (s.step w)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h1 : ‖E (s.step u) - E (s.step (E u))‖ ≤ s.eps * ‖x‖ := by
        calc ‖E (s.step u) - E (s.step (E u))‖
            ≤ s.eps * ‖u‖ := s.closure_defect u
          _ ≤ s.eps * ‖x‖ :=
              mul_le_mul_of_nonneg_left (applyRaw_norm_le rest x) s.eps_nonneg
      have h2 : ‖E (s.step (E u)) - E (s.step w)‖ ≤ (rest.map DefectStep.eps).sum * ‖x‖ := by
        have hsub : E (s.step (E u)) - E (s.step w) = E (s.step (E u - w)) := by
          rw [map_sub, map_sub]
        rw [hsub]
        calc ‖E (s.step (E u - w))‖
            ≤ ‖s.step (E u - w)‖ := hE _
          _ ≤ ‖E u - w‖ := s.step_contractive _
          _ ≤ (rest.map DefectStep.eps).sum * ‖x‖ := ih
      calc ‖E (s.step u) - E (s.step w)‖
          ≤ s.eps * ‖x‖ + (rest.map DefectStep.eps).sum * ‖x‖ :=
            htri.trans (add_le_add h1 h2)
        _ = (s.eps + (rest.map DefectStep.eps).sum) * ‖x‖ := by ring

/-- **Retained-output distance bound with unit constant.**
For any two inputs `x, x'` with the same retained summary (`E x = E x'`), their retained final
outputs satisfy
`(1 / 2) * ‖E (applyRaw steps x) − E (applyRaw steps x')‖ ≤ (∑_j ε_j) * ((1 / 2) * ‖x − x'‖)`,
and if `(1 / 2) * ‖x‖ ≤ 1 / 2` and `(1 / 2) * ‖x'‖ ≤ 1 / 2` (unit trace-norm states),
`(1 / 2) * ‖E (applyRaw steps x) − E (applyRaw steps x')‖ ≤ min 1 (∑_j ε_j)`. -/
theorem same_summary_trace_dist_le {V : Type*} [SeminormedAddCommGroup V]
    (E : V →+ V) (hE : ∀ v : V, ‖E v‖ ≤ ‖v‖)
    (steps : List (DefectStep V E)) {x x' : V} (hEx : E x = E x') :
    (1 / 2 : ℝ) * ‖E (applyRaw steps x) - E (applyRaw steps x')‖ ≤
      (steps.map DefectStep.eps).sum * ((1 / 2 : ℝ) * ‖x - x'‖) := by
  have hz : E (x - x') = 0 := by rw [map_sub, hEx, sub_self]
  have hproj : applyProj E steps (x - x') = 0 := applyProj_eq_zero_of_proj_zero E steps hz
  have htel := idempotent_history_telescope E hE steps (x - x')
  rw [hproj, sub_zero, map_sub, map_sub] at htel
  linarith

theorem same_summary_min_one_bound {V : Type*} [SeminormedAddCommGroup V]
    (E : V →+ V) (hE : ∀ v : V, ‖E v‖ ≤ ‖v‖)
    (steps : List (DefectStep V E)) {x x' : V} (hEx : E x = E x')
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    (1 / 2 : ℝ) * ‖E (applyRaw steps x) - E (applyRaw steps x')‖ ≤
      min 1 (steps.map DefectStep.eps).sum := by
  apply le_min
  · have hnorm : ‖E (applyRaw steps x) - E (applyRaw steps x')‖ ≤ 2 := by
      calc ‖E (applyRaw steps x) - E (applyRaw steps x')‖
          ≤ ‖E (applyRaw steps x)‖ + ‖E (applyRaw steps x')‖ := norm_sub_le _ _
        _ ≤ ‖applyRaw steps x‖ + ‖applyRaw steps x'‖ := add_le_add (hE _) (hE _)
        _ ≤ ‖x‖ + ‖x'‖ := add_le_add (applyRaw_norm_le steps x) (applyRaw_norm_le steps x')
        _ ≤ 1 + 1 := add_le_add hx hx'
        _ = 2 := by norm_num
    linarith
  · have hsum_nonneg : 0 ≤ (steps.map DefectStep.eps).sum := by
      apply List.sum_nonneg
      intro r hr
      rcases List.mem_map.mp hr with ⟨s, _, rfl⟩
      exact s.eps_nonneg
    have hdiff : (1 / 2 : ℝ) * ‖x - x'‖ ≤ 1 := by
      have := (norm_sub_le x x').trans (add_le_add hx hx')
      linarith
    calc (1 / 2 : ℝ) * ‖E (applyRaw steps x) - E (applyRaw steps x')‖
        ≤ (steps.map DefectStep.eps).sum * ((1 / 2 : ℝ) * ‖x - x'‖) :=
          same_summary_trace_dist_le E hE steps hEx
      _ ≤ (steps.map DefectStep.eps).sum * 1 :=
          mul_le_mul_of_nonneg_left hdiff hsum_nonneg
      _ = (steps.map DefectStep.eps).sum := mul_one _

/-! ## 3. Tightness: planar rotation + `Z`-dephasing separates in `L` steps at error `π / (2L)` -/

/-- Planar rotation by `θ` on `ℝ × ℝ`. -/
noncomputable def planarRot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Retaining only the `Z`-coordinate `(u, v) ↦ (u, 0)`. -/
def projZ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

theorem planarRot_comp (α β : ℝ) (p : ℝ × ℝ) :
    planarRot α (planarRot β p) = planarRot (α + β) p := by
  ext <;> simp only [planarRot, Real.cos_add, Real.sin_add] <;> ring

theorem planarRot_iter (θ : ℝ) : ∀ (L : ℕ) (p : ℝ × ℝ),
    (planarRot θ)^[L] p = planarRot ((L : ℝ) * θ) p
  | 0, p => by simp [planarRot]
  | L + 1, p => by
      rw [Function.iterate_succ_apply', planarRot_iter θ L p, planarRot_comp]
      push_cast
      have : θ + (L : ℝ) * θ = ((L : ℝ) + 1) * θ := by ring
      rw [this]

/-- One-step closure defect `(projZ ∘ planarRot θ − projZ ∘ planarRot θ ∘ projZ) (u, v)` equals
`(-v * sin θ, 0)`, whose magnitude is `|v| * |sin θ| ≤ |sin θ| * √(u² + v²)`. -/
theorem planarRot_one_step_defect (θ : ℝ) (p : ℝ × ℝ) :
    let d1 := (projZ (planarRot θ p)).1 - (projZ (planarRot θ (projZ p))).1
    let d2 := (projZ (planarRot θ p)).2 - (projZ (planarRot θ (projZ p))).2
    d1 = -p.2 * Real.sin θ ∧ d2 = 0 ∧ |d1| ≤ |Real.sin θ| * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  dsimp only [projZ, planarRot]
  refine ⟨by ring, by ring, ?_⟩
  have h1 : |0 - p.2 * Real.sin θ - (0 * Real.cos θ - 0 * Real.sin θ)| =
      |Real.sin θ| * |p.2| := by
    have : 0 - p.2 * Real.sin θ - (0 * Real.cos θ - 0 * Real.sin θ) = -p.2 * Real.sin θ := by ring
    rw [this, neg_mul, abs_neg, abs_mul, mul_comm]
  simpa only [zero_mul, sub_zero] using (by
    have hle : |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg p.1]
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (Real.sin θ))
    have heq : |p.1 * Real.cos θ - p.2 * Real.sin θ - p.1 * Real.cos θ| = |Real.sin θ| * |p.2| := by
      have : p.1 * Real.cos θ - p.2 * Real.sin θ - p.1 * Real.cos θ = -(p.2 * Real.sin θ) := by ring
      rw [this, abs_neg, abs_mul, mul_comm]
    exact heq.le.trans hmul)

/-- **Necessity of linear history-length dependence `L`.**
The opposite `X`-states `x_+ = (0, 1)` and `x_- = (0, -1)` have identical retained summaries
`projZ x_+ = projZ x_- = (0, 0)`, yet after `L ≥ 1` steps at `θ = π / (2 * L)`:
* their `L`-step retained half-difference equals `1` (maximal separation), while
* the single-step closure defect is `sin (π / (2 * L))`, strictly positive and at most
  `π / (2 * L)`. -/
theorem rotation_dephasing_tightness (L : ℕ) (hL : 1 ≤ L) :
    let θ := Real.pi / (2 * (L : ℝ))
    let xPlus : ℝ × ℝ := (0, 1)
    let xMinus : ℝ × ℝ := (0, -1)
    projZ xPlus = projZ xMinus ∧
    (1 / 2 : ℝ) * |(projZ ((planarRot θ)^[L] xMinus)).1 -
      (projZ ((planarRot θ)^[L] xPlus)).1| = 1 ∧
    0 < Real.sin θ ∧ Real.sin θ ≤ Real.pi / (2 * (L : ℝ)) := by
  intro θ xPlus xMinus
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hLθ : (L : ℝ) * θ = Real.pi / 2 := by
    dsimp only [θ]
    field_simp
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    positivity
  have hθ_le_pi2 : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h2 : (2 : ℝ) ≤ 2 * (L : ℝ) := by linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [planarRot_iter, planarRot_iter, hLθ]
    simp [projZ, planarRot, xPlus, xMinus, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le_pi2 (by linarith [Real.pi_pos]))
  · exact Real.sin_le hθ_pos.le

end ObeliskV6.Analysis.Information.HistoryTelescoping
