import ObeliskV6.Analysis.Information.HistoryTelescoping

/-! # Guard entries for `ObeliskV6.Analysis.Information.HistoryTelescoping`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.HistoryTelescoping — `ObeliskV6/Analysis/Information/HistoryTelescoping.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.total_component_equiv_of_summary' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.total_component_equiv_of_summary

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.total_component_equiv_of_summary {S Q A O : Type} (q : S → Q)
  (step : A → S → S) (stepQ : A → Q → Q) (obs : Q → O) (hcomm : ∀ (a : A) (s : S), q (step a s) = stepQ a (q s)) :
  have C :=
    { allowed := fun (x : S) (x_1 : A) => true, upd := fun (s : S) (a : A) => step a s,
      out := fun (s : S) => obs (q s) };
  ∀ (s t : S), q s = q t → C.Equiv s t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.total_component_equiv_of_summary

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.real_factor_product_telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.real_factor_product_telescope

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.real_factor_product_telescope (xs ys : List ℝ)
  (hlen : xs.length = ys.length) (hx : ∀ x ∈ xs, |x| ≤ 1) (hy : ∀ y ∈ ys, |y| ≤ 1) :
  |ys.prod - xs.prod| ≤ (List.zipWith (fun (x y : ℝ) => |y - x|) xs ys).sum
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.real_factor_product_telescope

/--
info: structure ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.{u_1} (V : Type u_1) [SeminormedAddCommGroup V]
  (E : V →+ V) : Type u_1
number of parameters: 3
fields:
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.step : V →+ V
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.eps : ℝ
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.eps_nonneg : 0 ≤ self.eps
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.step_contractive : ∀ (v : V),
      ‖(self.step : V → V) v‖ ≤ ‖v‖
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.closure_defect : ∀ (v : V),
      ‖(E : V → V) ((self.step : V → V) v) - (E : V → V) ((self.step : V → V) ((E : V → V) v))‖ ≤ self.eps * ‖v‖
constructor:
  ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.mk.{u_1} {V : Type u_1} [SeminormedAddCommGroup V]
    {E : V →+ V} (step : V →+ V) (eps : ℝ) (eps_nonneg : 0 ≤ eps)
    (step_contractive : ∀ (v : V), ‖(step : V → V) v‖ ≤ ‖v‖)
    (closure_defect :
      ∀ (v : V), ‖(E : V → V) ((step : V → V) v) - (E : V → V) ((step : V → V) ((E : V → V) v))‖ ≤ eps * ‖v‖) :
    ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep

/--
info: def ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw.{u_1} : {V : Type u_1} →
  [inst : SeminormedAddCommGroup V] →
    {E : V →+ V} → List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E) → V →+ V :=
fun {V : Type u_1} [SeminormedAddCommGroup V] {E : V →+ V}
    (x : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) =>
  List.brecOn x ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw

/--
info: def ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj.{u_1} : {V : Type u_1} →
  [inst : SeminormedAddCommGroup V] →
    (E : V →+ V) → List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E) → V →+ V :=
fun {V : Type u_1} [SeminormedAddCommGroup V] (E : V →+ V)
    (x : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) =>
  List.brecOn x (ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj._f E)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw_norm_le

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw_norm_le.{u_1} {V : Type u_1} [SeminormedAddCommGroup V]
  {E : V →+ V} (steps : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) (x : V) :
  ‖(ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x‖ ≤ ‖x‖
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw_norm_le

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj_eq_zero_of_proj_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj_eq_zero_of_proj_zero

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj_eq_zero_of_proj_zero.{u_1} {V : Type u_1}
  [SeminormedAddCommGroup V] (E : V →+ V)
  (steps : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) {z : V} (hz : (E : V → V) z = 0) :
  (ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj E steps : V → V) z = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj_eq_zero_of_proj_zero

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.idempotent_history_telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.idempotent_history_telescope

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.idempotent_history_telescope.{u_1} {V : Type u_1}
  [SeminormedAddCommGroup V] (E : V →+ V) (hE : ∀ (v : V), ‖(E : V → V) v‖ ≤ ‖v‖)
  (steps : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) (x : V) :
  ‖(E : V → V) ((ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x) -
        (ObeliskV6.Analysis.Information.HistoryTelescoping.applyProj E steps : V → V) x‖ ≤
    (List.map ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.eps steps).sum * ‖x‖
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.idempotent_history_telescope

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_trace_dist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_trace_dist_le

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_trace_dist_le.{u_1} {V : Type u_1}
  [SeminormedAddCommGroup V] (E : V →+ V) (hE : ∀ (v : V), ‖(E : V → V) v‖ ≤ ‖v‖)
  (steps : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) {x x' : V}
  (hEx : (E : V → V) x = (E : V → V) x') :
  1 / 2 *
      ‖(E : V → V) ((ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x) -
          (E : V → V) ((ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x')‖ ≤
    (List.map ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.eps steps).sum * (1 / 2 * ‖x - x'‖)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_trace_dist_le

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_min_one_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_min_one_bound

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_min_one_bound.{u_1} {V : Type u_1}
  [SeminormedAddCommGroup V] (E : V →+ V) (hE : ∀ (v : V), ‖(E : V → V) v‖ ≤ ‖v‖)
  (steps : List (ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep V E)) {x x' : V}
  (hEx : (E : V → V) x = (E : V → V) x') (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
  1 / 2 *
      ‖(E : V → V) ((ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x) -
          (E : V → V) ((ObeliskV6.Analysis.Information.HistoryTelescoping.applyRaw steps : V → V) x')‖ ≤
    min 1 (List.map ObeliskV6.Analysis.Information.HistoryTelescoping.DefectStep.eps steps).sum
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.same_summary_min_one_bound

/--
info: def ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (θ : ℝ) (p : ℝ × ℝ) => (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot

/--
info: def ObeliskV6.Analysis.Information.HistoryTelescoping.projZ : ℝ × ℝ → ℝ × ℝ :=
fun (p : ℝ × ℝ) => (p.1, 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HistoryTelescoping.projZ

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_comp

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_comp (α β : ℝ) (p : ℝ × ℝ) :
  ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot α
      (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot β p) =
    ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot (α + β) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_comp

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_iter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_iter

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_iter (θ : ℝ) (L : ℕ) (p : ℝ × ℝ) :
  (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ)^[L] p =
    ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot ((↑L : ℝ) * θ) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_iter

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_one_step_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_one_step_defect

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_one_step_defect (θ : ℝ) (p : ℝ × ℝ) :
  have d1 :=
    (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
          (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ p)).1 -
      (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
          (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ
            (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ p))).1;
  have d2 :=
    (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
          (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ p)).2 -
      (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
          (ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ
            (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ p))).2;
  d1 = -p.2 * Real.sin θ ∧ d2 = 0 ∧ |d1| ≤ |Real.sin θ| * √(p.1 ^ 2 + p.2 ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot_one_step_defect

/--
info: 'ObeliskV6.Analysis.Information.HistoryTelescoping.rotation_dephasing_tightness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HistoryTelescoping.rotation_dephasing_tightness

/--
info: ObeliskV6.Analysis.Information.HistoryTelescoping.rotation_dephasing_tightness (L : ℕ) (hL : 1 ≤ L) :
  have θ := Real.pi / (2 * (↑L : ℝ));
  have xPlus := (0, 1);
  have xMinus := (0, -1);
  ObeliskV6.Analysis.Information.HistoryTelescoping.projZ xPlus =
      ObeliskV6.Analysis.Information.HistoryTelescoping.projZ xMinus ∧
    1 / 2 *
          |(ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
                  ((ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ)^[L] xMinus)).1 -
              (ObeliskV6.Analysis.Information.HistoryTelescoping.projZ
                  ((ObeliskV6.Analysis.Information.HistoryTelescoping.planarRot θ)^[L] xPlus)).1| =
        1 ∧
      0 < Real.sin θ ∧ Real.sin θ ≤ Real.pi / (2 * (↑L : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HistoryTelescoping.rotation_dephasing_tightness
