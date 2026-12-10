import ObeliskV6.Analysis.Information.CausalAction

/-! # Guard entries for `ObeliskV6.Analysis.Information.CausalAction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.CausalAction — `ObeliskV6/Analysis/Information/CausalAction.lean` -/

/--
info: def ObeliskV6.Analysis.Information.CausalAction.W.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (a : ι → ℝ) => ∑ i : ι, a i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CausalAction.W

/--
info: def ObeliskV6.Analysis.Information.CausalAction.action.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (a : ι → ℝ) =>
  ∑ i : ι, a i ^ 2 - ObeliskV6.Analysis.Information.CausalAction.W a ^ 2 / (↑(Fintype.card ι) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CausalAction.action

/--
info: def ObeliskV6.Analysis.Information.CausalAction.collision.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p : ι → ℝ) => ∑ i : ι, p i ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CausalAction.collision

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.collision_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.collision_eq

/--
info: ObeliskV6.Analysis.Information.CausalAction.collision_eq.{u_1} {ι : Type u_1} [Fintype ι] {p : ι → ℝ}
  (h : 0 < ObeliskV6.Analysis.Information.CausalAction.collision p) :
  2 ^ (- -Real.logb 2 (ObeliskV6.Analysis.Information.CausalAction.collision p)) =
    ObeliskV6.Analysis.Information.CausalAction.collision p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.collision_eq

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_div

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_div.{u_1} {ι : Type u_1} [Fintype ι] {a : ι → ℝ}
  (hW : ObeliskV6.Analysis.Information.CausalAction.W a ≠ 0) :
  ObeliskV6.Analysis.Information.CausalAction.action a / ObeliskV6.Analysis.Information.CausalAction.W a ^ 2 =
    (ObeliskV6.Analysis.Information.CausalAction.collision fun (i : ι) =>
        a i / ObeliskV6.Analysis.Information.CausalAction.W a) -
      1 / (↑(Fintype.card ι) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_div

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.two_mul_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.two_mul_action

/--
info: ObeliskV6.Analysis.Information.CausalAction.two_mul_action.{u_1} {ι : Type u_1} [Fintype ι] (a : ι → ℝ) :
  2 * (↑(Fintype.card ι) : ℝ) * ObeliskV6.Analysis.Information.CausalAction.action a = ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.two_mul_action

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_nonneg

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
  0 ≤ ObeliskV6.Analysis.Information.CausalAction.action a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_nonneg

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_eq_zero_iff

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_eq_zero_iff.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι]
  (a : ι → ℝ) : ObeliskV6.Analysis.Information.CausalAction.action a = 0 ↔ ∀ (i j : ι), a i = a j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_eq_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_two

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_two (a b : ℝ) :
  ObeliskV6.Analysis.Information.CausalAction.action ![a, b] = (a - b) ^ 2 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_two

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_two_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_two_div

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_two_div {a b : ℝ} (hW : a + b ≠ 0) :
  ObeliskV6.Analysis.Information.CausalAction.action ![a, b] / (a + b) ^ 2 =
    (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 - 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_two_div

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.action_two_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.action_two_pos_iff

/--
info: ObeliskV6.Analysis.Information.CausalAction.action_two_pos_iff {a b : ℝ} (hW : 0 < a + b) :
  0 < ObeliskV6.Analysis.Information.CausalAction.action ![a, b] ↔ 1 / 2 < (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.action_two_pos_iff

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.comm_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.comm_entries

/--
info: ObeliskV6.Analysis.Information.CausalAction.comm_entries (a b c a' b' c' : ℝ) :
  !![a, b; c, -a] * !![a', b'; c', -a'] - !![a', b'; c', -a'] * !![a, b; c, -a] =
    !![b * c' - c * b', 2 * (a * b' - b * a'); 2 * (c * a' - a * c'), -(b * c' - c * b')]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.comm_entries

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.half_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.half_trace

/--
info: ObeliskV6.Analysis.Information.CausalAction.half_trace (a b c a' b' c' : ℝ) :
  (!![a, b; c, -a] * !![a', b'; c', -a']).trace / 2 = a * a' + (b * c' + c * b') / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.half_trace

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.det_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.det_AB

/--
info: ObeliskV6.Analysis.Information.CausalAction.det_AB {a b c a' b' c' : ℝ} (hA : a ^ 2 + b * c = 1)
  (hB : a' ^ 2 + b' * c' = 1) : (!![a, b; c, -a] * !![a', b'; c', -a']).det = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.det_AB

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.comm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.comm_sq

/--
info: ObeliskV6.Analysis.Information.CausalAction.comm_sq {a b c a' b' c' : ℝ} (hA : a ^ 2 + b * c = 1)
  (hB : a' ^ 2 + b' * c' = 1) :
  (b * c' - c * b') ^ 2 + 2 * (a * b' - b * a') * (2 * (c * a' - a * c')) =
    4 * ((a * a' + (b * c' + c * b') / 2) ^ 2 - 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.comm_sq

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.hyperbolic_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.hyperbolic_action

/--
info: ObeliskV6.Analysis.Information.CausalAction.hyperbolic_action {g : ℝ} (hg : 1 < g ^ 2) :
  have s := √(g ^ 2 - 1);
  (g + s) * (g - s) = 1 ∧
    (g + s) ^ 2 - 2 * g * (g + s) + 1 = 0 ∧
      (g - s) ^ 2 - 2 * g * (g - s) + 1 = 0 ∧
        ObeliskV6.Analysis.Information.CausalAction.action ![|g + s|, |g - s|] = 2 * (g ^ 2 - 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.hyperbolic_action

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.elliptic_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.elliptic_action

/--
info: ObeliskV6.Analysis.Information.CausalAction.elliptic_action {g : ℝ} (hg : g ^ 2 ≤ 1) :
  have z := { re := g, im := √(1 - g ^ 2) };
  z ^ 2 - 2 * (↑g : ℂ) * z + 1 = 0 ∧
    ‖z‖ = 1 ∧
      ‖(starRingEnd ℂ : ℂ → ℂ) z‖ = 1 ∧
        ObeliskV6.Analysis.Information.CausalAction.action ![‖z‖, ‖(starRingEnd ℂ : ℂ → ℂ) z‖] = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.elliptic_action

/--
info: 'ObeliskV6.Analysis.Information.CausalAction.odds_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CausalAction.odds_hyperbolic

/--
info: ObeliskV6.Analysis.Information.CausalAction.odds_hyperbolic (d : ℝ) :
  Real.exp d / Real.exp (-d) = Real.exp (2 * d) ∧
    ObeliskV6.Analysis.Information.CausalAction.action ![Real.exp d, Real.exp (-d)] / (Real.exp d + Real.exp (-d)) ^ 2 =
      Real.tanh d ^ 2 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CausalAction.odds_hyperbolic
