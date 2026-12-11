import ObeliskV6.Bridges.ShadowFunction

/-! # Guard entries for `ObeliskV6.Bridges.ShadowFunction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ShadowFunction — `core/ObeliskV6/Bridges/ShadowFunction.lean` -/

/--
info: def ObeliskV6.Bridges.ShadowFunction.IsShadowFn : (Rat → Rat) → Prop :=
fun (f : Rat → Rat) => f 0 = 0 ∧ (∀ (x : Rat), f (-x) = f x) ∧ ∀ (x : Rat), x ≠ 0 → 0 < f x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.IsShadowFn

/--
info: def ObeliskV6.Bridges.ShadowFunction.colSum : (Rat → Rat) → Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) (k : Nat) => Obelisk.sumTo n fun (i : Nat) => f (M i k)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.colSum

/--
info: def ObeliskV6.Bridges.ShadowFunction.shadowF : (Rat → Rat) →
  Nat → (Nat → Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) (i k : Nat) =>
  f (M i k) / ObeliskV6.Bridges.ShadowFunction.colSum f n M k
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.shadowF

/--
info: def ObeliskV6.Bridges.ShadowFunction.NoZeroCol : Nat → (Nat → Nat → Rat) → Prop :=
fun (n : Nat) (M : Nat → Nat → Rat) => ∀ (k : Nat), k < n → ∃ (i : Nat), i < n ∧ M i k ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.NoZeroCol

/--
info: 'ObeliskV6.Bridges.ShadowFunction.f_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.f_nonneg

/--
info: ObeliskV6.Bridges.ShadowFunction.f_nonneg {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  (x : Rat) : 0 ≤ f x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.f_nonneg

/--
info: 'ObeliskV6.Bridges.ShadowFunction.colSum_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.colSum_pos

/--
info: ObeliskV6.Bridges.ShadowFunction.colSum_pos {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  {n : Nat} {M : Nat → Nat → Rat} (hM : ObeliskV6.Bridges.ShadowFunction.NoZeroCol n M) {k : Nat} (hk : k < n) :
  0 < ObeliskV6.Bridges.ShadowFunction.colSum f n M k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.colSum_pos

/--
info: 'ObeliskV6.Bridges.ShadowFunction.shadowF_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.shadowF_stochastic

/--
info: ObeliskV6.Bridges.ShadowFunction.shadowF_stochastic {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  {n : Nat} {M : Nat → Nat → Rat} (hM : ObeliskV6.Bridges.ShadowFunction.NoZeroCol n M) :
  Obelisk.Readings.Dynamics.Stochastic n (ObeliskV6.Bridges.ShadowFunction.shadowF f n M)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.shadowF_stochastic

/--
info: 'ObeliskV6.Bridges.ShadowFunction.shadowF_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.shadowF_diag

/--
info: ObeliskV6.Bridges.ShadowFunction.shadowF_diag {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  {n : Nat} {D : Nat → Nat → Rat} (hdiag : ∀ (i k : Nat), i < n → k < n → i ≠ k → D i k = 0)
  (honz : ∀ (k : Nat), k < n → D k k ≠ 0) :
  Obelisk.Readings.Dynamics.TEq n (ObeliskV6.Bridges.ShadowFunction.shadowF f n D) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.shadowF_diag

/--
info: 'ObeliskV6.Bridges.ShadowFunction.shadowF_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.shadowF_spread

/--
info: ObeliskV6.Bridges.ShadowFunction.shadowF_spread {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  {n : Nat} {M : Nat → Nat → Rat} {i₁ i₂ k : Nat} (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hne : i₁ ≠ i₂) (h1 : M i₁ k ≠ 0)
  (h2 : M i₂ k ≠ 0) :
  0 < ObeliskV6.Bridges.ShadowFunction.shadowF f n M i₁ k ∧ ObeliskV6.Bridges.ShadowFunction.shadowF f n M i₁ k < 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.shadowF_spread

/--
info: 'ObeliskV6.Bridges.ShadowFunction.shadowF_no_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.shadowF_no_return

/--
info: ObeliskV6.Bridges.ShadowFunction.shadowF_no_return {f : Rat → Rat} (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f)
  {n : Nat} {M : Nat → Nat → Rat} (hM : ObeliskV6.Bridges.ShadowFunction.NoZeroCol n M) {i₁ i₂ k : Nat} (hi₁ : i₁ < n)
  (hi₂ : i₂ < n) (hk : k < n) (hne : i₁ ≠ i₂) (h1 : M i₁ k ≠ 0) (h2 : M i₂ k ≠ 0) :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic n K ∧
        Obelisk.Readings.Dynamics.Joins n K (ObeliskV6.Bridges.ShadowFunction.shadowF f n M)
          Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.shadowF_no_return

/--
info: def ObeliskV6.Bridges.ShadowFunction.returnProc : (Rat → Rat) →
  Nat → (Nat → Nat → Rat) → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) (x : Nat) =>
  match x with
  | 1 => ObeliskV6.Bridges.ShadowFunction.shadowF f n M
  | x => Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.returnProc

/--
info: 'ObeliskV6.Bridges.ShadowFunction.shadowF_return_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.shadowF_return_indivisible

/--
info: ObeliskV6.Bridges.ShadowFunction.shadowF_return_indivisible {f : Rat → Rat}
  (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f) {n : Nat} {M : Nat → Nat → Rat}
  (hM : ObeliskV6.Bridges.ShadowFunction.NoZeroCol n M) {i₁ i₂ k : Nat} (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hk : k < n)
  (hne : i₁ ≠ i₂) (h1 : M i₁ k ≠ 0) (h2 : M i₂ k ≠ 0) :
  Obelisk.Readings.Dynamics.Indivisible n (ObeliskV6.Bridges.ShadowFunction.returnProc f n M)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.shadowF_return_indivisible

/--
info: def ObeliskV6.Bridges.ShadowFunction.rotMat : Rat → Rat → Nat → Nat → Rat :=
fun (p q : Rat) (x x_1 : Nat) =>
  match x, x_1 with
  | 0, 0 => p
  | 0, 1 => q
  | 1, 0 => -q
  | 1, 1 => p
  | x, x_2 => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.rotMat

/--
info: 'ObeliskV6.Bridges.ShadowFunction.interior_rotation_indivisible_any_f' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.interior_rotation_indivisible_any_f

/--
info: ObeliskV6.Bridges.ShadowFunction.interior_rotation_indivisible_any_f {f : Rat → Rat}
  (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f) {p q : Rat} (hp : p ≠ 0) (hq : q ≠ 0) :
  Obelisk.Readings.Dynamics.Indivisible 2
    (ObeliskV6.Bridges.ShadowFunction.returnProc f 2 (ObeliskV6.Bridges.ShadowFunction.rotMat p q))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.interior_rotation_indivisible_any_f

/--
info: def ObeliskV6.Bridges.ShadowFunction.repS3Mat : Nat → Nat → Rat :=
fun (a k : Nat) => (↑(ObeliskV6.Bridges.FusionShadow.repS3Chi k a) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.repS3Mat

/--
info: 'ObeliskV6.Bridges.ShadowFunction.repS3_indivisible_any_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.repS3_indivisible_any_f

/--
info: ObeliskV6.Bridges.ShadowFunction.repS3_indivisible_any_f {f : Rat → Rat}
  (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f) :
  Obelisk.Readings.Dynamics.Indivisible 3
    (ObeliskV6.Bridges.ShadowFunction.returnProc f 3 ObeliskV6.Bridges.ShadowFunction.repS3Mat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.repS3_indivisible_any_f

/--
info: def ObeliskV6.Bridges.ShadowFunction.tyKleinMat : Nat → Nat → Rat :=
fun (a k : Nat) => (↑(ObeliskV6.Bridges.FusionShadow.tyKleinChi k a) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.tyKleinMat

/--
info: 'ObeliskV6.Bridges.ShadowFunction.tyKlein_indivisible_any_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.tyKlein_indivisible_any_f

/--
info: ObeliskV6.Bridges.ShadowFunction.tyKlein_indivisible_any_f {f : Rat → Rat}
  (hf : ObeliskV6.Bridges.ShadowFunction.IsShadowFn f) :
  Obelisk.Readings.Dynamics.Indivisible 5
    (ObeliskV6.Bridges.ShadowFunction.returnProc f 5 ObeliskV6.Bridges.ShadowFunction.tyKleinMat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.tyKlein_indivisible_any_f

/--
info: def ObeliskV6.Bridges.ShadowFunction.fAbs : Rat → Rat :=
fun (x : Rat) => if 0 ≤ x then x else -x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.fAbs

/--
info: 'ObeliskV6.Bridges.ShadowFunction.fAbs_isShadowFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.fAbs_isShadowFn

/--
info: ObeliskV6.Bridges.ShadowFunction.fAbs_isShadowFn :
  ObeliskV6.Bridges.ShadowFunction.IsShadowFn ObeliskV6.Bridges.ShadowFunction.fAbs
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.fAbs_isShadowFn

/--
info: 'ObeliskV6.Bridges.ShadowFunction.repS3_kernel_depends_on_squaring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.repS3_kernel_depends_on_squaring

/--
info: ObeliskV6.Bridges.ShadowFunction.repS3_kernel_depends_on_squaring :
  (Obelisk.sumTo 3 fun (j : Nat) =>
        ObeliskV6.Bridges.ShadowFunction.shadowF ObeliskV6.Bridges.ShadowFunction.fAbs 3
            ObeliskV6.Bridges.ShadowFunction.repS3Mat 0 j *
          if j = 2 then -2 else 1) =
      1 / 12 ∧
    1 / 12 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.repS3_kernel_depends_on_squaring

/--
info: 'ObeliskV6.Bridges.ShadowFunction.rot_shadow_bias_depends_on_squaring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.rot_shadow_bias_depends_on_squaring

/--
info: ObeliskV6.Bridges.ShadowFunction.rot_shadow_bias_depends_on_squaring :
  ObeliskV6.Bridges.ShadowFunction.shadowF ObeliskV6.Bridges.ShadowFunction.fAbs 2
        (ObeliskV6.Bridges.ShadowFunction.rotMat (4 / 5) (3 / 5)) 0 0 =
      4 / 7 ∧
    ObeliskV6.Bridges.FlowShadow.shadowM
          (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) (4 / 5) (3 / 5)) 0 0 =
        16 / 25 ∧
      4 / 7 ≠ 16 / 25
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.rot_shadow_bias_depends_on_squaring

/--
info: def ObeliskV6.Bridges.ShadowFunction.fPeak : Rat → Rat :=
fun (x : Rat) => if x = 0 then 0 else if x * x = 16 / 25 then 10 else x * x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowFunction.fPeak

/--
info: 'ObeliskV6.Bridges.ShadowFunction.fPeak_isShadowFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.fPeak_isShadowFn

/--
info: ObeliskV6.Bridges.ShadowFunction.fPeak_isShadowFn :
  ObeliskV6.Bridges.ShadowFunction.IsShadowFn ObeliskV6.Bridges.ShadowFunction.fPeak
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.fPeak_isShadowFn

/--
info: 'ObeliskV6.Bridges.ShadowFunction.rot_divides_depends_on_squaring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowFunction.rot_divides_depends_on_squaring

/--
info: ObeliskV6.Bridges.ShadowFunction.rot_divides_depends_on_squaring :
  Obelisk.Readings.Dynamics.DividesFrom 2
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) (12 / 13) (5 / 13)))
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) (4 / 5) (3 / 5))) ∧
    ¬Obelisk.Readings.Dynamics.DividesFrom 2
        (ObeliskV6.Bridges.ShadowFunction.shadowF ObeliskV6.Bridges.ShadowFunction.fPeak 2
          (ObeliskV6.Bridges.ShadowFunction.rotMat (12 / 13) (5 / 13)))
        (ObeliskV6.Bridges.ShadowFunction.shadowF ObeliskV6.Bridges.ShadowFunction.fPeak 2
          (ObeliskV6.Bridges.ShadowFunction.rotMat (4 / 5) (3 / 5)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowFunction.rot_divides_depends_on_squaring
