import ObeliskV6.Bridges.DefectShadow

/-! # Guard entries for `ObeliskV6.Bridges.DefectShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DefectShadow — `ObeliskV6/Bridges/DefectShadow.lean` -/

/--
info: def ObeliskV6.Bridges.DefectShadow.checkTEq : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Bool :=
fun (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  (List.range n).all fun (i : Nat) => (List.range n).all fun (k : Nat) => A i k == B i k
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.checkTEq

/--
info: 'ObeliskV6.Bridges.DefectShadow.checkTEq_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.checkTEq_sound

/--
info: ObeliskV6.Bridges.DefectShadow.checkTEq_sound (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable)
  (h : ObeliskV6.Bridges.DefectShadow.checkTEq n A B = true) : Obelisk.Readings.Dynamics.TEq n A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.checkTEq_sound

/--
info: def ObeliskV6.Bridges.DefectShadow.shadow : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) =>
  (↑(ObeliskV6.Fusion.KramersWannier.D N i j * ObeliskV6.Fusion.KramersWannier.D N i j) : Rat) / 2 ^ N
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadow

/--
info: def ObeliskV6.Bridges.DefectShadow.DD : Nat → Nat → Nat → Int :=
fun (N i j : Nat) =>
  ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
    (ObeliskV6.Fusion.KramersWannier.D N) i j
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.DD

/--
info: def ObeliskV6.Bridges.DefectShadow.shadowTwice : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) =>
  (↑(ObeliskV6.Bridges.DefectShadow.DD N i j) : Rat) / 2 ^ N *
      ((↑(ObeliskV6.Bridges.DefectShadow.DD N i j) : Rat) / 2 ^ N) /
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadowTwice

/--
info: def ObeliskV6.Bridges.DefectShadow.shadowProcess : Nat → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N x : Nat) =>
  match x with
  | 0 => Obelisk.Readings.Dynamics.idT
  | 1 => ObeliskV6.Bridges.DefectShadow.shadow N
  | x => ObeliskV6.Bridges.DefectShadow.shadowTwice N
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.shadowProcess

/--
info: 'ObeliskV6.Bridges.DefectShadow.D_sq_three' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.D_sq_three

/--
info: ObeliskV6.Bridges.DefectShadow.D_sq_three (i : Nat) :
  i < 8 → ∀ (j : Nat), j < 8 → ObeliskV6.Fusion.KramersWannier.D 3 i j * ObeliskV6.Fusion.KramersWannier.D 3 i j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.D_sq_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.D_sq_four' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.D_sq_four

/--
info: ObeliskV6.Bridges.DefectShadow.D_sq_four (i : Nat) :
  i < 16 → ∀ (j : Nat), j < 16 → ObeliskV6.Fusion.KramersWannier.D 4 i j * ObeliskV6.Fusion.KramersWannier.D 4 i j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.D_sq_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_uniform_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_uniform_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_uniform_three (i j : Nat) (hi : i < 8) (hj : j < 8) :
  ObeliskV6.Bridges.DefectShadow.shadow 3 i j = 1 / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_uniform_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_uniform_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_uniform_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_uniform_four (i j : Nat) (hi : i < 16) (hj : j < 16) :
  ObeliskV6.Bridges.DefectShadow.shadow 4 i j = 1 / 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_uniform_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.shadow 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.shadow 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadow_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.shadowTwice 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.shadowTwice 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three :
  ObeliskV6.Bridges.DefectShadow.shadowTwice 3 0 0 ≠ ObeliskV6.Bridges.DefectShadow.shadowTwice 3 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four

/--
info: ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four :
  ObeliskV6.Bridges.DefectShadow.shadowTwice 4 0 0 ≠ ObeliskV6.Bridges.DefectShadow.shadowTwice 4 0 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.shadowTwice_columns_differ_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.no_join_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.no_join_three

/--
info: ObeliskV6.Bridges.DefectShadow.no_join_three :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 8 K (ObeliskV6.Bridges.DefectShadow.shadow 3)
        (ObeliskV6.Bridges.DefectShadow.shadowTwice 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.no_join_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.no_join_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.no_join_four

/--
info: ObeliskV6.Bridges.DefectShadow.no_join_four :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 16 K (ObeliskV6.Bridges.DefectShadow.shadow 4)
        (ObeliskV6.Bridges.DefectShadow.shadowTwice 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.no_join_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three

/--
info: ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three :
  Obelisk.Readings.Dynamics.Indivisible 8 (ObeliskV6.Bridges.DefectShadow.shadowProcess 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four

/--
info: ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four :
  Obelisk.Readings.Dynamics.Indivisible 16 (ObeliskV6.Bridges.DefectShadow.shadowProcess 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.defect_shadow_indivisible_four

/--
info: def ObeliskV6.Bridges.DefectShadow.etaT : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N i j : Nat) => (↑(ObeliskV6.Fusion.KramersWannier.eta N i j) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DefectShadow.etaT

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_squares_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_squares_three

/--
info: ObeliskV6.Bridges.DefectShadow.eta_squares_three :
  Obelisk.Readings.Dynamics.TEq 8
    (Obelisk.Readings.Dynamics.tmul 8 (ObeliskV6.Bridges.DefectShadow.etaT 3) (ObeliskV6.Bridges.DefectShadow.etaT 3))
    Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_squares_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_squares_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_squares_four

/--
info: ObeliskV6.Bridges.DefectShadow.eta_squares_four :
  Obelisk.Readings.Dynamics.TEq 16
    (Obelisk.Readings.Dynamics.tmul 16 (ObeliskV6.Bridges.DefectShadow.etaT 4) (ObeliskV6.Bridges.DefectShadow.etaT 4))
    Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_squares_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three

/--
info: ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three :
  Obelisk.Readings.Dynamics.Stochastic 8 (ObeliskV6.Bridges.DefectShadow.etaT 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.etaT_stochastic_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four

/--
info: ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four :
  Obelisk.Readings.Dynamics.Stochastic 16 (ObeliskV6.Bridges.DefectShadow.etaT 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.etaT_stochastic_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three

/--
info: ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three :
  Obelisk.Readings.Dynamics.DividesFrom 8 (ObeliskV6.Bridges.DefectShadow.etaT 3) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four

/--
info: ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four :
  Obelisk.Readings.Dynamics.DividesFrom 16 (ObeliskV6.Bridges.DefectShadow.etaT 4) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.eta_shadow_divides_four

/-! ## ObeliskV6.Bridges.DefectShadow — `ObeliskV6/Bridges/DefectShadow.lean` -/

/--
info: 'ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three

/--
info: ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three :
  ((List.range 3).all fun (j : Nat) =>
      (List.range 8).all fun (i : Nat) =>
        (List.range 8).all fun (k : Nat) =>
          ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 3) i k *
                ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 3) i k ==
              1 &&
            ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j) i k *
                ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j) i k ==
              1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_three

/--
info: 'ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four

/--
info: ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four :
  ((List.range 4).all fun (j : Nat) =>
      (List.range 16).all fun (i : Nat) =>
        (List.range 16).all fun (k : Nat) =>
          ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 4) i k *
                ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
                  (ObeliskV6.Fusion.KramersWannier.D 4) i k ==
              1 &&
            ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j) i k *
                ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
                  (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j) i k ==
              1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.seam_shadow_blind_four

/--
info: 'ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible

/--
info: ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible :
  (∀ (f : Obelisk.MeridianSymmetry.Plane → Int),
      (∀ (p : Obelisk.MeridianSymmetry.Plane), 0 ≤ f p) →
        ∀ (p : Obelisk.MeridianSymmetry.Plane), 0 ≤ ObeliskV6.Bridges.MirrorFusion.L f p) ∧
    (∀ (c : Int) (p : Obelisk.MeridianSymmetry.Plane),
        ObeliskV6.Bridges.MirrorFusion.L (fun (x : Obelisk.MeridianSymmetry.Plane) => c) p = 2 * c) ∧
      ∀ (f : Obelisk.MeridianSymmetry.Plane → Int),
        ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f →
          ∀ (p : Obelisk.MeridianSymmetry.Plane),
            ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.L f) p =
              2 * (f p + ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DefectShadow.mirror_shadow_divisible
