import ObeliskV6.Bridges.FlowShadow

/-! # Guard entries for `ObeliskV6.Bridges.FlowShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FlowShadow — `ObeliskV6/Bridges/FlowShadow.lean` -/

/--
info: def ObeliskV6.Bridges.FlowShadow.flow : ObeliskV6.Forms.Traceless.Traceless →
  Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat) =>
  { a := p + q * A.a, b := q * A.b, c := q * A.c, d := p - q * A.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.flow

/--
info: def ObeliskV6.Bridges.FlowShadow.det : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.det

/--
info: 'ObeliskV6.Bridges.FlowShadow.flow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.flow_mul

/--
info: ObeliskV6.Bridges.FlowShadow.flow_mul (A : ObeliskV6.Forms.Traceless.Traceless) (p q p' q' : Rat) :
  (ObeliskV6.Bridges.FlowShadow.flow A p q).mul (ObeliskV6.Bridges.FlowShadow.flow A p' q') =
    ObeliskV6.Bridges.FlowShadow.flow A (p * p' + A.sq * q * q') (p * q' + q * p')
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.flow_mul

/--
info: 'ObeliskV6.Bridges.FlowShadow.det_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.det_flow

/--
info: ObeliskV6.Bridges.FlowShadow.det_flow (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat) :
  ObeliskV6.Bridges.FlowShadow.det (ObeliskV6.Bridges.FlowShadow.flow A p q) = p * p - A.sq * q * q
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.det_flow

/--
info: 'ObeliskV6.Bridges.FlowShadow.conic_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.conic_mul

/--
info: ObeliskV6.Bridges.FlowShadow.conic_mul (s p q p' q' : Rat) :
  (p * p' + s * q * q') * (p * p' + s * q * q') - s * (p * q' + q * p') * (p * q' + q * p') =
    (p * p - s * q * q) * (p' * p' - s * q' * q')
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.conic_mul

/--
info: 'ObeliskV6.Bridges.FlowShadow.flow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.flow_one

/--
info: ObeliskV6.Bridges.FlowShadow.flow_one (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Bridges.FlowShadow.flow A 1 0 = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.flow_one

/--
info: 'ObeliskV6.Bridges.FlowShadow.flow_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.flow_inv

/--
info: ObeliskV6.Bridges.FlowShadow.flow_inv (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat)
  (h : p * p - A.sq * q * q = 1) :
  (ObeliskV6.Bridges.FlowShadow.flow A p q).mul (ObeliskV6.Bridges.FlowShadow.flow A p (-q)) =
    ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.flow_inv

/--
info: def ObeliskV6.Bridges.FlowShadow.app : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat → Rat → Rat × Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (u w : Rat) => (M.a * u + M.b * w, M.c * u + M.d * w)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.app

/--
info: 'ObeliskV6.Bridges.FlowShadow.flow_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.flow_app

/--
info: ObeliskV6.Bridges.FlowShadow.flow_app (A : ObeliskV6.Forms.Traceless.Traceless) (p q u w : Rat) :
  ObeliskV6.Bridges.FlowShadow.app (ObeliskV6.Bridges.FlowShadow.flow A p q) u w =
    (p * u + q * (A.app u w).fst, p * w + q * (A.app u w).snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.flow_app

/--
info: 'ObeliskV6.Bridges.FlowShadow.exterior_attract_repel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.exterior_attract_repel

/--
info: ObeliskV6.Bridges.FlowShadow.exterior_attract_repel (A : ObeliskV6.Forms.Traceless.Traceless) (r p q u w u' w' : Rat)
  (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hc : p * p - r * r * q * q = 1) (hv : A.app u w = (r * u, r * w))
  (hw : A.app u' w' = (-r * u', -r * w')) :
  ObeliskV6.Bridges.FlowShadow.app (ObeliskV6.Bridges.FlowShadow.flow A p q) u w = ((p + q * r) * u, (p + q * r) * w) ∧
    ObeliskV6.Bridges.FlowShadow.app (ObeliskV6.Bridges.FlowShadow.flow A p q) u' w' =
        ((p - q * r) * u', (p - q * r) * w') ∧
      1 < p + q * r ∧ 0 < p - q * r ∧ p - q * r < 1 ∧ (p + q * r) * (p - q * r) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.exterior_attract_repel

/--
info: 'ObeliskV6.Bridges.FlowShadow.boundary_moves_to_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.boundary_moves_to_port

/--
info: ObeliskV6.Bridges.FlowShadow.boundary_moves_to_port (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0)
  (q u w : Rat) :
  ObeliskV6.Bridges.FlowShadow.app (ObeliskV6.Bridges.FlowShadow.flow A 1 q) u w =
      (u + q * (A.app u w).fst, w + q * (A.app u w).snd) ∧
    A.app (A.app u w).fst (A.app u w).snd = (0, 0) ∧
      (ObeliskV6.Bridges.FlowShadow.flow A 1 q).mul (ObeliskV6.Bridges.FlowShadow.flow A 1 q) =
        ObeliskV6.Bridges.FlowShadow.flow A 1 (q + q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.boundary_moves_to_port

/--
info: def ObeliskV6.Bridges.FlowShadow.ent : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Nat → Nat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (x x_1 : Nat) =>
  match x, x_1 with
  | 0, 0 => M.a
  | 0, 1 => M.b
  | 1, 0 => M.c
  | 1, 1 => M.d
  | x, x_2 => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.ent

/--
info: def ObeliskV6.Bridges.FlowShadow.colNorm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Nat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (j : Nat) =>
  ObeliskV6.Bridges.FlowShadow.ent M 0 j * ObeliskV6.Bridges.FlowShadow.ent M 0 j +
    ObeliskV6.Bridges.FlowShadow.ent M 1 j * ObeliskV6.Bridges.FlowShadow.ent M 1 j
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.colNorm

/--
info: def ObeliskV6.Bridges.FlowShadow.shadowM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  Obelisk.Readings.Dynamics.ChanceTable :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (i j : Nat) =>
  ObeliskV6.Bridges.FlowShadow.ent M i j * ObeliskV6.Bridges.FlowShadow.ent M i j *
    (ObeliskV6.Bridges.FlowShadow.colNorm M j)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.shadowM

/--
info: 'ObeliskV6.Bridges.FlowShadow.shadowM_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.shadowM_stochastic

/--
info: ObeliskV6.Bridges.FlowShadow.shadowM_stochastic (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hM : ObeliskV6.Bridges.FlowShadow.det M ≠ 0) :
  Obelisk.Readings.Dynamics.Stochastic 2 (ObeliskV6.Bridges.FlowShadow.shadowM M)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.shadowM_stochastic

/--
info: 'ObeliskV6.Bridges.FlowShadow.divides_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.divides_congr

/--
info: ObeliskV6.Bridges.FlowShadow.divides_congr (n : Nat) (A A' B B' : Obelisk.Readings.Dynamics.ChanceTable)
  (hA : Obelisk.Readings.Dynamics.TEq n A A') (hB : Obelisk.Readings.Dynamics.TEq n B B') :
  Obelisk.Readings.Dynamics.DividesFrom n A B ↔ Obelisk.Readings.Dynamics.DividesFrom n A' B'
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.divides_congr

/--
info: 'ObeliskV6.Bridges.FlowShadow.return_only_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.return_only_permutation

/--
info: ObeliskV6.Bridges.FlowShadow.return_only_permutation (G : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic 2 G)
  (h : Obelisk.Readings.Dynamics.DividesFrom 2 G Obelisk.Readings.Dynamics.idT) :
  G 0 0 = 1 ∧ G 0 1 = 0 ∨ G 0 0 = 0 ∧ G 0 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.return_only_permutation

/--
info: 'ObeliskV6.Bridges.FlowShadow.shadow_minus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.shadow_minus_one

/--
info: ObeliskV6.Bridges.FlowShadow.shadow_minus_one (A : ObeliskV6.Forms.Traceless.Traceless) :
  Obelisk.Readings.Dynamics.TEq 2 (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A (-1) 0))
    Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.shadow_minus_one

/--
info: def ObeliskV6.Bridges.FlowShadow.proc : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (x : Nat) =>
  match x with
  | 0 => Obelisk.Readings.Dynamics.idT
  | 1 => ObeliskV6.Bridges.FlowShadow.shadowM M
  | x => ObeliskV6.Bridges.FlowShadow.shadowM N
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.proc

/--
info: 'ObeliskV6.Bridges.FlowShadow.interior_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.interior_indivisible

/--
info: ObeliskV6.Bridges.FlowShadow.interior_indivisible (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat)
  (hdet : ObeliskV6.Bridges.FlowShadow.det (ObeliskV6.Bridges.FlowShadow.flow A p q) ≠ 0)
  (hnp :
    ¬(ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A p q) 0 0 = 1 ∧
          ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A p q) 0 1 = 0 ∨
        ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A p q) 0 0 = 0 ∧
          ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow A p q) 0 1 = 1)) :
  Obelisk.Readings.Dynamics.Indivisible 2
    (ObeliskV6.Bridges.FlowShadow.proc (ObeliskV6.Bridges.FlowShadow.flow A p q)
      (ObeliskV6.Bridges.FlowShadow.flow A (-1) 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.interior_indivisible

/--
info: def ObeliskV6.Bridges.FlowShadow.Ac : Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (c : Rat) => { a := 0, b := 1, c := c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.Ac

/--
info: 'ObeliskV6.Bridges.FlowShadow.Ac_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.Ac_sq

/--
info: ObeliskV6.Bridges.FlowShadow.Ac_sq (c : Rat) : (ObeliskV6.Bridges.FlowShadow.Ac c).sq = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.Ac_sq

/--
info: 'ObeliskV6.Bridges.FlowShadow.rot_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.rot_shadow

/--
info: ObeliskV6.Bridges.FlowShadow.rot_shadow (p q : Rat) (h : p * p + q * q = 1) :
  Obelisk.Readings.Dynamics.TEq 2
    (ObeliskV6.Bridges.FlowShadow.shadowM
      (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) p q))
    (Obelisk.Readings.Dynamics.sym2 (p * p - q * q))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.rot_shadow

/--
info: 'ObeliskV6.Bridges.FlowShadow.rot_divides_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.rot_divides_iff

/--
info: ObeliskV6.Bridges.FlowShadow.rot_divides_iff (p₁ q₁ p₂ q₂ : Rat) (h₁ : p₁ * p₁ + q₁ * q₁ = 1)
  (h₂ : p₂ * p₂ + q₂ * q₂ = 1) :
  Obelisk.Readings.Dynamics.DividesFrom 2
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) p₁ q₁))
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) p₂ q₂)) ↔
    ∃ (c : Rat), -1 ≤ c ∧ c ≤ 1 ∧ p₂ * p₂ - q₂ * q₂ = c * (p₁ * p₁ - q₁ * q₁)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.rot_divides_iff

/--
info: 'ObeliskV6.Bridges.FlowShadow.rot_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.rot_witness

/--
info: ObeliskV6.Bridges.FlowShadow.rot_witness :
  ¬Obelisk.Readings.Dynamics.DividesFrom 2
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) (3 / 5) (4 / 5)))
      (ObeliskV6.Bridges.FlowShadow.shadowM
        (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac (-1)) 0 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.rot_witness

/--
info: 'ObeliskV6.Bridges.FlowShadow.ext_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.ext_shadow

/--
info: ObeliskV6.Bridges.FlowShadow.ext_shadow (p q : Rat) (h : p * p - q * q = 1) :
  Obelisk.Readings.Dynamics.TEq 2
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 1) p q))
    (Obelisk.Readings.Dynamics.sym2 (p * p + q * q)⁻¹)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.ext_shadow

/--
info: 'ObeliskV6.Bridges.FlowShadow.ext_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.ext_divides

/--
info: ObeliskV6.Bridges.FlowShadow.ext_divides (p₁ q₁ p₂ q₂ : Rat) (h₁ : p₁ * p₁ - q₁ * q₁ = 1) (h₂ : p₂ * p₂ - q₂ * q₂ = 1)
  (hq : q₁ * q₁ ≤ q₂ * q₂) :
  Obelisk.Readings.Dynamics.DividesFrom 2
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 1) p₁ q₁))
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 1) p₂ q₂))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.ext_divides

/--
info: def ObeliskV6.Bridges.FlowShadow.bndT : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (a : Rat) (i j : Nat) => if j = 0 then if i = 0 then 1 else 0 else if i = 0 then a else 1 - a
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.bndT

/--
info: 'ObeliskV6.Bridges.FlowShadow.bnd_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.bnd_shadow

/--
info: ObeliskV6.Bridges.FlowShadow.bnd_shadow (q : Rat) :
  Obelisk.Readings.Dynamics.TEq 2
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 0) 1 q))
    (ObeliskV6.Bridges.FlowShadow.bndT (q * q * (1 + q * q)⁻¹))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.bnd_shadow

/--
info: 'ObeliskV6.Bridges.FlowShadow.bnd_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.bnd_divides

/--
info: ObeliskV6.Bridges.FlowShadow.bnd_divides (q₁ q₂ : Rat) (hq : q₁ * q₁ ≤ q₂ * q₂) :
  Obelisk.Readings.Dynamics.DividesFrom 2
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 0) 1 q₁))
    (ObeliskV6.Bridges.FlowShadow.shadowM (ObeliskV6.Bridges.FlowShadow.flow (ObeliskV6.Bridges.FlowShadow.Ac 0) 1 q₂))
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.bnd_divides

/--
info: 'ObeliskV6.Bridges.FlowShadow.rot_samples_twoCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.rot_samples_twoCell

/--
info: ObeliskV6.Bridges.FlowShadow.rot_samples_twoCell :
  Obelisk.Readings.Dynamics.sym2 (1 - 0) = Obelisk.Readings.Dynamics.twoCell 0 ∧
    Obelisk.Readings.Dynamics.sym2 (1 / 2 - 1 / 2) = Obelisk.Readings.Dynamics.twoCell 1 ∧
      Obelisk.Readings.Dynamics.sym2 (0 - 1) = Obelisk.Readings.Dynamics.twoCell 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.rot_samples_twoCell

/--
info: 'ObeliskV6.Bridges.FlowShadow.eighth_turn_is_z2_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.eighth_turn_is_z2_transform

/--
info: ObeliskV6.Bridges.FlowShadow.eighth_turn_is_z2_transform :
  Obelisk.Readings.Dynamics.TEq 2
    (ObeliskV6.Bridges.FusionShadow.shadow 2 fun (k a : Nat) => if k = 1 ∧ a = 1 then -1 else 1)
    (Obelisk.Readings.Dynamics.sym2 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.eighth_turn_is_z2_transform

/--
info: def ObeliskV6.Bridges.FlowShadow.words : List (ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :=
[{ a := 1, b := 0, c := 0, d := 1 }, { a := -1, b := 0, c := 0, d := -1 }, { a := 0, b := 1, c := 1, d := 0 },
  { a := 0, b := -1, c := -1, d := 0 }, { a := 1, b := 0, c := 0, d := -1 }, { a := -1, b := 0, c := 0, d := 1 },
  { a := 0, b := -1, c := 1, d := 0 }, { a := 0, b := 1, c := -1, d := 0 }]
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.words

/--
info: 'ObeliskV6.Bridges.FlowShadow.words_shadow_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.words_shadow_perm

/--
info: ObeliskV6.Bridges.FlowShadow.words_shadow_perm :
  (ObeliskV6.Bridges.FlowShadow.words.all fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
      ObeliskV6.Bridges.FlowShadow.shadowM M 0 0 == 1 && ObeliskV6.Bridges.FlowShadow.shadowM M 0 1 == 0 &&
            ObeliskV6.Bridges.FlowShadow.shadowM M 1 0 == 0 &&
          ObeliskV6.Bridges.FlowShadow.shadowM M 1 1 == 1 ||
        ObeliskV6.Bridges.FlowShadow.shadowM M 0 0 == 0 && ObeliskV6.Bridges.FlowShadow.shadowM M 0 1 == 1 &&
            ObeliskV6.Bridges.FlowShadow.shadowM M 1 0 == 1 &&
          ObeliskV6.Bridges.FlowShadow.shadowM M 1 1 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.words_shadow_perm

/--
info: def ObeliskV6.Bridges.FlowShadow.trace : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.FlowShadow.trace

/--
info: 'ObeliskV6.Bridges.FlowShadow.words_trace_is_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FlowShadow.words_trace_is_line

/--
info: ObeliskV6.Bridges.FlowShadow.words_trace_is_line :
  [ObeliskV6.Bridges.FlowShadow.trace { a := 1, b := 0, c := 0, d := 1 },
      ObeliskV6.Bridges.FlowShadow.trace { a := -1, b := 0, c := 0, d := -1 },
      ObeliskV6.Bridges.FlowShadow.trace { a := 0, b := 1, c := 1, d := 0 },
      ObeliskV6.Bridges.FlowShadow.trace { a := 1, b := 0, c := 0, d := -1 },
      ObeliskV6.Bridges.FlowShadow.trace { a := 0, b := -1, c := 1, d := 0 }] =
    List.map (fun (k : Nat) => (↑(ObeliskV6.Bridges.FusionShadow.tyKleinChi k 4) : Rat)) (List.range 5)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FlowShadow.words_trace_is_line
