import Obelisk.Readings.Games.Cubic

/-! # Guard entries for `Obelisk.Readings.Games.Cubic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Cubic — `Obelisk/Readings/Games/Cubic.lean` -/

/--
info: def Obelisk.Games.cubicC : Rat → Rat → Rat → Rat → Rat :=
fun (p q x y : Rat) => x * y * (p * x + q * y)
-/
#guard_msgs in
#print Obelisk.Games.cubicC

/--
info: def Obelisk.Games.gp : Obelisk.Games.TwoPort → Rat :=
fun (G : Obelisk.Games.TwoPort) => G.a - G.c
-/
#guard_msgs in
#print Obelisk.Games.gp

/--
info: def Obelisk.Games.gq : Obelisk.Games.TwoPort → Rat :=
fun (G : Obelisk.Games.TwoPort) => G.b - G.d
-/
#guard_msgs in
#print Obelisk.Games.gq

/--
info: 'Obelisk.Games.rest_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rest_cubic

/--
info: Obelisk.Games.rest_cubic (G : Obelisk.Games.TwoPort) (s : Rat) :
  s * (1 - s) * (s * G.a + (1 - s) * G.b - s * G.c - (1 - s) * G.d) =
    Obelisk.Games.cubicC (Obelisk.Games.gp G) (Obelisk.Games.gq G) s (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.rest_cubic

/--
info: 'Obelisk.Games.cubic_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cubic_zero_iff

/--
info: Obelisk.Games.cubic_zero_iff (p q x y : Rat) : Obelisk.Games.cubicC p q x y = 0 ↔ x = 0 ∨ y = 0 ∨ p * x + q * y = 0
-/
#guard_msgs in
#check Obelisk.Games.cubic_zero_iff

/--
info: def Obelisk.Games.disc3 : Rat → Rat → Rat → Rat → Rat :=
fun (A B C D : Rat) => B * B * C * C - 4 * A * C * C * C - 4 * B * B * B * D - 27 * A * A * D * D + 18 * A * B * C * D
-/
#guard_msgs in
#print Obelisk.Games.disc3

/--
info: 'Obelisk.Games.disc_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.disc_square

/--
info: Obelisk.Games.disc_square (p q : Rat) : Obelisk.Games.disc3 0 p q 0 = p * q * (p * q)
-/
#guard_msgs in
#check Obelisk.Games.disc_square

/--
info: def Obelisk.Games.bracketQ : Rat × Rat → Rat × Rat → Rat :=
fun (u v : Rat × Rat) => u.fst * v.snd - u.snd * v.fst
-/
#guard_msgs in
#print Obelisk.Games.bracketQ

/--
info: 'Obelisk.Games.third_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.third_cases

/--
info: Obelisk.Games.third_cases (p q : Rat) :
  (Obelisk.Games.bracketQ (q, -p) (1, 0) = 0 ↔ p = 0) ∧
    (Obelisk.Games.bracketQ (q, -p) (0, 1) = 0 ↔ q = 0) ∧ (Obelisk.Games.bracketQ (q, -p) (1, -1) = 0 ↔ p = q)
-/
#guard_msgs in
#check Obelisk.Games.third_cases

/--
info: def Obelisk.Games.portsAgent : Obelisk.ExteriorField.Excitation Rat :=
{ p := { u := 1, v := 0 }, q := { u := 0, v := 1 } }
-/
#guard_msgs in
#print Obelisk.Games.portsAgent

/--
info: def Obelisk.Games.restPoleAgent : Rat → Rat → Obelisk.ExteriorField.Excitation Rat :=
fun (p q : Rat) => { p := { u := q, v := -p }, q := { u := 1, v := -1 } }
-/
#guard_msgs in
#print Obelisk.Games.restPoleAgent

/--
info: 'Obelisk.Games.resultant_game' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.resultant_game

/--
info: Obelisk.Games.resultant_game (p q : Rat) :
  Obelisk.SharedPorts.resultant Obelisk.Games.portsAgent (Obelisk.Games.restPoleAgent p q) = p * q
-/
#guard_msgs in
#check Obelisk.Games.resultant_game

/--
info: 'Obelisk.Games.interior_iff_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.interior_iff_linked

/--
info: Obelisk.Games.interior_iff_linked (p q : Rat) (hp : p ≠ 0) (_hq : q ≠ 0) (hpq : p ≠ q) :
  0 < q / (q - p) ∧ q / (q - p) < 1 ↔
    Obelisk.SharedPorts.Linked Obelisk.Games.portsAgent (Obelisk.Games.restPoleAgent p q)
-/
#guard_msgs in
#check Obelisk.Games.interior_iff_linked

/--
info: 'Obelisk.Games.forms_one_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.forms_one_class

/--
info: Obelisk.Games.forms_one_class (p q : Rat) (hp : p ≠ 0) (hq : q ≠ 0) :
  ∃ (u : Rat),
    ∃ (v : Rat),
      ∃ (k : Rat), 0 < k ∧ ∀ (x y : Rat), Obelisk.Games.cubicC p q (u * x) (v * y) = k * Obelisk.Games.cubicC 1 1 x y
-/
#guard_msgs in
#check Obelisk.Games.forms_one_class

/--
info: 'Obelisk.Games.cubic_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cubic_neg

/--
info: Obelisk.Games.cubic_neg (p q x y : Rat) : Obelisk.Games.cubicC p q (-x) (-y) = -Obelisk.Games.cubicC p q x y
-/
#guard_msgs in
#check Obelisk.Games.cubic_neg

/--
info: 'Obelisk.Games.game_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.game_cross_ratio

/--
info: Obelisk.Games.game_cross_ratio (p q : Rat) :
  Obelisk.Games.bracketQ (1, 0) (q, -p) * Obelisk.Games.bracketQ (0, 1) (1, -1) = p ∧
    Obelisk.Games.bracketQ (1, 0) (1, -1) * Obelisk.Games.bracketQ (0, 1) (q, -p) = q
-/
#guard_msgs in
#check Obelisk.Games.game_cross_ratio

/--
info: 'Obelisk.Games.cross_portSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cross_portSwap

/--
info: Obelisk.Games.cross_portSwap (G : Obelisk.Games.TwoPort) :
  Obelisk.Games.gp (Obelisk.Games.portSwap G) = -Obelisk.Games.gq G ∧
    Obelisk.Games.gq (Obelisk.Games.portSwap G) = -Obelisk.Games.gp G
-/
#guard_msgs in
#check Obelisk.Games.cross_portSwap

/--
info: 'Obelisk.Games.kappa_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.kappa_bracket

/--
info: Obelisk.Games.kappa_bracket (p q : Rat) : Obelisk.Games.bracketQ (p, q) (1, 1) = p - q
-/
#guard_msgs in
#check Obelisk.Games.kappa_bracket

/--
info: 'Obelisk.Games.rate_at_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rate_at_rest

/--
info: Obelisk.Games.rate_at_rest (p q s sstar : Rat) (hrest : q + (p - q) * sstar = 0) :
  Obelisk.Games.cubicC p q s (1 - s) = s * (1 - s) * ((p - q) * (s - sstar))
-/
#guard_msgs in
#check Obelisk.Games.rate_at_rest

/--
info: 'Obelisk.Games.kappa_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.kappa_parts

/--
info: Obelisk.Games.kappa_parts (i j x z : Rat) :
  have G := { a := i + z, b := j + x, c := x - j, d := i - z };
  Obelisk.Games.gp G - Obelisk.Games.gq G = 2 * (i - x)
-/
#guard_msgs in
#check Obelisk.Games.kappa_parts

/--
info: def Obelisk.Games.hess : Rat → Rat → Rat → Rat → Rat :=
fun (p q x y : Rat) => 2 * p * y * (2 * q * x) - (2 * p * x + 2 * q * y) * (2 * p * x + 2 * q * y)
-/
#guard_msgs in
#print Obelisk.Games.hess

/--
info: 'Obelisk.Games.hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.hessian

/--
info: Obelisk.Games.hessian (p q x y : Rat) :
  Obelisk.Games.hess p q x y = -4 * (p * p * (x * x) + p * q * (x * y) + q * q * (y * y))
-/
#guard_msgs in
#check Obelisk.Games.hessian

/--
info: 'Obelisk.Games.hessian_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.hessian_disc

/--
info: Obelisk.Games.hessian_disc (p q : Rat) : p * q * (p * q) - 4 * (p * p) * (q * q) = -3 * (p * q * (p * q))
-/
#guard_msgs in
#check Obelisk.Games.hessian_disc

/--
info: 'Obelisk.Games.hessian_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.hessian_scale

/--
info: Obelisk.Games.hessian_scale (l p q x y : Rat) :
  Obelisk.Games.hess (l * p) (l * q) x y = l * l * Obelisk.Games.hess p q x y
-/
#guard_msgs in
#check Obelisk.Games.hessian_scale

/--
info: 'Obelisk.Games.kl_rate_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.kl_rate_identity

/--
info: Obelisk.Games.kl_rate_identity (p q s sstar : Rat) (hrest : q + (p - q) * sstar = 0) :
  Obelisk.Games.cubicC p q s (1 - s) * (s - sstar) = s * (1 - s) * ((p - q) * ((s - sstar) * (s - sstar)))
-/
#guard_msgs in
#check Obelisk.Games.kl_rate_identity
