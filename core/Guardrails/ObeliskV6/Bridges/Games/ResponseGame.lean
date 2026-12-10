import ObeliskV6.Bridges.Games.ResponseGame

/-! # Guard entries for `ObeliskV6.Bridges.Games.ResponseGame`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.ResponseGame — `core/ObeliskV6/Bridges/Games/ResponseGame.lean` -/

/--
info: def ObeliskV6.Bridges.Games.ResponseGame.freeGame : Rat → Rat → Obelisk.Games.TwoPort :=
fun (A B : Rat) => { a := A, b := A, c := B, d := B }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ResponseGame.freeGame

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.pay_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.pay_free

/--
info: ObeliskV6.Bridges.Games.ResponseGame.pay_free (A B q r : Rat) :
  Obelisk.Games.pay (ObeliskV6.Bridges.Games.ResponseGame.freeGame A B) q r = q * A + (1 - q) * B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.pay_free

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.free_ess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.free_ess_iff

/--
info: ObeliskV6.Bridges.Games.ResponseGame.free_ess_iff (A B : Rat) :
  Obelisk.Games.IsESS (ObeliskV6.Bridges.Games.ResponseGame.freeGame A B) 1 ↔ B < A
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.free_ess_iff

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.w_le_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.w_le_compl

/--
info: ObeliskV6.Bridges.Games.ResponseGame.w_le_compl (μ : ObeliskV6.Bridges.Information.OneBit.Law) {a b : Rat}
  (hab : a ≠ b) : μ.w a + μ.w b ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.w_le_compl

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.harmonic_ess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.harmonic_ess

/--
info: ObeliskV6.Bridges.Games.ResponseGame.harmonic_ess (μ : ObeliskV6.Bridges.Information.OneBit.Law) (hsym : μ.Symmetric)
  (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) (t : Rat) (ht : t ≠ -1) :
  Obelisk.Games.IsESS (ObeliskV6.Bridges.Games.ResponseGame.freeGame (μ.w (-1)) (μ.w t)) 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.harmonic_ess

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique

/--
info: ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique (μ : ObeliskV6.Bridges.Information.OneBit.Law) (hsym : μ.Symmetric)
  (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) (s : Rat) (hs : s ≠ -1) :
  ¬Obelisk.Games.IsESS (ObeliskV6.Bridges.Games.ResponseGame.freeGame (μ.w s) (μ.w (-1))) 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.harmonic_unique

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.sharp_not_ess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.sharp_not_ess

/--
info: ObeliskV6.Bridges.Games.ResponseGame.sharp_not_ess :
  ¬Obelisk.Games.IsESS
      (ObeliskV6.Bridges.Games.ResponseGame.freeGame (ObeliskV6.Bridges.Information.OneBit.sharp.w (-1))
        (ObeliskV6.Bridges.Information.OneBit.sharp.w 2))
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.sharp_not_ess

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.sharp_no_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.sharp_no_strict

/--
info: ObeliskV6.Bridges.Games.ResponseGame.sharp_no_strict :
  ¬Obelisk.Games.IsESS
        (ObeliskV6.Bridges.Games.ResponseGame.freeGame (ObeliskV6.Bridges.Information.OneBit.sharp.w 2)
          (ObeliskV6.Bridges.Information.OneBit.sharp.w (1 / 2)))
        1 ∧
    ¬Obelisk.Games.IsESS
        (ObeliskV6.Bridges.Games.ResponseGame.freeGame (ObeliskV6.Bridges.Information.OneBit.sharp.w (1 / 2))
          (ObeliskV6.Bridges.Information.OneBit.sharp.w 2))
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.sharp_no_strict

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.neg_mul_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.neg_mul_pos'

/--
info: ObeliskV6.Bridges.Games.ResponseGame.neg_mul_pos' {x y : Rat} (hx : x < 0) (hy : 0 < y) : x * y < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.neg_mul_pos'

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.pow_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.pow_nonneg'

/--
info: ObeliskV6.Bridges.Games.ResponseGame.pow_nonneg' (x : Rat) (h : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.pow_nonneg'

/--
info: def ObeliskV6.Bridges.Games.ResponseGame.popC : Rat → Rat :=
fun (s : Rat) => s * s + (1 - s) * (1 - s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ResponseGame.popC

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.pop_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.pop_collision

/--
info: ObeliskV6.Bridges.Games.ResponseGame.pop_collision (s : Rat) :
  ObeliskV6.Bridges.Games.ResponseGame.popC s = 1 / 2 + 2 * ((s - 1 / 2) * (s - 1 / 2))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.pop_collision

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.pop_collision_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.pop_collision_ge

/--
info: ObeliskV6.Bridges.Games.ResponseGame.pop_collision_ge (s : Rat) : 1 / 2 ≤ ObeliskV6.Bridges.Games.ResponseGame.popC s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.pop_collision_ge

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.path_crosses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.path_crosses

/--
info: ObeliskV6.Bridges.Games.ResponseGame.path_crosses (s s' : Rat) (h1 : 1 / 2 ≤ s) (h2 : s' ≤ 1 / 2) :
  ∃ (t : Rat), 0 ≤ t ∧ t ≤ 1 ∧ ObeliskV6.Bridges.Games.ResponseGame.popC ((1 - t) * s + t * s') = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.path_crosses

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.odds_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.odds_step

/--
info: ObeliskV6.Bridges.Games.ResponseGame.odds_step (s a b : Rat) (h0 : 0 < s) (h1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
  Obelisk.Games.step s a b * (1 - s) * b = s * (1 - Obelisk.Games.step s a b) * a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.odds_step

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.step_down' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.step_down

/--
info: ObeliskV6.Bridges.Games.ResponseGame.step_down (s a b : Rat) (h0 : 0 < s) (h1 : s < 1) (ha : 0 < a) (hab : a < b) :
  0 < Obelisk.Games.step s a b ∧ Obelisk.Games.step s a b < s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.step_down

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.pure_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.pure_rest

/--
info: ObeliskV6.Bridges.Games.ResponseGame.pure_rest (a b : Rat) (ha : 0 < a) : Obelisk.Games.step 1 a b = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.pure_rest

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.ratio_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.ratio_pow_le

/--
info: ObeliskV6.Bridges.Games.ResponseGame.ratio_pow_le (a b : Rat) (ha : 0 < a) (hab : a < b) (n : Nat) :
  (a / b) ^ (n + 1) * (a + ((↑n : Rat) + 1) * (b - a)) ≤ a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.ratio_pow_le

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.crossing_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.crossing_time

/--
info: ObeliskV6.Bridges.Games.ResponseGame.crossing_time (a b z0 : Rat) (ha : 0 < a) (hab : a < b) (hz : 0 ≤ z0) (n : Nat)
  (hn : a * z0 ≤ ((↑n : Rat) + 1) * (b - a)) : z0 * (a / b) ^ (n + 1) < 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.crossing_time

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.free_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.free_commutator

/--
info: ObeliskV6.Bridges.Games.ResponseGame.free_commutator (A B : Rat) :
  Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.freeGame A B) =
    Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.freeGame A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.free_commutator

/--
info: def ObeliskV6.Bridges.Games.ResponseGame.coordGame : Rat → Rat → Obelisk.Games.TwoPort :=
fun (m l : Rat) => { a := m + l, b := m, c := 1 - m, d := 1 - m + l }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ResponseGame.coordGame

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.coord_pq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.coord_pq

/--
info: ObeliskV6.Bridges.Games.ResponseGame.coord_pq (m l : Rat) :
  Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) = 2 * m - 1 + l ∧
    Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) = 2 * m - 1 - l
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.coord_pq

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.coord_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.coord_tau

/--
info: ObeliskV6.Bridges.Games.ResponseGame.coord_tau (m l : Rat) :
  l * l *
      ((Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) +
          Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l)) *
        (Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) +
          Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l))) =
    (2 * ObeliskV6.Bridges.Games.ResponseGame.popC m - 1) *
      ((Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) -
          Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l)) *
        (Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) -
          Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.coord_tau

/--
info: 'ObeliskV6.Bridges.Games.ResponseGame.one_bit_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ResponseGame.one_bit_harmonic

/--
info: ObeliskV6.Bridges.Games.ResponseGame.one_bit_harmonic (m l : Rat)
  (hC : ObeliskV6.Bridges.Games.ResponseGame.popC m = 1 / 2) :
  Obelisk.Games.gp (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l) =
    -Obelisk.Games.gq (ObeliskV6.Bridges.Games.ResponseGame.coordGame m l)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ResponseGame.one_bit_harmonic
