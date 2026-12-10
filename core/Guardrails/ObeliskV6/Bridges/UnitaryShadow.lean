import ObeliskV6.Bridges.UnitaryShadow

/-! # Guard entries for `ObeliskV6.Bridges.UnitaryShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.UnitaryShadow — `core/ObeliskV6/Bridges/UnitaryShadow.lean` -/

/--
info: def ObeliskV6.Bridges.UnitaryShadow.u00 : Rat → Rat → Rat → ObeliskV6.Forms.Gauss.GQ :=
fun (c s w : Rat) => { re := c, im := -(s * w) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.u00

/--
info: def ObeliskV6.Bridges.UnitaryShadow.u01 : Rat → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (s : Rat) (z : ObeliskV6.Forms.Gauss.GQ) => { re := s * z.im, im := -(s * z.re) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.u01

/--
info: def ObeliskV6.Bridges.UnitaryShadow.u10 : Rat → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (s : Rat) (z : ObeliskV6.Forms.Gauss.GQ) => { re := -(s * z.im), im := -(s * z.re) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.u10

/--
info: def ObeliskV6.Bridges.UnitaryShadow.u11 : Rat → Rat → Rat → ObeliskV6.Forms.Gauss.GQ :=
fun (c s w : Rat) => { re := c, im := s * w }
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.u11

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.U_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.U_unitary

/--
info: ObeliskV6.Bridges.UnitaryShadow.U_unitary (c s w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (hc : c * c + s * s = 1)
  (hz : w * w + z.normSq = 1) :
  ObeliskV6.Bridges.UnitaryShadow.u00 c s w * (ObeliskV6.Bridges.UnitaryShadow.u00 c s w).conj +
        ObeliskV6.Bridges.UnitaryShadow.u01 s z * (ObeliskV6.Bridges.UnitaryShadow.u01 s z).conj =
      1 ∧
    ObeliskV6.Bridges.UnitaryShadow.u00 c s w * (ObeliskV6.Bridges.UnitaryShadow.u10 s z).conj +
          ObeliskV6.Bridges.UnitaryShadow.u01 s z * (ObeliskV6.Bridges.UnitaryShadow.u11 c s w).conj =
        0 ∧
      ObeliskV6.Bridges.UnitaryShadow.u10 s z * (ObeliskV6.Bridges.UnitaryShadow.u10 s z).conj +
          ObeliskV6.Bridges.UnitaryShadow.u11 c s w * (ObeliskV6.Bridges.UnitaryShadow.u11 c s w).conj =
        1
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.U_unitary

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.shadow_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.shadow_entries

/--
info: ObeliskV6.Bridges.UnitaryShadow.shadow_entries (c s w : Rat) (z : ObeliskV6.Forms.Gauss.GQ)
  (hz : w * w + z.normSq = 1) :
  (ObeliskV6.Bridges.UnitaryShadow.u00 c s w).normSq = c * c + s * s * (w * w) ∧
    (ObeliskV6.Bridges.UnitaryShadow.u11 c s w).normSq = c * c + s * s * (w * w) ∧
      (ObeliskV6.Bridges.UnitaryShadow.u01 s z).normSq = s * s * (1 - w * w) ∧
        (ObeliskV6.Bridges.UnitaryShadow.u10 s z).normSq = s * s * (1 - w * w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.shadow_entries

/--
info: def ObeliskV6.Bridges.UnitaryShadow.shadow : Rat →
  Rat → Rat → ObeliskV6.Forms.Gauss.GQ → Obelisk.Readings.Dynamics.ChanceTable :=
fun (c s w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (i j : Nat) =>
  if i = j then
    if i = 0 then (ObeliskV6.Bridges.UnitaryShadow.u00 c s w).normSq
    else (ObeliskV6.Bridges.UnitaryShadow.u11 c s w).normSq
  else
    if i = 0 then (ObeliskV6.Bridges.UnitaryShadow.u01 s z).normSq else (ObeliskV6.Bridges.UnitaryShadow.u10 s z).normSq
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.shadow

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.shadow_is_sym2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.shadow_is_sym2

/--
info: ObeliskV6.Bridges.UnitaryShadow.shadow_is_sym2 (c s w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (hc : c * c + s * s = 1)
  (hz : w * w + z.normSq = 1) :
  Obelisk.Readings.Dynamics.TEq 2 (ObeliskV6.Bridges.UnitaryShadow.shadow c s w z)
    (Obelisk.Readings.Dynamics.sym2 (c * c - s * s + 2 * (s * s) * (w * w)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.shadow_is_sym2

/--
info: def ObeliskV6.Bridges.UnitaryShadow.happ : Rat →
  ObeliskV6.Forms.Gauss.GQ →
    ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (v : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) =>
  (ObeliskV6.Forms.Gauss.GQ.ofRat w * v.fst + z * v.snd, z.conj * v.fst - ObeliskV6.Forms.Gauss.GQ.ofRat w * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.happ

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.ports

/--
info: ObeliskV6.Bridges.UnitaryShadow.ports (w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (hz : w * w + z.normSq = 1) :
  ObeliskV6.Bridges.UnitaryShadow.happ w z (z, ObeliskV6.Forms.Gauss.GQ.ofRat (1 - w)) =
      (z, ObeliskV6.Forms.Gauss.GQ.ofRat (1 - w)) ∧
    ObeliskV6.Bridges.UnitaryShadow.happ w z (z, ObeliskV6.Forms.Gauss.GQ.ofRat (-1 - w)) =
      (-z, -ObeliskV6.Forms.Gauss.GQ.ofRat (-1 - w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.ports

/--
info: def ObeliskV6.Bridges.UnitaryShadow.brk : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (P Q : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) => P.fst * Q.snd - P.snd * Q.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.brk

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.cross_ratio

/--
info: ObeliskV6.Bridges.UnitaryShadow.cross_ratio (w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (hz0 : z ≠ 0) (hw : 1 + w ≠ 0) :
  ObeliskV6.Bridges.UnitaryShadow.brk (1, 0) (z, ObeliskV6.Forms.Gauss.GQ.ofRat (1 - w)) *
      ObeliskV6.Bridges.UnitaryShadow.brk (0, 1) (z, ObeliskV6.Forms.Gauss.GQ.ofRat (-1 - w)) =
    ObeliskV6.Forms.Gauss.GQ.ofRat (-(1 - w) / (1 + w)) *
      (ObeliskV6.Bridges.UnitaryShadow.brk (1, 0) (z, ObeliskV6.Forms.Gauss.GQ.ofRat (-1 - w)) *
        ObeliskV6.Bridges.UnitaryShadow.brk (0, 1) (z, ObeliskV6.Forms.Gauss.GQ.ofRat (1 - w)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.cross_ratio

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.w_of_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.w_of_chi

/--
info: ObeliskV6.Bridges.UnitaryShadow.w_of_chi (w : Rat) (hw : 1 + w ≠ 0) :
  1 + -(1 - w) / (1 + w) = w * (1 - -(1 - w) / (1 + w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.w_of_chi

/--
info: def ObeliskV6.Bridges.UnitaryShadow.proc : Rat →
  Rat → Rat → Rat → Rat → ObeliskV6.Forms.Gauss.GQ → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (c₁ s₁ c₂ s₂ w : Rat) (z : ObeliskV6.Forms.Gauss.GQ) (x : Nat) =>
  match x with
  | 0 => Obelisk.Readings.Dynamics.idT
  | 1 => ObeliskV6.Bridges.UnitaryShadow.shadow c₁ s₁ w z
  | x => ObeliskV6.Bridges.UnitaryShadow.shadow c₂ s₂ w z
-/
#guard_msgs in
#print ObeliskV6.Bridges.UnitaryShadow.proc

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.eigen_reading_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.eigen_reading_divisible

/--
info: ObeliskV6.Bridges.UnitaryShadow.eigen_reading_divisible (c s w : Rat) (hc : c * c + s * s = 1) (hw : w * w = 1) :
  Obelisk.Readings.Dynamics.TEq 2 (ObeliskV6.Bridges.UnitaryShadow.shadow c s w 0) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.eigen_reading_divisible

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.off_eigen_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.off_eigen_indivisible

/--
info: ObeliskV6.Bridges.UnitaryShadow.off_eigen_indivisible (w : Rat) (z : ObeliskV6.Forms.Gauss.GQ)
  (hz : w * w + z.normSq = 1) (hw : w * w < 1) :
  ∃ (c₁ : Rat),
    ∃ (s₁ : Rat),
      ∃ (c₂ : Rat),
        ∃ (s₂ : Rat),
          c₁ * c₁ + s₁ * s₁ = 1 ∧
            c₂ * c₂ + s₂ * s₂ = 1 ∧
              ¬Obelisk.Readings.Dynamics.DividesFrom 2 (ObeliskV6.Bridges.UnitaryShadow.shadow c₁ s₁ w z)
                  (ObeliskV6.Bridges.UnitaryShadow.shadow c₂ s₂ w z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.off_eigen_indivisible

/--
info: 'ObeliskV6.Bridges.UnitaryShadow.real_reading_is_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.UnitaryShadow.real_reading_is_harmonic

/--
info: ObeliskV6.Bridges.UnitaryShadow.real_reading_is_harmonic (c s : Rat) (z : ObeliskV6.Forms.Gauss.GQ)
  (hc : c * c + s * s = 1) (hz : z.normSq = 1) :
  -(1 - 0) / (1 + 0) = -1 ∧
    Obelisk.Readings.Dynamics.TEq 2 (ObeliskV6.Bridges.UnitaryShadow.shadow c s 0 z)
      (Obelisk.Readings.Dynamics.sym2 (c * c - s * s))
-/
#guard_msgs in
#check ObeliskV6.Bridges.UnitaryShadow.real_reading_is_harmonic
