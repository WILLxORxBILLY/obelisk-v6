import ObeliskV6.Analysis.Substrate.PairingBraid

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingBraid`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingBraid — `ObeliskV6/Analysis/Substrate/PairingBraid.lean` -/

/--
info: def Obelisk.Substrate.toC : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (M : Matrix (Fin 2) (Fin 2) ℝ) => M.map (⇑Complex.ofRealHom : ℝ → ℂ)
-/
#guard_msgs in
#print Obelisk.Substrate.toC

/--
info: 'Obelisk.Substrate.toC_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_mul

/--
info: Obelisk.Substrate.toC_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
  Obelisk.Substrate.toC (M * N) = Obelisk.Substrate.toC M * Obelisk.Substrate.toC N
-/
#guard_msgs in
#check Obelisk.Substrate.toC_mul

/--
info: 'Obelisk.Substrate.toC_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_one

/--
info: Obelisk.Substrate.toC_one : Obelisk.Substrate.toC 1 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.toC_one

/--
info: 'Obelisk.Substrate.toC_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_neg

/--
info: Obelisk.Substrate.toC_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : Obelisk.Substrate.toC (-M) = -Obelisk.Substrate.toC M
-/
#guard_msgs in
#check Obelisk.Substrate.toC_neg

/--
info: 'Obelisk.Substrate.toC_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_injective

/--
info: Obelisk.Substrate.toC_injective : Function.Injective Obelisk.Substrate.toC
-/
#guard_msgs in
#check Obelisk.Substrate.toC_injective

/--
info: 'Obelisk.Substrate.toC_recoupling_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_recoupling_sq

/--
info: Obelisk.Substrate.toC_recoupling_sq (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) *
      Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.toC_recoupling_sq

/--
info: def Obelisk.Substrate.turnOne : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (d : ℝ) => !![(↑d : ℂ), 0; 0, 0]
-/
#guard_msgs in
#print Obelisk.Substrate.turnOne

/--
info: def Obelisk.Substrate.turnTwo : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (d s : ℝ) =>
  Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) * Obelisk.Substrate.turnOne d *
    Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s)
-/
#guard_msgs in
#print Obelisk.Substrate.turnTwo

/--
info: def Obelisk.Substrate.braidOne : ℂ → ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (A B : ℂ) (d : ℝ) => A • 1 + B • Obelisk.Substrate.turnOne d
-/
#guard_msgs in
#print Obelisk.Substrate.braidOne

/--
info: def Obelisk.Substrate.braidTwo : ℂ → ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (A B : ℂ) (d s : ℝ) => A • 1 + B • Obelisk.Substrate.turnTwo d s
-/
#guard_msgs in
#print Obelisk.Substrate.braidTwo

/--
info: 'Obelisk.Substrate.turnTwo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turnTwo_eq

/--
info: Obelisk.Substrate.turnTwo_eq (d s : ℝ) (hd : d ≠ 0) :
  Obelisk.Substrate.turnTwo d s = !![1 / (↑d : ℂ), (↑s : ℂ) / (↑d : ℂ); (↑s : ℂ) / (↑d : ℂ), (↑s : ℂ) ^ 2 / (↑d : ℂ)]
-/
#guard_msgs in
#check Obelisk.Substrate.turnTwo_eq

/--
info: 'Obelisk.Substrate.turnOne_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turnOne_sq

/--
info: Obelisk.Substrate.turnOne_sq (d : ℝ) :
  Obelisk.Substrate.turnOne d * Obelisk.Substrate.turnOne d = (↑d : ℂ) • Obelisk.Substrate.turnOne d
-/
#guard_msgs in
#check Obelisk.Substrate.turnOne_sq

/--
info: 'Obelisk.Substrate.toC_recoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.toC_recoupling

/--
info: Obelisk.Substrate.toC_recoupling (d s : ℝ) :
  Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) =
    !![(↑(1 / d) : ℂ), (↑(s / d) : ℂ); (↑(s / d) : ℂ), (↑(-(1 / d)) : ℂ)]
-/
#guard_msgs in
#check Obelisk.Substrate.toC_recoupling

/--
info: 'Obelisk.Substrate.turnOne_rec_turnOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turnOne_rec_turnOne

/--
info: Obelisk.Substrate.turnOne_rec_turnOne (d s : ℝ) (hd : d ≠ 0) :
  Obelisk.Substrate.turnOne d * Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) *
      Obelisk.Substrate.turnOne d =
    Obelisk.Substrate.turnOne d
-/
#guard_msgs in
#check Obelisk.Substrate.turnOne_rec_turnOne

/--
info: 'Obelisk.Substrate.turnOne_rec_turnOne_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turnOne_rec_turnOne_right

/--
info: Obelisk.Substrate.turnOne_rec_turnOne_right (d s : ℝ) (hd : d ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
  Obelisk.Substrate.turnOne d *
      (Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) * (Obelisk.Substrate.turnOne d * X)) =
    Obelisk.Substrate.turnOne d * X
-/
#guard_msgs in
#check Obelisk.Substrate.turnOne_rec_turnOne_right

/--
info: 'Obelisk.Substrate.turnTwo_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turnTwo_sq

/--
info: Obelisk.Substrate.turnTwo_sq (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.turnTwo d s * Obelisk.Substrate.turnTwo d s = (↑d : ℂ) • Obelisk.Substrate.turnTwo d s
-/
#guard_msgs in
#check Obelisk.Substrate.turnTwo_sq

/--
info: 'Obelisk.Substrate.turn_one_two_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turn_one_two_one

/--
info: Obelisk.Substrate.turn_one_two_one (d s : ℝ) (hd : d ≠ 0) :
  Obelisk.Substrate.turnOne d * Obelisk.Substrate.turnTwo d s * Obelisk.Substrate.turnOne d =
    Obelisk.Substrate.turnOne d
-/
#guard_msgs in
#check Obelisk.Substrate.turn_one_two_one

/--
info: 'Obelisk.Substrate.turn_two_one_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.turn_two_one_two

/--
info: Obelisk.Substrate.turn_two_one_two (d s : ℝ) (hd : d ≠ 0) :
  Obelisk.Substrate.turnTwo d s * Obelisk.Substrate.turnOne d * Obelisk.Substrate.turnTwo d s =
    Obelisk.Substrate.turnTwo d s
-/
#guard_msgs in
#check Obelisk.Substrate.turn_two_one_two

/--
info: 'Obelisk.Substrate.braid_of_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braid_of_turns

/--
info: Obelisk.Substrate.braid_of_turns {E F : Matrix (Fin 2) (Fin 2) ℂ} {A B d : ℂ} (hAB : A * B = 1)
  (hd : d = -A ^ 2 - B ^ 2) (hE : E * E = d • E) (hF : F * F = d • F) (hEFE : E * F * E = E) (hFEF : F * E * F = F) :
  (A • 1 + B • E) * (A • 1 + B • F) * (A • 1 + B • E) = (A • 1 + B • F) * (A • 1 + B • E) * (A • 1 + B • F)
-/
#guard_msgs in
#check Obelisk.Substrate.braid_of_turns

/--
info: 'Obelisk.Substrate.braid_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braid_pairing

/--
info: Obelisk.Substrate.braid_pairing (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.braidOne A B d * Obelisk.Substrate.braidTwo A B d s * Obelisk.Substrate.braidOne A B d =
    Obelisk.Substrate.braidTwo A B d s * Obelisk.Substrate.braidOne A B d * Obelisk.Substrate.braidTwo A B d s
-/
#guard_msgs in
#check Obelisk.Substrate.braid_pairing

/--
info: 'Obelisk.Substrate.braidTwo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braidTwo_eq

/--
info: Obelisk.Substrate.braidTwo_eq (A B : ℂ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.braidTwo A B d s =
    Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) * Obelisk.Substrate.braidOne A B d *
      Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s)
-/
#guard_msgs in
#check Obelisk.Substrate.braidTwo_eq

/--
info: 'Obelisk.Substrate.braidTwo_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braidTwo_pow

/--
info: Obelisk.Substrate.braidTwo_pow (A B : ℂ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) :
  Obelisk.Substrate.braidTwo A B d s ^ k =
    Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) * Obelisk.Substrate.braidOne A B d ^ k *
      Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s)
-/
#guard_msgs in
#check Obelisk.Substrate.braidTwo_pow

/--
info: def Obelisk.Substrate.onPairing : ℝ → ObeliskV6.Fusion.Crossing.Two ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
fun (d : ℝ) (x : ObeliskV6.Fusion.Crossing.Two ℂ) => x.one • 1 + x.e • Obelisk.Substrate.turnOne d
-/
#guard_msgs in
#print Obelisk.Substrate.onPairing

/--
info: 'Obelisk.Substrate.onPairing_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onPairing_mul

/--
info: Obelisk.Substrate.onPairing_mul (d : ℝ) (x y : ObeliskV6.Fusion.Crossing.Two ℂ) :
  Obelisk.Substrate.onPairing d (ObeliskV6.Fusion.Crossing.Two.mul (↑d : ℂ) x y) =
    Obelisk.Substrate.onPairing d x * Obelisk.Substrate.onPairing d y
-/
#guard_msgs in
#check Obelisk.Substrate.onPairing_mul

/--
info: 'Obelisk.Substrate.braidOne_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braidOne_pow

/--
info: Obelisk.Substrate.braidOne_pow (A B : ℂ) (d : ℝ) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (k : ℕ) :
  Obelisk.Substrate.braidOne A B d ^ k = Obelisk.Substrate.onPairing d (ObeliskV6.Fusion.CrossingPowers.crossPow A B k)
-/
#guard_msgs in
#check Obelisk.Substrate.braidOne_pow

/--
info: 'Obelisk.Substrate.onPairing_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onPairing_reflection

/--
info: Obelisk.Substrate.onPairing_reflection (d : ℝ) (hd : d ≠ 0) (c : ℂ) :
  Obelisk.Substrate.onPairing d { one := c, e := -(2 * c) / (↑d : ℂ) } =
    c • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.onPairing_reflection

/--
info: 'Obelisk.Substrate.braidOne_fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braidOne_fifth

/--
info: Obelisk.Substrate.braidOne_fifth (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (h20 : B ^ 20 = 1) :
  Obelisk.Substrate.braidOne A B d ^ 5 = A ^ 5 • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.braidOne_fifth

/--
info: 'Obelisk.Substrate.braidOne_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.braidOne_square

/--
info: Obelisk.Substrate.braidOne_square (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (h8 : B ^ 8 = -1) :
  Obelisk.Substrate.braidOne A B d ^ 2 = A ^ 2 • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.braidOne_square

/--
info: 'Obelisk.Substrate.axisOp_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisOp_sq

/--
info: Obelisk.Substrate.axisOp_sq (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp u v = 1
-/
#guard_msgs in
#check Obelisk.Substrate.axisOp_sq

/--
info: 'Obelisk.Substrate.intertwine_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.intertwine_sign

/--
info: Obelisk.Substrate.intertwine_sign (c : ℂ) (S P : Matrix (Fin 2) (Fin 2) ℝ) (hS : S * S = 1) :
  c • Obelisk.Substrate.toC (-S) * Obelisk.Substrate.toC P =
    Obelisk.Substrate.toC (S * P * S) * c • Obelisk.Substrate.toC (-S)
-/
#guard_msgs in
#check Obelisk.Substrate.intertwine_sign

/--
info: 'Obelisk.Substrate.conj_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.conj_one

/--
info: Obelisk.Substrate.conj_one (A : ℂ) (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  A ^ k • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0) *
      Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorOne x)) *
      A ^ k • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.conj_one

/--
info: 'Obelisk.Substrate.conj_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.conj_two

/--
info: Obelisk.Substrate.conj_two (A : ℂ) (k : ℕ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) *
          A ^ k • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0) *
        Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) *
      Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC
        (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x)) *
      (Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s) *
          A ^ k • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp 1 0) *
        Obelisk.Substrate.toC (Obelisk.Substrate.recouplingOf d s))
-/
#guard_msgs in
#check Obelisk.Substrate.conj_two

/--
info: 'Obelisk.Substrate.fibonacci_conj_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fibonacci_conj_one

/--
info: Obelisk.Substrate.fibonacci_conj_one (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (h20 : B ^ 20 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.braidOne A B d ^ 5 * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorOne x)) *
      Obelisk.Substrate.braidOne A B d ^ 5
-/
#guard_msgs in
#check Obelisk.Substrate.fibonacci_conj_one

/--
info: 'Obelisk.Substrate.fibonacci_conj_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fibonacci_conj_two

/--
info: Obelisk.Substrate.fibonacci_conj_two (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2)
  (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h20 : B ^ 20 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.braidTwo A B d s ^ 5 * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC
        (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x)) *
      Obelisk.Substrate.braidTwo A B d s ^ 5
-/
#guard_msgs in
#check Obelisk.Substrate.fibonacci_conj_two

/--
info: 'Obelisk.Substrate.ising_conj_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ising_conj_one

/--
info: Obelisk.Substrate.ising_conj_one (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (h8 : B ^ 8 = -1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.braidOne A B d ^ 2 * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorOne x)) *
      Obelisk.Substrate.braidOne A B d ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.ising_conj_one

/--
info: 'Obelisk.Substrate.ising_conj_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ising_conj_two

/--
info: Obelisk.Substrate.ising_conj_two (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0)
  (hs : s ^ 2 = d ^ 2 - 1) (h8 : B ^ 8 = -1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.braidTwo A B d s ^ 2 * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC
        (Obelisk.Substrate.pairingOp (Obelisk.Substrate.mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x)) *
      Obelisk.Substrate.braidTwo A B d s ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.ising_conj_two

/--
info: 'Obelisk.Substrate.iterate_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.iterate_intertwine

/--
info: Obelisk.Substrate.iterate_intertwine (h : Matrix (Fin 2) (Fin 2) ℂ)
  (f : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
  (hf :
    ∀ (x : Obelisk.Substrate.Spin3),
      h * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
        Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (f x)) * h)
  (k : ℕ) (x : Obelisk.Substrate.Spin3) :
  h ^ k * Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (f^[k] x)) * h ^ k
-/
#guard_msgs in
#check Obelisk.Substrate.iterate_intertwine

/--
info: 'Obelisk.Substrate.det_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.det_sign

/--
info: Obelisk.Substrate.det_sign (c : ℂ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
  (c • Obelisk.Substrate.toC (-Obelisk.Substrate.axisOp u v)).det = -c ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.det_sign

/--
info: 'Obelisk.Substrate.fibonacci_braids_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fibonacci_braids_infinite

/--
info: Obelisk.Substrate.fibonacci_braids_infinite (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2)
  (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h20 : B ^ 20 = 1) (h5 : d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑5 : ℝ)))
  (k : ℕ) (hk : 0 < k) (c : ℂ) :
  (Obelisk.Substrate.braidTwo A B d s ^ 5 * Obelisk.Substrate.braidOne A B d ^ 5) ^ k ≠ c • 1
-/
#guard_msgs in
#check Obelisk.Substrate.fibonacci_braids_infinite

/--
info: 'Obelisk.Substrate.fibonacci_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fibonacci_parameters

/--
info: Obelisk.Substrate.fibonacci_parameters :
  ∃ (A : ℂ) (B : ℂ) (d : ℝ) (s : ℝ),
    A * B = 1 ∧
      (↑d : ℂ) = -A ^ 2 - B ^ 2 ∧
        d ≠ 0 ∧ s ^ 2 = d ^ 2 - 1 ∧ B ^ 20 = 1 ∧ d ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑5 : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.fibonacci_parameters

/--
info: 'Obelisk.Substrate.ising_square_half_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.ising_square_half_turn

/--
info: Obelisk.Substrate.ising_square_half_turn (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (↑d : ℂ) = -A ^ 2 - B ^ 2)
  (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h8 : B ^ 8 = -1) (h2 : d ^ 2 = 2) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.braidTwo A B d s ^ 2 * Obelisk.Substrate.braidOne A B d ^ 2 *
      Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp x) =
    Obelisk.Substrate.toC (Obelisk.Substrate.pairingOp (x.1, -x.2.1, -x.2.2)) *
      (Obelisk.Substrate.braidTwo A B d s ^ 2 * Obelisk.Substrate.braidOne A B d ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.ising_square_half_turn
