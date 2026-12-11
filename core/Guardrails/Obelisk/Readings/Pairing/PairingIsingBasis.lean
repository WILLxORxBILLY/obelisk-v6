import Obelisk.Readings.Pairing.PairingIsingBasis

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingBasis`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingBasis — `core/Obelisk/Readings/Pairing/PairingIsingBasis.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord : Nat → Type :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord._f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.words : (n : Nat) →
  List (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.Pairing.PairingIsing.Basis.words._f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.words

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.words_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.words_nodup

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.words_nodup (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).Nodup
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.words_nodup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.words_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.words_complete

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.words_complete (n : Nat)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) : w ∈ Obelisk.Readings.Pairing.PairingIsing.Basis.words n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.words_complete

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.words_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.words_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.words_length (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).length = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.words_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.enumeration' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.enumeration

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.enumeration (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).Nodup ∧
    (∀ (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n),
        w ∈ Obelisk.Readings.Pairing.PairingIsing.Basis.words n) ∧
      (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).length = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.enumeration

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
      Obelisk.Readings.Pairing.PairingIsing.Scalar)
    x Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_mul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_mul_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_mul_left (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
      fun (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a * f w) =
    a * Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_mul_left

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor : Bool →
  Bool → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x x_1 : Bool) =>
  match x, x_1 with
  | false, x => 1
  | true, false => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
  | true, true => 0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.state : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat) (x_1 x_2 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    x Obelisk.Readings.Pairing.PairingIsing.Basis.state._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.state

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.synth : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
    fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
    a s * Obelisk.Readings.Pairing.PairingIsing.Basis.state n s x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.synth

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.synth (n + 1) a (b, x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor false b *
        Obelisk.Readings.Pairing.PairingIsing.Basis.synth n
          (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a (false, s)) x +
      Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor true b *
        Obelisk.Readings.Pairing.PairingIsing.Basis.synth n
          (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a (true, s)) x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_false

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_false (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.synth (n + 1) a (false, x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.synth n
        (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a (false, s)) x +
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        Obelisk.Readings.Pairing.PairingIsing.Basis.synth n
          (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a (true, s)) x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_false

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_true

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_true (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.synth (n + 1) a (true, x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.synth n
      (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) => a (false, s)) x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synth_cons_true

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.analyse : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (x_2 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    x Obelisk.Readings.Pairing.PairingIsing.Basis.analyse._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.analyse

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synth_analyse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synth_analyse

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synth_analyse (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.synth n (Obelisk.Readings.Pairing.PairingIsing.Basis.analyse n f) x = f x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synth_analyse

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.analyse_synth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.analyse_synth

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.analyse_synth (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.analyse n (Obelisk.Readings.Pairing.PairingIsing.Basis.synth n a) s = a s
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.analyse_synth

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_exists

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_exists (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ∃ (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar),
    Obelisk.Readings.Pairing.PairingIsing.Basis.synth n a = f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_exists

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_unique

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_unique (n : Nat)
  (a b : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (h : Obelisk.Readings.Pairing.PairingIsing.Basis.synth n a = Obelisk.Readings.Pairing.PairingIsing.Basis.synth n b) :
  a = b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synthesis_unique

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram : Bool → Bool → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x x_1 : Bool) =>
  match x, x_1 with
  | false, false => 2
  | false, true => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
  | true, false => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
  | true, true => 2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram_eq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram_eq (b c : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor b false *
        Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor c false +
      Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor b true *
        Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor c true =
    Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram b c
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram_eq

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.gram : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (s t : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.state n s x * Obelisk.Readings.Pairing.PairingIsing.Basis.state n t x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.gram

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.gram_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.gram_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.gram_cons (n : Nat) (b c : Bool)
  (s t : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.gram (n + 1) (b, s) (c, t) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.bitGram b c * Obelisk.Readings.Pairing.PairingIsing.Basis.gram n s t
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.gram_cons

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.gramProduct : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat) (x_1 x_2 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    x Obelisk.Readings.Pairing.PairingIsing.Basis.gramProduct._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.gramProduct

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.gram_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.gram_product

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.gram_product (n : Nat)
  (s t : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.gram n s t =
    2 * Obelisk.Readings.Pairing.PairingIsing.Basis.gramProduct n s t
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.gram_product

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.toCube : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → Obelisk.Readings.Pairing.PairingIsing.Cube x) x
    Obelisk.Readings.Pairing.PairingIsing.Basis.toCube._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.toCube

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cube x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Cube x → Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) x
    Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube_toCube' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube_toCube

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube_toCube (n : Nat)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w) = w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube_toCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.toCube_ofCube' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.toCube_ofCube

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.toCube_ofCube (n : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x) = x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.toCube_ofCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_eq_cubeSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_eq_cubeSum

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_eq_cubeSum (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
      fun (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
      f (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords_eq_cubeSum

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.synth n a (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_analyse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_analyse

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_analyse (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n
      (Obelisk.Readings.Pairing.PairingIsing.Basis.analyse n
        fun (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w))
      x =
    f x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_analyse

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_unique

/--
info: Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_unique (n : Nat)
  (a b : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (h :
    Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n a =
      Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n b) :
  a = b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube_unique
