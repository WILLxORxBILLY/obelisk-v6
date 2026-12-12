import ObeliskV6.Bridges.PairingHorizontalGluing

/-! # Guard entries for `ObeliskV6.Bridges.PairingHorizontalGluing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingHorizontalGluing — `core/ObeliskV6/Bridges/PairingHorizontalGluing.lean` -/

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.castPath : {m n : Nat} →
  m = n →
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b :=
fun {m n : Nat} (h : m = n) {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
  h ▸ p
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.castPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.castPath_same' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.castPath_same

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.castPath_same {m : Nat} (h : m = m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) :
  ObeliskV6.Bridges.PairingHorizontalGluing.castPath h p = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.castPath_same

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.castPath_trans' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.castPath_trans

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.castPath_trans {m n k : Nat} (h₁ : m = n) (h₂ : n = k)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) :
  ObeliskV6.Bridges.PairingHorizontalGluing.castPath h₂ (ObeliskV6.Bridges.PairingHorizontalGluing.castPath h₁ p) =
    ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.castPath_trans

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.castPath_cons' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.castPath_cons

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.castPath_cons {m n : Nat} (h : m = n)
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (e : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e p) =
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e (ObeliskV6.Bridges.PairingHorizontalGluing.castPath h p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.castPath_cons

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.appendPath : {m n : Nat} →
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c :=
fun {m n : Nat} {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.brecOn (motive :=
    fun {m : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
      (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c)
    x (@ObeliskV6.Bridges.PairingHorizontalGluing.appendPath._f n c) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.appendPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_nil' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_nil

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_nil {n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.appendPath (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil a) q =
    ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_nil

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_cons' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_cons

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_cons {m n : Nat}
  {a d b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (e : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m d b)
  (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.appendPath (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e p) q =
    ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e
        (ObeliskV6.Bridges.PairingHorizontalGluing.appendPath p q))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_cons

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.splitPath : (m : Nat) →
  {n : Nat} →
    {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c →
        (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) ×
          Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b ×
            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c :=
fun (x x_1 : Nat) (x_2 x_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
    (x_4 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (x + x_1) x_2 x_3) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_5 : Nat) →
      (x_6 x_7 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path (x + x_5) x_6 x_7 →
          (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) ×
            Obelisk.Readings.Pairing.PairingIsing.Charges.Path x x_6 b ×
              Obelisk.Readings.Pairing.PairingIsing.Charges.Path x_5 b x_7)
    x ObeliskV6.Bridges.PairingHorizontalGluing.splitPath._f x_1 x_2 x_3 x_4
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.splitPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_zero

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_zero {n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (0 + n) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitPath 0 p =
    ⟨a,
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil a,
        ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)⟩
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_zero

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons {m n : Nat}
  {a d c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (e : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) d c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitPath (m + 1)
      (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e p)) =
    have s := ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m p;
    ⟨s.fst, (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons e s.snd.fst, s.snd.snd)⟩
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_appendPath' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_appendPath

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_appendPath {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
  (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m (ObeliskV6.Bridges.PairingHorizontalGluing.appendPath p q) =
    ⟨b, (p, q)⟩
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_appendPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_splitPath' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_splitPath

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_splitPath (m : Nat) {n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c) :
  have s := ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m p;
  ObeliskV6.Bridges.PairingHorizontalGluing.appendPath s.snd.fst s.snd.snd = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.appendPath_splitPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons2

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons2 (m : Nat) {n : Nat}
  {a a₁ d c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h₁ : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a a₁)
  (h₂ : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a₁ d)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) d c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitPath (m + 2)
      (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h₁
          (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h₂ p))) =
    have s := ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m p;
    ⟨s.fst,
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h₁
          (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h₂ s.snd.fst),
        s.snd.snd)⟩
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitPath_cons2

/--
info: @[reducible] def ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec : Nat →
  Nat →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Type :=
fun (m n : Nat) (a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c → Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.glueVec : {m n : Nat} →
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c :=
fun {m n : Nat} {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (g : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c) =>
  have s := ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m p;
  g s.fst s.snd.fst s.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.glueVec

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.splitVec : {m n : Nat} →
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c →
      ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c :=
fun {m n : Nat} {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c)
    (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a x)
    (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n x c) =>
  f (ObeliskV6.Bridges.PairingHorizontalGluing.appendPath p q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.splitVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_splitVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_splitVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_splitVec {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.glueVec (ObeliskV6.Bridges.PairingHorizontalGluing.splitVec f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_splitVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_glueVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_glueVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_glueVec {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (g : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitVec (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec g) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_glueVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_add

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_add {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (g₁ g₂ : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c) :
  (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec
      fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
        (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
      g₁ b p q + g₂ b p q) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec g₁)
      (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec g₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_add

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_scale

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_scale {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (g : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec m n a c) :
  (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec
      fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
        (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
      z * g b p q) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (ObeliskV6.Bridges.PairingHorizontalGluing.glueVec g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.glueVec_scale

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_add

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_add {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f₁ f₂ : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f₁ f₂) =
    fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
      (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
    ObeliskV6.Bridges.PairingHorizontalGluing.splitVec f₁ b p q +
      ObeliskV6.Bridges.PairingHorizontalGluing.splitVec f₂ b p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_add

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_scale

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_scale {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
      (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
    z * ObeliskV6.Bridges.PairingHorizontalGluing.splitVec f b p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitVec_scale

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec : {m n : Nat} →
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + n) a c :=
fun {m n : Nat} {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
    (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n) a c) =>
  have s := ObeliskV6.Bridges.PairingHorizontalGluing.splitPath m p;
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorApply✝ u v s.fst s.snd.fst s.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b)
  (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v (ObeliskV6.Bridges.PairingHorizontalGluing.appendPath p q) =
    u p * v q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath_ne

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath_ne {m n : Nat}
  {a b b' c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (h : b' ≠ b)
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b')
  (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b' c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v (ObeliskV6.Bridges.PairingHorizontalGluing.appendPath p q) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_appendPath_ne

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_left

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_left {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u₁ u₂ : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec u₁ u₂) v =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u₁ v)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u₂ v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_left

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_right

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_right {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v₁ v₂ : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec v₁ v₂) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v₁)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_add_right

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_left

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_left {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z u) v =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_left

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_right

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_right {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z v) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec_scale_right

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec : {m n : Nat} →
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec (2 * m) (2 * n) a c →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (m + n)) a c :=
fun {m n : Nat} {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (g : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec (2 * m) (2 * n) a c)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (m + n)) a c) =>
  ObeliskV6.Bridges.PairingHorizontalGluing.glueVec g (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec : {m n : Nat} →
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (m + n)) a c →
      ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec (2 * m) (2 * n) a c :=
fun {m n : Nat} {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (m + n)) a c) =>
  ObeliskV6.Bridges.PairingHorizontalGluing.splitVec
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * m + 2 * n) a c) =>
    f (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec_splitEvenVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec_splitEvenVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec_splitEvenVec {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (m + n)) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec (ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec_splitEvenVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec_glueEvenVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec_glueEvenVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec_glueEvenVec {m n : Nat}
  {a c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (g : ObeliskV6.Bridges.PairingHorizontalGluing.GluedVec (2 * m) (2 * n) a c) :
  ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec (ObeliskV6.Bridges.PairingHorizontalGluing.glueEvenVec g) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.splitEvenVec_glueEvenVec

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.castTerm : {n₁ n₂ m₁ m₂ : Nat} →
  n₁ = n₂ →
    m₁ = m₂ →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ m₁ →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₂ m₂ :=
fun {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂) (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ m₁) =>
  hn ▸ hm ▸ d
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.castTerm

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.castTerm_same' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.castTerm_same

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.castTerm_same {n m : Nat} (hn : n = n) (hm : m = m)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  ObeliskV6.Bridges.PairingHorizontalGluing.castTerm hn hm d = d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.castTerm_same

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.eval_castTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.eval_castTerm

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.eval_castTerm {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ m₁)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n₂ a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingHorizontalGluing.castTerm hn hm d) f =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m₂ a b) =>
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d
      (fun (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n₁ a b) =>
        f (ObeliskV6.Bridges.PairingHorizontalGluing.castPath hn q))
      (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.eval_castTerm

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.shiftN : (k : Nat) →
  {n m : Nat} →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (k + n) (k + m) :=
fun (x x_1 x_2 : Nat) (x_3 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x_1 x_2) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_4 x_5 : Nat) →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x_4 x_5 →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (x + x_4) (x + x_5))
    x ObeliskV6.Bridges.PairingHorizontalGluing.shiftN._f x_1 x_2 x_3
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.shiftN

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN : (k : Nat) →
  {n m : Nat} →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + k) (m + k) :=
fun (x x_1 x_2 : Nat) (x_3 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x_1 x_2) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_4 x_5 : Nat) →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x_4 x_5 →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (x_4 + x) (x_5 + x))
    x ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN._f x_1 x_2 x_3
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm : {m₁ m₂ n₁ n₂ : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂ →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂ →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (m₁ + n₁) (m₂ + n₂) :=
fun {m₁ m₂ n₁ n₂ : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
    (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂) =>
  (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN m₂ e).comp
    (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN n₁ d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.cup_left_tensorVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.cup_left_tensorVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.cup_left_tensorVec {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (m + 1))
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨(↑i : Nat), ⋯⟩
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n + 2) a c) =>
    ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i u) v
      (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.cup_left_tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.cap_left_tensorVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.cap_left_tensorVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.cap_left_tensorVec {m n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (m + 1))
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (m + 2) a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap ⟨(↑i : Nat), ⋯⟩
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (m + n + 2) a c) =>
      ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v
        (ObeliskV6.Bridges.PairingHorizontalGluing.castPath ⋯ p)) =
    ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i u) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.cap_left_tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.eval_rightShiftN_tensorVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.eval_rightShiftN_tensorVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.eval_rightShiftN_tensorVec {m₁ m₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂) {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m₁ a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN n d)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v) =
    ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d u) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.eval_rightShiftN_tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.eval_shiftN_tensorVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.eval_shiftN_tensorVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.eval_shiftN_tensorVec {m n₁ n₂ : Nat}
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂)
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n₁ b c) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN m e)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v) =
    ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.eval_shiftN_tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_tensorVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_tensorVec

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_tensorVec {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂)
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m₁ a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n₁ b c) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d e)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v) =
    ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d u)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_tensorVec

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_interchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_interchange

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_interchange {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂)
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m₁ a b)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n₁ b c) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      ((ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN n₂ d).comp
        (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN m₁ e))
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d e)
      (ObeliskV6.Bridges.PairingHorizontalGluing.tensorVec u v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.eval_horizTerm_interchange

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing : ObeliskV6.Bridges.PairingGram.Pairing →
  ObeliskV6.Bridges.PairingGram.Pairing → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (p q : ObeliskV6.Bridges.PairingGram.Pairing) => p ++ List.map (fun (x : Nat) => x + List.length p) q
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_length

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_length (p q : ObeliskV6.Bridges.PairingGram.Pairing) :
  List.length (ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing p q) = List.length p + List.length q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_length

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_left

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_left (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  {i : Nat} (hi : i < List.length p) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing p q) i =
    ObeliskV6.Bridges.PairingGram.partner p i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_left

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_right

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_right (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  {j : Nat} (hj : j < List.length q) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing p q)
      (List.length p + j) =
    List.length p + ObeliskV6.Bridges.PairingGram.partner q j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.partner_concatPairing_right

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_isPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_isPairing

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_isPairing (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing p q) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_isPairing

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_nonCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_nonCrossing

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_nonCrossing (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (_hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hncp : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hncq : ObeliskV6.Bridges.PairingGram.nonCrossing q = true) :
  ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing p q) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.concatPairing_nonCrossing

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_Related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_Related

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_Related (k : Nat) {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN k d)
    (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN k e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_Related

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_EqMod

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_EqMod (k : Nat) {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN k d)
    (ObeliskV6.Bridges.PairingHorizontalGluing.shiftN k e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.shiftN_EqMod

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_Related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_Related

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_Related (k : Nat) {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN k d)
    (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN k e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_Related

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_EqMod

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_EqMod (k : Nat) {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m} (h : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN k d)
    (ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN k e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.rightShiftN_EqMod

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_Related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_Related

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_Related {m₁ m₂ n₁ n₂ : Nat}
  {d₁ d₂ : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂}
  {e₁ e₂ : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂}
  (hd : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d₁ d₂)
  (he : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related e₁ e₂) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d₁ e₁)
    (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d₂ e₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_Related

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_EqMod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_EqMod

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_EqMod {m₁ m₂ n₁ n₂ : Nat}
  {d₁ d₂ : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂}
  {e₁ e₂ : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂}
  (hd : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod d₁ d₂) (he : ObeliskV6.Bridges.PairingPlanarIdeal.EqMod e₁ e₂) :
  ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d₁ e₁)
    (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d₂ e₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_EqMod

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_left

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_left {m₁ m₂ n₁ n₂ : Nat}
  {d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂}
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂)
  (hd : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal d) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_left

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_right

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_right {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
  {e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂}
  (he : ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal e) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm_InIdeal_right

/--
info: def ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram : {m₁ m₂ n₁ n₂ : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m₁ m₂ →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n₁ n₂ →
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram (m₁ + n₁) (m₂ + n₂) :=
fun {m₁ m₂ n₁ n₂ : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m₁ m₂)
    (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n₁ n₂) =>
  Quotient.liftOn₂ d e
    (fun (a : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
        (b : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂) =>
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm a b))
    ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram_ofTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram_ofTerm

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram_ofTerm {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m₁ m₂)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n₁ n₂) :
  ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm d)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm e) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram_ofTerm

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_left

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_left {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m₁ m₂)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n₁ n₂)
  (hd : ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal d) :
  ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal
    (ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_left

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_right

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_right {m₁ m₂ n₁ n₂ : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m₁ m₂)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n₁ n₂)
  (he : ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal e) :
  ObeliskV6.Bridges.PairingPlanarCompleteness.DiagramInIdeal
    (ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram d e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.diagramInIdeal_horizDiagram_right

/--
info: 'ObeliskV6.Bridges.PairingHorizontalGluing.pairing_horizontal_gluing_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingHorizontalGluing.pairing_horizontal_gluing_witness

/--
info: ObeliskV6.Bridges.PairingHorizontalGluing.pairing_horizontal_gluing_witness :
  ObeliskV6.Bridges.PairingHorizontalGluing.horizDiagram
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 0))
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 0)) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
      (ObeliskV6.Bridges.PairingHorizontalGluing.horizTerm
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 0)
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 0))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingHorizontalGluing.pairing_horizontal_gluing_witness
