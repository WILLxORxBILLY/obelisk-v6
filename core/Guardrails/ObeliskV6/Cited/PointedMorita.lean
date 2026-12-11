import ObeliskV6.Cited.PointedMorita

/-! # Guard entries for `ObeliskV6.Cited.PointedMorita`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.PointedMorita — `core/ObeliskV6/Cited/PointedMorita.lean` -/

/--
info: def ObeliskV6.Cited.PointedMorita.cob3 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Fin n → Rat) (g h k l : Fin n) =>
  η h k l - η (mul g h) k l + η g (mul h k) l - η g h (mul k l) + η g h k
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.cob3

/--
info: def ObeliskV6.Cited.PointedMorita.TrivialOn : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Bool) → (Fin n → Fin n → Fin n → Fin n → Rat) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool) (π : Fin n → Fin n → Fin n → Fin n → Rat) =>
  ∃ (η : Fin n → Fin n → Fin n → Rat),
    ∀ (g h k l : Fin n),
      A g = true →
        A h = true →
          A k = true →
            A l = true → ∃ (m : Int), π g h k l - ObeliskV6.Cited.PointedMorita.cob3 mul η g h k l = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.TrivialOn

/--
info: def ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Bool) → ((Fin n → Fin n → Fin n → Fin n → Rat) → Prop) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
    (morita : (Fin n → Fin n → Fin n → Fin n → Rat) → Prop) =>
  ∀ (π : Fin n → Fin n → Fin n → Fin n → Rat), morita π ↔ ObeliskV6.Cited.PointedMorita.TrivialOn mul A π
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion

/--
info: def ObeliskV6.Cited.PointedMorita.cob4 : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Fin n → Rat) (g h k l m : Fin n) =>
  f h k l m - f (mul g h) k l m + f g (mul h k) l m - f g h (mul k l) m + f g h k (mul l m) - f g h k l
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.cob4

/--
info: def ObeliskV6.Cited.PointedMorita.CocycleQZ : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Fin n → Rat) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Fin n → Rat) =>
  ∀ (g h k l m : Fin n), ∃ (z : Int), ObeliskV6.Cited.PointedMorita.cob4 mul f g h k l m = (↑z : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.CocycleQZ

/--
info: def ObeliskV6.Cited.PointedMorita.CentreDetectsMorita : {n : Nat} →
  ((Fin n → Fin n → Fin n → Fin n → Rat) → Prop) → ((Fin n → Fin n → Fin n → Fin n → Rat) → Prop) → Prop :=
fun {n : Nat} (centreEquiv morita : (Fin n → Fin n → Fin n → Fin n → Rat) → Prop) =>
  ∀ (π : Fin n → Fin n → Fin n → Fin n → Rat), centreEquiv π → morita π
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.CentreDetectsMorita

/--
info: def ObeliskV6.Cited.PointedMorita.SpannedBy3 : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (Fin n → Fin n → Fin n → Fin n → Rat) →
      (Fin n → Fin n → Fin n → Fin n → Rat) → (Fin n → Fin n → Fin n → Fin n → Rat) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (u v w : Fin n → Fin n → Fin n → Fin n → Rat) =>
  ∀ (f : Fin n → Fin n → Fin n → Fin n → Rat),
    ObeliskV6.Cited.PointedMorita.CocycleQZ mul f →
      ∃ (a : Nat),
        ∃ (b : Nat),
          ∃ (c : Nat),
            a < 2 ∧
              b < 2 ∧
                c < 2 ∧
                  ObeliskV6.Cited.PointedMorita.TrivialOn mul (fun (x : Fin n) => true) fun (g h k l : Fin n) =>
                    f g h k l - (↑a : Rat) * u g h k l - (↑b : Rat) * v g h k l - (↑c : Rat) * w g h k l
-/
#guard_msgs in
#print ObeliskV6.Cited.PointedMorita.SpannedBy3
