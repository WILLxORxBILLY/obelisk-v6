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
