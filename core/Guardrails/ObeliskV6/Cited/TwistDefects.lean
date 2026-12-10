import ObeliskV6.Cited.TwistDefects

/-! # Guard entries for `ObeliskV6.Cited.TwistDefects`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.TwistDefects — `core/ObeliskV6/Cited/TwistDefects.lean` -/

/--
info: def ObeliskV6.Cited.TwistDefects.TwistFusion : (Nat → Nat → Nat → Nat) → Prop :=
fun (N : Nat → Nat → Nat → Nat) =>
  ∀ (c : Nat),
    c < 6 →
      (N 4 4 c = if c = 0 ∨ c = 3 then 1 else 0) ∧
        (N 5 5 c = if c = 0 ∨ c = 3 then 1 else 0) ∧
          (N 4 5 c = if c = 1 ∨ c = 2 then 1 else 0) ∧
            (N 4 3 c = if c = 4 then 1 else 0) ∧
              (N 5 3 c = if c = 5 then 1 else 0) ∧
                (N 4 1 c = if c = 5 then 1 else 0) ∧
                  (N 4 2 c = if c = 5 then 1 else 0) ∧
                    (N 5 1 c = if c = 4 then 1 else 0) ∧ N 5 2 c = if c = 4 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cited.TwistDefects.TwistFusion

/--
info: def ObeliskV6.Cited.TwistDefects.GaugedMirror : (Bool → Prop) → Prop :=
fun (gaugedIs : Bool → Prop) => ∀ (κ : Bool), gaugedIs κ
-/
#guard_msgs in
#print ObeliskV6.Cited.TwistDefects.GaugedMirror
