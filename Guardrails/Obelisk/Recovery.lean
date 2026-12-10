import Obelisk.Recovery

/-! # Guard entries for `Obelisk.Recovery`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Recovery.lean` -/

/--
info: 'Obelisk.recovery_iff_constant_on_fibres' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Obelisk.recovery_iff_constant_on_fibres

/--
info: Obelisk.recovery_iff_constant_on_fibres {X Y Z : Type} (read : X → Y) (target : X → Z) :
  (∃ (decode : { y : Y // ∃ (x : X), read x = y } → Z), ∀ (x : X), decode ⟨read x, ⋯⟩ = target x) ↔
    ∀ (x x' : X), read x = read x' → target x = target x'
-/
#guard_msgs in
#check Obelisk.recovery_iff_constant_on_fibres
