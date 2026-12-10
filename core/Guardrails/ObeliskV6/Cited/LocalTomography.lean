import ObeliskV6.Cited.LocalTomography

/-! # Guard entries for `ObeliskV6.Cited.LocalTomography`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.LocalTomography — `core/ObeliskV6/Cited/LocalTomography.lean` -/

/--
info: def ObeliskV6.Cited.LocalTomography.JordanLocalTomography : {Sys : Type} → Prop → Prop → Prop → (Sys → Prop) → Prop :=
fun {Sys : Type} (isJordan locallyTomographic hasQubit : Prop) (isComplexQuantum : Sys → Prop) =>
  isJordan → locallyTomographic → hasQubit → ∀ (s : Sys), isComplexQuantum s
-/
#guard_msgs in
#print ObeliskV6.Cited.LocalTomography.JordanLocalTomography

/--
info: def ObeliskV6.Cited.LocalTomography.BlochBallThree : Prop → Nat → Prop :=
fun (requirements : Prop) (blochDim : Nat) => requirements → blochDim = 3
-/
#guard_msgs in
#print ObeliskV6.Cited.LocalTomography.BlochBallThree

/--
info: def ObeliskV6.Cited.LocalTomography.ReconstructionByLocality : Prop → Prop → Prop → Prop → Prop :=
fun (capacity locality continuousReversibility isQuantum : Prop) =>
  capacity → locality → continuousReversibility → isQuantum
-/
#guard_msgs in
#print ObeliskV6.Cited.LocalTomography.ReconstructionByLocality
