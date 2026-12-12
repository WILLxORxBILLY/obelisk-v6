import ObeliskV6.Analysis.Memory.FourStateSquareSixty

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateSquareSixty`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateSquareSixty — `ObeliskV6/Analysis/Memory/FourStateSquareSixty.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
fun (a : ℝ) => ![!![1, 0, 0; 0, a, 0; 0, 0, -a], !![1, 0, 0; 0, a / 2, a * √3 / 2; 0, a * √3 / 2, -a / 2]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates

/--
info: def ObeliskV6.Analysis.Memory.FourStateSquareSixty.readout : ℝ → Matrix (Fin 3) (Fin 4) ℝ :=
fun (d : ℝ) => !![1, 1, 1, 1; 1, d, -1, -d; -d, 1, d, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSquareSixty.readout

/--
info: def ObeliskV6.Analysis.Memory.FourStateSquareSixty.table : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (p q : ℝ) =>
  have h := (1 - p - q) / 4;
  !![p + h, q + h, h, h; q + h, h, h, p + h; h, h, p + h, q + h; h, p + h, q + h, h]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSquareSixty.table

/--
info: def ObeliskV6.Analysis.Memory.FourStateSquareSixty.mix : ℝ → ℝ → Fin 4 → ℝ :=
fun (x y : ℝ) => ![(1 + x) / 4, (1 + y) / 4, (1 - x) / 4, (1 - y) / 4]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSquareSixty.mix

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSquareSixty.sixty_suffices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSquareSixty.sixty_suffices

/--
info: ObeliskV6.Analysis.Memory.FourStateSquareSixty.sixty_suffices (a : ℝ) (ha : 0 ≤ a) (h : 3 * a ^ 2 ≤ 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
    (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond (1 / 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSquareSixty.sixty_suffices
