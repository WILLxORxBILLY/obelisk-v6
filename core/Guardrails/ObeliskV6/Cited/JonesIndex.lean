import ObeliskV6.Cited.JonesIndex

/-! # Guard entries for `ObeliskV6.Cited.JonesIndex`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.JonesIndex — `core/ObeliskV6/Cited/JonesIndex.lean` -/

/--
info: structure ObeliskV6.Cited.JonesIndex.CosineSquares.{u} (K : Type u) [Lean.Grind.Field K] : Type u
number of parameters: 2
fields:
  ObeliskV6.Cited.JonesIndex.CosineSquares.value : Nat → K
  ObeliskV6.Cited.JonesIndex.CosineSquares.at_three : self.value 3 = 1 / 4
  ObeliskV6.Cited.JonesIndex.CosineSquares.at_four : self.value 4 = 1 / 2
constructor:
  ObeliskV6.Cited.JonesIndex.CosineSquares.mk.{u} {K : Type u} [Lean.Grind.Field K] (value : Nat → K)
    (at_three : value 3 = 1 / 4) (at_four : value 4 = 1 / 2) : ObeliskV6.Cited.JonesIndex.CosineSquares K
-/
#guard_msgs in
#print ObeliskV6.Cited.JonesIndex.CosineSquares

/--
info: def ObeliskV6.Cited.JonesIndex.AllowedIndex.{u} : {K : Type u} →
  [inst : Lean.Grind.Field K] → [LE K] → ObeliskV6.Cited.JonesIndex.CosineSquares K → K → Prop :=
fun {K : Type u} [Lean.Grind.Field K] [LE K] (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (s : K) =>
  4 ≤ s ∨ ∃ (k : Nat), 3 ≤ k ∧ s = 4 * cosSq.value k
-/
#guard_msgs in
#print ObeliskV6.Cited.JonesIndex.AllowedIndex

/--
info: def ObeliskV6.Cited.JonesIndex.PositivityRestriction.{u} : {K : Type u} →
  [inst : Lean.Grind.Field K] → [LE K] → [LT K] → (K → Prop) → ObeliskV6.Cited.JonesIndex.CosineSquares K → Prop :=
fun {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] (positive : K → Prop)
    (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) =>
  ∀ (d : K), 0 < d → positive d → ObeliskV6.Cited.JonesIndex.AllowedIndex cosSq (d * d)
-/
#guard_msgs in
#print ObeliskV6.Cited.JonesIndex.PositivityRestriction
