import Obelisk.Readings.Games.Tables

/-! # Guard entries for `Obelisk.Readings.Games.Tables`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Tables — `Obelisk/Readings/Games/Tables.lean` -/

/--
info: @[reducible] def Obelisk.Games.Table : Type → Type → Type :=
fun (S β : Type) => S → S → β
-/
#guard_msgs in
#print Obelisk.Games.Table

/--
info: def Obelisk.Games.ZeroSum : {S β : Type} → [Lean.Grind.CommRing β] → Obelisk.Games.Table S β → Prop :=
fun {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) => ∀ (i j : S), A i j + A j i = 0
-/
#guard_msgs in
#print Obelisk.Games.ZeroSum

/--
info: def Obelisk.Games.CommonInterest : {S β : Type} → Obelisk.Games.Table S β → Prop :=
fun {S β : Type} (A : Obelisk.Games.Table S β) => ∀ (i j : S), A i j = A j i
-/
#guard_msgs in
#print Obelisk.Games.CommonInterest

/--
info: def Obelisk.Games.Gradient : {S β : Type} → [Lean.Grind.CommRing β] → Obelisk.Games.Table S β → Prop :=
fun {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) => ∃ (r : S → β), ∀ (i j : S), A i j = r i - r j
-/
#guard_msgs in
#print Obelisk.Games.Gradient

/--
info: def Obelisk.Games.IsPotential : {S β : Type} →
  [Lean.Grind.CommRing β] → Obelisk.Games.Table S β → Obelisk.Games.Table S β → Obelisk.Games.Table S β → Prop :=
fun {S β : Type} [Lean.Grind.CommRing β] (A B P : Obelisk.Games.Table S β) =>
  (∀ (i i' j : S), A i j - A i' j = P i j - P i' j) ∧ ∀ (i j j' : S), B i j - B i j' = P i j - P i j'
-/
#guard_msgs in
#print Obelisk.Games.IsPotential

/--
info: def Obelisk.Games.opp : {S β : Type} → Obelisk.Games.Table S β → Obelisk.Games.Table S β :=
fun {S β : Type} (A : Obelisk.Games.Table S β) (i j : S) => A j i
-/
#guard_msgs in
#print Obelisk.Games.opp

/--
info: def Obelisk.Games.triangle : {S β : Type} → [Lean.Grind.CommRing β] → Obelisk.Games.Table S β → S → S → S → β :=
fun {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) (i j k : S) => A i j + A j k + A k i
-/
#guard_msgs in
#print Obelisk.Games.triangle

/--
info: def Obelisk.Games.cob : {S β : Type} → [Lean.Grind.CommRing β] → Obelisk.Games.Table S β → S → S → S → β :=
fun {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) (i j k : S) => A j k - A i k + A i j
-/
#guard_msgs in
#print Obelisk.Games.cob

/--
info: 'Obelisk.Games.cob_eq_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cob_eq_triangle

/--
info: Obelisk.Games.cob_eq_triangle {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β)
  (h : Obelisk.Games.ZeroSum A) (i j k : S) : Obelisk.Games.cob A i j k = Obelisk.Games.triangle A i j k
-/
#guard_msgs in
#check Obelisk.Games.cob_eq_triangle

/--
info: 'Obelisk.Games.zeroSum_iff_opp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.zeroSum_iff_opp

/--
info: Obelisk.Games.zeroSum_iff_opp {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) :
  Obelisk.Games.ZeroSum A ↔ ∀ (i j : S), A i j + Obelisk.Games.opp A i j = 0
-/
#guard_msgs in
#check Obelisk.Games.zeroSum_iff_opp

/--
info: 'Obelisk.Games.commonInterest_iff_opp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.commonInterest_iff_opp

/--
info: Obelisk.Games.commonInterest_iff_opp {S β : Type} (A : Obelisk.Games.Table S β) :
  Obelisk.Games.CommonInterest A ↔ ∀ (i j : S), A i j = Obelisk.Games.opp A i j
-/
#guard_msgs in
#check Obelisk.Games.commonInterest_iff_opp

/--
info: 'Obelisk.Games.gradient_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.gradient_zeroSum

/--
info: Obelisk.Games.gradient_zeroSum {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β)
  (h : Obelisk.Games.Gradient A) : Obelisk.Games.ZeroSum A
-/
#guard_msgs in
#check Obelisk.Games.gradient_zeroSum

/--
info: 'Obelisk.Games.commonInterest_potential' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Games.commonInterest_potential

/--
info: Obelisk.Games.commonInterest_potential {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β)
  (h : Obelisk.Games.CommonInterest A) : Obelisk.Games.IsPotential A (Obelisk.Games.opp A) A
-/
#guard_msgs in
#check Obelisk.Games.commonInterest_potential

/--
info: 'Obelisk.Games.gradient_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.gradient_potential

/--
info: Obelisk.Games.gradient_potential {S β : Type} [Lean.Grind.CommRing β] (A : Obelisk.Games.Table S β) (r : S → β)
  (hr : ∀ (i j : S), A i j = r i - r j) : Obelisk.Games.IsPotential A (Obelisk.Games.opp A) fun (i j : S) => r i + r j
-/
#guard_msgs in
#check Obelisk.Games.gradient_potential

/--
info: 'Obelisk.Games.zeroSum_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.zeroSum_diag

/--
info: Obelisk.Games.zeroSum_diag {S β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table S β) (h : Obelisk.Games.ZeroSum A) (i : S) : A i i = 0
-/
#guard_msgs in
#check Obelisk.Games.zeroSum_diag

/--
info: 'Obelisk.Games.separable_zeroSum_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.separable_zeroSum_gradient

/--
info: Obelisk.Games.separable_zeroSum_gradient {S β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table S β) (h : Obelisk.Games.ZeroSum A) (g k : S → β) (hs : ∀ (i j : S), A i j = g i + k j) :
  Obelisk.Games.Gradient A
-/
#guard_msgs in
#check Obelisk.Games.separable_zeroSum_gradient

/--
info: 'Obelisk.Games.gradient_iff_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.gradient_iff_cocycle

/--
info: Obelisk.Games.gradient_iff_cocycle {S β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table S β) : Obelisk.Games.Gradient A ↔ ∀ (i j k : S), Obelisk.Games.triangle A i j k = 0
-/
#guard_msgs in
#check Obelisk.Games.gradient_iff_cocycle

/--
info: 'Obelisk.Games.cocycle_iff_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cocycle_iff_coboundary

/--
info: Obelisk.Games.cocycle_iff_coboundary {S β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table S β) :
  (∀ (i j k : S), Obelisk.Games.cob A i j k = 0) ↔ ∃ (r : S → β), ∀ (i j : S), A i j = -(r j - r i)
-/
#guard_msgs in
#check Obelisk.Games.cocycle_iff_coboundary

/--
info: 'Obelisk.Games.potential_zeroSum_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.potential_zeroSum_gradient

/--
info: Obelisk.Games.potential_zeroSum_gradient {S β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table S β) (h : Obelisk.Games.ZeroSum A) :
  (∃ (P : Obelisk.Games.Table S β), Obelisk.Games.IsPotential A (Obelisk.Games.opp A) P) ↔ Obelisk.Games.Gradient A
-/
#guard_msgs in
#check Obelisk.Games.potential_zeroSum_gradient

/--
info: def Obelisk.Games.rps : Fin 3 → Fin 3 → Int :=
fun (i j : Fin 3) => if j = i + 1 then -1 else if i = j + 1 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Games.rps

/--
info: 'Obelisk.Games.rps_zeroSum' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.rps_zeroSum

/--
info: Obelisk.Games.rps_zeroSum : Obelisk.Games.ZeroSum Obelisk.Games.rps
-/
#guard_msgs in
#check Obelisk.Games.rps_zeroSum

/--
info: 'Obelisk.Games.rps_triangle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.rps_triangle

/--
info: Obelisk.Games.rps_triangle : Obelisk.Games.triangle Obelisk.Games.rps 0 1 2 = -3
-/
#guard_msgs in
#check Obelisk.Games.rps_triangle

/--
info: 'Obelisk.Games.rps_not_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rps_not_gradient

/--
info: Obelisk.Games.rps_not_gradient : ¬Obelisk.Games.Gradient Obelisk.Games.rps
-/
#guard_msgs in
#check Obelisk.Games.rps_not_gradient

/--
info: 'Obelisk.Games.two_strategies_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.two_strategies_gradient

/--
info: Obelisk.Games.two_strategies_gradient {β : Type} [Lean.Grind.CommRing β] [Lean.Grind.NoNatZeroDivisors β]
  (A : Obelisk.Games.Table Bool β) (h : Obelisk.Games.ZeroSum A) : Obelisk.Games.Gradient A
-/
#guard_msgs in
#check Obelisk.Games.two_strategies_gradient
