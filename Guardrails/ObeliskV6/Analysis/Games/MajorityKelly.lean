import ObeliskV6.Analysis.Games.MajorityKelly

/-! # Guard entries for `ObeliskV6.Analysis.Games.MajorityKelly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.MajorityKelly — `ObeliskV6/Analysis/Games/MajorityKelly.lean` -/

/--
info: 'ObeliskV6.Analysis.Games.evenLaw_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.evenLaw_two

/--
info: ObeliskV6.Analysis.Games.evenLaw_two : ObeliskV6.Analysis.Games.evenLaw = fun (x : Fin 2) => 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.evenLaw_two

/--
info: 'ObeliskV6.Analysis.Games.twoLaw_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.twoLaw_pos

/--
info: ObeliskV6.Analysis.Games.twoLaw_pos (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (i : Fin 2) :
  0 < ObeliskV6.Analysis.Games.twoLaw m i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.twoLaw_pos

/--
info: 'ObeliskV6.Analysis.Games.majority_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.majority_credit

/--
info: ObeliskV6.Analysis.Games.majority_credit (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (o : Fin 2 → ℝ)
  (ho : ∀ (i : Fin 2), 0 < o i) :
  ObeliskV6.Analysis.Games.credit (ObeliskV6.Analysis.Games.twoLaw m) o (ObeliskV6.Analysis.Games.twoLaw m) =
    ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Games.twoLaw m) ObeliskV6.Analysis.Games.evenLaw
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.majority_credit

/--
info: 'ObeliskV6.Analysis.Games.majority_credit_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.majority_credit_zero_iff

/--
info: ObeliskV6.Analysis.Games.majority_credit_zero_iff (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (o : Fin 2 → ℝ)
  (ho : ∀ (i : Fin 2), 0 < o i) :
  ObeliskV6.Analysis.Games.credit (ObeliskV6.Analysis.Games.twoLaw m) o (ObeliskV6.Analysis.Games.twoLaw m) = 0 ↔
    m = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.majority_credit_zero_iff

/--
info: 'ObeliskV6.Analysis.Games.collision_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.collision_half_iff

/--
info: ObeliskV6.Analysis.Games.collision_half_iff (m : ℝ) : m * m + (1 - m) * (1 - m) = 1 / 2 ↔ m = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.collision_half_iff
