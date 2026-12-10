import ObeliskV6.Analysis.Games.Credit

/-! # Guard entries for `ObeliskV6.Analysis.Games.Credit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.Credit — `ObeliskV6/Analysis/Games/Credit.lean` -/

/--
info: def ObeliskV6.Analysis.Games.evenLaw.{u_1} : {ι : Type u_1} → [Fintype ι] → ι → ℝ :=
fun {ι : Type u_1} [Fintype ι] (x : ι) => 1 / (↑(Fintype.card ι) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.evenLaw

/--
info: 'ObeliskV6.Analysis.Games.evenLaw_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.evenLaw_pos

/--
info: ObeliskV6.Analysis.Games.evenLaw_pos.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] (i : ι) :
  0 < ObeliskV6.Analysis.Games.evenLaw i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.evenLaw_pos

/--
info: 'ObeliskV6.Analysis.Games.evenLaw_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.evenLaw_sum

/--
info: ObeliskV6.Analysis.Games.evenLaw_sum.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] :
  ∑ i : ι, ObeliskV6.Analysis.Games.evenLaw i = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.evenLaw_sum

/--
info: def ObeliskV6.Analysis.Games.credit.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) =>
  ObeliskV6.Analysis.Games.growth p o b - ObeliskV6.Analysis.Games.growth p o ObeliskV6.Analysis.Games.evenLaw
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.credit

/--
info: 'ObeliskV6.Analysis.Games.credit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.credit_eq

/--
info: ObeliskV6.Analysis.Games.credit_eq.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] (p o b : ι → ℝ)
  (hp : ∀ (i : ι), 0 < p i) (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) :
  ObeliskV6.Analysis.Games.credit p o b =
    ObeliskV6.Analysis.Information.Shannon.relEnt p ObeliskV6.Analysis.Games.evenLaw -
      ObeliskV6.Analysis.Information.Shannon.relEnt p b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.credit_eq

/--
info: 'ObeliskV6.Analysis.Games.credit_uniform_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.credit_uniform_zero

/--
info: ObeliskV6.Analysis.Games.credit_uniform_zero.{u_1} {ι : Type u_1} [Fintype ι] (p o : ι → ℝ) :
  ObeliskV6.Analysis.Games.credit p o ObeliskV6.Analysis.Games.evenLaw = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.credit_uniform_zero

/--
info: 'ObeliskV6.Analysis.Games.credit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.credit_le

/--
info: ObeliskV6.Analysis.Games.credit_le.{u_1} {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) (hps : ∑ i : ι, p i = 1) (hbs : ∑ i : ι, b i = 1) :
  ObeliskV6.Analysis.Games.credit p o b ≤ ObeliskV6.Analysis.Games.credit p o p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.credit_le

/--
info: 'ObeliskV6.Analysis.Games.credit_eq_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.credit_eq_max_iff

/--
info: ObeliskV6.Analysis.Games.credit_eq_max_iff.{u_1} {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) (hps : ∑ i : ι, p i = 1) (hbs : ∑ i : ι, b i = 1) :
  ObeliskV6.Analysis.Games.credit p o b = ObeliskV6.Analysis.Games.credit p o p ↔ b = p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.credit_eq_max_iff

/--
info: 'ObeliskV6.Analysis.Games.credit_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.credit_pos_iff

/--
info: ObeliskV6.Analysis.Games.credit_pos_iff.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] (p o b : ι → ℝ)
  (hp : ∀ (i : ι), 0 < p i) (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) :
  0 < ObeliskV6.Analysis.Games.credit p o b ↔
    ObeliskV6.Analysis.Information.Shannon.relEnt p b <
      ObeliskV6.Analysis.Information.Shannon.relEnt p ObeliskV6.Analysis.Games.evenLaw
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.credit_pos_iff
