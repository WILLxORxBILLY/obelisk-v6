import ObeliskV6.Analysis.Games.Kelly

/-! # Guard entries for `ObeliskV6.Analysis.Games.Kelly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.Kelly — `ObeliskV6/Analysis/Games/Kelly.lean` -/

/--
info: def ObeliskV6.Analysis.Games.growth.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) => ∑ i : ι, p i * Real.log (b i * o i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.growth

/--
info: 'ObeliskV6.Analysis.Games.growth_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.growth_gap

/--
info: ObeliskV6.Analysis.Games.growth_gap.{u_1} {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) :
  ObeliskV6.Analysis.Games.growth p o p - ObeliskV6.Analysis.Games.growth p o b =
    ObeliskV6.Analysis.Information.Shannon.relEnt p b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.growth_gap

/--
info: 'ObeliskV6.Analysis.Games.kelly_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.kelly_optimal

/--
info: ObeliskV6.Analysis.Games.kelly_optimal.{u_1} {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) (hps : ∑ i : ι, p i = 1) (hbs : ∑ i : ι, b i = 1) :
  ObeliskV6.Analysis.Games.growth p o b ≤ ObeliskV6.Analysis.Games.growth p o p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.kelly_optimal

/--
info: 'ObeliskV6.Analysis.Games.kelly_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.kelly_unique

/--
info: ObeliskV6.Analysis.Games.kelly_unique.{u_1} {ι : Type u_1} [Fintype ι] (p o b : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) (hb : ∀ (i : ι), 0 < b i) (hps : ∑ i : ι, p i = 1) (hbs : ∑ i : ι, b i = 1) :
  ObeliskV6.Analysis.Games.growth p o b = ObeliskV6.Analysis.Games.growth p o p ↔ b = p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.kelly_unique

/--
info: def ObeliskV6.Analysis.Games.informedGrowth.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → (I → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) (o : I → ℝ) =>
  ∑ z : I × J, P z * Real.log (P z / ObeliskV6.Analysis.Information.Shannon.colTot P z.2 * o z.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.informedGrowth

/--
info: 'ObeliskV6.Analysis.Games.sideInfo_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.sideInfo_gain

/--
info: ObeliskV6.Analysis.Games.sideInfo_gain.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ)
  (o : I → ℝ) (hP : ∀ (z : I × J), 0 < P z) (ho : ∀ (i : I), 0 < o i)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ObeliskV6.Analysis.Games.informedGrowth P o -
      ObeliskV6.Analysis.Games.growth (ObeliskV6.Analysis.Information.Shannon.rowTot P) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot P) =
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.sideInfo_gain
