import ObeliskV6.Analysis.Games.PortKelly

/-! # Guard entries for `ObeliskV6.Analysis.Games.PortKelly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.PortKelly — `ObeliskV6/Analysis/Games/PortKelly.lean` -/

/--
info: def ObeliskV6.Analysis.Games.knownGrowth.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p o : ι → ℝ) => ∑ i : ι, p i * Real.log (o i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.knownGrowth

/--
info: 'ObeliskV6.Analysis.Games.known_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.known_gain

/--
info: ObeliskV6.Analysis.Games.known_gain.{u_1} {ι : Type u_1} [Fintype ι] (p o : ι → ℝ) (hp : ∀ (i : ι), 0 < p i)
  (ho : ∀ (i : ι), 0 < o i) :
  ObeliskV6.Analysis.Games.knownGrowth p o - ObeliskV6.Analysis.Games.growth p o p =
    ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.known_gain

/--
info: def ObeliskV6.Analysis.Games.portLaw : ℝ → Fin 2 → ℝ :=
fun (s : ℝ) (i : Fin 2) => if i = 0 then s else 1 - s
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.portLaw

/--
info: 'ObeliskV6.Analysis.Games.shared_port_worth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.shared_port_worth

/--
info: ObeliskV6.Analysis.Games.shared_port_worth (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (o : Fin 2 → ℝ)
  (ho : ∀ (i : Fin 2), 0 < o i) :
  ObeliskV6.Analysis.Games.knownGrowth (ObeliskV6.Analysis.Games.portLaw s) o -
      ObeliskV6.Analysis.Games.growth (ObeliskV6.Analysis.Games.portLaw s) o (ObeliskV6.Analysis.Games.portLaw s) =
    s.negMulLog + (1 - s).negMulLog
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.shared_port_worth

/--
info: 'ObeliskV6.Analysis.Games.shared_port_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.shared_port_half

/--
info: ObeliskV6.Analysis.Games.shared_port_half (o : Fin 2 → ℝ) (ho : ∀ (i : Fin 2), 0 < o i) :
  ObeliskV6.Analysis.Games.knownGrowth (ObeliskV6.Analysis.Games.portLaw (1 / 2)) o -
      ObeliskV6.Analysis.Games.growth (ObeliskV6.Analysis.Games.portLaw (1 / 2)) o
        (ObeliskV6.Analysis.Games.portLaw (1 / 2)) =
    Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.shared_port_half

/--
info: 'ObeliskV6.Analysis.Games.independent_worth_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.independent_worth_zero

/--
info: ObeliskV6.Analysis.Games.independent_worth_zero.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  (P : I × J → ℝ) (o : I → ℝ) (hP : ∀ (z : I × J), 0 < P z) (ho : ∀ (i : I), 0 < o i)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P = 1) (a : I → ℝ) (b : J → ℝ)
  (hprod : ∀ (z : I × J), P z = a z.1 * b z.2) :
  ObeliskV6.Analysis.Games.informedGrowth P o -
      ObeliskV6.Analysis.Games.growth (ObeliskV6.Analysis.Information.Shannon.rowTot P) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot P) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.independent_worth_zero
