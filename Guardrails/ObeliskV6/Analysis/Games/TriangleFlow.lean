import ObeliskV6.Analysis.Games.TriangleFlow

/-! # Guard entries for `ObeliskV6.Analysis.Games.TriangleFlow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.TriangleFlow — `ObeliskV6/Analysis/Games/TriangleFlow.lean` -/

/--
info: def ObeliskV6.Analysis.Games.cyc3 : Fin 3 → Fin 3 → ℝ :=
fun (i j : Fin 3) => if j = i + 1 then 1 else if i = j + 1 then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.cyc3

/--
info: def ObeliskV6.Analysis.Games.triangleTable : ℝ → Fin 3 → Fin 3 → ℝ :=
fun (w : ℝ) (i j : Fin 3) => w * ObeliskV6.Analysis.Games.cyc3 i j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.triangleTable

/--
info: 'ObeliskV6.Analysis.Games.triangleTable_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.triangleTable_zeroSum

/--
info: ObeliskV6.Analysis.Games.triangleTable_zeroSum (w : ℝ) :
  ObeliskV6.Analysis.Games.ZeroSum (ObeliskV6.Analysis.Games.triangleTable w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.triangleTable_zeroSum

/--
info: 'ObeliskV6.Analysis.Games.uniform_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.uniform_rest

/--
info: ObeliskV6.Analysis.Games.uniform_rest (w : ℝ) (i : Fin 3) :
  ObeliskV6.Analysis.Games.payoff (ObeliskV6.Analysis.Games.triangleTable w) (fun (x : Fin 3) => 1 / 3) i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.uniform_rest

/--
info: 'ObeliskV6.Analysis.Games.triangle_relEnt_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.triangle_relEnt_const

/--
info: ObeliskV6.Analysis.Games.triangle_relEnt_const (w : ℝ) (x : ℝ → Fin 3 → ℝ) (hx : ∀ (t : ℝ) (i : Fin 3), 0 < x t i)
  (hflow :
    ∀ (t : ℝ) (i : Fin 3),
      HasDerivAt (fun (s : ℝ) => x s i)
        (x t i *
          (ObeliskV6.Analysis.Games.payoff (ObeliskV6.Analysis.Games.triangleTable w) (x t) i -
            ObeliskV6.Analysis.Games.meanPayoff (ObeliskV6.Analysis.Games.triangleTable w) (x t)))
        t)
  (s t : ℝ) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (fun (x : Fin 3) => 1 / 3) (x s) =
    ObeliskV6.Analysis.Information.Shannon.relEnt (fun (x : Fin 3) => 1 / 3) (x t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.triangle_relEnt_const

/--
info: 'ObeliskV6.Analysis.Games.star_still' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.star_still

/--
info: ObeliskV6.Analysis.Games.star_still (x : Fin 3 → ℝ) (i : Fin 3) :
  x i *
      (ObeliskV6.Analysis.Games.payoff (ObeliskV6.Analysis.Games.triangleTable 0) x i -
        ObeliskV6.Analysis.Games.meanPayoff (ObeliskV6.Analysis.Games.triangleTable 0) x) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.star_still
