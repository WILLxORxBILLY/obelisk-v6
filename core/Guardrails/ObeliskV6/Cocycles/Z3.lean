import ObeliskV6.Cocycles.Z3

/-! # Guard entries for `ObeliskV6.Cocycles.Z3`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cocycles: Lemma 0, the `ℤ/3` case — `ObeliskV6/Cocycles/Z3.lean` -/

/--
info: 'ObeliskV6.Cocycles.Z3.loop_explicit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.loop_explicit

/--
info: ObeliskV6.Cocycles.Z3.loop_explicit (f : Fin 3 → Fin 3 → Fin 3 → Int) (a c : Fin 3) :
  ObeliskV6.Cocycles.loop f a c = f a 0 c + f a 1 c + f a 2 c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.loop_explicit

/--
info: 'ObeliskV6.Cocycles.Z3.not_coboundary_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.not_coboundary_at

/--
info: ObeliskV6.Cocycles.Z3.not_coboundary_at (a c : Fin 3) (hac : (↑(↑a : Nat) : Int) * (↑(↑c : Nat) : Int) % 3 ≠ 0) :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (b : Fin 3), (ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.not_coboundary_at

/--
info: 'ObeliskV6.Cocycles.Z3.not_coboundary_QZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.not_coboundary_QZ

/--
info: ObeliskV6.Cocycles.Z3.not_coboundary_QZ :
  ¬∃ (β : Fin 3 → Fin 3 → Rat),
      ∀ (a b c : Fin 3),
        ∃ (z : Int), (↑(ObeliskV6.Cocycles.Cyclic.h a b c) : Rat) / 3 - ObeliskV6.Cocycles.cob β a b c = (↑z : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.not_coboundary_QZ

/--
info: def ObeliskV6.Cocycles.Z3.relabel : Fin 3 → (Fin 3 → Fin 3 → Fin 3 → Int) → Fin 3 → Fin 3 → Fin 3 → Int :=
fun (k : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → Int) (a b c : Fin 3) => f (k * a) (k * b) (k * c)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z3.relabel

/--
info: 'ObeliskV6.Cocycles.Z3.three_dvd_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: ObeliskV6.Cocycles.Z3.three_dvd_loop (g : Fin 3 → Fin 3 → Fin 3 → Int) (β : Fin 3 → Fin 3 → Int) (a c : Fin 3)
  (hβ : ∀ (b : Fin 3), (g a b c - ObeliskV6.Cocycles.cob β a b c) % 3 = 0) : 3 ∣ ObeliskV6.Cocycles.loop g a c
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.three_dvd_loop

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_relabelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_relabelling (k : Fin 3) (hk : k ≠ 0) :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Z3.relabel k ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c -
              ObeliskV6.Cocycles.cob β a b c) %
            3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_relabelling

/--
info: 'ObeliskV6.Cocycles.Z3.mirror_not_cohomologous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z3.mirror_not_cohomologous

/--
info: ObeliskV6.Cocycles.Z3.mirror_not_cohomologous :
  ¬∃ (β : Fin 3 → Fin 3 → Int),
      ∀ (a b c : Fin 3),
        (ObeliskV6.Cocycles.Cyclic.h a b c - -ObeliskV6.Cocycles.Cyclic.h a b c - ObeliskV6.Cocycles.cob β a b c) % 3 =
          0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z3.mirror_not_cohomologous
