import ObeliskV6.Bridges.SeamClasses

/-! # Guard entries for `ObeliskV6.Bridges.SeamClasses`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SeamClasses — `core/ObeliskV6/Bridges/SeamClasses.lean` -/

/--
info: def ObeliskV6.Bridges.SeamClasses.δ : {V : Nat} → (Fin V → Bool) → Fin V × Fin V → Bool :=
fun {V : Nat} (g : Fin V → Bool) (e : Fin V × Fin V) => g e.fst ^^ g e.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.δ

/--
info: structure ObeliskV6.Bridges.SeamClasses.Label (V : Nat) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.SeamClasses.Label.z₀ : Fin V × Fin V → Bool
  ObeliskV6.Bridges.SeamClasses.Label.z₁ : Fin V × Fin V → Bool
constructor:
  ObeliskV6.Bridges.SeamClasses.Label.mk {V : Nat} (z₀ z₁ : Fin V × Fin V → Bool) :
    ObeliskV6.Bridges.SeamClasses.Label V
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.Label

/--
info: def ObeliskV6.Bridges.SeamClasses.gauge : {V : Nat} →
  (Fin V → Bool) → ObeliskV6.Bridges.SeamClasses.Label V → ObeliskV6.Bridges.SeamClasses.Label V :=
fun {V : Nat} (g : Fin V → Bool) (L : ObeliskV6.Bridges.SeamClasses.Label V) =>
  { z₀ := fun (e : Fin V × Fin V) => L.z₀ e ^^ ObeliskV6.Bridges.SeamClasses.δ g e,
    z₁ := fun (e : Fin V × Fin V) => L.z₁ e ^^ ObeliskV6.Bridges.SeamClasses.δ g e }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.gauge

/--
info: def ObeliskV6.Bridges.SeamClasses.T : {V : Nat} →
  ObeliskV6.Bridges.SeamClasses.Label V → ObeliskV6.Bridges.SeamClasses.Label V :=
fun {V : Nat} (L : ObeliskV6.Bridges.SeamClasses.Label V) => { z₀ := L.z₁, z₁ := L.z₀ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.T

/--
info: def ObeliskV6.Bridges.SeamClasses.d : {V : Nat} → ObeliskV6.Bridges.SeamClasses.Label V → Fin V × Fin V → Bool :=
fun {V : Nat} (L : ObeliskV6.Bridges.SeamClasses.Label V) (e : Fin V × Fin V) => L.z₀ e ^^ L.z₁ e
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.d

/--
info: 'ObeliskV6.Bridges.SeamClasses.d_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.d_invariant

/--
info: ObeliskV6.Bridges.SeamClasses.d_invariant {V : Nat} (g : Fin V → Bool) (L : ObeliskV6.Bridges.SeamClasses.Label V)
  (e : Fin V × Fin V) :
  ObeliskV6.Bridges.SeamClasses.d (ObeliskV6.Bridges.SeamClasses.gauge g L) e = ObeliskV6.Bridges.SeamClasses.d L e
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.d_invariant

/--
info: 'ObeliskV6.Bridges.SeamClasses.T_action' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.T_action

/--
info: ObeliskV6.Bridges.SeamClasses.T_action {V : Nat} (L : ObeliskV6.Bridges.SeamClasses.Label V) (e : Fin V × Fin V) :
  (ObeliskV6.Bridges.SeamClasses.T L).z₀ e = (L.z₀ e ^^ ObeliskV6.Bridges.SeamClasses.d L e) ∧
    ObeliskV6.Bridges.SeamClasses.d (ObeliskV6.Bridges.SeamClasses.T L) e = ObeliskV6.Bridges.SeamClasses.d L e
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.T_action

/--
info: 'ObeliskV6.Bridges.SeamClasses.compensated_fixes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.compensated_fixes

/--
info: ObeliskV6.Bridges.SeamClasses.compensated_fixes {V : Nat} (g : Fin V → Bool) (L : ObeliskV6.Bridges.SeamClasses.Label V)
  (hg : ∀ (e : Fin V × Fin V), ObeliskV6.Bridges.SeamClasses.δ g e = ObeliskV6.Bridges.SeamClasses.d L e)
  (e : Fin V × Fin V) :
  (ObeliskV6.Bridges.SeamClasses.gauge g (ObeliskV6.Bridges.SeamClasses.T L)).z₀ e = L.z₀ e ∧
    (ObeliskV6.Bridges.SeamClasses.gauge g (ObeliskV6.Bridges.SeamClasses.T L)).z₁ e = L.z₁ e
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.compensated_fixes

/--
info: def ObeliskV6.Bridges.SeamClasses.deg : {V : Nat} → List (Fin V × Fin V) → Fin V → Nat :=
fun {V : Nat} (E : List (Fin V × Fin V)) (v : Fin V) =>
  (List.map (fun (e : Fin V × Fin V) => (if e.fst = v then 1 else 0) + if e.snd = v then 1 else 0) E).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.SeamClasses.deg

/--
info: 'ObeliskV6.Bridges.SeamClasses.coboundary_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.coboundary_count

/--
info: ObeliskV6.Bridges.SeamClasses.coboundary_count {V : Nat} (g : Fin V → Bool) (E : List (Fin V × Fin V)) :
  (List.map (fun (e : Fin V × Fin V) => if ObeliskV6.Bridges.SeamClasses.δ g e = true then 1 else 0) E).sum % 2 =
    (List.map (fun (e : Fin V × Fin V) => (if g e.fst = true then 1 else 0) + if g e.snd = true then 1 else 0) E).sum %
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.coboundary_count

/--
info: 'ObeliskV6.Bridges.SeamClasses.handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.handshake

/--
info: ObeliskV6.Bridges.SeamClasses.handshake {V : Nat} (g : Fin V → Bool) (E : List (Fin V × Fin V)) :
  (List.map (fun (e : Fin V × Fin V) => (if g e.fst = true then 1 else 0) + if g e.snd = true then 1 else 0) E).sum =
    (List.map (fun (v : Fin V) => (if g v = true then 1 else 0) * ObeliskV6.Bridges.SeamClasses.deg E v)
        (List.finRange V)).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.handshake

/--
info: 'ObeliskV6.Bridges.SeamClasses.eulerian_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.eulerian_even

/--
info: ObeliskV6.Bridges.SeamClasses.eulerian_even {V : Nat} (E : List (Fin V × Fin V))
  (heven : ∀ (v : Fin V), ObeliskV6.Bridges.SeamClasses.deg E v % 2 = 0) (g : Fin V → Bool) :
  (List.map (fun (e : Fin V × Fin V) => if ObeliskV6.Bridges.SeamClasses.δ g e = true then 1 else 0) E).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.eulerian_even

/--
info: 'ObeliskV6.Bridges.SeamClasses.odd_parity_obstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.odd_parity_obstructs

/--
info: ObeliskV6.Bridges.SeamClasses.odd_parity_obstructs {V : Nat} (E : List (Fin V × Fin V))
  (heven : ∀ (v : Fin V), ObeliskV6.Bridges.SeamClasses.deg E v % 2 = 0) (L : ObeliskV6.Bridges.SeamClasses.Label V)
  (hodd :
    (List.map (fun (e : Fin V × Fin V) => if ObeliskV6.Bridges.SeamClasses.d L e = true then 1 else 0) E).sum % 2 = 1) :
  ¬∃ (g : Fin V → Bool),
      ∀ (e : Fin V × Fin V), ObeliskV6.Bridges.SeamClasses.δ g e = ObeliskV6.Bridges.SeamClasses.d L e
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.odd_parity_obstructs

/--
info: 'ObeliskV6.Bridges.SeamClasses.realisation' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.realisation

/--
info: ObeliskV6.Bridges.SeamClasses.realisation {V : Nat} (θ : Fin V × Fin V → Bool) (e : Fin V × Fin V) :
  ObeliskV6.Bridges.SeamClasses.d { z₀ := θ, z₁ := θ } e = false ∧ { z₀ := θ, z₁ := θ }.z₀ e = θ e
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.realisation

/--
info: 'ObeliskV6.Bridges.SeamClasses.delta_prefix_eq_seam' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SeamClasses.delta_prefix_eq_seam

/--
info: ObeliskV6.Bridges.SeamClasses.delta_prefix_eq_seam {V : Nat} (X : Nat → Bool) (i : Nat) (hi : i < V) (hi1 : i + 1 < V) :
  ObeliskV6.Bridges.SeamClasses.δ (fun (v : Fin V) => ObeliskV6.Bridges.KramersWannierSeams.Z X (↑v : Nat))
      (⟨i, hi⟩, ⟨i + 1, hi1⟩) =
    X i
-/
#guard_msgs in
#check ObeliskV6.Bridges.SeamClasses.delta_prefix_eq_seam
