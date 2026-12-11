import ObeliskV6.Bridges.OddSector

/-! # Guard entries for `ObeliskV6.Bridges.OddSector`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.OddSector — `core/ObeliskV6/Bridges/OddSector.lean` -/

/--
info: def ObeliskV6.Bridges.OddSector.meet : {α : Type} →
  [BEq α] → ObeliskV6.Cited.FusionExtensions.TYGroupData α → α → List α :=
fun {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (g : α) =>
  List.filter (fun (h : α) => (T.conjH g).contains h) T.Hl
-/
#guard_msgs in
#print ObeliskV6.Bridges.OddSector.meet

/--
info: def ObeliskV6.Bridges.OddSector.twist : {α : Type} →
  ObeliskV6.Cited.FusionExtensions.TYGroupData α → (α → α → α → α → Nat) → (α → α → α → Nat) → α → α → α → α → Nat :=
fun {α : Type} (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α) (Ω : α → α → α → α → Nat) (ψ : α → α → α → Nat)
    (g a b c : α) =>
  Ω g a b c + Ω a g b c + Ω a b g c + Ω a b c g + ψ a b c + ψ (T.conj g a) (T.conj g b) (T.conj g c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.OddSector.twist

/--
info: 'ObeliskV6.Bridges.OddSector.conditions_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.conditions_meet

/--
info: ObeliskV6.Bridges.OddSector.conditions_meet {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α)
  [LawfulBEq α] (h : T.conditions = true) (g : α) (hg : g ∈ T.odds) : ObeliskV6.Bridges.OddSector.meet T g = [T.one]
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.conditions_meet

/--
info: 'ObeliskV6.Bridges.OddSector.meet_obstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.meet_obstructs

/--
info: ObeliskV6.Bridges.OddSector.meet_obstructs {α : Type} [BEq α] (T : ObeliskV6.Cited.FusionExtensions.TYGroupData α)
  [LawfulBEq α] (g : α) (hg : g ∈ T.odds) (hm : ObeliskV6.Bridges.OddSector.meet T g ≠ [T.one]) : T.conditions = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.meet_obstructs

/--
info: 'ObeliskV6.Bridges.OddSector.mirror_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.mirror_meet

/--
info: ObeliskV6.Bridges.OddSector.mirror_meet (g : ObeliskV6.Bridges.MirrorExtension.D)
  (hg : g ∈ ObeliskV6.Bridges.MirrorTwoCategory.d8X.odds) :
  ObeliskV6.Bridges.OddSector.meet ObeliskV6.Bridges.MirrorTwoCategory.d8X g =
    [ObeliskV6.Bridges.MirrorTwoCategory.d8X.one]
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.mirror_meet

/--
info: def ObeliskV6.Bridges.OddSector.swapT : ObeliskV6.Cited.FusionExtensions.TYGroupData
  ObeliskV6.Bridges.SwapExtension.Gt :=
{ elts := List.finRange 32, mul := ObeliskV6.Bridges.SwapExtension.tmul, inv := ObeliskV6.Bridges.SwapExtension.tinv,
  one := ObeliskV6.Bridges.SwapExtension.tone,
  odd := fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => decide (16 ≤ (↑u : Nat)),
  inH := ObeliskV6.Bridges.SwapExtension.inH,
  pi := fun (u v w z : ObeliskV6.Bridges.SwapExtension.Gt) =>
    (↑(ObeliskV6.Bridges.OmegaExtension.Omega u v w z) : Int) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.OddSector.swapT

/--
info: 'ObeliskV6.Bridges.OddSector.s_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.s_odd

/--
info: ObeliskV6.Bridges.OddSector.s_odd : ObeliskV6.Bridges.SwapExtension.s ∈ ObeliskV6.Bridges.OddSector.swapT.odds
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.s_odd

/--
info: 'ObeliskV6.Bridges.OddSector.swap_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.swap_meet

/--
info: ObeliskV6.Bridges.OddSector.swap_meet :
  List.map (fun (x : ObeliskV6.Bridges.SwapExtension.Gt) => (↑x : Nat))
      (ObeliskV6.Bridges.OddSector.meet ObeliskV6.Bridges.OddSector.swapT ObeliskV6.Bridges.SwapExtension.s) =
    [0, 4, 8, 12]
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.swap_meet

/--
info: 'ObeliskV6.Bridges.OddSector.swap_meet_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.swap_meet_four

/--
info: ObeliskV6.Bridges.OddSector.swap_meet_four :
  (ObeliskV6.Bridges.OddSector.swapT.odds.all fun (g : ObeliskV6.Bridges.SwapExtension.Gt) =>
      (ObeliskV6.Bridges.OddSector.meet ObeliskV6.Bridges.OddSector.swapT g).length == 4) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.swap_meet_four

/--
info: 'ObeliskV6.Bridges.OddSector.swap_not_ty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.swap_not_ty

/--
info: ObeliskV6.Bridges.OddSector.swap_not_ty : ObeliskV6.Bridges.OddSector.swapT.conditions = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.swap_not_ty

/--
info: 'ObeliskV6.Bridges.OddSector.swap_twist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.swap_twist

/--
info: ObeliskV6.Bridges.OddSector.swap_twist (k : Fin 2) (a b c : ObeliskV6.Bridges.SwapTwist.NG) :
  ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) a b c =
    ObeliskV6.Bridges.OddSector.twist ObeliskV6.Bridges.OddSector.swapT (ObeliskV6.Bridges.SwapTwist.Om (↑k : Nat))
        ObeliskV6.Bridges.SwapTwist.psi ObeliskV6.Bridges.SwapExtension.s (ObeliskV6.Bridges.SwapTwist.ιt a)
        (ObeliskV6.Bridges.SwapTwist.ιt b) (ObeliskV6.Bridges.SwapTwist.ιt c) %
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.swap_twist

/--
info: 'ObeliskV6.Bridges.OddSector.meet_to_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OddSector.meet_to_mirror

/--
info: ObeliskV6.Bridges.OddSector.meet_to_mirror :
  ((ObeliskV6.Bridges.OddSector.meet ObeliskV6.Bridges.OddSector.swapT ObeliskV6.Bridges.SwapExtension.s).all
        fun (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
        ObeliskV6.Bridges.SwapExtension.toD u == ObeliskV6.Bridges.MirrorExtension.one) =
      true ∧
    ObeliskV6.Bridges.SwapExtension.toD ObeliskV6.Bridges.SwapExtension.s = ObeliskV6.Bridges.MirrorExtension.mirror ∧
      ObeliskV6.Bridges.OddSector.meet ObeliskV6.Bridges.MirrorTwoCategory.d8X
          ObeliskV6.Bridges.MirrorExtension.mirror =
        [ObeliskV6.Bridges.MirrorExtension.one]
-/
#guard_msgs in
#check ObeliskV6.Bridges.OddSector.meet_to_mirror
