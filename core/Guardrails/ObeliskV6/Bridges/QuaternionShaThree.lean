import ObeliskV6.Bridges.QuaternionShaThree

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionShaThree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionShaThree — `core/ObeliskV6/Bridges/QuaternionShaThree.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionShaThree.G : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.G

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.gm : ObeliskV6.Bridges.QuaternionShaThree.G →
  ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G :=
fun (g h : ObeliskV6.Bridges.QuaternionShaThree.G) =>
  ⟨8 * (((↑g : Nat) / 8 + (↑h : Nat) / 8) % 2) +
      (↑(ObeliskV6.Bridges.QuaternionClass.mul ⟨(↑g : Nat) % 8, ⋯⟩ ⟨(↑h : Nat) % 8, ⋯⟩) : Nat),
    ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.gm

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.X : ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => ObeliskV6.Bridges.QuaternionClass.x ⟨(↑g : Nat) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.X

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.Y : ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => ObeliskV6.Bridges.QuaternionClass.y ⟨(↑g : Nat) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.Y

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.A : ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => (↑g : Nat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.A

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.homs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.homs

/--
info: ObeliskV6.Bridges.QuaternionShaThree.homs (g h : ObeliskV6.Bridges.QuaternionShaThree.G) :
  ObeliskV6.Bridges.QuaternionShaThree.X (ObeliskV6.Bridges.QuaternionShaThree.gm g h) =
      (ObeliskV6.Bridges.QuaternionShaThree.X g + ObeliskV6.Bridges.QuaternionShaThree.X h) % 2 ∧
    ObeliskV6.Bridges.QuaternionShaThree.Y (ObeliskV6.Bridges.QuaternionShaThree.gm g h) =
        (ObeliskV6.Bridges.QuaternionShaThree.Y g + ObeliskV6.Bridges.QuaternionShaThree.Y h) % 2 ∧
      ObeliskV6.Bridges.QuaternionShaThree.A (ObeliskV6.Bridges.QuaternionShaThree.gm g h) =
        (ObeliskV6.Bridges.QuaternionShaThree.A g + ObeliskV6.Bridges.QuaternionShaThree.A h) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.homs

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.bits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.bits

/--
info: ObeliskV6.Bridges.QuaternionShaThree.bits (g : ObeliskV6.Bridges.QuaternionShaThree.G) :
  ObeliskV6.Bridges.QuaternionShaThree.X g ≤ 1 ∧
    ObeliskV6.Bridges.QuaternionShaThree.Y g ≤ 1 ∧ ObeliskV6.Bridges.QuaternionShaThree.A g ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.bits

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cup3 : (ObeliskV6.Bridges.QuaternionShaThree.G → Nat) →
  (ObeliskV6.Bridges.QuaternionShaThree.G → Nat) →
    (ObeliskV6.Bridges.QuaternionShaThree.G → Nat) →
      ObeliskV6.Bridges.QuaternionShaThree.G →
        ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
fun (f₁ f₂ f₃ : ObeliskV6.Bridges.QuaternionShaThree.G → Nat) (g h k : ObeliskV6.Bridges.QuaternionShaThree.G) =>
  f₁ g * f₂ h * f₃ k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cup3

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cxxy : ObeliskV6.Bridges.QuaternionShaThree.G →
  ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
ObeliskV6.Bridges.QuaternionShaThree.cup3 ObeliskV6.Bridges.QuaternionShaThree.X ObeliskV6.Bridges.QuaternionShaThree.X
  ObeliskV6.Bridges.QuaternionShaThree.Y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cxxy

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cxaa : ObeliskV6.Bridges.QuaternionShaThree.G →
  ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
ObeliskV6.Bridges.QuaternionShaThree.cup3 ObeliskV6.Bridges.QuaternionShaThree.X ObeliskV6.Bridges.QuaternionShaThree.A
  ObeliskV6.Bridges.QuaternionShaThree.A
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cxaa

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cyaa : ObeliskV6.Bridges.QuaternionShaThree.G →
  ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
ObeliskV6.Bridges.QuaternionShaThree.cup3 ObeliskV6.Bridges.QuaternionShaThree.Y ObeliskV6.Bridges.QuaternionShaThree.A
  ObeliskV6.Bridges.QuaternionShaThree.A
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cyaa

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.cup3_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.cup3_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaThree.cup3_cocycle (f₁ f₂ f₃ : ObeliskV6.Bridges.QuaternionShaThree.G → Nat)
  (h₁ :
    ∀ (g h : ObeliskV6.Bridges.QuaternionShaThree.G),
      f₁ (ObeliskV6.Bridges.QuaternionShaThree.gm g h) = (f₁ g + f₁ h) % 2)
  (h₂ :
    ∀ (g h : ObeliskV6.Bridges.QuaternionShaThree.G),
      f₂ (ObeliskV6.Bridges.QuaternionShaThree.gm g h) = (f₂ g + f₂ h) % 2)
  (h₃ :
    ∀ (g h : ObeliskV6.Bridges.QuaternionShaThree.G),
      f₃ (ObeliskV6.Bridges.QuaternionShaThree.gm g h) = (f₃ g + f₃ h) % 2)
  (b₁ : ∀ (g : ObeliskV6.Bridges.QuaternionShaThree.G), f₁ g ≤ 1)
  (b₂ : ∀ (g : ObeliskV6.Bridges.QuaternionShaThree.G), f₂ g ≤ 1)
  (b₃ : ∀ (g : ObeliskV6.Bridges.QuaternionShaThree.G), f₃ g ≤ 1) (g h k l : ObeliskV6.Bridges.QuaternionShaThree.G) :
  (ObeliskV6.Bridges.QuaternionShaThree.cup3 f₁ f₂ f₃ h k l +
              ObeliskV6.Bridges.QuaternionShaThree.cup3 f₁ f₂ f₃ (ObeliskV6.Bridges.QuaternionShaThree.gm g h) k l +
            ObeliskV6.Bridges.QuaternionShaThree.cup3 f₁ f₂ f₃ g (ObeliskV6.Bridges.QuaternionShaThree.gm h k) l +
          ObeliskV6.Bridges.QuaternionShaThree.cup3 f₁ f₂ f₃ g h (ObeliskV6.Bridges.QuaternionShaThree.gm k l) +
        ObeliskV6.Bridges.QuaternionShaThree.cup3 f₁ f₂ f₃ g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.cup3_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.cocycles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.cocycles

/--
info: ObeliskV6.Bridges.QuaternionShaThree.cocycles (g h k l : ObeliskV6.Bridges.QuaternionShaThree.G) :
  (ObeliskV6.Bridges.QuaternionShaThree.cxxy h k l +
                ObeliskV6.Bridges.QuaternionShaThree.cxxy (ObeliskV6.Bridges.QuaternionShaThree.gm g h) k l +
              ObeliskV6.Bridges.QuaternionShaThree.cxxy g (ObeliskV6.Bridges.QuaternionShaThree.gm h k) l +
            ObeliskV6.Bridges.QuaternionShaThree.cxxy g h (ObeliskV6.Bridges.QuaternionShaThree.gm k l) +
          ObeliskV6.Bridges.QuaternionShaThree.cxxy g h k) %
        2 =
      0 ∧
    (ObeliskV6.Bridges.QuaternionShaThree.cxaa h k l +
                  ObeliskV6.Bridges.QuaternionShaThree.cxaa (ObeliskV6.Bridges.QuaternionShaThree.gm g h) k l +
                ObeliskV6.Bridges.QuaternionShaThree.cxaa g (ObeliskV6.Bridges.QuaternionShaThree.gm h k) l +
              ObeliskV6.Bridges.QuaternionShaThree.cxaa g h (ObeliskV6.Bridges.QuaternionShaThree.gm k l) +
            ObeliskV6.Bridges.QuaternionShaThree.cxaa g h k) %
          2 =
        0 ∧
      (ObeliskV6.Bridges.QuaternionShaThree.cyaa h k l +
                  ObeliskV6.Bridges.QuaternionShaThree.cyaa (ObeliskV6.Bridges.QuaternionShaThree.gm g h) k l +
                ObeliskV6.Bridges.QuaternionShaThree.cyaa g (ObeliskV6.Bridges.QuaternionShaThree.gm h k) l +
              ObeliskV6.Bridges.QuaternionShaThree.cyaa g h (ObeliskV6.Bridges.QuaternionShaThree.gm k l) +
            ObeliskV6.Bridges.QuaternionShaThree.cyaa g h k) %
          2 =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.cocycles

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.one : ObeliskV6.Bridges.QuaternionShaThree.G → Int :=
fun (x : ObeliskV6.Bridges.QuaternionShaThree.G) => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.one

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.comb : Nat →
  Nat →
    Nat →
      ObeliskV6.Bridges.QuaternionShaThree.G →
        ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Nat :=
fun (e₁ e₂ e₃ : Nat) (g h k : ObeliskV6.Bridges.QuaternionShaThree.G) =>
  e₁ * ObeliskV6.Bridges.QuaternionShaThree.cxxy g h k + e₂ * ObeliskV6.Bridges.QuaternionShaThree.cxaa g h k +
    e₃ * ObeliskV6.Bridges.QuaternionShaThree.cyaa g h k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.comb

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy : List
  (Int ×
    ObeliskV6.Bridges.QuaternionShaThree.G ×
      ObeliskV6.Bridges.QuaternionShaThree.G × ObeliskV6.Bridges.QuaternionShaThree.G) :=
[(1, 1, 1, 2), (1, 1, 2, 3), (-1, 2, 2, 2), (1, 2, 3, 3)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy_closed

/--
info: ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
        ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy_closed

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa : List
  (Int ×
    ObeliskV6.Bridges.QuaternionShaThree.G ×
      ObeliskV6.Bridges.QuaternionShaThree.G × ObeliskV6.Bridges.QuaternionShaThree.G) :=
[(1, 1, 2, 8), (1, 1, 3, 8), (1, 1, 6, 8), (-1, 1, 8, 2), (-1, 1, 8, 3), (-1, 1, 8, 6), (1, 1, 8, 9), (-1, 2, 1, 8),
  (1, 2, 8, 1), (1, 8, 1, 2), (1, 8, 1, 3), (1, 8, 1, 6), (-1, 8, 1, 8), (-1, 8, 2, 1), (1, 9, 8, 1)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa_closed

/--
info: ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
        ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa_closed

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa : List
  (Int ×
    ObeliskV6.Bridges.QuaternionShaThree.G ×
      ObeliskV6.Bridges.QuaternionShaThree.G × ObeliskV6.Bridges.QuaternionShaThree.G) :=
[(-1, 1, 1, 8), (1, 1, 2, 8), (1, 1, 3, 8), (1, 1, 6, 8), (1, 1, 8, 1), (-1, 1, 8, 2), (-1, 1, 8, 3), (-1, 1, 8, 6),
  (-1, 2, 1, 8), (1, 2, 2, 8), (1, 2, 8, 1), (1, 2, 8, 10), (-1, 8, 1, 1), (1, 8, 1, 2), (1, 8, 1, 3), (1, 8, 1, 6),
  (-1, 8, 2, 1), (1, 8, 10, 10)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa_closed

/--
info: ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
        ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa_closed

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.pairings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.pairings

/--
info: ObeliskV6.Bridges.QuaternionShaThree.pairings (e₁ e₂ e₃ : Fin 2) :
  ObeliskV6.Bridges.QuaternionClass.pair3
        (ObeliskV6.Bridges.QuaternionClass.half
          (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)))
        ObeliskV6.Bridges.QuaternionShaThree.cyc_xxy =
      (↑(↑e₁ : Nat) : Rat) / 2 ∧
    ObeliskV6.Bridges.QuaternionClass.pair3
          (ObeliskV6.Bridges.QuaternionClass.half
            (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)))
          ObeliskV6.Bridges.QuaternionShaThree.cyc_xaa =
        (↑(↑e₂ : Nat) : Rat) / 2 ∧
      ObeliskV6.Bridges.QuaternionClass.pair3
          (ObeliskV6.Bridges.QuaternionClass.half
            (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)))
          ObeliskV6.Bridges.QuaternionShaThree.cyc_yaa =
        (↑(↑e₃ : Nat) : Rat) / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.pairings

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.half_not_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.half_not_int

/--
info: ObeliskV6.Bridges.QuaternionShaThree.half_not_int (M : Int) : (↑1 : Rat) / 2 ≠ (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.half_not_int

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.independent

/--
info: ObeliskV6.Bridges.QuaternionShaThree.independent (e₁ e₂ e₃ : Fin 2)
  (hne : (↑e₁ : Nat) + (↑e₂ : Nat) + (↑e₃ : Nat) ≠ 0) :
  ¬∃ (η : ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionShaThree.G),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half
                (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)) g h k -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.independent

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.si : ObeliskV6.Bridges.QuaternionShaThree.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.si

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.sj : ObeliskV6.Bridges.QuaternionShaThree.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.sj

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.sk : ObeliskV6.Bridges.QuaternionShaThree.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionShaThree.G) => decide ((↑g : Nat) % 4 = 0) || decide ((↑g : Nat) % 4 = 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.sk

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.commuting_triples' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.commuting_triples

/--
info: ObeliskV6.Bridges.QuaternionShaThree.commuting_triples (g h k : ObeliskV6.Bridges.QuaternionShaThree.G) :
  ObeliskV6.Bridges.QuaternionShaThree.gm g h = ObeliskV6.Bridges.QuaternionShaThree.gm h g →
    ObeliskV6.Bridges.QuaternionShaThree.gm h k = ObeliskV6.Bridges.QuaternionShaThree.gm k h →
      ObeliskV6.Bridges.QuaternionShaThree.gm g k = ObeliskV6.Bridges.QuaternionShaThree.gm k g →
        (ObeliskV6.Bridges.QuaternionShaThree.si g && ObeliskV6.Bridges.QuaternionShaThree.si h &&
              ObeliskV6.Bridges.QuaternionShaThree.si k) =
            true ∨
          (ObeliskV6.Bridges.QuaternionShaThree.sj g && ObeliskV6.Bridges.QuaternionShaThree.sj h &&
                ObeliskV6.Bridges.QuaternionShaThree.sj k) =
              true ∨
            (ObeliskV6.Bridges.QuaternionShaThree.sk g && ObeliskV6.Bridges.QuaternionShaThree.sk h &&
                ObeliskV6.Bridges.QuaternionShaThree.sk k) =
              true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.commuting_triples

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xxy_i : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xxy_i

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_i' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_i

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_i :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxxy
      ObeliskV6.Bridges.QuaternionShaThree.si ObeliskV6.Bridges.QuaternionShaThree.t_xxy_i =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_i

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xxy_j : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xxy_j

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_j' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_j

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_j :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxxy
      ObeliskV6.Bridges.QuaternionShaThree.sj ObeliskV6.Bridges.QuaternionShaThree.t_xxy_j =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_j

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xxy_k : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 2];
          0 :: 0 :: 0 :: 2 :: y;
        have y := 0 :: 0 :: 0 :: 2 :: y;
        0 :: 0 :: 0 :: 2 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 2 :: y;
      0 :: 0 :: 0 :: 2 :: y;
    have y := 0 :: 0 :: 0 :: 2 :: y;
    0 :: 0 :: 0 :: 2 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 2 :: y;
        0 :: 0 :: 0 :: 2 :: y;
      have y := 0 :: 0 :: 0 :: 2 :: y;
      0 :: 0 :: 0 :: 2 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 2 :: y;
    0 :: 0 :: 0 :: 2 :: y;
  have y := 0 :: 0 :: 0 :: 2 :: y;
  0 :: 0 :: 0 :: 2 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xxy_k

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_k

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_k :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxxy
      ObeliskV6.Bridges.QuaternionShaThree.sk ObeliskV6.Bridges.QuaternionShaThree.t_xxy_k =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xxy_k

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xaa_i : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 1 :: 0 :: 0 :: y;
      0 :: 1 :: 0 :: 0 :: y;
    have y := 0 :: 3 :: 0 :: 0 :: y;
    0 :: 3 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 2 :: 2 :: 0 :: 0 :: y;
      2 :: 2 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 3 :: 0 :: 0 :: y;
    2 :: 3 :: 0 :: 0 :: y;
  have y := 0 :: 3 :: 0 :: 0 :: y;
  0 :: 3 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 1 :: 0 :: 0 :: y;
      0 :: 1 :: 0 :: 0 :: y;
    have y := 0 :: 3 :: 0 :: 0 :: y;
    0 :: 3 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 2 :: 0 :: 0 :: y;
    2 :: 2 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 2 :: 3 :: 0 :: 0 :: y;
    2 :: 3 :: 0 :: 0 :: y;
  have y := 0 :: 3 :: 0 :: 0 :: y;
  0 :: 3 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xaa_i

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_i' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_i

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_i :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxaa
      ObeliskV6.Bridges.QuaternionShaThree.si ObeliskV6.Bridges.QuaternionShaThree.t_xaa_i =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_i

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xaa_j : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xaa_j

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_j' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_j

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_j :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxaa
      ObeliskV6.Bridges.QuaternionShaThree.sj ObeliskV6.Bridges.QuaternionShaThree.t_xaa_j =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_j

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_xaa_k : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 1 :: y;
      0 :: 0 :: 0 :: 1 :: y;
    have y := 0 :: 0 :: 0 :: 3 :: y;
    0 :: 0 :: 0 :: 3 :: y;
  have y :=
    have y :=
      have y :=
        have y := 2 :: 0 :: 0 :: 2 :: y;
        2 :: 0 :: 0 :: 2 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 0 :: 3 :: y;
    2 :: 0 :: 0 :: 3 :: y;
  have y := 0 :: 0 :: 0 :: 3 :: y;
  0 :: 0 :: 0 :: 3 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 1 :: y;
        0 :: 0 :: 0 :: 1 :: y;
      have y := 0 :: 0 :: 0 :: 3 :: y;
      0 :: 0 :: 0 :: 3 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 0 :: 2 :: y;
    2 :: 0 :: 0 :: 2 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 2 :: 0 :: 0 :: 3 :: y;
      2 :: 0 :: 0 :: 3 :: y;
    have y := 0 :: 0 :: 0 :: 3 :: y;
    0 :: 0 :: 0 :: 3 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_xaa_k

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_k

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_k :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cxaa
      ObeliskV6.Bridges.QuaternionShaThree.sk ObeliskV6.Bridges.QuaternionShaThree.t_xaa_k =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_xaa_k

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_yaa_i : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_yaa_i

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_i' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_i

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_i :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyaa
      ObeliskV6.Bridges.QuaternionShaThree.si ObeliskV6.Bridges.QuaternionShaThree.t_yaa_i =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_i

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_yaa_j : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 1 :: 0 :: y;
      0 :: 0 :: 1 :: 0 :: y;
    have y := 0 :: 0 :: 3 :: 0 :: y;
    0 :: 0 :: 3 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 2 :: 0 :: 2 :: 0 :: y;
      2 :: 0 :: 2 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 3 :: 0 :: y;
    2 :: 0 :: 3 :: 0 :: y;
  have y := 0 :: 0 :: 3 :: 0 :: y;
  0 :: 0 :: 3 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 1 :: 0 :: y;
      0 :: 0 :: 1 :: 0 :: y;
    have y := 0 :: 0 :: 3 :: 0 :: y;
    0 :: 0 :: 3 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 2 :: 0 :: y;
    2 :: 0 :: 2 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 3 :: 0 :: y;
    2 :: 0 :: 3 :: 0 :: y;
  have y := 0 :: 0 :: 3 :: 0 :: y;
  0 :: 0 :: 3 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_yaa_j

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_j' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_j

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_j :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyaa
      ObeliskV6.Bridges.QuaternionShaThree.sj ObeliskV6.Bridges.QuaternionShaThree.t_yaa_j =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_j

/--
info: def ObeliskV6.Bridges.QuaternionShaThree.t_yaa_k : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [0, 0, 0, 0];
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 0 :: y;
        0 :: 0 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 1 :: y;
      0 :: 0 :: 0 :: 1 :: y;
    have y := 0 :: 0 :: 0 :: 3 :: y;
    0 :: 0 :: 0 :: 3 :: y;
  have y :=
    have y :=
      have y :=
        have y := 2 :: 0 :: 0 :: 2 :: y;
        2 :: 0 :: 0 :: 2 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 0 :: 3 :: y;
    2 :: 0 :: 0 :: 3 :: y;
  have y := 0 :: 0 :: 0 :: 3 :: y;
  0 :: 0 :: 0 :: 3 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 0 :: 0 :: 0 :: 1 :: y;
        0 :: 0 :: 0 :: 1 :: y;
      have y := 0 :: 0 :: 0 :: 3 :: y;
      0 :: 0 :: 0 :: 3 :: y;
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 2 :: 0 :: 0 :: 2 :: y;
    2 :: 0 :: 0 :: 2 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 2 :: 0 :: 0 :: 3 :: y;
      2 :: 0 :: 0 :: 3 :: y;
    have y := 0 :: 0 :: 0 :: 3 :: y;
    0 :: 0 :: 0 :: 3 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaThree.t_yaa_k

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_k

/--
info: ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_k :
  ObeliskV6.Bridges.QuaternionClass.quarterTriv ObeliskV6.Bridges.QuaternionShaThree.gm
      ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaThree.cyaa
      ObeliskV6.Bridges.QuaternionShaThree.sk ObeliskV6.Bridges.QuaternionShaThree.t_yaa_k =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.triv_yaa_k

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.blind_xxy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.blind_xxy

/--
info: ObeliskV6.Bridges.QuaternionShaThree.blind_xxy (S : ObeliskV6.Bridges.QuaternionShaThree.G → Bool)
  (hS :
    ∀ (a b : ObeliskV6.Bridges.QuaternionShaThree.G),
      S a = true →
        S b = true → ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionShaThree.G),
      S g = true →
        S h = true →
          S k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                    ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.blind_xxy

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.blind_xaa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.blind_xaa

/--
info: ObeliskV6.Bridges.QuaternionShaThree.blind_xaa (S : ObeliskV6.Bridges.QuaternionShaThree.G → Bool)
  (hS :
    ∀ (a b : ObeliskV6.Bridges.QuaternionShaThree.G),
      S a = true →
        S b = true → ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionShaThree.G),
      S g = true →
        S h = true →
          S k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                    ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.blind_xaa

/--
info: 'ObeliskV6.Bridges.QuaternionShaThree.blind_yaa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaThree.blind_yaa

/--
info: ObeliskV6.Bridges.QuaternionShaThree.blind_yaa (S : ObeliskV6.Bridges.QuaternionShaThree.G → Bool)
  (hS :
    ∀ (a b : ObeliskV6.Bridges.QuaternionShaThree.G),
      S a = true →
        S b = true → ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a) :
  ∃ (η : ObeliskV6.Bridges.QuaternionShaThree.G → ObeliskV6.Bridges.QuaternionShaThree.G → Rat),
    ∀ (g h k : ObeliskV6.Bridges.QuaternionShaThree.G),
      S g = true →
        S h = true →
          S k = true →
            ∃ (m : Int),
              ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                    ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaThree.blind_yaa
