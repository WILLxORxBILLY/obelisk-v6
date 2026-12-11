import ObeliskV6.Analysis.Memory.PortHolonomy

/-! # Guard entries for `ObeliskV6.Analysis.Memory.PortHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.PortHolonomy — `ObeliskV6/Analysis/Memory/PortHolonomy.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.loops.{u_1} : {Γ : Type u_1} →
  [inst : Group Γ] → Subgroup Γ → Subgroup Γ → Set Γ :=
fun {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) => {g : Γ | ∃ a ∈ A, ∃ b ∈ B, g = a * b * a⁻¹ * b⁻¹}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.loops

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.hol.{u_1} : {Γ : Type u_1} →
  [inst : Group Γ] → Subgroup Γ → Subgroup Γ → Subgroup Γ :=
fun {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) =>
  Subgroup.normalClosure (ObeliskV6.Analysis.Memory.PortHolonomy.loops A B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.hol

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.commute_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.commute_mod

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.commute_mod.{u_1} {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) {a b : Γ}
  (ha : a ∈ A) (hb : b ∈ B) :
  (↑a : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B) *
      (↑b : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B) =
    (↑b : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B) *
      (↑a : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.commute_mod

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.cover.{u_1} : {Γ : Type u_1} →
  [inst : Group Γ] → Subgroup Γ → Subgroup Γ → Subgroup Γ :=
fun {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) =>
  {
    carrier :=
      {g : Γ |
        ∃ a ∈ A,
          ∃ b ∈ B,
            (↑g : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B) =
              (↑a : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B) *
                (↑b : Γ ⧸ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B)},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.cover

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.le_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.le_cover

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.le_cover.{u_1} {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤) :
  ⊤ ≤ ObeliskV6.Analysis.Memory.PortHolonomy.cover A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.le_cover

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.hol_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.hol_cover

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.hol_cover.{u_1} {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤)
  (g : Γ) : ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ ObeliskV6.Analysis.Memory.PortHolonomy.hol A B, g = a * b * c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.hol_cover

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.card_le_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.card_le_holonomy

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.card_le_holonomy.{u_1} {Γ : Type u_1} [Group Γ] [Finite Γ] (A B : Subgroup Γ)
  (hAB : A ⊔ B = ⊤) :
  Nat.card Γ ≤ Nat.card ↥A * Nat.card ↥B * Nat.card ↥(ObeliskV6.Analysis.Memory.PortHolonomy.hol A B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.card_le_holonomy

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.hol_le_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.hol_le_commutator

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.hol_le_commutator.{u_1} {Γ : Type u_1} [Group Γ] (A B : Subgroup Γ) :
  ObeliskV6.Analysis.Memory.PortHolonomy.hol A B ≤ commutator Γ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.hol_le_commutator

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.card_le_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.card_le_flat

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.card_le_flat.{u_1} {Γ : Type u_1} [Group Γ] [Finite Γ] (A B : Subgroup Γ)
  (hAB : A ⊔ B = ⊤) (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : Nat.card Γ ≤ Nat.card ↥A * Nat.card ↥B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.card_le_flat

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.orbit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.orbit_le

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.orbit_le.{u_1, u_2} {Γ : Type u_1} [Group Γ] [Finite Γ] {X : Type u_2}
  [MulAction Γ X] (x : X) : Nat.card (↑(MulAction.orbit Γ x) : Type u_2) ≤ Nat.card Γ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.orbit_le

/--
info: structure ObeliskV6.Analysis.Memory.PortHolonomy.H3 : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.PortHolonomy.H3.a : ZMod 3
  ObeliskV6.Analysis.Memory.PortHolonomy.H3.b : ZMod 3
  ObeliskV6.Analysis.Memory.PortHolonomy.H3.c : ZMod 3
constructor:
  ObeliskV6.Analysis.Memory.PortHolonomy.H3.mk (a b c : ZMod 3) : ObeliskV6.Analysis.Memory.PortHolonomy.H3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.H3

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.mul_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.mul_def

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.mul_def (g h : ObeliskV6.Analysis.Memory.PortHolonomy.H3) :
  g * h = { a := g.a + h.a, b := g.b + h.b, c := g.c + h.c + g.a * h.b }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.mul_def

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.one_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.one_def

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.one_def : 1 = { a := 0, b := 0, c := 0 }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.one_def

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.inv_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.inv_def

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.inv_def (g : ObeliskV6.Analysis.Memory.PortHolonomy.H3) :
  g⁻¹ = { a := -g.a, b := -g.b, c := -g.c + g.a * g.b }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.inv_def

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.X : ObeliskV6.Analysis.Memory.PortHolonomy.H3 :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.X

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.Y : ObeliskV6.Analysis.Memory.PortHolonomy.H3 :=
{ a := 0, b := 1, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.Y

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.Z : ObeliskV6.Analysis.Memory.PortHolonomy.H3 :=
{ a := 0, b := 0, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.Z

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.X_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.X_pow

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.X_pow (n : ℕ) :
  ObeliskV6.Analysis.Memory.PortHolonomy.X ^ n = { a := (↑n : ZMod 3), b := 0, c := 0 }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.X_pow

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.Y_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.Y_pow

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.Y_pow (n : ℕ) :
  ObeliskV6.Analysis.Memory.PortHolonomy.Y ^ n = { a := 0, b := (↑n : ZMod 3), c := 0 }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.Y_pow

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.Z_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.Z_pow

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.Z_pow (n : ℕ) :
  ObeliskV6.Analysis.Memory.PortHolonomy.Z ^ n = { a := 0, b := 0, c := (↑n : ZMod 3) }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.Z_pow

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.commutator_XY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.commutator_XY

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.commutator_XY :
  ObeliskV6.Analysis.Memory.PortHolonomy.X * ObeliskV6.Analysis.Memory.PortHolonomy.Y *
        ObeliskV6.Analysis.Memory.PortHolonomy.X⁻¹ *
      ObeliskV6.Analysis.Memory.PortHolonomy.Y⁻¹ =
    ObeliskV6.Analysis.Memory.PortHolonomy.Z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.commutator_XY

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.card_H3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.card_H3

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.card_H3 : Nat.card ObeliskV6.Analysis.Memory.PortHolonomy.H3 = 27
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.card_H3

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.order_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.order_three

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.order_three (g : ObeliskV6.Analysis.Memory.PortHolonomy.H3) (hg : g ≠ 1)
  (h3 : g ^ 3 = 1) : Nat.card ↥(Subgroup.zpowers g) = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.order_three

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.port_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.port_X

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.port_X :
  Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X) = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.port_X

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.port_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.port_Y

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.port_Y :
  Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y) = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.port_Y

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.generate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.generate

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.generate :
  Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X ⊔
      Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y =
    ⊤
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.generate

/--
info: def ObeliskV6.Analysis.Memory.PortHolonomy.centre : Subgroup ObeliskV6.Analysis.Memory.PortHolonomy.H3 :=
{ carrier := {g : ObeliskV6.Analysis.Memory.PortHolonomy.H3 | g.a = 0 ∧ g.b = 0},
  mul_mem' := @ObeliskV6.Analysis.Memory.PortHolonomy.centre._proof_1,
  one_mem' := ObeliskV6.Analysis.Memory.PortHolonomy.centre._proof_2,
  inv_mem' := @ObeliskV6.Analysis.Memory.PortHolonomy.centre._proof_3 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortHolonomy.centre

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.commutator_le_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.commutator_le_centre

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.commutator_le_centre :
  commutator ObeliskV6.Analysis.Memory.PortHolonomy.H3 ≤ ObeliskV6.Analysis.Memory.PortHolonomy.centre
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.commutator_le_centre

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.card_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.card_centre

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.card_centre : Nat.card ↥ObeliskV6.Analysis.Memory.PortHolonomy.centre = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.card_centre

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.card_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.card_hol

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.card_hol :
  Nat.card
      ↥(ObeliskV6.Analysis.Memory.PortHolonomy.hol (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X)
          (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y)) =
    3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.card_hol

/--
info: 'ObeliskV6.Analysis.Memory.PortHolonomy.heisenberg_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortHolonomy.heisenberg_sharp

/--
info: ObeliskV6.Analysis.Memory.PortHolonomy.heisenberg_sharp :
  Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X) = 3 ∧
    Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y) = 3 ∧
      Nat.card ObeliskV6.Analysis.Memory.PortHolonomy.H3 = 27 ∧
        Nat.card
              ↥(ObeliskV6.Analysis.Memory.PortHolonomy.hol (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X)
                  (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y)) =
            3 ∧
          Nat.card ObeliskV6.Analysis.Memory.PortHolonomy.H3 =
            Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X) *
                Nat.card ↥(Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y) *
              Nat.card
                ↥(ObeliskV6.Analysis.Memory.PortHolonomy.hol (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.X)
                    (Subgroup.zpowers ObeliskV6.Analysis.Memory.PortHolonomy.Y))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortHolonomy.heisenberg_sharp
