import ObeliskV6.Bridges.BranchCharacters

/-! # Guard entries for `ObeliskV6.Bridges.BranchCharacters`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.BranchCharacters — `core/ObeliskV6/Bridges/BranchCharacters.lean` -/

/--
info: def ObeliskV6.Bridges.BranchCharacters.IsHom : (ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) → Prop :=
fun (φ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat) =>
  ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
    φ (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) = (φ g + φ h) % 8 ∧ φ g < 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.IsHom

/--
info: def ObeliskV6.Bridges.BranchCharacters.ext : Nat → Nat → ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
fun (x y : Nat) (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) => (x * ((↑g : Nat) % 4) + y * ((↑g : Nat) / 4)) % 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.ext

/--
info: def ObeliskV6.Bridges.BranchCharacters.chars : List (Nat × Nat) :=
[(0, 0), (0, 2), (0, 4), (0, 6), (4, 0), (4, 2), (4, 4), (4, 6)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.chars

/--
info: 'ObeliskV6.Bridges.BranchCharacters.chars_are_homs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.chars_are_homs

/--
info: ObeliskV6.Bridges.BranchCharacters.chars_are_homs (p : Nat × Nat) :
  p ∈ ObeliskV6.Bridges.BranchCharacters.chars →
    ∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.BranchCharacters.ext p.fst p.snd (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
        (ObeliskV6.Bridges.BranchCharacters.ext p.fst p.snd g + ObeliskV6.Bridges.BranchCharacters.ext p.fst p.snd h) %
          8
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.chars_are_homs

/--
info: 'ObeliskV6.Bridges.BranchCharacters.only_chars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.only_chars

/--
info: ObeliskV6.Bridges.BranchCharacters.only_chars (x y : Fin 8) :
  (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
      ObeliskV6.Bridges.BranchCharacters.ext (↑x : Nat) (↑y : Nat)
          (ObeliskV6.Bridges.QuaternionClass.Twisted.emul g h) =
        (ObeliskV6.Bridges.BranchCharacters.ext (↑x : Nat) (↑y : Nat) g +
            ObeliskV6.Bridges.BranchCharacters.ext (↑x : Nat) (↑y : Nat) h) %
          8) →
    ((↑x : Nat), (↑y : Nat)) ∈ ObeliskV6.Bridges.BranchCharacters.chars
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.only_chars

/--
info: 'ObeliskV6.Bridges.BranchCharacters.hom_determined' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.hom_determined

/--
info: ObeliskV6.Bridges.BranchCharacters.hom_determined (φ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hφ : ObeliskV6.Bridges.BranchCharacters.IsHom φ) (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E) :
  φ g = ObeliskV6.Bridges.BranchCharacters.ext (φ 1) (φ 4) g
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.hom_determined

/--
info: 'ObeliskV6.Bridges.BranchCharacters.chars_classified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.chars_classified

/--
info: ObeliskV6.Bridges.BranchCharacters.chars_classified (φ : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat)
  (hφ : ObeliskV6.Bridges.BranchCharacters.IsHom φ) :
  ∃ (α : Nat),
    ∃ (k : Nat),
      α < 2 ∧
        k < 4 ∧
          ∀ (g : ObeliskV6.Bridges.QuaternionClass.Twisted.E),
            φ g = ObeliskV6.Bridges.BranchCharacters.ext (4 * α) (2 * k) g
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.chars_classified

/--
info: @[reducible] def ObeliskV6.Bridges.BranchCharacters.Abs : Type :=
Fin 4 × Fin 4 × Fin 2 × Fin 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.Abs

/--
info: def ObeliskV6.Bridges.BranchCharacters.gysin : Fin 2 → Fin 4 → ObeliskV6.Bridges.BranchCharacters.Abs :=
fun (_a : Fin 2) (k : Fin 4) => (2 * k, k, 0, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.gysin

/--
info: 'ObeliskV6.Bridges.BranchCharacters.gysin_kernel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.gysin_kernel

/--
info: ObeliskV6.Bridges.BranchCharacters.gysin_kernel (a : Fin 2) (k : Fin 4) :
  ObeliskV6.Bridges.BranchCharacters.gysin a k = (0, 0, 0, 0) ↔ k = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.gysin_kernel

/--
info: 'ObeliskV6.Bridges.BranchCharacters.gysin_image_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.gysin_image_order

/--
info: ObeliskV6.Bridges.BranchCharacters.gysin_image_order (k : Fin 4) :
  ObeliskV6.Bridges.BranchCharacters.gysin 0 k = (0, 0, 0, 0) → k = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.gysin_image_order

/--
info: 'ObeliskV6.Bridges.BranchCharacters.Lambda_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.Lambda_order

/--
info: ObeliskV6.Bridges.BranchCharacters.Lambda_order :
  [ObeliskV6.Bridges.BranchCharacters.gysin 0 0, ObeliskV6.Bridges.BranchCharacters.gysin 0 1,
        ObeliskV6.Bridges.BranchCharacters.gysin 0 2, ObeliskV6.Bridges.BranchCharacters.gysin 0 3].Nodup ∧
    ObeliskV6.Bridges.BranchCharacters.gysin 1 0 = ObeliskV6.Bridges.BranchCharacters.gysin 0 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.Lambda_order

/--
info: def ObeliskV6.Bridges.BranchCharacters.lamF : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
ObeliskV6.Bridges.BranchCharacters.ext 4 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.lamF

/--
info: def ObeliskV6.Bridges.BranchCharacters.lamC : ObeliskV6.Bridges.QuaternionClass.Twisted.E → Nat :=
ObeliskV6.Bridges.BranchCharacters.ext 0 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.BranchCharacters.lamC

/--
info: 'ObeliskV6.Bridges.BranchCharacters.open_detector' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.open_detector

/--
info: ObeliskV6.Bridges.BranchCharacters.open_detector : ObeliskV6.Bridges.BranchCharacters.lamF 1 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.open_detector

/--
info: 'ObeliskV6.Bridges.BranchCharacters.torus_detector' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.torus_detector

/--
info: ObeliskV6.Bridges.BranchCharacters.torus_detector : ObeliskV6.Bridges.BranchCharacters.lamC 4 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.torus_detector

/--
info: 'ObeliskV6.Bridges.BranchCharacters.response_table' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BranchCharacters.response_table

/--
info: ObeliskV6.Bridges.BranchCharacters.response_table :
  List.map (fun (k : Nat) => k * ObeliskV6.Bridges.BranchCharacters.lamC 4 % 8) [0, 1, 2, 3] = [0, 2, 4, 6]
-/
#guard_msgs in
#check ObeliskV6.Bridges.BranchCharacters.response_table
