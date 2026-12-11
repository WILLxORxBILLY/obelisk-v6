import ObeliskV6.Bridges.BoundaryCharacters

/-! # Guard entries for `ObeliskV6.Bridges.BoundaryCharacters`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.BoundaryCharacters — `core/ObeliskV6/Bridges/BoundaryCharacters.lean` -/

/--
info: def ObeliskV6.Bridges.BoundaryCharacters.ab : ObeliskV6.Bridges.QuaternionFourClass.G → Bool × Bool × Bool :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ((ObeliskV6.Bridges.BoundaryTwoCategory.C.galois g).fst == 1,
    (ObeliskV6.Bridges.BoundaryTwoCategory.C.galois g).snd == 1, ObeliskV6.Bridges.BoundaryTwoCategory.C.nappe g == 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryCharacters.ab

/--
info: def ObeliskV6.Bridges.BoundaryCharacters.add3 : Bool × Bool × Bool → Bool × Bool × Bool → Bool × Bool × Bool :=
fun (u v : Bool × Bool × Bool) => (u.fst ^^ v.fst, u.snd.fst ^^ v.snd.fst, u.snd.snd ^^ v.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryCharacters.add3

/--
info: def ObeliskV6.Bridges.BoundaryCharacters.dot3 : Bool × Bool × Bool → Bool × Bool × Bool → Bool :=
fun (u v : Bool × Bool × Bool) => u.fst && v.fst ^^ u.snd.fst && v.snd.fst ^^ u.snd.snd && v.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryCharacters.dot3

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.ab_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.ab_hom

/--
info: ObeliskV6.Bridges.BoundaryCharacters.ab_hom (g h : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.BoundaryCharacters.ab (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
    ObeliskV6.Bridges.BoundaryCharacters.add3 (ObeliskV6.Bridges.BoundaryCharacters.ab g)
      (ObeliskV6.Bridges.BoundaryCharacters.ab h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.ab_hom

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.ab_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.ab_onto

/--
info: ObeliskV6.Bridges.BoundaryCharacters.ab_onto (a b c : Bool) :
  ∃ (g : ObeliskV6.Bridges.QuaternionFourClass.G), ObeliskV6.Bridges.BoundaryCharacters.ab g = (a, b, c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.ab_onto

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.ab_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.ab_kernel

/--
info: ObeliskV6.Bridges.BoundaryCharacters.ab_kernel (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.BoundaryCharacters.ab g = (false, false, false) ↔
    g = 0 ∨ g = ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.ab_kernel

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.commutator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.commutator

/--
info: ObeliskV6.Bridges.BoundaryCharacters.commutator :
  ObeliskV6.Bridges.QuaternionFourClass.gmul 1 2 =
    ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1)
      (ObeliskV6.Bridges.QuaternionFourClass.gmul 2 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.commutator

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.decomp

/--
info: ObeliskV6.Bridges.BoundaryCharacters.decomp (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ∃ (a : Bool),
    ∃ (b : Bool),
      ∃ (c : Bool),
        ∃ (s : Bool),
          g =
              ObeliskV6.Bridges.QuaternionFourClass.gmul
                (ObeliskV6.Bridges.QuaternionFourClass.gmul
                  (ObeliskV6.Bridges.QuaternionFourClass.gmul (if a = true then 1 else 0) (if b = true then 2 else 0))
                  (if c = true then ObeliskV6.Bridges.QuaternionFourClass.tt else 0))
                (if s = true then ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1 else 0) ∧
            ObeliskV6.Bridges.BoundaryCharacters.ab g = (a, b, c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.decomp

/--
info: def ObeliskV6.Bridges.BoundaryCharacters.IsChar : (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) → Prop :=
fun (χ : ObeliskV6.Bridges.QuaternionFourClass.G → Bool) =>
  ∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G), χ (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) = (χ g ^^ χ h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryCharacters.IsChar

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.chars_from_ab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.chars_from_ab

/--
info: ObeliskV6.Bridges.BoundaryCharacters.chars_from_ab (u : Bool × Bool × Bool) :
  ObeliskV6.Bridges.BoundaryCharacters.IsChar fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
    ObeliskV6.Bridges.BoundaryCharacters.dot3 u (ObeliskV6.Bridges.BoundaryCharacters.ab g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.chars_from_ab

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.char_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.char_classification

/--
info: ObeliskV6.Bridges.BoundaryCharacters.char_classification (χ : ObeliskV6.Bridges.QuaternionFourClass.G → Bool)
  (hχ : ObeliskV6.Bridges.BoundaryCharacters.IsChar χ) (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  χ g =
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (χ 1, χ 2, χ ObeliskV6.Bridges.QuaternionFourClass.tt)
      (ObeliskV6.Bridges.BoundaryCharacters.ab g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.char_classification

/--
info: def ObeliskV6.Bridges.BoundaryCharacters.slantAt : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (g p q r : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  w g p q r + w p g q r + w p q g r + w p q r g
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryCharacters.slantAt

/--
info: 'ObeliskV6.Bridges.BoundaryCharacters.twist_misses_charges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryCharacters.twist_misses_charges

/--
info: ObeliskV6.Bridges.BoundaryCharacters.twist_misses_charges (p q r : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.BoundaryCharacters.slantAt ObeliskV6.Bridges.QuaternionFourClass.om 0 p q r % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryCharacters.twist_misses_charges
