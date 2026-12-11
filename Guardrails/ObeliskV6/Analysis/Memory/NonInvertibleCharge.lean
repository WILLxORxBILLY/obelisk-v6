import ObeliskV6.Analysis.Memory.NonInvertibleCharge

/-! # Guard entries for `ObeliskV6.Analysis.Memory.NonInvertibleCharge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.NonInvertibleCharge — `ObeliskV6/Analysis/Memory/NonInvertibleCharge.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI : Type :=
ℤ × ℤ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI → ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (x y : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI) => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI → ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (x y : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI) => (x.1 + y.1, x.2 + y.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (x : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI) => (-x.1, -x.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (x : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI) => (-x.2, x.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI

/--
info: @[reducible] def ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat : Type :=
ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI ×
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI ×
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI × ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat → ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (A B : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat) =>
  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.1 B.1)
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.1 B.2.2.1),
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.1 B.2.1)
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.1 B.2.2.2),
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.2.1 B.1)
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.2.2 B.2.2.1),
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.2.1 B.2.1)
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gmul A.2.2.2 B.2.2.2))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (A : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat) =>
  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg A.1, ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg A.2.1,
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg A.2.2.1,
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gneg A.2.2.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (A : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat) =>
  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI A.1, ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI A.2.1,
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI A.2.2.1, ObeliskV6.Analysis.Memory.NonInvertibleCharge.gI A.2.2.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (A : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat) =>
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.gadd A.1 A.2.2.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.one : ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
((1, 0), (0, 0), (0, 0), 1, 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.one

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitMat : ℕ → ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (x : ℕ) =>
  match x with
  | 0 => ObeliskV6.Analysis.Memory.NonInvertibleCharge.one
  | 1 => ((0, 1), (0, 0), (0, 0), 0, -1)
  | 2 => ((0, 0), (1, 0), (-1, 0), 0, 0)
  | x => ((0, 0), (0, 1), (0, 1), 0, 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitMat

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if (↑g : ℕ) / 4 = 1 then
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitMat ((↑g : ℕ) % 4))
  else ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitMat ((↑g : ℕ) % 4)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_hom

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_hom (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho (ObeliskV6.Bridges.QuaternionClass.mul a b) =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho a)
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_hom

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_faithful' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_faithful

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_faithful (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho a = ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho b → a = b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_faithful

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_minus' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_minus

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_minus :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho 4 =
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg ObeliskV6.Analysis.Memory.NonInvertibleCharge.one ∧
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho 0 = ObeliskV6.Analysis.Memory.NonInvertibleCharge.one
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_minus

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.D : Fin 3 → ObeliskV6.Analysis.Memory.NonInvertibleCharge.Mat :=
fun (k : Fin 3) =>
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho ⟨(↑k : ℕ) + 1, ⋯⟩)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.D

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.quantum_dualities' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.quantum_dualities

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.quantum_dualities :
  (∀ (k : Fin 3),
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D k)
          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D k) =
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.one) ∧
    (∀ (k : Fin 3),
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D k) =
          (0, 0)) ∧
      ∀ (k l : Fin 3),
        k ≠ l →
          ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D k)
              (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D l) =
            ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg
              (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D l)
                (ObeliskV6.Analysis.Memory.NonInvertibleCharge.D k))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.quantum_dualities

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.blades_are_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.blades_are_units

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.blades_are_units :
  ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade ObeliskV6.Bridges.ConeSign.Fhat = 1 ∧
    ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade ObeliskV6.Bridges.ConeSign.chat = 2 ∧
      ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade
          (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat) =
        3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.blades_are_units

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep (x y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
      (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade
        (ObeliskV6.Bridges.RefinementTable.coneLift
          (ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true)) x y))) =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
        (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift x)))
      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
        (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift y)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep_faithful

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep_faithful (s a1 a2 t b1 b2 : Bool) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
        (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift (s, a1, a2))) =
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
        (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift (t, b1, b2))) →
    s = t ∧ a1 = b1 ∧ a2 = b2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.cone_rep_faithful

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf : ObeliskV6.Bridges.QuaternionClass.Q → Option (Fin 3) :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if (↑g : ℕ) % 4 = 0 then none else if (↑g : ℕ) % 4 = 1 then some 0 else if (↑g : ℕ) % 4 = 2 then some 1 else some 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin : Option (Fin 3) → ObeliskV6.Bridges.QuaternionClass.Q → ℤ :=
fun (a : Option (Fin 3)) (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if
      ObeliskV6.Analysis.Memory.HadamardToric.pairBit (ObeliskV6.Analysis.Memory.HadamardToric.anyon a)
          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf g)) =
        0 then
    1
  else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin : (ObeliskV6.Bridges.QuaternionClass.Q → ℤ) → Prop :=
fun (χ : ObeliskV6.Bridges.QuaternionClass.Q → ℤ) =>
  (∀ (g h : ObeliskV6.Bridges.QuaternionClass.Q), χ (ObeliskV6.Bridges.QuaternionClass.mul g h) = χ g * χ h) ∧
    ∀ (g : ObeliskV6.Bridges.QuaternionClass.Q), χ g = 1 ∨ χ g = -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_hom

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_hom (a : Option (Fin 3)) (g h : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a (ObeliskV6.Bridges.QuaternionClass.mul g h) =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a g * ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a h
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_hom

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_minus

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_minus (a : Option (Fin 3)) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a 4 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_minus

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_injective

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_injective (a b : Option (Fin 3)) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a = ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin b → a = b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_injective

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_isLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_isLin

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_isLin (a : Option (Fin 3)) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin (ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_isLin

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.one_dim_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.one_dim_classification

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.one_dim_classification (χ : ObeliskV6.Bridges.QuaternionClass.Q → ℤ)
  (hχ : ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin χ) :
  ∃! a : Option (Fin 3), χ = ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.one_dim_classification

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.uOf : Option (Fin 3) → Bool × Bool × Bool :=
fun (x : Option (Fin 3)) =>
  match x with
  | none => (false, false, false)
  | some k => ![(false, true, false), (true, false, false), (true, true, false)] k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.uOf

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_is_boundary_char' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_is_boundary_char

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_is_boundary_char (a : Option (Fin 3))
  (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a g =
    if
        ObeliskV6.Bridges.BoundaryCharacters.dot3 (ObeliskV6.Analysis.Memory.NonInvertibleCharge.uOf a)
            (ObeliskV6.Bridges.BoundaryCharacters.ab (ObeliskV6.Bridges.QuaternionFourClass.ι g)) =
          true then
      -1
    else 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_is_boundary_char

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar : ObeliskV6.Bridges.QuaternionClass.Q → ℤ :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho g)).1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace_real' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace_real

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace_real (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho g)).2 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.trace_real

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_rho' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_rho

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_rho (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g * ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin none g +
          ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 0) g +
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 1) g +
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 2) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho_rho

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_rho

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_rho (a : Option (Fin 3)) (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a g * ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_rho

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.inner8 : (ObeliskV6.Bridges.QuaternionClass.Q → ℤ) →
  (ObeliskV6.Bridges.QuaternionClass.Q → ℤ) → ℤ :=
fun (φ ψ : ObeliskV6.Bridges.QuaternionClass.Q → ℤ) =>
  (List.map (fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => φ g * ψ g) (List.finRange 8)).sum
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.inner8

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.orthogonality

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.orthogonality :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.inner8 ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar =
      8 ∧
    (∀ (a : Option (Fin 3)),
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.inner8 (ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a)
            ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar =
          0) ∧
      ∀ (a b : Option (Fin 3)),
        ObeliskV6.Analysis.Memory.NonInvertibleCharge.inner8 (ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a)
            (ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin b) =
          if a = b then 8 else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.orthogonality

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.dimensions

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.dimensions :
  (∀ (a : Option (Fin 3)), ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a 0 = 1) ∧
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar 0 = 2 ∧
      ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin none 0 ^ 2 +
                ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 0) 0 ^ 2 +
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 1) 0 ^ 2 +
            ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (some 2) 0 ^ 2 +
          ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar 0 ^ 2 =
        8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.dimensions

/--
info: def ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ : Fin 3 → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (k : Fin 3) => ⟨(↑k : ℕ) + 1, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf_unitQ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf_unitQ

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf_unitQ (k : Fin 3) :
  ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k) = some k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitOf_unitQ

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_unit_braid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_unit_braid

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_unit_braid (a : Option (Fin 3)) (k : Fin 3) :
  (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin a (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k)) : ℝ) =
    ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon a)
      (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin_unit_braid

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.minimal_model_is_one_dim_irreps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.minimal_model_is_one_dim_irreps

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.minimal_model_is_one_dim_irreps {V : Fin 4 → Fin 3 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (ℓ : Fin 4 → Option (Fin 3)),
    Function.Bijective ℓ ∧
      ℓ 0 = none ∧
        (∀ (j : Fin 4) (k : Fin 3),
            V j k * V 0 k =
              (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (ℓ j)
                    (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k)) :
                ℝ)) ∧
          (∀ (j : Fin 4),
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin
                (ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (ℓ j))) ∧
            ∀ (χ : ObeliskV6.Bridges.QuaternionClass.Q → ℤ),
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.IsLin χ →
                ∃! j : Fin 4, χ = ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (ℓ j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.minimal_model_is_one_dim_irreps

/--
info: 'ObeliskV6.Analysis.Memory.NonInvertibleCharge.charge_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.NonInvertibleCharge.charge_join

/--
info: ObeliskV6.Analysis.Memory.NonInvertibleCharge.charge_join {V : Fin 4 → Fin 3 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (ℓ : Fin 4 → Option (Fin 3)),
    Function.Bijective ℓ ∧
      ℓ 0 = none ∧
        (∀ (j : Fin 4) (k : Fin 3),
            V j k * V 0 k =
              (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (ℓ j)
                    (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k)) :
                ℝ)) ∧
          (∀ (k : Fin 3),
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm
                  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                    (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k)))
                  (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                    (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k))) =
                ObeliskV6.Analysis.Memory.NonInvertibleCharge.one) ∧
            (∀ (k l : Fin 3),
                k ≠ l →
                  ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k)))
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ l))) =
                    ObeliskV6.Analysis.Memory.NonInvertibleCharge.mneg
                      (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mm
                        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                            (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ l)))
                        (ObeliskV6.Analysis.Memory.NonInvertibleCharge.mI
                          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho
                            (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ k))))) ∧
              ∀ (g : ObeliskV6.Bridges.QuaternionClass.Q),
                ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g *
                    ObeliskV6.Analysis.Memory.NonInvertibleCharge.rhoChar g =
                  ∑ j : Fin 4, ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (ℓ j) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.NonInvertibleCharge.charge_join
