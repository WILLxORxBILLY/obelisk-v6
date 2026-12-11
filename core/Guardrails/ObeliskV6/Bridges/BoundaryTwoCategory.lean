import ObeliskV6.Bridges.BoundaryTwoCategory

/-! # Guard entries for `ObeliskV6.Bridges.BoundaryTwoCategory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.BoundaryTwoCategory — `core/ObeliskV6/Bridges/BoundaryTwoCategory.lean` -/

/--
info: structure ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.mul : Fin n → Fin n → Fin n
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.unit : Fin n
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.assoc : Fin n → Fin n → Fin n → Fin n → Rat
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.nappe : Fin n → Nat
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.galois : Fin n → Nat × Nat
constructor:
  ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum.mk {n : Nat} (mul : Fin n → Fin n → Fin n) (unit : Fin n)
    (assoc : Fin n → Fin n → Fin n → Fin n → Rat) (nappe : Fin n → Nat) (galois : Fin n → Nat × Nat) :
    ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum n
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum

/--
info: def ObeliskV6.Bridges.BoundaryTwoCategory.C : ObeliskV6.Bridges.BoundaryTwoCategory.PointedDatum 16 :=
{ mul := ObeliskV6.Bridges.QuaternionFourClass.gmul, unit := 0,
  assoc := ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om,
  nappe := ObeliskV6.Bridges.QuaternionFourClass.aa,
  galois := fun (g : Fin 16) =>
    (ObeliskV6.Bridges.QuaternionClass.x (ObeliskV6.Bridges.QuaternionFourClass.pq g),
      ObeliskV6.Bridges.QuaternionClass.y (ObeliskV6.Bridges.QuaternionFourClass.pq g)) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.BoundaryTwoCategory.C

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.simples_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.simples_invertible

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.simples_invertible (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ∃ (h : ObeliskV6.Bridges.QuaternionFourClass.G),
    ObeliskV6.Bridges.BoundaryTwoCategory.C.mul g h = ObeliskV6.Bridges.BoundaryTwoCategory.C.unit ∧
      ObeliskV6.Bridges.BoundaryTwoCategory.C.mul h g = ObeliskV6.Bridges.BoundaryTwoCategory.C.unit
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.simples_invertible

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.fusion_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.fusion_assoc

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.fusion_assoc :
  (∀ (a b c : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.BoundaryTwoCategory.C.mul (ObeliskV6.Bridges.BoundaryTwoCategory.C.mul a b) c =
        ObeliskV6.Bridges.BoundaryTwoCategory.C.mul a (ObeliskV6.Bridges.BoundaryTwoCategory.C.mul b c)) ∧
    ∀ (a : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.BoundaryTwoCategory.C.mul ObeliskV6.Bridges.BoundaryTwoCategory.C.unit a = a ∧
        ObeliskV6.Bridges.BoundaryTwoCategory.C.mul a ObeliskV6.Bridges.BoundaryTwoCategory.C.unit = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.fusion_assoc

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.nonabelian

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.nonabelian :
  ObeliskV6.Bridges.BoundaryTwoCategory.C.mul 1 2 ≠ ObeliskV6.Bridges.BoundaryTwoCategory.C.mul 2 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.nonabelian

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.nappe_is_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.nappe_is_factor

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.nappe_is_factor :
  (∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.BoundaryTwoCategory.C.nappe (ObeliskV6.Bridges.BoundaryTwoCategory.C.mul g h) =
        (ObeliskV6.Bridges.BoundaryTwoCategory.C.nappe g + ObeliskV6.Bridges.BoundaryTwoCategory.C.nappe h) % 2) ∧
    ObeliskV6.Bridges.BoundaryTwoCategory.C.nappe ObeliskV6.Bridges.QuaternionFourClass.tt = 1 ∧
      ObeliskV6.Bridges.QuaternionFourClass.pq ObeliskV6.Bridges.QuaternionFourClass.tt = 0 ∧
        ∀ (g : ObeliskV6.Bridges.QuaternionFourClass.G),
          ObeliskV6.Bridges.BoundaryTwoCategory.C.mul ObeliskV6.Bridges.QuaternionFourClass.tt g =
            ObeliskV6.Bridges.BoundaryTwoCategory.C.mul g ObeliskV6.Bridges.QuaternionFourClass.tt
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.nappe_is_factor

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.galois_dictionary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.galois_dictionary

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.galois_dictionary :
  (∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G),
      (ObeliskV6.Bridges.BoundaryTwoCategory.C.galois (ObeliskV6.Bridges.BoundaryTwoCategory.C.mul g h)).fst =
          ((ObeliskV6.Bridges.BoundaryTwoCategory.C.galois g).fst +
              (ObeliskV6.Bridges.BoundaryTwoCategory.C.galois h).fst) %
            2 ∧
        (ObeliskV6.Bridges.BoundaryTwoCategory.C.galois (ObeliskV6.Bridges.BoundaryTwoCategory.C.mul g h)).snd =
          ((ObeliskV6.Bridges.BoundaryTwoCategory.C.galois g).snd +
              (ObeliskV6.Bridges.BoundaryTwoCategory.C.galois h).snd) %
            2) ∧
    ObeliskV6.Bridges.BoundaryTwoCategory.C.galois ObeliskV6.Bridges.QuaternionFourClass.tt = (0, 0) ∧
      ObeliskV6.Bridges.BoundaryTwoCategory.C.galois 1 = (1, 0) ∧
        ObeliskV6.Bridges.BoundaryTwoCategory.C.galois 2 = (0, 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.galois_dictionary

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.associator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.associator

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.associator :
  (∀ (g h k l m : ObeliskV6.Bridges.QuaternionFourClass.G),
      (ObeliskV6.Bridges.QuaternionFourClass.om h k l m +
                    ObeliskV6.Bridges.QuaternionFourClass.om (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) k l m +
                  ObeliskV6.Bridges.QuaternionFourClass.om g (ObeliskV6.Bridges.QuaternionFourClass.gmul h k) l m +
                ObeliskV6.Bridges.QuaternionFourClass.om g h (ObeliskV6.Bridges.QuaternionFourClass.gmul k l) m +
              ObeliskV6.Bridges.QuaternionFourClass.om g h k (ObeliskV6.Bridges.QuaternionFourClass.gmul l m) +
            ObeliskV6.Bridges.QuaternionFourClass.om g h k l) %
          2 =
        0) ∧
    ¬ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.BoundaryTwoCategory.C.mul
          ObeliskV6.Bridges.QuaternionFourClass.univ ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc ∧
      ∀ (A : ObeliskV6.Bridges.QuaternionFourClass.G → Bool),
        (∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
            A a = true →
              A b = true →
                ObeliskV6.Bridges.QuaternionFourClass.gmul a b = ObeliskV6.Bridges.QuaternionFourClass.gmul b a) →
          ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.BoundaryTwoCategory.C.mul A
            ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.associator

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.boundary_two_category' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.boundary_two_category

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.boundary_two_category (isZero : List (Nat × Nat × Nat × Nat) → Prop)
  (hasQ8 : Prop) (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
  (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
  (hK :
    ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3))
  (morita :
    (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) →
      (ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G →
            ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
        Prop)
  (hD :
    ∀ (A : Fin 16 → Bool),
      ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion ObeliskV6.Bridges.QuaternionFourClass.gmul A (morita A))
  (centreEquiv :
    (ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
      Prop)
  (hC :
    ObeliskV6.Cited.PointedMorita.CentreDetectsMorita centreEquiv (morita ObeliskV6.Bridges.QuaternionFourClass.univ)) :
  hasQ8 ∧
    (¬morita ObeliskV6.Bridges.QuaternionFourClass.univ ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc ∧
        ∀ (A : ObeliskV6.Bridges.QuaternionFourClass.G → Bool),
          (∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
              A a = true →
                A b = true →
                  ObeliskV6.Bridges.QuaternionFourClass.gmul a b = ObeliskV6.Bridges.QuaternionFourClass.gmul b a) →
            morita A ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc) ∧
      ¬centreEquiv ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc ∧
        (∀
            (f :
              ObeliskV6.Bridges.QuaternionFourClass.G →
                ObeliskV6.Bridges.QuaternionFourClass.G →
                  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat),
            ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f →
              ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                  ObeliskV6.Bridges.QuaternionFourClass.Mi f →
                ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                    ObeliskV6.Bridges.QuaternionFourClass.Mj f →
                  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ f ∨
                    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
                      f g h k l - ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc g h k l) ∧
          ∀
            (f :
              ObeliskV6.Bridges.QuaternionFourClass.G →
                ObeliskV6.Bridges.QuaternionFourClass.G →
                  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat),
            ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f →
              ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                  ObeliskV6.Bridges.QuaternionFourClass.Mi f →
                ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                    ObeliskV6.Bridges.QuaternionFourClass.Mj f →
                  (∀ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f ≠ (↑M : Rat)) →
                    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
                      f g h k l - ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.boundary_two_category

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.beta_from_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.beta_from_field

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.beta_from_field :
  (∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
      (ObeliskV6.Bridges.QuaternionClass.c3 g h k + ObeliskV6.Bridges.QuaternionFieldAnomaly.sym g h k +
                  ObeliskV6.Bridges.QuaternionFieldAnomaly.sy h k +
                ObeliskV6.Bridges.QuaternionFieldAnomaly.sy (ObeliskV6.Bridges.QuaternionClass.mul g h) k +
              ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g (ObeliskV6.Bridges.QuaternionClass.mul h k) +
            ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g h) %
          2 =
        0) ∧
    ¬∃ (η : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Rat),
        ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
          ∃ (m : Int),
            ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionFieldAnomaly.sym g h k -
                ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionClass.mul
                  ObeliskV6.Bridges.QuaternionClass.one η g h k =
              (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.beta_from_field

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.swap_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.swap_extends

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.swap_extends :
  (∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.SwapExtension.sigma (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
        ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.SwapExtension.sigma g)
          (ObeliskV6.Bridges.SwapExtension.sigma h)) ∧
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
        ObeliskV6.Bridges.QuaternionFourClass.univ
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.SwapExtension.omMove) ∧
      ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
        ObeliskV6.Bridges.QuaternionFourClass.univ
        (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.OmegaExtension.OmegaMinus)
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.swap_extends

/--
info: 'ObeliskV6.Bridges.BoundaryTwoCategory.theories_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.BoundaryTwoCategory.theories_differ

/--
info: ObeliskV6.Bridges.BoundaryTwoCategory.theories_differ :
  ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ ObeliskV6.Bridges.QuaternionFourClass.om
        ObeliskV6.Bridges.QuaternionClass.cyc ObeliskV6.Bridges.QuaternionPartitionFunction.homsG =
      256 ∧
    ObeliskV6.Bridges.QuaternionPartitionFunction.sixteenZ
        (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) ObeliskV6.Bridges.QuaternionClass.cyc
        ObeliskV6.Bridges.QuaternionPartitionFunction.homsG =
      640
-/
#guard_msgs in
#check ObeliskV6.Bridges.BoundaryTwoCategory.theories_differ
