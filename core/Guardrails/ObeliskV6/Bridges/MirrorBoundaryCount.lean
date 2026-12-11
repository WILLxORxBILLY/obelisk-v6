import ObeliskV6.Bridges.MirrorBoundaryCount

/-! # Guard entries for `ObeliskV6.Bridges.MirrorBoundaryCount`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorBoundaryCount — `core/ObeliskV6/Bridges/MirrorBoundaryCount.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.MirrorBoundaryCount.T3 : Type :=
ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.T3

/--
info: @[reducible] def ObeliskV6.Bridges.MirrorBoundaryCount.T4 : Type :=
ObeliskV6.Bridges.MirrorExtension.D ×
  ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D × ObeliskV6.Bridges.MirrorExtension.D
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.T4

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.el : Nat → ObeliskV6.Bridges.MirrorExtension.D :=
fun (n : Nat) => ((n.testBit 1, n.testBit 0), n.testBit 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.el

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.el3 : Nat → ObeliskV6.Bridges.MirrorBoundaryCount.T3 :=
fun (n : Nat) =>
  (ObeliskV6.Bridges.MirrorBoundaryCount.el (n / 64), ObeliskV6.Bridges.MirrorBoundaryCount.el (n / 8 % 8),
    ObeliskV6.Bridges.MirrorBoundaryCount.el (n % 8))
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.el3

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.el4 : Nat → ObeliskV6.Bridges.MirrorBoundaryCount.T4 :=
fun (n : Nat) =>
  (ObeliskV6.Bridges.MirrorBoundaryCount.el (n / 512), ObeliskV6.Bridges.MirrorBoundaryCount.el (n / 64 % 8),
    ObeliskV6.Bridges.MirrorBoundaryCount.el (n / 8 % 8), ObeliskV6.Bridges.MirrorBoundaryCount.el (n % 8))
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.el4

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.cob3Q : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → Rat) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun (f : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  f b c - f (ObeliskV6.Bridges.MirrorExtension.mul a b) c + f a (ObeliskV6.Bridges.MirrorExtension.mul b c) - f a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.cob3Q

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises : Nat →
  (ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
    Prop :=
fun (m : Nat)
    (ψ :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) =>
  ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
    a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
      ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
        b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
          ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
            c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
              ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                  ∃ (n : Int),
                    (↑(ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d) : Rat) / 2 -
                        ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q ψ a b c d =
                      (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn : Nat →
  (ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
    Prop :=
fun (m : Nat)
    (χ :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) =>
  ∃ (f : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∃ (n : Int), χ a b c - ObeliskV6.Bridges.MirrorBoundaryCount.cob3Q f a b c = (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.Om8 : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (g a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  4 *
    (ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorTwoCategory.conj g a)
            (ObeliskV6.Bridges.MirrorTwoCategory.conj g b) g c +
          ObeliskV6.Bridges.MirrorTwoCategory.pt g a b c -
        ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorTwoCategory.conj g a)
          (ObeliskV6.Bridges.MirrorTwoCategory.conj g b) (ObeliskV6.Bridges.MirrorTwoCategory.conj g c) g -
      ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorTwoCategory.conj g a) g b c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.Om8

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.Omega : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun (g a b c : ObeliskV6.Bridges.MirrorExtension.D) => (↑(ObeliskV6.Bridges.MirrorBoundaryCount.Om8 g a b c) : Rat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.Omega

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv : Nat →
  (ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
    Nat →
      (ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
        Prop :=
fun (m₁ : Nat)
    (ψ₁ :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (m₂ : Nat)
    (ψ₂ :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) =>
  ∃ (g : ObeliskV6.Bridges.MirrorExtension.D),
    ObeliskV6.Bridges.MirrorGappedBoundaries.conjM g m₁ = m₂ ∧
      ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn m₁ fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
        ψ₂ (ObeliskV6.Bridges.MirrorTwoCategory.conj g a) (ObeliskV6.Bridges.MirrorTwoCategory.conj g b)
              (ObeliskV6.Bridges.MirrorTwoCategory.conj g c) -
            ψ₁ a b c -
          ObeliskV6.Bridges.MirrorBoundaryCount.Omega g a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification : Type → Prop :=
fun (Bd : Type) =>
  ∃ (ofPair :
    Nat →
      (ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
        Bd),
    (∀ (b : Bd),
        ∃ (m : Nat),
          ∃ (ψ :
            ObeliskV6.Bridges.MirrorExtension.D →
              ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
            m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks ∧
              ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m ψ ∧ ofPair m ψ = b) ∧
      ∀ (m₁ : Nat)
        (ψ₁ :
          ObeliskV6.Bridges.MirrorExtension.D →
            ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
        (m₂ : Nat)
        (ψ₂ :
          ObeliskV6.Bridges.MirrorExtension.D →
            ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
        m₁ ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks →
          m₂ ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks →
            ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m₁ ψ₁ →
              ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m₂ ψ₂ →
                (ofPair m₁ ψ₁ = ofPair m₂ ψ₂ ↔ ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv m₁ ψ₁ m₂ ψ₂)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.hsOf : Nat → List ObeliskV6.Bridges.MirrorExtension.D :=
fun (x : Nat) =>
  match x with
  | 3 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 1]
  | 5 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 2]
  | 9 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 3]
  | 17 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 4]
  | 129 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 7]
  | 105 => [ObeliskV6.Bridges.MirrorBoundaryCount.el 5]
  | 153 =>
    [ObeliskV6.Bridges.MirrorBoundaryCount.el 3, ObeliskV6.Bridges.MirrorBoundaryCount.el 4,
      ObeliskV6.Bridges.MirrorBoundaryCount.el 7]
  | x => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.hsOf

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.pw : ObeliskV6.Bridges.MirrorExtension.D →
  List ObeliskV6.Bridges.MirrorExtension.D :=
fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  if h = ObeliskV6.Bridges.MirrorExtension.one then [ObeliskV6.Bridges.MirrorExtension.one]
  else
    if ObeliskV6.Bridges.MirrorExtension.mul h h = ObeliskV6.Bridges.MirrorExtension.one then
      [ObeliskV6.Bridges.MirrorExtension.one, h]
    else
      [ObeliskV6.Bridges.MirrorExtension.one, h, ObeliskV6.Bridges.MirrorExtension.mul h h,
        ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.mul h h) h]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.pw

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.lg4 : ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
  if y = ObeliskV6.Bridges.MirrorExtension.one then 0
  else
    if y = ObeliskV6.Bridges.MirrorBoundaryCount.el 5 then 1
    else
      if
          y =
            ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorBoundaryCount.el 5)
              (ObeliskV6.Bridges.MirrorBoundaryCount.el 5) then
        2
      else 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.lg4

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.bi : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.bi

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.k1 : ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorBoundaryCount.bi
    (y == ObeliskV6.Bridges.MirrorBoundaryCount.el 3 || y == ObeliskV6.Bridges.MirrorBoundaryCount.el 7)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.k1

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.k2 : ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorBoundaryCount.bi
    (y == ObeliskV6.Bridges.MirrorBoundaryCount.el 4 || y == ObeliskV6.Bridges.MirrorBoundaryCount.el 7)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.k2

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eta8 : Nat →
  Nat →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (m j : Nat) (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  match m with
  | 105 =>
    2 * ObeliskV6.Bridges.MirrorBoundaryCount.lg4 a *
      ((ObeliskV6.Bridges.MirrorBoundaryCount.lg4 b + ObeliskV6.Bridges.MirrorBoundaryCount.lg4 c) / 4)
  | 153 =>
    match j with
    | 0 =>
      4 *
        (ObeliskV6.Bridges.MirrorBoundaryCount.k1 a * ObeliskV6.Bridges.MirrorBoundaryCount.k1 b *
            ObeliskV6.Bridges.MirrorBoundaryCount.k1 c +
          ObeliskV6.Bridges.MirrorBoundaryCount.k1 a * ObeliskV6.Bridges.MirrorBoundaryCount.k2 b *
            ObeliskV6.Bridges.MirrorBoundaryCount.k2 c)
    | 1 =>
      4 *
        (ObeliskV6.Bridges.MirrorBoundaryCount.k2 a * ObeliskV6.Bridges.MirrorBoundaryCount.k2 b *
            ObeliskV6.Bridges.MirrorBoundaryCount.k2 c +
          ObeliskV6.Bridges.MirrorBoundaryCount.k1 a * ObeliskV6.Bridges.MirrorBoundaryCount.k2 b *
            ObeliskV6.Bridges.MirrorBoundaryCount.k2 c)
    | x =>
      4 *
        (ObeliskV6.Bridges.MirrorBoundaryCount.k1 a * ObeliskV6.Bridges.MirrorBoundaryCount.k2 b *
          ObeliskV6.Bridges.MirrorBoundaryCount.k2 c)
  | x =>
    match ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m with
    | [h] => if a = h ∧ b = h ∧ c = h then 4 else 0
    | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eta8

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.comb : Nat →
  List Nat →
    Nat →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (m : Nat) (x : List Nat) (x_1 : Nat) (x_2 x_3 x_4 : ObeliskV6.Bridges.MirrorExtension.D) =>
  List.brecOn (motive := fun (x : List Nat) =>
    Nat →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    x (ObeliskV6.Bridges.MirrorBoundaryCount.comb._f m) x_1 x_2 x_3 x_4
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.comb

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.psi8 : Nat × List Nat →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (p : Nat × List Nat) (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  4 * ObeliskV6.Bridges.MirrorGappedBoundaries.beta p.fst a b c +
    ObeliskV6.Bridges.MirrorBoundaryCount.comb p.fst p.snd 0 a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.psi8

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.psiQ : Nat × List Nat →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun (p : Nat × List Nat) (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  (↑(ObeliskV6.Bridges.MirrorBoundaryCount.psi8 p a b c) : Rat) / 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.psiQ

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.den : Nat → Int :=
fun (x : Nat) =>
  match x with
  | 1 => 1
  | 3 => 1
  | 5 => 1
  | 9 => 1
  | 17 => 1
  | 105 => 1
  | 129 => 1
  | 153 => 2
  | x => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.den

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.sCert : Nat → List (Nat × List (Int × Nat)) :=
fun (x : Nat) =>
  match x with
  | 1 => []
  | 3 => [(1, [(1, 1)]), (8, [(-1, 64)])]
  | 5 => [(2, [(1, 2)]), (16, [(-1, 128)])]
  | 9 => [(3, [(1, 3)]), (24, [(-1, 192)])]
  | 17 => [(4, [(1, 4)]), (32, [(-1, 256)])]
  | 105 =>
    [(3, [(1, 3)]), (5, [(1, 5)]), (6, [(1, 6)]), (24, [(-1, 192)]), (30, [(1, 5), (1, 221)]), (40, [(-1, 320)]),
      (43, [(1, 365)]), (46, [(-1, 237), (1, 349), (1, 365)]), (48, [(-1, 232), (-1, 320)]),
      (51, [(1, 5), (1, 221), (-1, 235), (1, 365)]), (53, [(-1, 237)]),
      (54, [(-1, 192), (-1, 237), (-1, 238), (1, 349), (1, 365)])]
  | 129 => [(7, [(1, 7)]), (56, [(-1, 448)])]
  | 153 =>
    [(3, [(2, 3)]), (4, [(2, 4)]), (7, [(2, 7)]), (24, [(-2, 192)]), (31, [(2, 4), (2, 220)]), (32, [(-2, 256)]),
      (35, [(-1, 4), (-1, 220), (1, 227), (-1, 256), (-1, 283)]),
      (39, [(-1, 4), (-2, 192), (-1, 220), (1, 227), (-2, 228), (-1, 256), (-1, 283), (2, 284)]),
      (56, [(-2, 224), (-2, 256)]), (59, [(1, 4), (1, 220), (-1, 227), (-1, 256), (-1, 283)]),
      (60, [(-2, 192), (-2, 228)]),
      (63, [(-1, 4), (-2, 192), (-1, 220), (1, 227), (-2, 228), (-2, 231), (-1, 256), (-1, 283), (2, 284)])]
  | x => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.sCert

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC1 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], [])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC1

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC3 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], []), (1, [], []), (8, [(1, 8)], []), (9, [(1, 0), (1, 9)], []), (64, [], []), (65, [(-1, 513)], []),
  (72, [(1, 0), (1, 576)], []), (73, [(1, 513)], [(1, 1)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC3

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC5 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], []), (2, [], []), (16, [(1, 16)], []), (18, [(1, 0), (1, 18)], []), (128, [], []),
  (130, [(-1, 1026)], []), (144, [(1, 0), (1, 1152)], []), (146, [(1, 1026)], [(1, 2)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC5

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC9 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], []), (3, [], []), (24, [(1, 24)], []), (27, [(1, 0), (1, 27)], []), (192, [], []),
  (195, [(-1, 1539)], []), (216, [(1, 0), (1, 1728)], []), (219, [(1, 1539)], [(1, 3)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC9

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC17 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], []), (4, [], []), (32, [(1, 32)], []), (36, [(1, 0), (1, 36)], []), (256, [], []),
  (260, [(-1, 2052)], []), (288, [(1, 0), (1, 2304)], []), (292, [(1, 2052)], [(1, 4)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC17

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC105 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
have y :=
  have y :=
    have y :=
      have y :=
        [(432, [(1, 0), (1, 1728), (-1, 1896), (-1, 1904), (1, 2792), (1, 2880)], []),
          (435,
            [(2, 0), (1, 27), (1, 45), (1, 1728), (1, 1755), (1, 1773), (2, 1856), (-1, 1885), (-1, 1899), (-1, 1901),
              (2, 1902), (-1, 1907), (-2, 2565), (-2, 2752), (1, 2781), (1, 2795), (1, 2797), (-2, 2798), (2, 2909),
              (2, 2910), (3, 2925)],
            [(-3, 5)]),
          (437,
            [(2, 0), (1, 27), (2, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885),
              (-2, 1901), (2, 1902), (-1, 1909), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909),
              (2, 2910), (4, 2925)],
            [(-3, 5)]),
          (438,
            [(-2, 0), (-1, 27), (-1, 29), (-3, 45), (-1, 1539), (-1, 1541), (-1, 1542), (-1, 1728), (-1, 1755),
              (-1, 1757), (-3, 1773), (-4, 1856), (3, 1885), (3, 1901), (-4, 1902), (-1, 1910), (4, 2565), (4, 2752),
              (-3, 2781), (-3, 2797), (4, 2798), (-4, 2909), (-3, 2910), (-7, 2925)],
            [(7, 5)])];
      (424, [(1, 0), (1, 1728), (-1, 1896), (1, 2880)], []) ::
        (427,
            [(-1, 45), (-1, 1773), (-1, 1856), (1, 1885), (-1, 1899), (1, 1901), (-1, 1902), (1, 2565), (1, 2752),
              (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-3, 2925)],
            [(2, 5)]) ::
          (429, [(-1, 1901)], []) ::
            (430,
                [(2, 0), (1, 27), (-1, 29), (1, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (-1, 1757), (1, 1773),
                  (1, 1856), (-1, 1885), (-1, 1901), (-1, 2752), (1, 2781), (1, 2797), (-1, 2798), (1, 2910),
                  (1, 2925)],
                [(-1, 5)]) ::
              y;
    have y :=
      (408, [(1, 40), (1, 1768), (-1, 1856), (-1, 1880), (1, 2752)], []) ::
        (411,
            [(2, 0), (1, 27), (-1, 29), (1, 43), (1, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (-1, 1757),
              (1, 1771), (1, 1773), (1, 1856), (-1, 1883), (-1, 1885), (1, 1902), (-1, 2752), (1, 2781), (-1, 2798),
              (1, 2909), (1, 2910), (2, 2925)],
            [(-1, 5)]) ::
          (413,
              [(-1, 1856), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909),
                (-1, 2910), (-2, 2925)],
              [(2, 5)]) ::
            (414,
                [(4, 0), (1, 27), (2, 45), (1, 46), (1, 1539), (2, 1728), (1, 1755), (2, 1773), (1, 1774), (3, 1856),
                  (-2, 1885), (-1, 1886), (-2, 1901), (3, 1902), (-3, 2565), (-3, 2752), (2, 2781), (2, 2797),
                  (-3, 2798), (3, 2909), (3, 2910), (6, 2925)],
                [(-5, 5)]) ::
              y;
    (384, [(-1, 1856)], []) ::
      (387, [(-1, 1859), (-1, 2563)], []) ::
        (389, [(-1, 1861), (-1, 2565)], []) :: (390, [(-1, 1862), (-1, 2566)], []) :: y;
  have y :=
    have y :=
      (368, [(1, 0), (1, 1728), (-1, 1896), (1, 2792), (1, 2880)], []) ::
        (371,
            [(2, 0), (1, 27), (1, 45), (1, 1539), (1, 1728), (1, 1755), (1, 1773), (2, 1856), (-1, 1885), (-1, 1899),
              (-1, 1901), (2, 1902), (-2, 2565), (-2, 2752), (1, 2781), (1, 2795), (1, 2797), (-2, 2798), (2, 2909),
              (2, 2910), (3, 2925)],
            [(-3, 5)]) ::
          (373,
              [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901),
                (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)],
              [(-3, 5)]) ::
            (374,
                [(-2, 0), (-1, 27), (-1, 29), (-3, 45), (-1, 1539), (-1, 1541), (-1, 1728), (-1, 1755), (-1, 1757),
                  (-3, 1773), (-4, 1856), (3, 1885), (3, 1901), (-4, 1902), (4, 2565), (4, 2752), (-3, 2781),
                  (-3, 2797), (4, 2798), (-4, 2909), (-3, 2910), (-7, 2925)],
                [(7, 5)]) ::
              y;
    (360, [(1, 2880)], []) ::
      (363, [(-1, 2925)], []) ::
        (365, [], []) ::
          (366,
              [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901),
                (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (1, 2909), (2, 2910), (3, 2925)],
              [(-3, 5)]) ::
            y;
  have y :=
    (344, [(-1, 1856), (1, 2752)], []) ::
      (347,
          [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-1, 1901),
            (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (1, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)],
          [(-3, 5)]) ::
        (349, [], []) ::
          (350,
              [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (3, 1856), (-2, 1885), (-2, 1901),
                (3, 1902), (-3, 2565), (-3, 2752), (2, 2781), (2, 2797), (-3, 2798), (3, 2909), (3, 2910), (6, 2925)],
              [(-5, 5)]) ::
            y;
  (320, [], []) :: (323, [(-1, 2563)], []) :: (325, [(-1, 2565)], []) :: (326, [(-1, 2566)], []) :: y;
have y :=
  have y :=
    have y :=
      (240, [(1, 40), (1, 1768)], []) ::
        (243,
            [(-1, 29), (1, 43), (-1, 45), (-1, 1541), (-1, 1757), (1, 1771), (-1, 1773), (-1, 1856), (1, 1885),
              (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910),
              (-2, 2925)],
            [(2, 5)]) ::
          (245,
              [(-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798),
                (-1, 2909), (-1, 2910), (-2, 2925)],
              [(2, 5)]) ::
            (246, [(2, 0), (1, 46), (1, 1728), (1, 1774)], []) :: y;
    (232, [], []) :: (235, [], []) :: (237, [], []) :: (238, [], []) :: y;
  have y :=
    (216, [(1, 0), (1, 1728)], []) ::
      (219,
          [(-1, 45), (-1, 1773), (-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781),
            (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)],
          [(2, 5)]) ::
        (221, [], []) ::
          (222,
              [(-1, 29), (-1, 45), (-1, 1541), (-1, 1757), (-1, 1773), (-1, 1856), (1, 1885), (1, 1901), (-1, 1902),
                (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)],
              [(2, 5)]) ::
            y;
  (192, [], []) :: (195, [(-1, 1539)], []) :: (197, [(-1, 1541)], []) :: (198, [(-1, 1542)], []) :: y;
have y :=
  have y := (48, [(1, 48)], []) :: (51, [(1, 51)], []) :: (53, [(1, 0), (1, 53)], []) :: (54, [(1, 54)], []) :: y;
  (40, [(1, 40)], []) :: (43, [(1, 43)], []) :: (45, [(1, 45)], []) :: (46, [(1, 0), (1, 46)], []) :: y;
have y := (24, [(1, 24)], []) :: (27, [(1, 0), (1, 27)], []) :: (29, [(1, 29)], []) :: (30, [(1, 30)], []) :: y;
(0, [(1, 0)], []) :: (3, [], []) :: (5, [], []) :: (6, [], []) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC105

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC129 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
[(0, [(1, 0)], []), (7, [], []), (56, [(1, 56)], []), (63, [(1, 0), (1, 63)], []), (448, [], []),
  (455, [(-1, 3591)], []), (504, [(1, 0), (1, 4032)], []), (511, [(1, 3591)], [(1, 7)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC129

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqC153 : List (Nat × List (Int × Nat) × List (Int × Nat)) :=
have y :=
  have y :=
    have y :=
      have y :=
        [(504, [(2, 0), (1, 1728), (-1, 1824), (-1, 1848), (1, 2272), (1, 2304)], []),
          (507,
            [(-2, 0), (2, 28), (-1, 36), (-1, 1539), (2, 1540), (1, 1543), (-1, 1728), (1, 1756), (-1, 1764), (1, 1792),
              (1, 1799), (1, 1820), (-1, 1827), (1, 1828), (1, 1831), (-1, 1851), (1, 1855), (-2, 2052), (1, 2055),
              (-1, 2240), (-1, 2268), (1, 2275), (-1, 2276), (-1, 2279), (1, 2332)],
            [(-1, 4), (1, 7)]),
          (508, [(-1, 1540), (-1, 1792), (-1, 1828), (-1, 1852), (1, 2052), (1, 2240), (1, 2276)], [(1, 4)]),
          (511, [(1, 1799), (1, 2055)], [(1, 7)])];
      (480, [(1, 0), (-1, 1824), (1, 2304)], []) ::
        (483,
            [(2, 28), (-2, 1539), (2, 1540), (1, 1543), (1, 1756), (1, 1792), (1, 1799), (-1, 1827), (1, 1828),
              (1, 1831), (1, 1855), (-1, 2052), (1, 2055), (-1, 2240), (-1, 2276), (-1, 2279), (1, 2332)],
            [(-1, 3), (-1, 4), (1, 7)]) ::
          (484, [(-1, 1540), (-1, 1828), (1, 2052)], [(1, 4)]) ::
            (487, [(1, 28), (-1, 1539), (1, 1540), (1, 1756), (1, 1799), (1, 1855), (1, 2055), (-1, 2279)],
                [(-1, 3), (1, 7)]) ::
              y;
    have y :=
      (472, [(1, 32), (1, 1760), (-1, 1792), (-1, 1816), (1, 2240)], []) ::
        (475, [(-1, 28), (1, 35), (1, 1539), (-1, 1540), (-1, 1756), (1, 1763), (-1, 1819)], [(1, 3)]) ::
          (476, [(2, 0), (1, 36), (1, 1728), (1, 1764), (-1, 1820)], []) ::
            (479,
                [(-2, 0), (-1, 36), (1, 39), (1, 1539), (-1, 1728), (-1, 1764), (1, 1767), (1, 1820), (-1, 1823),
                  (-1, 2052), (-1, 2268)],
                [(1, 3)]) ::
              y;
    (448, [(-1, 1792)], []) ::
      (451, [(-1, 1795), (-1, 2051)], []) ::
        (452, [(-1, 1796), (-1, 2052)], []) :: (455, [(-1, 1799), (-1, 2055)], []) :: y;
  have y :=
    have y :=
      (312, [(1, 0), (-1, 1824), (1, 2272), (1, 2304)], []) ::
        (315,
            [(-2, 0), (2, 28), (-1, 36), (-2, 1539), (2, 1540), (1, 1543), (-1, 1728), (1, 1756), (-1, 1764), (1, 1792),
              (1, 1799), (1, 1820), (-1, 1827), (1, 1828), (1, 1831), (1, 1855), (-2, 2052), (1, 2055), (-1, 2240),
              (-1, 2268), (1, 2275), (-1, 2276), (-1, 2279), (1, 2332)],
            [(-1, 3), (-1, 4), (1, 7)]) ::
          (316, [(-1, 1540), (-1, 1792), (-1, 1828), (1, 2052), (1, 2240), (1, 2276)], [(1, 4)]) ::
            (319, [(1, 28), (-1, 1539), (1, 1540), (1, 1756), (1, 1799), (1, 1855), (1, 2055)], [(-1, 3), (1, 7)]) :: y;
    (288, [(1, 0), (1, 2304)], []) ::
      (291,
          [(2, 28), (-1, 1539), (2, 1540), (1, 1543), (1, 1756), (1, 1792), (1, 1799), (1, 1828), (1, 1831), (1, 1855),
            (-1, 2052), (1, 2055), (-1, 2240), (-1, 2276), (-1, 2279), (1, 2332)],
          [(-1, 3), (-1, 4), (1, 7)]) ::
        (292, [(1, 2052)], [(1, 4)]) ::
          (295,
              [(1, 28), (-1, 1539), (1, 1540), (1, 1543), (1, 1756), (1, 1799), (1, 1831), (1, 1855), (1, 2055),
                (-1, 2279)],
              [(-1, 3), (1, 7)]) ::
            y;
  have y :=
    (280, [(-1, 1792), (1, 2240)], []) ::
      (283, [], []) ::
        (284, [], []) :: (287, [(-2, 0), (-1, 36), (-1, 1728), (-1, 1764), (1, 1820), (-1, 2052), (-1, 2268)], []) :: y;
  (256, [], []) :: (259, [(-1, 2051)], []) :: (260, [(-1, 2052)], []) :: (263, [(-1, 2055)], []) :: y;
have y :=
  have y :=
    have y :=
      (248, [(1, 32), (1, 1760)], []) ::
        (251, [(-1, 28), (1, 35), (1, 1539), (-1, 1540), (-1, 1756), (1, 1763)], [(1, 3)]) ::
          (252, [(2, 0), (1, 36), (1, 1728), (1, 1764)], []) :: (255, [(1, 39), (1, 1539), (1, 1767)], [(1, 3)]) :: y;
    (224, [], []) :: (227, [], []) :: (228, [], []) :: (231, [], []) :: y;
  have y :=
    (216, [(1, 0), (1, 1728)], []) ::
      (219, [(1, 1539)], [(1, 3)]) ::
        (220, [], []) :: (223, [(-1, 28), (1, 1539), (-1, 1540), (-1, 1756)], [(1, 3)]) :: y;
  (192, [], []) :: (195, [(-1, 1539)], []) :: (196, [(-1, 1540)], []) :: (199, [(-1, 1543)], []) :: y;
have y :=
  have y := (56, [(1, 56)], []) :: (59, [(1, 59)], []) :: (60, [(1, 60)], []) :: (63, [(1, 0), (1, 63)], []) :: y;
  (32, [(1, 32)], []) :: (35, [(1, 35)], []) :: (36, [(1, 0), (1, 36)], []) :: (39, [(1, 39)], []) :: y;
have y := (24, [(1, 24)], []) :: (27, [(1, 0), (1, 27)], []) :: (28, [(1, 28)], []) :: (31, [(1, 31)], []) :: y;
(0, [(1, 0)], []) :: (3, [], []) :: (4, [], []) :: (7, [], []) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqC153

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqCert : Nat → List (Nat × List (Int × Nat) × List (Int × Nat)) :=
fun (x : Nat) =>
  match x with
  | 1 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC1
  | 3 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC3
  | 5 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC5
  | 9 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC9
  | 17 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC17
  | 105 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC105
  | 129 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC129
  | 153 => ObeliskV6.Bridges.MirrorBoundaryCount.eqC153
  | x => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqCert

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.torsCert : Nat → List (Nat × Nat × List (Int × Nat)) :=
fun (x : Nat) =>
  match x with
  | 1 => []
  | 3 => [(1, 2, [(2, 0), (1, 9), (-1, 513), (1, 576), (1, 585)])]
  | 5 => [(2, 2, [(2, 0), (1, 18), (-1, 1026), (1, 1152), (1, 1170)])]
  | 9 => [(3, 2, [(2, 0), (1, 27), (-1, 1539), (1, 1728), (1, 1755)])]
  | 17 => [(4, 2, [(2, 0), (1, 36), (-1, 2052), (1, 2304), (1, 2340)])]
  | 105 =>
    [(5, 4,
        [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901),
          (2, 1902), (-2, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)])]
  | 129 => [(7, 2, [(2, 0), (1, 63), (-1, 3591), (1, 4032), (1, 4095)])]
  | 153 =>
    [(3, 2, [(2, 0), (1, 27), (-1, 1539), (1, 1728), (1, 1755)]),
      (4, 2, [(2, 0), (1, 36), (-1, 2052), (1, 2304), (1, 2340)]),
      (7, 2,
        [(8, 0), (2, 27), (-4, 28), (2, 36), (2, 1539), (-4, 1540), (-2, 1543), (2, 1728), (1, 1755), (-2, 1756),
          (1, 1764), (-2, 1792), (-2, 1799), (-1, 1820), (1, 1827), (-2, 1828), (-2, 1831), (-2, 1855), (2, 2052),
          (-2, 2055), (2, 2240), (1, 2268), (-1, 2275), (2, 2276), (2, 2279), (2, 2304), (1, 2331), (-2, 2332),
          (1, 2340)])]
  | x => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.torsCert

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.reps : List (Nat × List Nat) :=
[(1, []), (3, [0]), (3, [1]), (5, [0]), (5, [1]), (9, [0]), (9, [1]), (17, [0]), (17, [1]), (105, [0]), (105, [1]),
  (105, [2]), (105, [3]), (129, [0]), (129, [1]), (153, [0, 0, 0]), (153, [0, 0, 1]), (153, [0, 1, 0]),
  (153, [0, 1, 1]), (153, [1, 0, 0]), (153, [1, 0, 1]), (153, [1, 1, 0]), (153, [1, 1, 1])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.reps

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.classReps : List (Nat × List Nat) :=
[(1, []), (3, [0]), (9, [0]), (9, [1]), (17, [0]), (17, [1]), (105, [0]), (105, [1]), (153, [0, 0, 0]),
  (153, [0, 0, 1]), (153, [0, 1, 1]), (153, [1, 0, 0]), (153, [1, 0, 1]), (153, [1, 1, 1])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.classReps

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.glue : List ((Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) :=
[((3, [1]), (3, [0]), 2, []), ((5, [0]), (3, [0]), 4, []), ((5, [1]), (3, [0]), 6, []), ((129, [0]), (17, [0]), 1, []),
  ((129, [1]), (17, [1]), 1, []), ((105, [2]), (105, [0]), 1, [(5, 4), (6, 4), (27, 4), (51, 4), (53, 4), (54, 4)]),
  ((105, [3]), (105, [1]), 1, [(5, 4), (6, 4), (27, 4), (30, 4), (43, 6), (51, 2), (54, 4)]),
  ((153, [0, 1, 0]), (153, [0, 0, 1]), 1, []),
  ((153, [1, 1, 0]), (153, [1, 0, 1]), 1, [(31, 4), (35, 2), (36, 6), (59, 2), (60, 2)])]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.glue

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.ev : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) → Rat :=
fun
    (z :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (x : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) =>
  List.brecOn x (ObeliskV6.Bridges.MirrorBoundaryCount.ev._f z)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.ev

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_append

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_append
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (c d : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (c ++ d) =
    ObeliskV6.Bridges.MirrorBoundaryCount.ev z c + ObeliskV6.Bridges.MirrorBoundaryCount.ev z d
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_append

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.negChain : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) =>
  List.map (fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) => (-p.fst, p.snd)) c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.negChain

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.scale : Int →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (k : Int) (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) =>
  List.map (fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) => (k * p.fst, p.snd)) c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.scale

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_neg

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_neg
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.negChain c) =
    -ObeliskV6.Bridges.MirrorBoundaryCount.ev z c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_neg

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_scale

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_scale
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (k : Int) (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.scale k c) =
    (↑k : Rat) * ObeliskV6.Bridges.MirrorBoundaryCount.ev z c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_scale

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_sub

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_sub
  (z w :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev (fun (a b d : ObeliskV6.Bridges.MirrorExtension.D) => z a b d - w a b d) c =
    ObeliskV6.Bridges.MirrorBoundaryCount.ev z c - ObeliskV6.Bridges.MirrorBoundaryCount.ev w c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_sub

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.ins : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3 →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) (x : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) =>
  List.brecOn x (ObeliskV6.Bridges.MirrorBoundaryCount.ins._f p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.ins

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_ins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_ins

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_ins
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.ins p c) =
    (↑p.fst : Rat) * z p.snd.fst p.snd.snd.fst p.snd.snd.snd + ObeliskV6.Bridges.MirrorBoundaryCount.ev z c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_ins

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.collect : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (x : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) =>
  List.brecOn x ObeliskV6.Bridges.MirrorBoundaryCount.collect._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.collect

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_collect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_collect

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_collect
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.collect c) =
    ObeliskV6.Bridges.MirrorBoundaryCount.ev z c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_collect

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_of_zero

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_of_zero
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (c : List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3))
  (h : (c.all fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) => p.fst == 0) = true) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_of_zero

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.bd4 : ObeliskV6.Bridges.MirrorBoundaryCount.T4 →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (q : ObeliskV6.Bridges.MirrorBoundaryCount.T4) =>
  [(1, q.snd.fst, q.snd.snd.fst, q.snd.snd.snd),
    (-1, ObeliskV6.Bridges.MirrorExtension.mul q.fst q.snd.fst, q.snd.snd.fst, q.snd.snd.snd),
    (1, q.fst, ObeliskV6.Bridges.MirrorExtension.mul q.snd.fst q.snd.snd.fst, q.snd.snd.snd),
    (-1, q.fst, q.snd.fst, ObeliskV6.Bridges.MirrorExtension.mul q.snd.snd.fst q.snd.snd.snd),
    (1, q.fst, q.snd.fst, q.snd.snd.fst)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.bd4

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_bd4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_bd4

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_bd4
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (a b c d : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.bd4 (a, b, c, d)) =
    ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q z a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_bd4

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.loopChain : ObeliskV6.Bridges.MirrorExtension.D →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  List.map (fun (y : ObeliskV6.Bridges.MirrorExtension.D) => (1, h, y, h)) (ObeliskV6.Bridges.MirrorBoundaryCount.pw h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.loopChain

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_cob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_cob

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_cob
  (f : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (h : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev (ObeliskV6.Bridges.MirrorBoundaryCount.cob3Q f)
      (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_cob

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_flat_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_flat_int

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_flat_int {α : Type}
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (ch : α → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3)) (Q : List (Int × α))
  (h : ∀ (r : Int × α), r ∈ Q → ∃ (n : Int), ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ch r.snd) = (↑n : Rat)) :
  ∃ (n : Int),
    ObeliskV6.Bridges.MirrorBoundaryCount.ev z
        (List.flatMap (fun (r : Int × α) => ObeliskV6.Bridges.MirrorBoundaryCount.scale r.fst (ch r.snd)) Q) =
      (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_flat_int

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_int

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_int
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (h : ObeliskV6.Bridges.MirrorExtension.D) (l : List ObeliskV6.Bridges.MirrorExtension.D)
  (hl : ∀ (y : ObeliskV6.Bridges.MirrorExtension.D), y ∈ l → ∃ (n : Int), z h y h = (↑n : Rat)) :
  ∃ (n : Int),
    ObeliskV6.Bridges.MirrorBoundaryCount.ev z
        (List.map (fun (y : ObeliskV6.Bridges.MirrorExtension.D) => (1, h, y, h)) l) =
      (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_loop_int

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.mem_L' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.mem_L

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.mem_L {m : Nat} {x : ObeliskV6.Bridges.MirrorExtension.D} :
  x ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m ↔ ObeliskV6.Bridges.MirrorGappedBoundaries.memM m x = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.mem_L

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.loop_int_of_cohom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.loop_int_of_cohom

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.loop_int_of_cohom (m : Nat)
  (χ :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (h : ObeliskV6.Bridges.MirrorExtension.D)
  (hh :
    ∀ (y : ObeliskV6.Bridges.MirrorExtension.D),
      y ∈ ObeliskV6.Bridges.MirrorBoundaryCount.pw h →
        h ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m ∧ y ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m)
  (hc : ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn m χ) :
  ∃ (n : Int),
    ObeliskV6.Bridges.MirrorBoundaryCount.ev χ (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.loop_int_of_cohom

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.qChain : List (Int × Nat) →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (Q : List (Int × Nat)) =>
  List.flatMap
    (fun (r : Int × Nat) =>
      ObeliskV6.Bridges.MirrorBoundaryCount.scale r.fst
        (ObeliskV6.Bridges.MirrorBoundaryCount.bd4 (ObeliskV6.Bridges.MirrorBoundaryCount.el4 r.snd)))
    Q
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.qChain

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.rChain : List (Int × Nat) →
  List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (R : List (Int × Nat)) =>
  List.flatMap
    (fun (r : Int × Nat) =>
      ObeliskV6.Bridges.MirrorBoundaryCount.scale r.fst
        (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain (ObeliskV6.Bridges.MirrorBoundaryCount.el r.snd)))
    R
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.rChain

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.slook : Nat →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (m : Nat) (a b : ObeliskV6.Bridges.MirrorExtension.D) =>
  match
    List.find?
      (fun (r : Nat × List (Int × Nat)) =>
        ObeliskV6.Bridges.MirrorBoundaryCount.el (r.fst / 8) == a &&
          ObeliskV6.Bridges.MirrorBoundaryCount.el (r.fst % 8) == b)
      (ObeliskV6.Bridges.MirrorBoundaryCount.sCert m) with
  | some r => List.map (fun (p : Int × Nat) => (p.fst, ObeliskV6.Bridges.MirrorBoundaryCount.el3 p.snd)) r.snd
  | none => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.slook

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.sBd : Nat →
  ObeliskV6.Bridges.MirrorBoundaryCount.T3 → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (m : Nat) (e : ObeliskV6.Bridges.MirrorBoundaryCount.T3) =>
  ObeliskV6.Bridges.MirrorBoundaryCount.slook m e.snd.fst e.snd.snd ++
        ObeliskV6.Bridges.MirrorBoundaryCount.negChain
          (ObeliskV6.Bridges.MirrorBoundaryCount.slook m (ObeliskV6.Bridges.MirrorExtension.mul e.fst e.snd.fst)
            e.snd.snd) ++
      ObeliskV6.Bridges.MirrorBoundaryCount.slook m e.fst (ObeliskV6.Bridges.MirrorExtension.mul e.snd.fst e.snd.snd) ++
    ObeliskV6.Bridges.MirrorBoundaryCount.negChain (ObeliskV6.Bridges.MirrorBoundaryCount.slook m e.fst e.snd.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.sBd

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.eqFor : Nat →
  ObeliskV6.Bridges.MirrorBoundaryCount.T3 → List (Int × Nat) × List (Int × Nat) :=
fun (m : Nat) (e : ObeliskV6.Bridges.MirrorBoundaryCount.T3) =>
  match
    List.find?
      (fun (r : Nat × List (Int × Nat) × List (Int × Nat)) => ObeliskV6.Bridges.MirrorBoundaryCount.el3 r.fst == e)
      (ObeliskV6.Bridges.MirrorBoundaryCount.eqCert m) with
  | some r => (r.snd.fst, r.snd.snd)
  | none => ([], [])
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.eqFor

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.big : Nat →
  ObeliskV6.Bridges.MirrorBoundaryCount.T3 → List (Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) :=
fun (m : Nat) (e : ObeliskV6.Bridges.MirrorBoundaryCount.T3) =>
  (ObeliskV6.Bridges.MirrorBoundaryCount.den m, e) ::
    (ObeliskV6.Bridges.MirrorBoundaryCount.negChain (ObeliskV6.Bridges.MirrorBoundaryCount.sBd m e) ++
        ObeliskV6.Bridges.MirrorBoundaryCount.negChain
          (ObeliskV6.Bridges.MirrorBoundaryCount.scale (ObeliskV6.Bridges.MirrorBoundaryCount.den m)
            (ObeliskV6.Bridges.MirrorBoundaryCount.qChain (ObeliskV6.Bridges.MirrorBoundaryCount.eqFor m e).fst)) ++
      ObeliskV6.Bridges.MirrorBoundaryCount.negChain
        (ObeliskV6.Bridges.MirrorBoundaryCount.scale (ObeliskV6.Bridges.MirrorBoundaryCount.den m)
          (ObeliskV6.Bridges.MirrorBoundaryCount.rChain (ObeliskV6.Bridges.MirrorBoundaryCount.eqFor m e).snd)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.big

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.triplesOf : Nat → List ObeliskV6.Bridges.MirrorBoundaryCount.T3 :=
fun (m : Nat) =>
  List.flatMap
    (fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      List.flatMap
        (fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
          List.map (fun (c : ObeliskV6.Bridges.MirrorExtension.D) => (a, b, c))
            (ObeliskV6.Bridges.MirrorGappedBoundaries.L m))
        (ObeliskV6.Bridges.MirrorGappedBoundaries.L m))
    (ObeliskV6.Bridges.MirrorGappedBoundaries.L m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.triplesOf

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.quadIn : Nat → Nat → Bool :=
fun (m q : Nat) =>
  ObeliskV6.Bridges.MirrorGappedBoundaries.memM m (ObeliskV6.Bridges.MirrorBoundaryCount.el4 q).fst &&
        ObeliskV6.Bridges.MirrorGappedBoundaries.memM m (ObeliskV6.Bridges.MirrorBoundaryCount.el4 q).snd.fst &&
      ObeliskV6.Bridges.MirrorGappedBoundaries.memM m (ObeliskV6.Bridges.MirrorBoundaryCount.el4 q).snd.snd.fst &&
    ObeliskV6.Bridges.MirrorGappedBoundaries.memM m (ObeliskV6.Bridges.MirrorBoundaryCount.el4 q).snd.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.quadIn

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd : Nat → ObeliskV6.Bridges.MirrorExtension.D → Nat :=
fun (m : Nat) (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  match
    List.find? (fun (r : Nat × Nat × List (Int × Nat)) => ObeliskV6.Bridges.MirrorBoundaryCount.el r.fst == h)
      (ObeliskV6.Bridges.MirrorBoundaryCount.torsCert m) with
  | some r => r.snd.fst
  | none => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.torsChain : Nat → ObeliskV6.Bridges.MirrorExtension.D → List (Int × Nat) :=
fun (m : Nat) (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  match
    List.find? (fun (r : Nat × Nat × List (Int × Nat)) => ObeliskV6.Bridges.MirrorBoundaryCount.el r.fst == h)
      (ObeliskV6.Bridges.MirrorBoundaryCount.torsCert m) with
  | some r => r.snd.snd
  | none => []
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.torsChain

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.certOK : Nat → Bool :=
fun (m : Nat) =>
  (decide (0 < ObeliskV6.Bridges.MirrorBoundaryCount.den m) &&
      (ObeliskV6.Bridges.MirrorBoundaryCount.triplesOf m).all fun (e : ObeliskV6.Bridges.MirrorBoundaryCount.T3) =>
        (((ObeliskV6.Bridges.MirrorBoundaryCount.collect (ObeliskV6.Bridges.MirrorBoundaryCount.big m e)).all
              fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) => p.fst == 0) &&
            (ObeliskV6.Bridges.MirrorBoundaryCount.eqFor m e).fst.all fun (r : Int × Nat) =>
              ObeliskV6.Bridges.MirrorBoundaryCount.quadIn m r.snd) &&
          (ObeliskV6.Bridges.MirrorBoundaryCount.eqFor m e).snd.all fun (r : Int × Nat) =>
            (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m).contains (ObeliskV6.Bridges.MirrorBoundaryCount.el r.snd)) &&
    (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m).all fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
      (((ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h == 2 ||
              ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h == 4) &&
            (ObeliskV6.Bridges.MirrorBoundaryCount.collect
                  (ObeliskV6.Bridges.MirrorBoundaryCount.scale
                      (↑(ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h) : Int)
                      (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) ++
                    ObeliskV6.Bridges.MirrorBoundaryCount.negChain
                      (ObeliskV6.Bridges.MirrorBoundaryCount.qChain
                        (ObeliskV6.Bridges.MirrorBoundaryCount.torsChain m h)))).all
              fun (p : Int × ObeliskV6.Bridges.MirrorBoundaryCount.T3) => p.fst == 0) &&
          (ObeliskV6.Bridges.MirrorBoundaryCount.torsChain m h).all fun (r : Int × Nat) =>
            ObeliskV6.Bridges.MirrorBoundaryCount.quadIn m r.snd) &&
        (ObeliskV6.Bridges.MirrorBoundaryCount.pw h).all fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorGappedBoundaries.memM m h && ObeliskV6.Bridges.MirrorGappedBoundaries.memM m y
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.certOK

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.certs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.certs

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.certs :
  ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.all ObeliskV6.Bridges.MirrorBoundaryCount.certOK = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.certs

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.dz_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.dz_chain

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.dz_chain (m : Nat)
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (hd :
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                  d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                    ∃ (n : Int), ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q z a b c d = (↑n : Rat))
  (Q : List (Int × Nat))
  (hQ : (Q.all fun (r : Int × Nat) => ObeliskV6.Bridges.MirrorBoundaryCount.quadIn m r.snd) = true) :
  ∃ (n : Int), ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.qChain Q) = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.dz_chain

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.cohom_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.cohom_of_cert

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.cohom_of_cert (m : Nat)
  (hc : ObeliskV6.Bridges.MirrorBoundaryCount.certOK m = true)
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (hd :
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                  d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                    ∃ (n : Int), ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q z a b c d = (↑n : Rat))
  (hi :
    ∀ (h : ObeliskV6.Bridges.MirrorExtension.D),
      h ∈ ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m →
        ∃ (n : Int),
          ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) = (↑n : Rat)) :
  ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn m z
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.cohom_of_cert

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.loops_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.loops_rational

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.loops_rational (m : Nat)
  (hc : ObeliskV6.Bridges.MirrorBoundaryCount.certOK m = true)
  (z :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (hd :
    ∀ (a : ObeliskV6.Bridges.MirrorExtension.D),
      a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
          b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
              c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
                  d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                    ∃ (n : Int), ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q z a b c d = (↑n : Rat))
  (h : ObeliskV6.Bridges.MirrorExtension.D) (hh : h ∈ ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m) :
  (ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h = 2 ∨ ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h = 4) ∧
    ∃ (N : Int),
      (↑(ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h) : Rat) *
          ObeliskV6.Bridges.MirrorBoundaryCount.ev z (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) =
        (↑N : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.loops_rational

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.d4Q : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun
    (F :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (a b c d : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorExtension.d4 F a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.d4Q

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.bases : List (Nat × List Nat) :=
List.map (fun (m : Nat) => (m, [])) ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.bases

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.trivOK : Nat × List Nat → Bool :=
fun (p : Nat × List Nat) =>
  (ObeliskV6.Bridges.MirrorGappedBoundaries.L p.fst).all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
    (ObeliskV6.Bridges.MirrorGappedBoundaries.L p.fst).all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
      (ObeliskV6.Bridges.MirrorGappedBoundaries.L p.fst).all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
        (ObeliskV6.Bridges.MirrorGappedBoundaries.L p.fst).all fun (d : ObeliskV6.Bridges.MirrorExtension.D) =>
          (4 * ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d -
                ObeliskV6.Bridges.MirrorExtension.d4 (ObeliskV6.Bridges.MirrorBoundaryCount.psi8 p) a b c d) %
              8 ==
            0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.trivOK

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.triv_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.triv_checks

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.triv_checks :
  (ObeliskV6.Bridges.MirrorBoundaryCount.reps ++ ObeliskV6.Bridges.MirrorBoundaryCount.bases).all
      ObeliskV6.Bridges.MirrorBoundaryCount.trivOK =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.triv_checks

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_div8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_div8

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_div8
  (F :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
  (a b c d : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q
      (fun (x y w : ObeliskV6.Bridges.MirrorExtension.D) => (↑(F x y w) : Rat) / 8) a b c d =
    (↑(ObeliskV6.Bridges.MirrorExtension.d4 F a b c d) : Rat) / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_div8

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.trivialises_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.trivialises_of

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.trivialises_of (p : Nat × List Nat)
  (hp : ObeliskV6.Bridges.MirrorBoundaryCount.trivOK p = true) :
  ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises p.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.trivialises_of

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.reps_trivialise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.reps_trivialise

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.reps_trivialise (p : Nat × List Nat) :
  p ∈ ObeliskV6.Bridges.MirrorBoundaryCount.reps →
    ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises p.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.reps_trivialise

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.bases_trivialise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.bases_trivialise

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.bases_trivialise (p : Nat × List Nat) :
  p ∈ ObeliskV6.Bridges.MirrorBoundaryCount.bases →
    ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises p.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.bases_trivialise

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.chi8 : Nat × List Nat →
  Nat × List Nat →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (p q : Nat × List Nat) (g a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorBoundaryCount.psi8 q (ObeliskV6.Bridges.MirrorTwoCategory.conj g a)
        (ObeliskV6.Bridges.MirrorTwoCategory.conj g b) (ObeliskV6.Bridges.MirrorTwoCategory.conj g c) -
      ObeliskV6.Bridges.MirrorBoundaryCount.psi8 p a b c -
    ObeliskV6.Bridges.MirrorBoundaryCount.Om8 g a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.chi8

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.fLook : List (Nat × Int) →
  ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (tbl : List (Nat × Int)) (a b : ObeliskV6.Bridges.MirrorExtension.D) =>
  match
    List.find?
      (fun (r : Nat × Int) =>
        ObeliskV6.Bridges.MirrorBoundaryCount.el (r.fst / 8) == a &&
          ObeliskV6.Bridges.MirrorBoundaryCount.el (r.fst % 8) == b)
      tbl with
  | some r => r.snd
  | none => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.fLook

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.glueOK : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int) →
  Bool :=
fun (r : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) =>
  ObeliskV6.Bridges.MirrorGappedBoundaries.conjM (ObeliskV6.Bridges.MirrorBoundaryCount.el r.snd.snd.fst) r.fst.fst ==
      r.snd.fst.fst &&
    (ObeliskV6.Bridges.MirrorGappedBoundaries.L r.fst.fst).all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      (ObeliskV6.Bridges.MirrorGappedBoundaries.L r.fst.fst).all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        (ObeliskV6.Bridges.MirrorGappedBoundaries.L r.fst.fst).all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          (ObeliskV6.Bridges.MirrorBoundaryCount.chi8 r.fst r.snd.fst
                  (ObeliskV6.Bridges.MirrorBoundaryCount.el r.snd.snd.fst) a b c -
                ObeliskV6.Bridges.MirrorExtension.d3 (ObeliskV6.Bridges.MirrorBoundaryCount.fLook r.snd.snd.snd) a b
                  c) %
              8 ==
            0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.glueOK

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.glue_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.glue_checks

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.glue_checks :
  ObeliskV6.Bridges.MirrorBoundaryCount.glue.all ObeliskV6.Bridges.MirrorBoundaryCount.glueOK = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.glue_checks

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.glued

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.glued (r : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) :
  r ∈ ObeliskV6.Bridges.MirrorBoundaryCount.glue →
    ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv r.fst.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ r.fst)
      r.snd.fst.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ r.snd.fst)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.glued

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.loop8 : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun
    (F :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  (List.map (fun (y : ObeliskV6.Bridges.MirrorExtension.D) => F h y h) (ObeliskV6.Bridges.MirrorBoundaryCount.pw h)).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.loop8

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.ev_div8_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.ev_div8_loop

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.ev_div8_loop
  (F :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
  (h : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorBoundaryCount.ev (fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) => (↑(F a b c) : Rat) / 8)
      (ObeliskV6.Bridges.MirrorBoundaryCount.loopChain h) =
    (↑(ObeliskV6.Bridges.MirrorBoundaryCount.loop8 F h) : Rat) / 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.ev_div8_loop

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.sepOK : Nat × List Nat → Nat × List Nat → Bool :=
fun (p q : Nat × List Nat) =>
  ObeliskV6.Bridges.MirrorExtension.allD.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
    ObeliskV6.Bridges.MirrorGappedBoundaries.conjM g p.fst != q.fst ||
      (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf p.fst).any fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
        ((ObeliskV6.Bridges.MirrorBoundaryCount.pw h).all fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorGappedBoundaries.memM p.fst h &&
              ObeliskV6.Bridges.MirrorGappedBoundaries.memM p.fst y) &&
          ObeliskV6.Bridges.MirrorBoundaryCount.loop8 (ObeliskV6.Bridges.MirrorBoundaryCount.chi8 p q g) h % 8 != 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.sepOK

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.sep_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.sep_checks

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.sep_checks :
  List.Pairwise
    (fun (p q : Nat × List Nat) =>
      ObeliskV6.Bridges.MirrorBoundaryCount.sepOK p q = true ∧ ObeliskV6.Bridges.MirrorBoundaryCount.sepOK q p = true)
    ObeliskV6.Bridges.MirrorBoundaryCount.classReps
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.sep_checks

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.not_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.not_equiv

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.not_equiv (p q : Nat × List Nat)
  (hs : ObeliskV6.Bridges.MirrorBoundaryCount.sepOK p q = true) :
  ¬ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv p.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p) q.fst
      (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.not_equiv

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.separated

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.separated :
  List.Pairwise
    (fun (p q : Nat × List Nat) =>
      ¬ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv p.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p) q.fst
            (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ q) ∧
        ¬ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv q.fst (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ q) p.fst
            (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p))
    ObeliskV6.Bridges.MirrorBoundaryCount.classReps
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.separated

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.omega_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.omega_relation

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.omega_relation :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorExtension.allD.all fun (d : ObeliskV6.Bridges.MirrorExtension.D) =>
              (ObeliskV6.Bridges.MirrorExtension.d4 (ObeliskV6.Bridges.MirrorBoundaryCount.Om8 g) a b c d -
                      4 * ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d +
                    4 *
                      ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorTwoCategory.conj g a)
                        (ObeliskV6.Bridges.MirrorTwoCategory.conj g b) (ObeliskV6.Bridges.MirrorTwoCategory.conj g c)
                        (ObeliskV6.Bridges.MirrorTwoCategory.conj g d)) %
                  8 ==
                0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.omega_relation

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.repsOf : Nat → List (Nat × List Nat) :=
fun (m : Nat) => List.filter (fun (p : Nat × List Nat) => p.fst == m) ObeliskV6.Bridges.MirrorBoundaryCount.reps
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.repsOf

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.vecs : Nat → List (List Int) :=
fun (x : Nat) => Nat.brecOn x ObeliskV6.Bridges.MirrorBoundaryCount.vecs._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.vecs

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.agree : (ObeliskV6.Bridges.MirrorExtension.D → Int → Bool) →
  List ObeliskV6.Bridges.MirrorExtension.D → List Int → Bool :=
fun (F : ObeliskV6.Bridges.MirrorExtension.D → Int → Bool) (x : List ObeliskV6.Bridges.MirrorExtension.D)
    (x_1 : List Int) =>
  List.brecOn (motive := fun (x : List ObeliskV6.Bridges.MirrorExtension.D) => List Int → Bool) x
    (ObeliskV6.Bridges.MirrorBoundaryCount.agree._f F) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.agree

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.loopD : Nat × List Nat → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (p : Nat × List Nat) (h : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorBoundaryCount.loop8
    (fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorBoundaryCount.psi8 p a b c - ObeliskV6.Bridges.MirrorBoundaryCount.psi8 (p.fst, []) a b c)
    h
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.loopD

/--
info: def ObeliskV6.Bridges.MirrorBoundaryCount.pickOK : Nat → Bool :=
fun (m : Nat) =>
  (ObeliskV6.Bridges.MirrorBoundaryCount.vecs (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m).length).all
    fun (w : List Int) =>
    !ObeliskV6.Bridges.MirrorBoundaryCount.agree
          (fun (h : ObeliskV6.Bridges.MirrorExtension.D) (x : Int) =>
            (↑(ObeliskV6.Bridges.MirrorBoundaryCount.torsOrd m h) : Int) * x % 8 == 0)
          (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m) w ||
      (ObeliskV6.Bridges.MirrorBoundaryCount.repsOf m).any fun (p : Nat × List Nat) =>
        ObeliskV6.Bridges.MirrorBoundaryCount.agree
          (fun (h : ObeliskV6.Bridges.MirrorExtension.D) (x : Int) =>
            (x + ObeliskV6.Bridges.MirrorBoundaryCount.loopD p h) % 8 == 0)
          (ObeliskV6.Bridges.MirrorBoundaryCount.hsOf m) w
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorBoundaryCount.pickOK

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.pick_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.pick_checks

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.pick_checks :
  ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.all ObeliskV6.Bridges.MirrorBoundaryCount.pickOK = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.pick_checks

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.agree_map' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.agree_map

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.agree_map (F : ObeliskV6.Bridges.MirrorExtension.D → Int → Bool)
  (g : ObeliskV6.Bridges.MirrorExtension.D → Int) (hs : List ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorBoundaryCount.agree F hs (List.map g hs) = true ↔
    ∀ (h : ObeliskV6.Bridges.MirrorExtension.D), h ∈ hs → F h (g h) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.agree_map

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.mem_vecs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.mem_vecs

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.mem_vecs (w : List Int) (hw : ∀ (x : Int), x ∈ w → 0 ≤ x ∧ x < 8) :
  w ∈ ObeliskV6.Bridges.MirrorBoundaryCount.vecs w.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.mem_vecs

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_sub

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_sub
  (φ ψ :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (a b c d : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q
      (fun (x y w : ObeliskV6.Bridges.MirrorExtension.D) => φ x y w - ψ x y w) a b c d =
    ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q φ a b c d - ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q ψ a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.cob4Q_sub

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.dz_of_triv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.dz_of_triv

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.dz_of_triv (m : Nat)
  (φ ψ :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (hφ : ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m φ)
  (hψ : ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m ψ) (a : ObeliskV6.Bridges.MirrorExtension.D) :
  a ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
    ∀ (b : ObeliskV6.Bridges.MirrorExtension.D),
      b ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
        ∀ (c : ObeliskV6.Bridges.MirrorExtension.D),
          c ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
            ∀ (d : ObeliskV6.Bridges.MirrorExtension.D),
              d ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.L m →
                ∃ (n : Int),
                  ObeliskV6.Bridges.MirrorGappedBoundaries.cob4Q
                      (fun (x y w : ObeliskV6.Bridges.MirrorExtension.D) => φ x y w - ψ x y w) a b c d =
                    (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.dz_of_triv

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.complete

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.complete (m : Nat) (hm : m ∈ ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks)
  (ψ :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
  (hψ : ObeliskV6.Bridges.MirrorBoundaryCount.Trivialises m ψ) :
  ∃ (p : Nat × List Nat),
    p ∈ ObeliskV6.Bridges.MirrorBoundaryCount.reps ∧
      p.fst = m ∧
        ObeliskV6.Bridges.MirrorBoundaryCount.CohomOn m fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorBoundaryCount.psiQ p a b c - ψ a b c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.complete

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.conj_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.conj_one

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.conj_one (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.conj ObeliskV6.Bridges.MirrorExtension.one x = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.conj_one

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.om_one_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.om_one_check

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.om_one_check :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorBoundaryCount.Om8 ObeliskV6.Bridges.MirrorExtension.one a b c == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.om_one_check

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.omega_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.omega_one

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.omega_one (a b c : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorBoundaryCount.Omega ObeliskV6.Bridges.MirrorExtension.one a b c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.omega_one

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.conjM_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.conjM_one

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.conjM_one :
  (ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.all fun (m : Nat) =>
      ObeliskV6.Bridges.MirrorGappedBoundaries.conjM ObeliskV6.Bridges.MirrorExtension.one m == m) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.conjM_one

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.data_checks' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.data_checks

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.data_checks :
  (ObeliskV6.Bridges.MirrorBoundaryCount.reps.all fun (p : Nat × List Nat) =>
        ObeliskV6.Bridges.MirrorGappedBoundaries.subMasks.contains p.fst) =
      true ∧
    (ObeliskV6.Bridges.MirrorBoundaryCount.reps.all fun (p : Nat × List Nat) =>
          ObeliskV6.Bridges.MirrorBoundaryCount.classReps.contains p ||
            ObeliskV6.Bridges.MirrorBoundaryCount.glue.any
              fun (r : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) => r.fst == p) =
        true ∧
      (ObeliskV6.Bridges.MirrorBoundaryCount.glue.all
            fun (r : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) =>
            ObeliskV6.Bridges.MirrorBoundaryCount.classReps.contains r.snd.fst &&
                ObeliskV6.Bridges.MirrorBoundaryCount.reps.contains r.fst &&
              ObeliskV6.Bridges.MirrorBoundaryCount.reps.contains r.snd.fst) =
          true ∧
        ObeliskV6.Bridges.MirrorBoundaryCount.classReps.all ObeliskV6.Bridges.MirrorBoundaryCount.reps.contains = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.data_checks

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.boundary_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.boundary_count

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.boundary_count (Bd : Type)
  (hB : ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification Bd) :
  ∃ (l : List Bd), l.length = 14 ∧ l.Nodup ∧ ∀ (b : Bd), b ∈ l
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.boundary_count

/--
info: 'ObeliskV6.Bridges.MirrorBoundaryCount.by_class' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorBoundaryCount.by_class

/--
info: ObeliskV6.Bridges.MirrorBoundaryCount.by_class :
  (List.map ObeliskV6.Bridges.MirrorGappedBoundaries.rep ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks).eraseDups =
      [1, 3, 9, 17, 105, 153] ∧
    List.map
          (fun (c : Nat) =>
            (List.filter (fun (p : Nat × List Nat) => ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.fst == c)
                ObeliskV6.Bridges.MirrorBoundaryCount.reps).length)
          [1, 3, 9, 17, 105, 153] =
        [1, 4, 2, 4, 4, 8] ∧
      List.map
          (fun (c : Nat) =>
            (List.filter (fun (p : Nat × List Nat) => ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.fst == c)
                ObeliskV6.Bridges.MirrorBoundaryCount.classReps).length)
          [1, 3, 9, 17, 105, 153] =
        [1, 1, 2, 2, 2, 6]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorBoundaryCount.by_class
