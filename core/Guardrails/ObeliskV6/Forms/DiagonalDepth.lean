import ObeliskV6.Forms.DiagonalDepth

/-! # Guard entries for `ObeliskV6.Forms.DiagonalDepth`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.DiagonalDepth — `core/ObeliskV6/Forms/DiagonalDepth.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.DiagonalDepth.Mat : Type :=
ObeliskV6.Forms.HarmonicQuadruple.M2 Rat
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.Mat

/--
info: def ObeliskV6.Forms.DiagonalDepth.tr : ObeliskV6.Forms.DiagonalDepth.Mat → Rat :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) => g.a + g.d
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.tr

/--
info: def ObeliskV6.Forms.DiagonalDepth.det : ObeliskV6.Forms.DiagonalDepth.Mat → Rat :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) => g.a * g.d - g.b * g.c
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.det

/--
info: def ObeliskV6.Forms.DiagonalDepth.pow : ObeliskV6.Forms.DiagonalDepth.Mat → Nat → ObeliskV6.Forms.DiagonalDepth.Mat :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) (x : Nat) => Nat.brecOn x (ObeliskV6.Forms.DiagonalDepth.pow._f g)
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.pow

/--
info: def ObeliskV6.Forms.DiagonalDepth.U : Rat → Rat → Nat → Rat :=
fun (t δ : Rat) (x : Nat) => Nat.brecOn x (ObeliskV6.Forms.DiagonalDepth.U._f t δ)
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.U

/--
info: def ObeliskV6.Forms.DiagonalDepth.IsScalar : ObeliskV6.Forms.DiagonalDepth.Mat → Prop :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) => g.b = 0 ∧ g.c = 0 ∧ g.a = g.d
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.IsScalar

/--
info: 'ObeliskV6.Forms.DiagonalDepth.pow_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.pow_formula

/--
info: ObeliskV6.Forms.DiagonalDepth.pow_formula (g : ObeliskV6.Forms.DiagonalDepth.Mat) (n : Nat) :
  ObeliskV6.Forms.DiagonalDepth.pow g (n + 1) =
    {
      a :=
        ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
              (n + 1) *
            g.a -
          ObeliskV6.Forms.DiagonalDepth.det g *
            ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
              n,
      b :=
        ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
            (n + 1) *
          g.b,
      c :=
        ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
            (n + 1) *
          g.c,
      d :=
        ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
              (n + 1) *
            g.d -
          ObeliskV6.Forms.DiagonalDepth.det g *
            ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g)
              n }
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.pow_formula

/--
info: 'ObeliskV6.Forms.DiagonalDepth.pow_scalar_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.pow_scalar_iff

/--
info: ObeliskV6.Forms.DiagonalDepth.pow_scalar_iff (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (hg : ¬ObeliskV6.Forms.DiagonalDepth.IsScalar g) (n : Nat) :
  ObeliskV6.Forms.DiagonalDepth.IsScalar (ObeliskV6.Forms.DiagonalDepth.pow g (n + 1)) ↔
    ObeliskV6.Forms.DiagonalDepth.U (ObeliskV6.Forms.DiagonalDepth.tr g) (ObeliskV6.Forms.DiagonalDepth.det g) (n + 1) =
      0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.pow_scalar_iff

/--
info: def ObeliskV6.Forms.DiagonalDepth.Fixes : ObeliskV6.Forms.DiagonalDepth.Mat → Rat → Rat → Prop :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) (u w : Rat) => u * (g.c * u + g.d * w) - w * (g.a * u + g.b * w) = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.Fixes

/--
info: 'ObeliskV6.Forms.DiagonalDepth.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.sq_nonneg'

/--
info: ObeliskV6.Forms.DiagonalDepth.sq_nonneg' (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.sq_nonneg'

/--
info: 'ObeliskV6.Forms.DiagonalDepth.moves_all_of_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.moves_all_of_disc

/--
info: ObeliskV6.Forms.DiagonalDepth.moves_all_of_disc (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (h :
    ObeliskV6.Forms.DiagonalDepth.tr g * ObeliskV6.Forms.DiagonalDepth.tr g < 4 * ObeliskV6.Forms.DiagonalDepth.det g)
  (u w : Rat) (hf : ObeliskV6.Forms.DiagonalDepth.Fixes g u w) : u = 0 ∧ w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.moves_all_of_disc

/--
info: def ObeliskV6.Forms.DiagonalDepth.MovesAll : ObeliskV6.Forms.DiagonalDepth.Mat → Prop :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) => ∀ (u w : Rat), ObeliskV6.Forms.DiagonalDepth.Fixes g u w → u = 0 ∧ w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.MovesAll

/--
info: def ObeliskV6.Forms.DiagonalDepth.Depth : ObeliskV6.Forms.DiagonalDepth.Mat → Nat → Prop :=
fun (g : ObeliskV6.Forms.DiagonalDepth.Mat) (n : Nat) =>
  (∀ (k : Nat), 0 < k → k < n → ObeliskV6.Forms.DiagonalDepth.MovesAll (ObeliskV6.Forms.DiagonalDepth.pow g k)) ∧
    ObeliskV6.Forms.DiagonalDepth.IsScalar (ObeliskV6.Forms.DiagonalDepth.pow g n)
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.Depth

/--
info: 'ObeliskV6.Forms.DiagonalDepth.movesAll_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.movesAll_of

/--
info: ObeliskV6.Forms.DiagonalDepth.movesAll_of (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (h :
    ObeliskV6.Forms.DiagonalDepth.tr g * ObeliskV6.Forms.DiagonalDepth.tr g < 4 * ObeliskV6.Forms.DiagonalDepth.det g) :
  ObeliskV6.Forms.DiagonalDepth.MovesAll g
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.movesAll_of

/--
info: def ObeliskV6.Forms.DiagonalDepth.R2 : ObeliskV6.Forms.DiagonalDepth.Mat :=
{ a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.R2

/--
info: def ObeliskV6.Forms.DiagonalDepth.R3 : ObeliskV6.Forms.DiagonalDepth.Mat :=
{ a := 0, b := -1, c := 1, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.R3

/--
info: def ObeliskV6.Forms.DiagonalDepth.R4 : ObeliskV6.Forms.DiagonalDepth.Mat :=
{ a := 1, b := -1, c := 1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.R4

/--
info: def ObeliskV6.Forms.DiagonalDepth.R6 : ObeliskV6.Forms.DiagonalDepth.Mat :=
{ a := 1, b := -1, c := 1, d := 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalDepth.R6

/--
info: 'ObeliskV6.Forms.DiagonalDepth.depth_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.depth_two

/--
info: ObeliskV6.Forms.DiagonalDepth.depth_two : ObeliskV6.Forms.DiagonalDepth.Depth ObeliskV6.Forms.DiagonalDepth.R2 2
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.depth_two

/--
info: 'ObeliskV6.Forms.DiagonalDepth.depth_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.depth_three

/--
info: ObeliskV6.Forms.DiagonalDepth.depth_three : ObeliskV6.Forms.DiagonalDepth.Depth ObeliskV6.Forms.DiagonalDepth.R3 3
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.depth_three

/--
info: 'ObeliskV6.Forms.DiagonalDepth.depth_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.depth_four

/--
info: ObeliskV6.Forms.DiagonalDepth.depth_four : ObeliskV6.Forms.DiagonalDepth.Depth ObeliskV6.Forms.DiagonalDepth.R4 4
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.depth_four

/--
info: 'ObeliskV6.Forms.DiagonalDepth.depth_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.depth_six

/--
info: ObeliskV6.Forms.DiagonalDepth.depth_six : ObeliskV6.Forms.DiagonalDepth.Depth ObeliskV6.Forms.DiagonalDepth.R6 6
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.depth_six

/--
info: 'ObeliskV6.Forms.DiagonalDepth.five_dvd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.five_dvd_sq

/--
info: ObeliskV6.Forms.DiagonalDepth.five_dvd_sq (a : Int) (h : 5 ∣ a * a) : 5 ∣ a
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.five_dvd_sq

/--
info: 'ObeliskV6.Forms.DiagonalDepth.no_sqrt5_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.no_sqrt5_int

/--
info: ObeliskV6.Forms.DiagonalDepth.no_sqrt5_int (a b : Int) (h : a * a = 5 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.no_sqrt5_int

/--
info: 'ObeliskV6.Forms.DiagonalDepth.no_sqrt5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.no_sqrt5

/--
info: ObeliskV6.Forms.DiagonalDepth.no_sqrt5 (q : Rat) : q * q ≠ 5
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.no_sqrt5

/--
info: 'ObeliskV6.Forms.DiagonalDepth.U_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.U_five

/--
info: ObeliskV6.Forms.DiagonalDepth.U_five (t δ : Rat) :
  4 * ObeliskV6.Forms.DiagonalDepth.U t δ 5 = (2 * (t * t) - 3 * δ) * (2 * (t * t) - 3 * δ) - 5 * (δ * δ)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.U_five

/--
info: 'ObeliskV6.Forms.DiagonalDepth.no_depth_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.no_depth_five

/--
info: ObeliskV6.Forms.DiagonalDepth.no_depth_five (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (hdet : ObeliskV6.Forms.DiagonalDepth.det g ≠ 0) (hg : ¬ObeliskV6.Forms.DiagonalDepth.IsScalar g) :
  ¬ObeliskV6.Forms.DiagonalDepth.IsScalar (ObeliskV6.Forms.DiagonalDepth.pow g 5)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.no_depth_five

/--
info: 'ObeliskV6.Forms.DiagonalDepth.not_scalar_of_movesAll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.not_scalar_of_movesAll

/--
info: ObeliskV6.Forms.DiagonalDepth.not_scalar_of_movesAll (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (h : ObeliskV6.Forms.DiagonalDepth.MovesAll g) : ¬ObeliskV6.Forms.DiagonalDepth.IsScalar g
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.not_scalar_of_movesAll

/--
info: 'ObeliskV6.Forms.DiagonalDepth.not_depth_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalDepth.not_depth_five

/--
info: ObeliskV6.Forms.DiagonalDepth.not_depth_five (g : ObeliskV6.Forms.DiagonalDepth.Mat)
  (hdet : ObeliskV6.Forms.DiagonalDepth.det g ≠ 0) : ¬ObeliskV6.Forms.DiagonalDepth.Depth g 5
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalDepth.not_depth_five
