import ObeliskV6.Bridges.Information.ChiSquare

/-! # Guard entries for `ObeliskV6.Bridges.Information.ChiSquare`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.ChiSquare — `ObeliskV6/Bridges/Information/ChiSquare.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Information.ChiSquare.RS : Nat → (Nat → Rat) → Rat :=
fun (k : Nat) (f : Nat → Rat) => ObeliskV6.Sums.S k f
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.RS

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.rowM : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) (a : Nat) => ObeliskV6.Bridges.Information.ChiSquare.RS n fun (b : Nat) => p a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.rowM

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.colM : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) (b : Nat) => ObeliskV6.Bridges.Information.ChiSquare.RS n fun (a : Nat) => p a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.colM

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.chiSq : Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (p q : Nat → Nat → Rat) =>
  ObeliskV6.Bridges.Information.ChiSquare.RS n fun (a : Nat) =>
    ObeliskV6.Bridges.Information.ChiSquare.RS n fun (b : Nat) => (p a b - q a b) * (p a b - q a b) / q a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.chiSq

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.chiInfo : Nat → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (p : Nat → Nat → Rat) =>
  ObeliskV6.Bridges.Information.ChiSquare.chiSq n p fun (a b : Nat) =>
    ObeliskV6.Bridges.Information.ChiSquare.rowM n p a * ObeliskV6.Bridges.Information.ChiSquare.colM n p b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.chiInfo

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.law : Nat → Rat → (Nat → Nat → Int) → Nat → Nat → Rat :=
fun (n : Nat) (ε : Rat) (t : Nat → Nat → Int) (a b : Nat) => 1 / ((↑n : Rat) * (↑n : Rat)) + ε * (↑(t a b) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.law

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_zero

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_zero (k : Nat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_zero

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_ext

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_ext {k : Nat} {f g : Nat → Rat} (h : ∀ (i : Nat), i < k → f i = g i) :
  ObeliskV6.Bridges.Information.ChiSquare.RS k f = ObeliskV6.Bridges.Information.ChiSquare.RS k g
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_ext

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_add

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_add (k : Nat) (f g : Nat → Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => f i + g i) =
    ObeliskV6.Bridges.Information.ChiSquare.RS k f + ObeliskV6.Bridges.Information.ChiSquare.RS k g
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_add

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_mul

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_mul (k : Nat) (c : Rat) (f : Nat → Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => c * f i) =
    c * ObeliskV6.Bridges.Information.ChiSquare.RS k f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_mul

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.RS_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.RS_const

/--
info: ObeliskV6.Bridges.Information.ChiSquare.RS_const (k : Nat) (c : Rat) :
  (ObeliskV6.Bridges.Information.ChiSquare.RS k fun (x : Nat) => c) = (↑k : Rat) * c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.RS_const

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.cast_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.cast_S

/--
info: ObeliskV6.Bridges.Information.ChiSquare.cast_S (k : Nat) (f : Nat → Int) :
  (↑(ObeliskV6.Tables.S k f) : Rat) = ObeliskV6.Bridges.Information.ChiSquare.RS k fun (i : Nat) => (↑(f i) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.cast_S

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'

/--
info: ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg' (e : Rat) : 0 ≤ e * e
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.sq_nonneg'

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.law_rowM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.law_rowM

/--
info: ObeliskV6.Bridges.Information.ChiSquare.law_rowM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (a : Nat) :
  ObeliskV6.Bridges.Information.ChiSquare.rowM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) a =
    1 / (↑n : Rat) + ε * (↑(ObeliskV6.Tables.rowSum n t a) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.law_rowM

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.law_colM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.law_colM

/--
info: ObeliskV6.Bridges.Information.ChiSquare.law_colM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (b : Nat) :
  ObeliskV6.Bridges.Information.ChiSquare.colM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) b =
    1 / (↑n : Rat) + ε * (↑(ObeliskV6.Tables.colSum n t b) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.law_colM

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden

/--
info: ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
  (t : Nat → Nat → Int) :
  ((∀ (a : Nat),
        a < n →
          ObeliskV6.Bridges.Information.ChiSquare.rowM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) a =
            1 / (↑n : Rat)) ∧
      ∀ (b : Nat),
        b < n →
          ObeliskV6.Bridges.Information.ChiSquare.colM n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) b =
            1 / (↑n : Rat)) ↔
    ObeliskV6.Tables.Hidden n t
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.uniform_margins_iff_hidden

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
  (ht : ObeliskV6.Tables.Hidden n t) :
  ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) =
    2 * ((↑n : Rat) * (↑n : Rat)) * (ε * ε) * (↑(ObeliskV6.Tables.Q n t) : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
  (ht : ObeliskV6.Tables.Hidden n t) :
  0 ≤ ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_nonneg

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff

/--
info: ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
  (t : Nat → Nat → Int) (ht : ObeliskV6.Tables.Hidden n t) :
  ObeliskV6.Bridges.Information.ChiSquare.chiInfo n (ObeliskV6.Bridges.Information.ChiSquare.law n ε t) = 0 ↔
    ObeliskV6.Tables.Q n t = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.chiInfo_law_hidden_eq_zero_iff

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.weighted : Nat → Nat → Rat :=
fun (a _b : Nat) => (if a = 0 then 1 / 2 else 1 / 4) * (1 / 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.weighted

/--
info: def ObeliskV6.Bridges.Information.ChiSquare.weightedChi : (Nat → Nat → Int) → Rat :=
fun (t : Nat → Nat → Int) =>
  ObeliskV6.Bridges.Information.ChiSquare.chiSq 3
    (fun (a b : Nat) => ObeliskV6.Bridges.Information.ChiSquare.weighted a b + (↑(t a b) : Rat))
    ObeliskV6.Bridges.Information.ChiSquare.weighted
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.ChiSquare.weightedChi

/--
info: 'ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break

/--
info: ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break :
  ObeliskV6.Tables.Q 3 (ObeliskV6.Tables.sq 2 0 0) = 2 ∧
    ObeliskV6.Tables.Q 3 (ObeliskV6.Tables.sq 2 1 1) = 2 ∧
      ObeliskV6.Bridges.Information.ChiSquare.weightedChi (ObeliskV6.Tables.sq 2 0 0) = 36 ∧
        ObeliskV6.Bridges.Information.ChiSquare.weightedChi (ObeliskV6.Tables.sq 2 1 1) = 48
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.ChiSquare.weighted_margins_break
