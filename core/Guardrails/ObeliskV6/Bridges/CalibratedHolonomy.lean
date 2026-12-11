import ObeliskV6.Bridges.CalibratedHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.CalibratedHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CalibratedHolonomy — `core/ObeliskV6/Bridges/CalibratedHolonomy.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.CalibratedHolonomy.Mat2 : Type → Type :=
fun (α : Type) => (α × α) × α × α
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.Mat2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.I2 : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α :=
fun {α : Type} [Lean.Grind.Field α] => ((1, 0), 0, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.I2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.negI2 : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α :=
fun {α : Type} [Lean.Grind.Field α] => ((-1, 0), 0, -1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.negI2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.det2 : {α : Type} →
  [Lean.Grind.Field α] → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α → α :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α) =>
  M.fst.fst * M.snd.snd - M.fst.snd * M.snd.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.det2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.mul2 : {α : Type} →
  [Lean.Grind.Field α] →
    ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α →
      ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α :=
fun {α : Type} [Lean.Grind.Field α] (M N : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α) =>
  ((M.fst.fst * N.fst.fst + M.fst.snd * N.snd.fst, M.fst.fst * N.fst.snd + M.fst.snd * N.snd.snd),
    M.snd.fst * N.fst.fst + M.snd.snd * N.snd.fst, M.snd.fst * N.fst.snd + M.snd.snd * N.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.mul2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.act2 : {α : Type} →
  [Lean.Grind.Field α] →
    ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (M : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α)
    (v : Obelisk.ExteriorField.Port α) =>
  { u := M.fst.fst * v.u + M.fst.snd * v.v, v := M.snd.fst * v.u + M.snd.snd * v.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.act2

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.D : {α : Type} →
  [Lean.Grind.Field α] → α → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α :=
fun {α : Type} [Lean.Grind.Field α] (t : α) => ((t, 0), 0, t⁻¹)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.D

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.R : {α : Type} →
  [Lean.Grind.Field α] → α → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α :=
fun {α : Type} [Lean.Grind.Field α] (t : α) => ((0, -t⁻¹), t, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.R

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.det2_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.det2_D

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.det2_D {α : Type} [Lean.Grind.Field α] (t : α) (ht : t ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.det2 (ObeliskV6.Bridges.CalibratedHolonomy.D t) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.det2_D

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.det2_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.det2_R

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.det2_R {α : Type} [Lean.Grind.Field α] (t : α) (ht : t ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.det2 (ObeliskV6.Bridges.CalibratedHolonomy.R t) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.det2_R

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.D_mul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.D_mul_D

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.D_mul_D {α : Type} [Lean.Grind.Field α] (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.D a)
      (ObeliskV6.Bridges.CalibratedHolonomy.D b) =
    ObeliskV6.Bridges.CalibratedHolonomy.D (a * b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.D_mul_D

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.D_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.D_inv

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.D_inv {α : Type} [Lean.Grind.Field α] (t : α) (ht : t ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.D t)
      (ObeliskV6.Bridges.CalibratedHolonomy.D t⁻¹) =
    ObeliskV6.Bridges.CalibratedHolonomy.I2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.D_inv

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.R_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.R_sq

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.R_sq {α : Type} [Lean.Grind.Field α] (t : α) (ht : t ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.R t)
      (ObeliskV6.Bridges.CalibratedHolonomy.R t) =
    ObeliskV6.Bridges.CalibratedHolonomy.negI2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.R_sq

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.R_mul_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.R_mul_R

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.R_mul_R {α : Type} [Lean.Grind.Field α] (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.R a)
      (ObeliskV6.Bridges.CalibratedHolonomy.R b) =
    ObeliskV6.Bridges.CalibratedHolonomy.D (-b / a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.R_mul_R

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.gauge_conj_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.gauge_conj_R

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.gauge_conj_R {α : Type} [Lean.Grind.Field α] (g t : α) (hg : g ≠ 0) (ht : t ≠ 0) :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2
      (ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.D g)
        (ObeliskV6.Bridges.CalibratedHolonomy.R t))
      (ObeliskV6.Bridges.CalibratedHolonomy.D g⁻¹) =
    ObeliskV6.Bridges.CalibratedHolonomy.R (t / (g * g))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.gauge_conj_R

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.normalizer_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.normalizer_classification

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.normalizer_classification {α : Type} [Lean.Grind.Field α]
  (M : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 α) (hdet : ObeliskV6.Bridges.CalibratedHolonomy.det2 M = 1)
  (hnorm : M.snd.fst = 0 ∧ M.fst.snd = 0 ∨ M.fst.fst = 0 ∧ M.snd.snd = 0) :
  ∃ (t : α), t ≠ 0 ∧ (M = ObeliskV6.Bridges.CalibratedHolonomy.D t ∨ M = ObeliskV6.Bridges.CalibratedHolonomy.R t)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.normalizer_classification

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.powRat : Rat → Nat → Rat :=
fun (t : Rat) (x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.CalibratedHolonomy.powRat._f t)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.powRat

/--
info: def ObeliskV6.Bridges.CalibratedHolonomy.pow2 : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 Rat →
  Nat → ObeliskV6.Bridges.CalibratedHolonomy.Mat2 Rat :=
fun (M : ObeliskV6.Bridges.CalibratedHolonomy.Mat2 Rat) (x : Nat) =>
  Nat.brecOn x (ObeliskV6.Bridges.CalibratedHolonomy.pow2._f M)
-/
#guard_msgs in
#print ObeliskV6.Bridges.CalibratedHolonomy.pow2

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_ne_zero

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_ne_zero (t : Rat) (ht : t ≠ 0) (k : Nat) :
  ObeliskV6.Bridges.CalibratedHolonomy.powRat t k ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_ne_zero

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.pow2_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.pow2_D

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.pow2_D (t : Rat) (ht : t ≠ 0) (k : Nat) :
  ObeliskV6.Bridges.CalibratedHolonomy.pow2 (ObeliskV6.Bridges.CalibratedHolonomy.D t) k =
    ObeliskV6.Bridges.CalibratedHolonomy.D (ObeliskV6.Bridges.CalibratedHolonomy.powRat t k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.pow2_D

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.nat_pow_gt_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.nat_pow_gt_one

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.nat_pow_gt_one (a : Nat) (ha : 1 < a) (n : Nat) : 0 < n → 1 < a ^ n
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.nat_pow_gt_one

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.nat_eq_of_pow_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.nat_eq_of_pow_eq

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.nat_eq_of_pow_eq (a b n : Nat) (hn : 0 < n) (h : a ^ n = b ^ n) : a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.nat_eq_of_pow_eq

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_pos

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_pos (t : Rat) (h0 : 0 < t) (n : Nat) :
  0 < ObeliskV6.Bridges.CalibratedHolonomy.powRat t n
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_pos

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_abs_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_abs_ge

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_abs_ge (t : Rat) (ht : 1 < t) (n : Nat) :
  0 < n → 1 < ObeliskV6.Bridges.CalibratedHolonomy.powRat t n
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_abs_ge

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_lt_one

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_lt_one (t : Rat) (h0 : 0 < t) (ht : t < 1) (n : Nat) :
  0 < n → ObeliskV6.Bridges.CalibratedHolonomy.powRat t n < 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_lt_one

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_neg

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_neg (t : Rat) (n : Nat) :
  ObeliskV6.Bridges.CalibratedHolonomy.powRat (-t) n =
    (if n % 2 = 0 then 1 else -1) * ObeliskV6.Bridges.CalibratedHolonomy.powRat t n
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_neg

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.rat_root_of_unity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.rat_root_of_unity

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.rat_root_of_unity (t : Rat) (n : Nat) (hn : 0 < n)
  (h : ObeliskV6.Bridges.CalibratedHolonomy.powRat t n = 1) : t = 1 ∨ t = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.rat_root_of_unity

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_pos

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_pos (k : Nat) : 0 < ObeliskV6.Bridges.CalibratedHolonomy.powRat 2 k
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_pos

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_strictMono

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_strictMono (j k : Nat) :
  j < k → ObeliskV6.Bridges.CalibratedHolonomy.powRat 2 j < ObeliskV6.Bridges.CalibratedHolonomy.powRat 2 k
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.powRat_two_strictMono

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.odd_loops_infinite_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.odd_loops_infinite_orbit

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.odd_loops_infinite_orbit :
  ObeliskV6.Bridges.CalibratedHolonomy.mul2 (ObeliskV6.Bridges.CalibratedHolonomy.R 1)
        (ObeliskV6.Bridges.CalibratedHolonomy.R 2) =
      ObeliskV6.Bridges.CalibratedHolonomy.D (-2) ∧
    (∀ (j k : Nat),
        j < k →
          ObeliskV6.Bridges.CalibratedHolonomy.act2
              (ObeliskV6.Bridges.CalibratedHolonomy.pow2 (ObeliskV6.Bridges.CalibratedHolonomy.D (-2)) j)
              { u := 1, v := 1 } ≠
            ObeliskV6.Bridges.CalibratedHolonomy.act2
              (ObeliskV6.Bridges.CalibratedHolonomy.pow2 (ObeliskV6.Bridges.CalibratedHolonomy.D (-2)) k)
              { u := 1, v := 1 }) ∧
      ∀ (j k : Nat),
        j < k →
          Obelisk.ExteriorField.bracket
              (ObeliskV6.Bridges.CalibratedHolonomy.act2
                (ObeliskV6.Bridges.CalibratedHolonomy.pow2 (ObeliskV6.Bridges.CalibratedHolonomy.D (-2)) j)
                { u := 1, v := 1 })
              (ObeliskV6.Bridges.CalibratedHolonomy.act2
                (ObeliskV6.Bridges.CalibratedHolonomy.pow2 (ObeliskV6.Bridges.CalibratedHolonomy.D (-2)) k)
                { u := 1, v := 1 }) ≠
            0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.odd_loops_infinite_orbit

/--
info: 'ObeliskV6.Bridges.CalibratedHolonomy.two_L_plus_one_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CalibratedHolonomy.two_L_plus_one_counterexample

/--
info: ObeliskV6.Bridges.CalibratedHolonomy.two_L_plus_one_counterexample :
  have A := ((-1, 0), 0, 1);
  have B := ((-1, 1), 0, 1);
  have e1 := { u := 1, v := 0 };
  have v := { u := 0, v := 1 };
  ObeliskV6.Bridges.CalibratedHolonomy.act2 A e1 = { u := -1, v := 0 } ∧
    ObeliskV6.Bridges.CalibratedHolonomy.act2 B e1 = { u := -1, v := 0 } ∧
      (∀ (u : Obelisk.ExteriorField.Port Rat),
          Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.CalibratedHolonomy.act2 A u) u = 0 →
            Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.CalibratedHolonomy.act2 B u) u = 0 → u.v = 0) ∧
        Obelisk.ExteriorField.bracket e1 v ≠ 0 ∧
          ObeliskV6.Bridges.CalibratedHolonomy.act2 A v = v ∧
            ObeliskV6.Bridges.CalibratedHolonomy.act2 B v = { u := 1, v := 1 } ∧
              ObeliskV6.Bridges.CalibratedHolonomy.act2 B v ≠ v
-/
#guard_msgs in
#check ObeliskV6.Bridges.CalibratedHolonomy.two_L_plus_one_counterexample
