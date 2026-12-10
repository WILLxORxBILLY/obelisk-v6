import ObeliskV6.Analysis.Games.ParityWynerTangent

/-! # Guard entries for `ObeliskV6.Analysis.Games.ParityWynerTangent`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.ParityWynerTangent — `ObeliskV6/Analysis/Games/ParityWynerTangent.lean` -/

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.A : ℝ → ℝ :=
fun (a : ℝ) => (Real.log (1 + a) - Real.log (1 - a)) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.A

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_fN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_fN

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_fN {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
  HasDerivAt ObeliskV6.Analysis.Games.ParityWyner.fN (ObeliskV6.Analysis.Games.ParityWyner.A a) a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_fN

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_A

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_A {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
  HasDerivAt ObeliskV6.Analysis.Games.ParityWyner.A (1 / (1 - a ^ 2)) a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_A

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.A_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.A_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.A_nonneg {a : ℝ} (h0 : 0 ≤ a) (h2 : a < 1) :
  0 ≤ ObeliskV6.Analysis.Games.ParityWyner.A a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.A_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.A_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.A_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.A_zero : ObeliskV6.Analysis.Games.ParityWyner.A 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.A_zero

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuousOn_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuousOn_A

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuousOn_A :
  ContinuousOn ObeliskV6.Analysis.Games.ParityWyner.A (Set.Ioo (-1) 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuousOn_A

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.Q : ℕ → ℝ → ℝ :=
fun (n : ℕ) (a : ℝ) => a / (1 - a ^ 2) - ((↑n : ℝ) - 1) * ObeliskV6.Analysis.Games.ParityWyner.A a
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.Q

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Q

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Q (n : ℕ) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
  HasDerivAt (ObeliskV6.Analysis.Games.ParityWyner.Q n) (((↑n : ℝ) * a ^ 2 - ((↑n : ℝ) - 2)) / (1 - a ^ 2) ^ 2) a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Q

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuousOn_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuousOn_Q

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuousOn_Q (n : ℕ) :
  ContinuousOn (ObeliskV6.Analysis.Games.ParityWyner.Q n) (Set.Ioo (-1) 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuousOn_Q

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Q_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Q_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Q_zero (n : ℕ) : ObeliskV6.Analysis.Games.ParityWyner.Q n 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Q_zero

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.H : ℕ → ℝ → ℝ :=
fun (n : ℕ) (a : ℝ) =>
  a * ObeliskV6.Analysis.Games.ParityWyner.A a - (↑n : ℝ) * ObeliskV6.Analysis.Games.ParityWyner.fN a
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.H

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_H

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_H (n : ℕ) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
  HasDerivAt (ObeliskV6.Analysis.Games.ParityWyner.H n) (ObeliskV6.Analysis.Games.ParityWyner.Q n a) a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_H

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuousOn_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuousOn_H

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuousOn_H (n : ℕ) :
  ContinuousOn (ObeliskV6.Analysis.Games.ParityWyner.H n) (Set.Ioo (-1) 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuousOn_H

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.H_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.H_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.H_zero (n : ℕ) : ObeliskV6.Analysis.Games.ParityWyner.H n 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.H_zero

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.r : ℕ → ℝ → ℝ :=
fun (n : ℕ) (a : ℝ) => ObeliskV6.Analysis.Games.ParityWyner.A a / a ^ (n - 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.r

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_r

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_r {n : ℕ} (hn : 0 < n) {a : ℝ} (h0 : 0 < a) (h2 : a < 1) :
  HasDerivAt (ObeliskV6.Analysis.Games.ParityWyner.r n) (ObeliskV6.Analysis.Games.ParityWyner.Q n a / a ^ n) a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_r

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuousOn_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuousOn_r

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuousOn_r {n : ℕ} (hn : 0 < n) :
  ContinuousOn (ObeliskV6.Analysis.Games.ParityWyner.r n) (Set.Ioo 0 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuousOn_r

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.mono_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.mono_Icc

/--
info: ObeliskV6.Analysis.Games.ParityWyner.mono_Icc {f f' : ℝ → ℝ} {x y : ℝ} (hf : ContinuousOn f (Set.Icc x y))
  (hd : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f' t) t) (hs : ∀ t ∈ Set.Ioo x y, 0 ≤ f' t) : MonotoneOn f (Set.Icc x y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.mono_Icc

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.anti_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.anti_Icc

/--
info: ObeliskV6.Analysis.Games.ParityWyner.anti_Icc {f f' : ℝ → ℝ} {x y : ℝ} (hf : ContinuousOn f (Set.Icc x y))
  (hd : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f' t) t) (hs : ∀ t ∈ Set.Ioo x y, f' t ≤ 0) : AntitoneOn f (Set.Icc x y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.anti_Icc

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.santi_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.santi_Icc

/--
info: ObeliskV6.Analysis.Games.ParityWyner.santi_Icc {f f' : ℝ → ℝ} {x y : ℝ} (hf : ContinuousOn f (Set.Icc x y))
  (hd : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f' t) t) (hs : ∀ t ∈ Set.Ioo x y, f' t < 0) : StrictAntiOn f (Set.Icc x y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.santi_Icc

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.a1 : ℕ → ℝ :=
fun (n : ℕ) => √(((↑n : ℝ) - 2) / (↑n : ℝ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.a1

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.a1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.a1_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.a1_nonneg (n : ℕ) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.a1 n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.a1_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.a1_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.a1_lt_one

/--
info: ObeliskV6.Analysis.Games.ParityWyner.a1_lt_one {n : ℕ} (hn : 0 < n) : ObeliskV6.Analysis.Games.ParityWyner.a1 n < 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.a1_lt_one

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.a1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.a1_sq

/--
info: ObeliskV6.Analysis.Games.ParityWyner.a1_sq {n : ℕ} (hn : 2 ≤ n) :
  ObeliskV6.Analysis.Games.ParityWyner.a1 n ^ 2 = ((↑n : ℝ) - 2) / (↑n : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.a1_sq

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Qd_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Qd_neg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Qd_neg {n : ℕ} {t : ℝ} (ht0 : 0 < t)
  (ht : t < ObeliskV6.Analysis.Games.ParityWyner.a1 n) : ((↑n : ℝ) * t ^ 2 - ((↑n : ℝ) - 2)) / (1 - t ^ 2) ^ 2 < 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Qd_neg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Qd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Qd_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Qd_nonneg {n : ℕ} {t : ℝ} (ht : ObeliskV6.Analysis.Games.ParityWyner.a1 n ≤ t) :
  0 ≤ ((↑n : ℝ) * t ^ 2 - ((↑n : ℝ) - 2)) / (1 - t ^ 2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Qd_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Q_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Q_neg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Q_neg {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a)
  (ha : a ≤ ObeliskV6.Analysis.Games.ParityWyner.a1 n) : ObeliskV6.Analysis.Games.ParityWyner.Q n a < 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Q_neg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Q_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Q_mono

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Q_mono {n : ℕ} {x y : ℝ} (hx : ObeliskV6.Analysis.Games.ParityWyner.a1 n ≤ x)
  (hxy : x ≤ y) (hy : y < 1) : ObeliskV6.Analysis.Games.ParityWyner.Q n x ≤ ObeliskV6.Analysis.Games.ParityWyner.Q n y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Q_mono

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Q_nonneg_of_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Q_nonneg_of_H

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Q_nonneg_of_H {n : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b) :
  0 ≤ ObeliskV6.Analysis.Games.ParityWyner.Q n b ∧ ObeliskV6.Analysis.Games.ParityWyner.a1 n < b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Q_nonneg_of_H

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.split

/--
info: ObeliskV6.Analysis.Games.ParityWyner.split {n : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b) :
  ∃ (c : ℝ),
    0 ≤ c ∧
      c ≤ b ∧
        (∀ (t : ℝ), 0 < t → t ≤ c → ObeliskV6.Analysis.Games.ParityWyner.Q n t ≤ 0) ∧
          ∀ (t : ℝ), c ≤ t → t < 1 → 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.Q n t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.split

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.Dfun : ℕ → ℝ → ℝ → ℝ :=
fun (n : ℕ) (b a : ℝ) =>
  (↑n : ℝ) * ObeliskV6.Analysis.Games.ParityWyner.fN a - ObeliskV6.Analysis.Games.ParityWyner.r n b * a ^ n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.Dfun

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuous_Dfun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuous_Dfun

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuous_Dfun (n : ℕ) (b : ℝ) :
  Continuous (ObeliskV6.Analysis.Games.ParityWyner.Dfun n b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuous_Dfun

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Dfun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Dfun

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Dfun {n : ℕ} (hn : 0 < n) (b : ℝ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
  HasDerivAt (ObeliskV6.Analysis.Games.ParityWyner.Dfun n b)
    ((↑n : ℝ) * a ^ (n - 1) * (ObeliskV6.Analysis.Games.ParityWyner.r n a - ObeliskV6.Analysis.Games.ParityWyner.r n b))
    a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_Dfun

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Dfun_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Dfun_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Dfun_zero {n : ℕ} (hn : 0 < n) (b : ℝ) :
  ObeliskV6.Analysis.Games.ParityWyner.Dfun n b 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Dfun_zero

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.Dfun_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.Dfun_self

/--
info: ObeliskV6.Analysis.Games.ParityWyner.Dfun_self {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
  ObeliskV6.Analysis.Games.ParityWyner.Dfun n b b = -ObeliskV6.Analysis.Games.ParityWyner.H n b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.Dfun_self

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.supporting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.supporting

/--
info: ObeliskV6.Analysis.Games.ParityWyner.supporting {n : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b) (a : ℝ) :
  0 ≤ a → a ≤ 1 → ObeliskV6.Analysis.Games.ParityWyner.Dfun n b b ≤ ObeliskV6.Analysis.Games.ParityWyner.Dfun n b a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.supporting

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.rpow_inv_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.rpow_inv_pow

/--
info: ObeliskV6.Analysis.Games.ParityWyner.rpow_inv_pow {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
  (z ^ (1 / (↑n : ℝ))) ^ n = z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.rpow_inv_pow

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.pow_rpow_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.pow_rpow_inv

/--
info: ObeliskV6.Analysis.Games.ParityWyner.pow_rpow_inv {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
  (b ^ n) ^ (1 / (↑n : ℝ)) = b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.pow_rpow_inv

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.minorant

/--
info: ObeliskV6.Analysis.Games.ParityWyner.minorant {n : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b) (z : ℝ) :
  0 ≤ z →
    z ≤ 1 →
      ObeliskV6.Analysis.Games.ParityWyner.Dfun n b b + ObeliskV6.Analysis.Games.ParityWyner.r n b * z ≤
        ObeliskV6.Analysis.Games.ParityWyner.g n z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.minorant

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.r_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.r_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.r_nonneg {n : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
  0 ≤ ObeliskV6.Analysis.Games.ParityWyner.r n b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.r_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_curved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_curved

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_curved {n : ℕ} (hn : 0 < n) {b lam : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b) (hl : |lam| = b ^ n) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
    ObeliskV6.Analysis.Games.ParityWyner.g n lam - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_curved

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.exists_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.exists_tangent

/--
info: ObeliskV6.Analysis.Games.ParityWyner.exists_tangent {n : ℕ} (hn : 3 ≤ n) :
  ∃ (a : ℝ), ObeliskV6.Analysis.Games.ParityWyner.a1 n < a ∧ a < 1 ∧ ObeliskV6.Analysis.Games.ParityWyner.H n a = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.exists_tangent

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_mono

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  ObeliskV6.Analysis.Games.ParityWyner.fN x ≤ ObeliskV6.Analysis.Games.ParityWyner.fN y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_mono

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.tangent_touch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.tangent_touch

/--
info: ObeliskV6.Analysis.Games.ParityWyner.tangent_touch {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a)
  (hH : ObeliskV6.Analysis.Games.ParityWyner.H n a = 0) :
  (↑n : ℝ) * ObeliskV6.Analysis.Games.ParityWyner.fN a = ObeliskV6.Analysis.Games.ParityWyner.r n a * a ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.tangent_touch

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.H_nonneg_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.H_nonneg_above

/--
info: ObeliskV6.Analysis.Games.ParityWyner.H_nonneg_above {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
  (hb1 : b < 1) (hH : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n a) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.H n b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.H_nonneg_above

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_explicit

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_explicit {n : ℕ} (hn : 3 ≤ n) :
  ∃ (a : ℝ),
    ObeliskV6.Analysis.Games.ParityWyner.a1 n < a ∧
      a < 1 ∧
        ObeliskV6.Analysis.Games.ParityWyner.H n a = 0 ∧
          (∀ (lam : ℝ),
              |lam| ≤ a ^ n →
                ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
                  ObeliskV6.Analysis.Games.ParityWyner.r n a * |lam| - ObeliskV6.Analysis.Games.ParityWyner.fN lam) ∧
            ∀ (lam : ℝ),
              a ^ n ≤ |lam| →
                |lam| < 1 →
                  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
                    ObeliskV6.Analysis.Games.ParityWyner.g n lam - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_explicit

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_two

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_two {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 2) {lam : ℝ} (hl0 : 0 < |lam|)
  (hl1 : |lam| < 1) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
    ObeliskV6.Analysis.Games.ParityWyner.g n lam - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_two

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.tangentPt : ℕ → ℝ :=
fun (n : ℕ) => if h : 3 ≤ n then Classical.choose ⋯ else 1 / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.tangentPt

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.kappa : ℕ → ℝ :=
fun (n : ℕ) => ObeliskV6.Analysis.Games.ParityWyner.r n (ObeliskV6.Analysis.Games.ParityWyner.tangentPt n)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.kappa

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.tangentPt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.tangentPt_spec

/--
info: ObeliskV6.Analysis.Games.ParityWyner.tangentPt_spec {n : ℕ} (h : 3 ≤ n) :
  ObeliskV6.Analysis.Games.ParityWyner.a1 n < ObeliskV6.Analysis.Games.ParityWyner.tangentPt n ∧
    ObeliskV6.Analysis.Games.ParityWyner.tangentPt n < 1 ∧
      ObeliskV6.Analysis.Games.ParityWyner.H n (ObeliskV6.Analysis.Games.ParityWyner.tangentPt n) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.tangentPt_spec

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.kappa_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.kappa_bounds

/--
info: ObeliskV6.Analysis.Games.ParityWyner.kappa_bounds {n : ℕ} (h : 3 ≤ n) :
  ObeliskV6.Analysis.Games.ParityWyner.fN (ObeliskV6.Analysis.Games.ParityWyner.a1 n) ≤
      ObeliskV6.Analysis.Games.ParityWyner.kappa n / (↑n : ℝ) ∧
    ObeliskV6.Analysis.Games.ParityWyner.kappa n / (↑n : ℝ) ≤ Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.kappa_bounds

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.kappa_div_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.kappa_div_tendsto

/--
info: ObeliskV6.Analysis.Games.ParityWyner.kappa_div_tendsto :
  Filter.Tendsto (fun (n : ℕ) => ObeliskV6.Analysis.Games.ParityWyner.kappa n / (↑n : ℝ)) Filter.atTop
    (nhds (Real.log 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.kappa_div_tendsto
