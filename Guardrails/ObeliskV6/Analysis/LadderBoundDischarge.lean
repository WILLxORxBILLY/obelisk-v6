import ObeliskV6.Analysis.LadderBoundDischarge

/-! # Guard entries for `ObeliskV6.Analysis.LadderBoundDischarge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.LadderBoundDischarge — `ObeliskV6/Analysis/LadderBoundDischarge.lean` -/

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.dR.{u_1} : {A : Type u_1} →
  [CommRing A] →
    {n d : ℕ} →
      ((Fin d → ObeliskV6.Analysis.LadderBound.V n) → A) → (Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) → A :=
fun {A : Type u_1} [CommRing A] {n d : ℕ} (f : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → A)
    (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
  (f fun (i : Fin d) => g i.succ) +
    ∑ j : Fin (d + 1),
      (-1) ^ ((↑j : ℕ) + 1) * f (j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.dR

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dQ_eq_dR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dQ_eq_dR

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dQ_eq_dR {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d) :
  ObeliskV6.Analysis.LadderBound.dQ f = ObeliskV6.Analysis.LadderBoundDischarge.dR f
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dQ_eq_dR

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dZ_eq_dR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dZ_eq_dR

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dZ_eq_dR {n d : ℕ} (K : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) :
  ObeliskV6.Analysis.LadderBound.dZ K = ObeliskV6.Analysis.LadderBoundDischarge.dR K
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dZ_eq_dR

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_zero

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_zero {n k : ℕ} (s : ObeliskV6.Analysis.LadderBound.V n)
  (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  Fin.contractNth 0 (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) (Fin.cons s x) =
    Fin.cons (s + x 0) fun (i : Fin k) => x i.succ
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_zero

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_succ

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_succ {n k : ℕ} (s : ObeliskV6.Analysis.LadderBound.V n)
  (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) (j : Fin (k + 1)) :
  j.succ.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) (Fin.cons s x) =
    Fin.cons s (j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.contract_cons_succ

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.avg.{u_1} : {A : Type u_1} →
  [CommRing A] →
    {n k : ℕ} →
      ((Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) → A) → (Fin k → ObeliskV6.Analysis.LadderBound.V n) → A :=
fun {A : Type u_1} [CommRing A] {n k : ℕ} (h : (Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) → A)
    (x : Fin k → ObeliskV6.Analysis.LadderBound.V n) =>
  ∑ s : ObeliskV6.Analysis.LadderBound.V n, h (Fin.cons s x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.avg

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.sum_dR_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.sum_dR_cons

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.sum_dR_cons.{u_1} {A : Type u_1} [CommRing A] {n k : ℕ}
  (h : (Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) → A) (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ∑ s : ObeliskV6.Analysis.LadderBound.V n, ObeliskV6.Analysis.LadderBoundDischarge.dR h (Fin.cons s x) =
    (↑(Fintype.card (ObeliskV6.Analysis.LadderBound.V n)) : A) * h x -
      ObeliskV6.Analysis.LadderBoundDischarge.dR (ObeliskV6.Analysis.LadderBoundDischarge.avg h) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.sum_dR_cons

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.card_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.card_V

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.card_V (n : ℕ) : Fintype.card (ObeliskV6.Analysis.LadderBound.V n) = 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.card_V

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.pow_mul_eq_dR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.pow_mul_eq_dR

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.pow_mul_eq_dR.{u_1} {A : Type u_1} [CommRing A] {n k : ℕ}
  {h : (Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) → A}
  (hh :
    ∀ (g : Fin (k + 1 + 1) → ObeliskV6.Analysis.LadderBound.V n), ObeliskV6.Analysis.LadderBoundDischarge.dR h g = 0)
  (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  2 ^ n * h x = ObeliskV6.Analysis.LadderBoundDischarge.dR (ObeliskV6.Analysis.LadderBoundDischarge.avg h) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.pow_mul_eq_dR

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dR_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dR_const_mul

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dR_const_mul.{u_1} {A : Type u_1} [CommRing A] {n d : ℕ} (a : A)
  (f : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → A) (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBoundDischarge.dR (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => a * f x) g =
    a * ObeliskV6.Analysis.LadderBoundDischarge.dR f g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dR_const_mul

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dR_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dR_add

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dR_add.{u_1} {A : Type u_1} [CommRing A] {n d : ℕ}
  (f f' : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → A) (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBoundDischarge.dR (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => f x + f' x) g =
    ObeliskV6.Analysis.LadderBoundDischarge.dR f g + ObeliskV6.Analysis.LadderBoundDischarge.dR f' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dR_add

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dR_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dR_sub

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dR_sub.{u_1} {A : Type u_1} [CommRing A] {n d : ℕ}
  (f f' : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → A) (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBoundDischarge.dR (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => f x - f' x) g =
    ObeliskV6.Analysis.LadderBoundDischarge.dR f g - ObeliskV6.Analysis.LadderBoundDischarge.dR f' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dR_sub

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dR_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dR_map

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dR_map.{u_1, u_2} {A : Type u_1} {B : Type u_2} [CommRing A] [CommRing B]
  (φ : A →+* B) {n d : ℕ} (f : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → A)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBoundDischarge.dR (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => (φ : A → B) (f x))
      g =
    (φ : A → B) (ObeliskV6.Analysis.LadderBoundDischarge.dR f g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dR_map

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.dZ_dZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.dZ_dZ

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.dZ_dZ {n d : ℕ} (K : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ)
  (g : Fin (d + 2) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dZ (ObeliskV6.Analysis.LadderBound.dZ K) g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.dZ_dZ

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.rational_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.rational_exact

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.rational_exact {n k : ℕ} {h : ObeliskV6.Analysis.LadderBound.QCochain n (k + 1)}
  (hh : ∀ (g : Fin (k + 1 + 1) → ObeliskV6.Analysis.LadderBound.V n), ObeliskV6.Analysis.LadderBound.dQ h g = 0) :
  ∃ (β : ObeliskV6.Analysis.LadderBound.QCochain n k),
    ∀ (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n), h x = ObeliskV6.Analysis.LadderBound.dQ β x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.rational_exact

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ : {n d : ℕ} →
  ((Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) → Prop :=
fun {n d : ℕ} (z : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) =>
  ∀ (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n), ObeliskV6.Analysis.LadderBound.dZ z g = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.integral_pow_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.integral_pow_exact

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.integral_pow_exact {n k : ℕ}
  {z : (Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n) → ℤ}
  (hz : ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ z) :
  ∃ (c : (Fin k → ObeliskV6.Analysis.LadderBound.V n) → ℤ),
    ∀ (x : Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V n), 2 ^ n * z x = ObeliskV6.Analysis.LadderBound.dZ c x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.integral_pow_exact

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled : ℕ → ℕ → ℤ → Prop :=
fun (m k : ℕ) (N : ℤ) =>
  ∀ (z : (Fin (k + 2) → ObeliskV6.Analysis.LadderBound.V m) → ℤ),
    ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ z →
      ∃ (c : (Fin (k + 1) → ObeliskV6.Analysis.LadderBound.V m) → ℤ),
        ∀ (x : Fin (k + 2) → ObeliskV6.Analysis.LadderBound.V m), N * z x = ObeliskV6.Analysis.LadderBound.dZ c x
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo : Prop :=
∀ (m k : ℕ), ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m k 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_pow

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_pow (m k : ℕ) :
  ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m k (2 ^ m)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_pow

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_of_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_of_dvd

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_of_dvd {m k : ℕ} {N N' : ℤ}
  (h : ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m k N) (hd : N ∣ N') :
  ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m k N'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.integralKilled_of_dvd

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.cocycleZ_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.cocycleZ_floor

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.cocycleZ_floor {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n d}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) :
  ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
    ⌊ObeliskV6.Analysis.LadderBound.dQ f x⌋
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.cocycleZ_floor

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_mul_of_bock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_mul_of_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_mul_of_bock {m d : ℕ} {e : ℤ}
  (hK : ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m d (2 * e))
  {f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hb : ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)) :
  ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) =>
    (↑e : ℚ) * f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_mul_of_bock

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt : ℕ → Prop :=
fun (m : ℕ) =>
  ∀ (d : ℕ) (f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f →
      ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f) →
        ObeliskV6.Analysis.LadderBound.CoboundaryQ f
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff_at

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff_at :
  ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo ↔
    ∀ (m : ℕ), ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt m
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff_at

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_of_killed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_of_killed

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_of_killed {m : ℕ}
  (h : ∀ (d : ℕ), ObeliskV6.Analysis.LadderBoundDischarge.IntegralKilled m d 2) :
  ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt m
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_of_killed

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_of_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_of_integral

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_of_integral
  (h : ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo) :
  ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_of_integral

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.integral_of_bocksteinExponentTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.integral_of_bocksteinExponentTwo

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.integral_of_bocksteinExponentTwo
  (h : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo) :
  ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.integral_of_bocksteinExponentTwo

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff :
  ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo ↔ ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwo_iff

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_le_one

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_le_one {m : ℕ} (hm : m ≤ 1) :
  ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt m
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bocksteinExponentTwoAt_le_one

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_pow_of_bock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_pow_of_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_pow_of_bock {m d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hb : ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)) :
  ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) =>
    2 ^ (m - 1) * f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.coboundaryQ_pow_of_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.not_coboundaryB_of_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.not_coboundaryB_of_pow

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.not_coboundaryB_of_pow {m d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (h :
    ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) =>
        2 ^ (m - 1) * f x) :
  ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.not_coboundaryB_of_pow

/--
info: def ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper : {n d : ℕ} →
  ObeliskV6.Analysis.LadderBound.QCochain n (d + 1) → Prop :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)) =>
  ∀ (m : ℕ) (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n),
    ¬Function.Surjective (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) →
      ObeliskV6.Analysis.LadderBound.CoboundaryB
        (ObeliskV6.Analysis.LadderBound.bock (ObeliskV6.Analysis.LadderBound.pullQ φ f))
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.bockVanishesOnProper_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.bockVanishesOnProper_of

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.bockVanishesOnProper_of {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (h : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) :
  ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.bockVanishesOnProper_of

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.reading_essential_bock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.reading_essential_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.reading_essential_bock {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)) :
  Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) ≠ 0 ∧
    MvPolynomial.IsHomogeneous (Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f)) (d + 2) ∧
      ∀ (v : ObeliskV6.Analysis.LadderBound.V n),
        v ≠ 0 → ObeliskV6.Analysis.LadderBound.form v ∣ Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.reading_essential_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_bock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_bock {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)) : 2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_pow

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_pow {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f)
  (hnz :
    ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
        2 ^ (n - 1) * f x) :
  2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_pow

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_reading_bock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_reading_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_reading_bock {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)) :
  Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_reading_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_bock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_bock {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f f' : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f))
  (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f')
  (hvan' : ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f')
  (hnz' : ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f')) :
  ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock (f - f')) ∧
    ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
      2 ^ (n - 1) * (f - f') x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_bock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_bock

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_bock {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hS : ObeliskV6.Analysis.LadderBound.SqOneImage Θ) {n d : ℕ}
  (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBoundDischarge.BockVanishesOnProper f ∧
        (∀ (m : ℕ) (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n),
            ¬Function.Surjective (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) →
              ObeliskV6.Analysis.LadderBound.CoboundaryQ fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) =>
                2 ^ (m - 1) * ObeliskV6.Analysis.LadderBound.pullQ φ f x) ∧
          ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
            ¬ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f) ∧
              Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_bock

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_integral

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_integral {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ)
  (hI : ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo) {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_bound_integral

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_integral

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_integral {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ)
  (hI : ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo) {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f f' : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f)
  (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f') (hvan' : ObeliskV6.Analysis.LadderBound.VanishesOnProper f')
  (hnz' : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f') : ObeliskV6.Analysis.LadderBound.CoboundaryQ (f - f')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_unique_integral

/--
info: 'ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_integral

/--
info: ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_integral {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ)
  (hI : ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo) (hS : ObeliskV6.Analysis.LadderBound.SqOneImage Θ)
  {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBound.VanishesOnProper f ∧
        ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
          Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBoundDischarge.ladder_exists_integral
