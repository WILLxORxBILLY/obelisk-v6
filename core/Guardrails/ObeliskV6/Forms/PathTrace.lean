import ObeliskV6.Forms.PathTrace

/-! # Guard entries for `ObeliskV6.Forms.PathTrace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.PathTrace — `core/ObeliskV6/Forms/PathTrace.lean` -/

/--
info: def ObeliskV6.Forms.PathTrace.mul3 : {R : Type} →
  [Lean.Grind.CommRing R] → (Nat → Nat → R) → (Nat → Nat → R) → Nat → Nat → R :=
fun {R : Type} [Lean.Grind.CommRing R] (A B : Nat → Nat → R) (i j : Nat) =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.mul3

/--
info: def ObeliskV6.Forms.PathTrace.sub3 : {R : Type} →
  [Lean.Grind.CommRing R] → (Nat → Nat → R) → (Nat → Nat → R) → Nat → Nat → R :=
fun {R : Type} [Lean.Grind.CommRing R] (A B : Nat → Nat → R) (i j : Nat) => A i j - B i j
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.sub3

/--
info: def ObeliskV6.Forms.PathTrace.tr3 : {R : Type} → [Lean.Grind.CommRing R] → (Nat → Nat → R) → R :=
fun {R : Type} [Lean.Grind.CommRing R] (A : Nat → Nat → R) => A 0 0 + A 1 1 + A 2 2
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.tr3

/--
info: def ObeliskV6.Forms.PathTrace.gate : {R : Type} → [Lean.Grind.CommRing R] → R → R → R → R → Nat → Nat → R :=
fun {R : Type} [Lean.Grind.CommRing R] (a b c s : R) (i j : Nat) =>
  if i = 0 then if j = 0 then 1 - a else if j = 1 then 0 else a
  else
    if i = 1 then if j = 0 then 0 else if j = 1 then 1 - b else b
    else if j = 0 then c else if j = 1 then s - c else 1 - s
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.gate

/--
info: 'ObeliskV6.Forms.PathTrace.path_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.path_trace

/--
info: ObeliskV6.Forms.PathTrace.path_trace {R : Type} [Lean.Grind.CommRing R] (a b c d e f s : R) :
  have U := ObeliskV6.Forms.PathTrace.gate a b c s;
  have V := ObeliskV6.Forms.PathTrace.gate d e f s;
  have D := ObeliskV6.Forms.PathTrace.sub3 V U;
  have K := ObeliskV6.Forms.PathTrace.sub3 (ObeliskV6.Forms.PathTrace.mul3 U V) (ObeliskV6.Forms.PathTrace.mul3 V U);
  ObeliskV6.Forms.PathTrace.tr3 (ObeliskV6.Forms.PathTrace.mul3 K K) =
    s * s *
        (ObeliskV6.Forms.PathTrace.tr3 D * ObeliskV6.Forms.PathTrace.tr3 D -
          ObeliskV6.Forms.PathTrace.tr3 (ObeliskV6.Forms.PathTrace.mul3 D D)) +
      2 * K 2 2 * (K 2 2 + s * ObeliskV6.Forms.PathTrace.tr3 D)
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.path_trace

/--
info: 'ObeliskV6.Forms.PathTrace.kappa_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.kappa_eq

/--
info: ObeliskV6.Forms.PathTrace.kappa_eq {R : Type} [Lean.Grind.CommRing R] (a b c d e f s : R) :
  ObeliskV6.Forms.PathTrace.sub3
      (ObeliskV6.Forms.PathTrace.mul3 (ObeliskV6.Forms.PathTrace.gate a b c s) (ObeliskV6.Forms.PathTrace.gate d e f s))
      (ObeliskV6.Forms.PathTrace.mul3 (ObeliskV6.Forms.PathTrace.gate d e f s) (ObeliskV6.Forms.PathTrace.gate a b c s))
      2 2 =
    c * d + (s - c) * e - f * a - (s - f) * b
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.kappa_eq

/--
info: 'ObeliskV6.Forms.PathTrace.stationary_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.stationary_kappa

/--
info: ObeliskV6.Forms.PathTrace.stationary_kappa {R : Type} [Lean.Grind.CommRing R] (a b c d e f s p1 p2 p3 : R)
  (h1 : p1 * a = p3 * c) (h2 : p2 * b = p3 * (s - c)) (h3 : p1 * d = p3 * f) (h4 : p2 * e = p3 * (s - f))
  (hp1 : ∀ (x : R), p1 * x = 0 → x = 0) (hp2 : ∀ (x : R), p2 * x = 0 → x = 0) :
  c * d + (s - c) * e - f * a - (s - f) * b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.stationary_kappa

/--
info: 'ObeliskV6.Forms.PathTrace.scalar_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.scalar_form

/--
info: ObeliskV6.Forms.PathTrace.scalar_form (trK2 s T δ κ : Rat) (hδ : δ ≠ 0)
  (h : trK2 = s * s * (2 * δ) + 2 * κ * (κ + s * T)) :
  trK2 / (2 * δ) = s * s + κ * (κ + s * T) / δ ∧ (trK2 / (2 * δ) = s * s ↔ κ = 0 ∨ κ = -(s * T))
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.scalar_form

/--
info: 'ObeliskV6.Forms.PathTrace.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.sq_nn

/--
info: ObeliskV6.Forms.PathTrace.sq_nn (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.sq_nn

/--
info: 'ObeliskV6.Forms.PathTrace.ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.ceiling

/--
info: ObeliskV6.Forms.PathTrace.ceiling (s T δ κ I : Rat) (hδ : δ < 0) (hI : I = s * s + κ * (κ + s * T) / δ) :
  s * s * (T * T) + 4 * δ * (I - s * s) = (2 * κ + s * T) * (2 * κ + s * T) ∧
    I ≤ s * s + s * s * (T * T) / (4 * -δ) ∧ (I = s * s + s * s * (T * T) / (4 * -δ) ↔ 2 * κ + s * T = 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.ceiling

/--
info: def ObeliskV6.Forms.PathTrace.Uw : Nat → Nat → Rat :=
fun (i j : Nat) => ObeliskV6.Forms.PathTrace.gate (3 / 5) (2 / 5) (1 / 2) 1 i j
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.Uw

/--
info: def ObeliskV6.Forms.PathTrace.Vw : Rat → Nat → Nat → Rat :=
fun (f : Rat) (i j : Nat) => ObeliskV6.Forms.PathTrace.gate (2 / 5) (1 / 2) f 1 i j
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.Vw

/--
info: def ObeliskV6.Forms.PathTrace.Kw : Rat → Nat → Nat → Rat :=
fun (f : Rat) =>
  ObeliskV6.Forms.PathTrace.sub3
    (ObeliskV6.Forms.PathTrace.mul3 ObeliskV6.Forms.PathTrace.Uw (ObeliskV6.Forms.PathTrace.Vw f))
    (ObeliskV6.Forms.PathTrace.mul3 (ObeliskV6.Forms.PathTrace.Vw f) ObeliskV6.Forms.PathTrace.Uw)
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.Kw

/--
info: def ObeliskV6.Forms.PathTrace.Dw : Rat → Nat → Nat → Rat :=
fun (f : Rat) => ObeliskV6.Forms.PathTrace.sub3 (ObeliskV6.Forms.PathTrace.Vw f) ObeliskV6.Forms.PathTrace.Uw
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.Dw

/--
info: def ObeliskV6.Forms.PathTrace.Iw : Rat → Rat :=
fun (f : Rat) =>
  ObeliskV6.Forms.PathTrace.tr3
      (ObeliskV6.Forms.PathTrace.mul3 (ObeliskV6.Forms.PathTrace.Kw f) (ObeliskV6.Forms.PathTrace.Kw f)) /
    (ObeliskV6.Forms.PathTrace.tr3 (ObeliskV6.Forms.PathTrace.Dw f) *
        ObeliskV6.Forms.PathTrace.tr3 (ObeliskV6.Forms.PathTrace.Dw f) -
      ObeliskV6.Forms.PathTrace.tr3
        (ObeliskV6.Forms.PathTrace.mul3 (ObeliskV6.Forms.PathTrace.Dw f) (ObeliskV6.Forms.PathTrace.Dw f)))
-/
#guard_msgs in
#print ObeliskV6.Forms.PathTrace.Iw

/--
info: 'ObeliskV6.Forms.PathTrace.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.witnesses

/--
info: ObeliskV6.Forms.PathTrace.witnesses :
  ObeliskV6.Forms.PathTrace.Iw (1 / 4) = 1 ∧
    ObeliskV6.Forms.PathTrace.Iw (3 / 10) = 809 / 800 ∧ ObeliskV6.Forms.PathTrace.Iw (1 / 2) = 9 / 8
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.witnesses

/--
info: 'ObeliskV6.Forms.PathTrace.no_common_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PathTrace.no_common_row

/--
info: ObeliskV6.Forms.PathTrace.no_common_row :
  (fun (j : Nat) =>
          10 / 37 * ObeliskV6.Forms.PathTrace.Uw 0 j + 15 / 37 * ObeliskV6.Forms.PathTrace.Uw 1 j +
            12 / 37 * ObeliskV6.Forms.PathTrace.Uw 2 j)
        0 =
      10 / 37 ∧
    (fun (j : Nat) =>
            10 / 37 * ObeliskV6.Forms.PathTrace.Uw 0 j + 15 / 37 * ObeliskV6.Forms.PathTrace.Uw 1 j +
              12 / 37 * ObeliskV6.Forms.PathTrace.Uw 2 j)
          1 =
        15 / 37 ∧
      (fun (j : Nat) =>
            10 / 37 * ObeliskV6.Forms.PathTrace.Vw (1 / 4) 0 j + 15 / 37 * ObeliskV6.Forms.PathTrace.Vw (1 / 4) 1 j +
              12 / 37 * ObeliskV6.Forms.PathTrace.Vw (1 / 4) 2 j)
          0 ≠
        10 / 37
-/
#guard_msgs in
#check ObeliskV6.Forms.PathTrace.no_common_row
