import ObeliskV6.Forms.CommonFace

/-! # Guard entries for `ObeliskV6.Forms.CommonFace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.CommonFace — `core/ObeliskV6/Forms/CommonFace.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.CommonFace.Coord.M3 : Type → Type :=
fun (K : Type) => Nat → Nat → K
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.M3

/--
info: def ObeliskV6.Forms.CommonFace.Coord.mul3 : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.CommonFace.Coord.M3 K →
      ObeliskV6.Forms.CommonFace.Coord.M3 K → ObeliskV6.Forms.CommonFace.Coord.M3 K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.CommonFace.Coord.M3 K) (i j : Nat) =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.mul3

/--
info: def ObeliskV6.Forms.CommonFace.Coord.tr3 : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.CommonFace.Coord.M3 K → K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.CommonFace.Coord.M3 K) => A 0 0 + A 1 1 + A 2 2
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.tr3

/--
info: def ObeliskV6.Forms.CommonFace.Coord.FixesOne : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.CommonFace.Coord.M3 K → Prop :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.CommonFace.Coord.M3 K) =>
  ∀ (i : Nat), A i 0 + A i 1 + A i 2 = 1
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.FixesOne

/--
info: def ObeliskV6.Forms.CommonFace.Coord.quot : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.CommonFace.Coord.M3 K → K × K × K × K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.CommonFace.Coord.M3 K) =>
  (A 0 0 - A 2 0, A 0 1 - A 2 1, A 1 0 - A 2 0, A 1 1 - A 2 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.quot

/--
info: def ObeliskV6.Forms.CommonFace.Coord.mul2 : {K : Type} →
  [Lean.Grind.Field K] → K × K × K × K → K × K × K × K → K × K × K × K :=
fun {K : Type} [Lean.Grind.Field K] (L M : K × K × K × K) =>
  (L.fst * M.fst + L.snd.fst * M.snd.snd.fst, L.fst * M.snd.fst + L.snd.fst * M.snd.snd.snd,
    L.snd.snd.fst * M.fst + L.snd.snd.snd * M.snd.snd.fst, L.snd.snd.fst * M.snd.fst + L.snd.snd.snd * M.snd.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.mul2

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.quot_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.quot_trace

/--
info: ObeliskV6.Forms.CommonFace.Coord.quot_trace {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A : ObeliskV6.Forms.CommonFace.Coord.M3 K) (h : A 2 0 + A 2 1 + A 2 2 = 1) :
  (ObeliskV6.Forms.CommonFace.Coord.quot A).fst + (ObeliskV6.Forms.CommonFace.Coord.quot A).snd.snd.snd =
    ObeliskV6.Forms.CommonFace.Coord.tr3 A - 1
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.quot_trace

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.quot_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.quot_mul

/--
info: ObeliskV6.Forms.CommonFace.Coord.quot_mul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.CommonFace.Coord.M3 K) (hA : ObeliskV6.Forms.CommonFace.Coord.FixesOne A)
  (hB : ObeliskV6.Forms.CommonFace.Coord.FixesOne B) :
  ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Forms.CommonFace.Coord.mul3 A B) =
    ObeliskV6.Forms.CommonFace.Coord.mul2 (ObeliskV6.Forms.CommonFace.Coord.quot A)
      (ObeliskV6.Forms.CommonFace.Coord.quot B)
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.quot_mul

/--
info: def ObeliskV6.Forms.CommonFace.Coord.swapP : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.CommonFace.Coord.M3 K :=
fun {K : Type} [Lean.Grind.Field K] (i j : Nat) => if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 2 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.swapP

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.quot_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.quot_swap

/--
info: ObeliskV6.Forms.CommonFace.Coord.quot_swap {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] :
  ObeliskV6.Forms.CommonFace.Coord.quot ObeliskV6.Forms.CommonFace.Coord.swapP = (0, 1, 1, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.quot_swap

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.offface_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.offface_mass

/--
info: ObeliskV6.Forms.CommonFace.Coord.offface_mass {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (U : ObeliskV6.Forms.CommonFace.Coord.M3 K) :
  ObeliskV6.Forms.CommonFace.Coord.tr3
      (ObeliskV6.Forms.CommonFace.Coord.mul3 ObeliskV6.Forms.CommonFace.Coord.swapP U) =
    U 1 0 + U 0 1 + U 2 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.offface_mass

/--
info: def ObeliskV6.Forms.CommonFace.Coord.nrm : {K : Type} → [Lean.Grind.Field K] → K × K × K × K → K :=
fun {K : Type} [Lean.Grind.Field K] (L : K × K × K × K) => (L.snd.fst + L.snd.snd.fst) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.nrm

/--
info: def ObeliskV6.Forms.CommonFace.Coord.tan : {K : Type} → [Lean.Grind.Field K] → K × K × K × K → K :=
fun {K : Type} [Lean.Grind.Field K] (L : K × K × K × K) => (L.fst - L.snd.snd.snd) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.tan

/--
info: def ObeliskV6.Forms.CommonFace.Coord.skw : {K : Type} → [Lean.Grind.Field K] → K × K × K × K → K :=
fun {K : Type} [Lean.Grind.Field K] (L : K × K × K × K) => (L.snd.fst - L.snd.snd.fst) / 2
-/
#guard_msgs in
#print ObeliskV6.Forms.CommonFace.Coord.skw

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.q_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.q_coords

/--
info: ObeliskV6.Forms.CommonFace.Coord.q_coords {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (L : K × K × K × K) :
  (L.fst - (L.fst + L.snd.snd.snd) / 2) * (L.fst - (L.fst + L.snd.snd.snd) / 2) + L.snd.fst * L.snd.snd.fst =
    ObeliskV6.Forms.CommonFace.Coord.nrm L * ObeliskV6.Forms.CommonFace.Coord.nrm L +
        ObeliskV6.Forms.CommonFace.Coord.tan L * ObeliskV6.Forms.CommonFace.Coord.tan L -
      ObeliskV6.Forms.CommonFace.Coord.skw L * ObeliskV6.Forms.CommonFace.Coord.skw L
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.q_coords

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.normal_is_leak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.normal_is_leak

/--
info: ObeliskV6.Forms.CommonFace.Coord.normal_is_leak {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (U : ObeliskV6.Forms.CommonFace.Coord.M3 K) (h : U 2 0 + U 2 1 + U 2 2 = 1) :
  ObeliskV6.Forms.CommonFace.Coord.nrm (ObeliskV6.Forms.CommonFace.Coord.quot U) = -1 / 2 + (U 0 1 + U 1 0 + U 2 2) / 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.normal_is_leak

/--
info: 'ObeliskV6.Forms.CommonFace.Coord.on_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Coord.on_face

/--
info: ObeliskV6.Forms.CommonFace.Coord.on_face {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (U : ObeliskV6.Forms.CommonFace.Coord.M3 K) (h : U 2 0 + U 2 1 + U 2 2 = 1) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0)
  (h22 : U 2 2 = 0) : ObeliskV6.Forms.CommonFace.Coord.nrm (ObeliskV6.Forms.CommonFace.Coord.quot U) = -1 / 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Coord.on_face

/--
info: 'ObeliskV6.Forms.CommonFace.Face.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Face.sq_nn

/--
info: ObeliskV6.Forms.CommonFace.Face.sq_nn {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (t : K) : 0 ≤ t * t
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Face.sq_nn

/--
info: 'ObeliskV6.Forms.CommonFace.Face.psd_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Face.psd_form

/--
info: ObeliskV6.Forms.CommonFace.Face.psd_form {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (p c d v1 v2 : K) (hp : 0 ≤ p) (hd : 0 ≤ d)
  (hdet : 0 ≤ p * d - c * c) : 0 ≤ p * v1 * v1 + 2 * c * v1 * v2 + d * v2 * v2
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Face.psd_form

/--
info: 'ObeliskV6.Forms.CommonFace.Face.diag_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Face.diag_nn

/--
info: ObeliskV6.Forms.CommonFace.Face.diag_nn {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (p c d : K) (htr : 0 ≤ p + d) (hdet : 0 ≤ p * d - c * c) :
  0 ≤ p ∧ 0 ≤ d
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Face.diag_nn

/--
info: 'ObeliskV6.Forms.CommonFace.Face.common_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Face.common_face

/--
info: ObeliskV6.Forms.CommonFace.Face.common_face {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (ρ g r x1 x2 y1 y2 : K) (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r)
  (hr2 : r * r = 4 * g - 1) (hthr : (1 - r) * (1 - r) / 2 < g)
  (hx :
    ∀ (i : Nat),
      i < 3 →
        0 ≤
          1 +
            2 *
              ((if i = 0 then -1 / 2 else if i = 1 then -1 / 2 else 1) * x1 +
                (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * x2))
  (hy :
    ∀ (i : Nat),
      i < 3 →
        0 ≤
          1 +
            2 *
              ((if i = 0 then -1 / 2 else if i = 1 then -1 / 2 else 1) * y1 +
                (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * y2))
  (h11 : 0 ≤ x1 * x1 + x2 * x2 - g) (h22 : 0 ≤ y1 * y1 + y2 * y2 - g)
  (hdet : 0 ≤ (x1 * x1 + x2 * x2 - g) * (y1 * y1 + y2 * y2 - g) - (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2)) :
  ∃ (i : Nat),
    i < 3 ∧
      (if i = 0 then -1 / 2 else if i = 1 then -1 / 2 else 1) * (x1 + y1) +
          (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * (x2 + y2) ≤
        -(1 + r) / 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Face.common_face

/--
info: 'ObeliskV6.Forms.CommonFace.Tangent.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Tangent.sq_nn

/--
info: ObeliskV6.Forms.CommonFace.Tangent.sq_nn {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (t : K) : 0 ≤ t * t
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Tangent.sq_nn

/--
info: 'ObeliskV6.Forms.CommonFace.Tangent.le_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Tangent.le_of_sq

/--
info: ObeliskV6.Forms.CommonFace.Tangent.le_of_sq {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (σ t : K) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (h : σ * σ ≤ t * t) : σ ≤ t
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Tangent.le_of_sq

/--
info: 'ObeliskV6.Forms.CommonFace.Tangent.opposite_tangents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Tangent.opposite_tangents

/--
info: ObeliskV6.Forms.CommonFace.Tangent.opposite_tangents {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (nA nB tA tB zA zB κ g ρ σ : K) (hκ : κ ≤ 1)
  (hnA : -1 / 2 ≤ nA ∧ nA ≤ -1 / 2 + κ / 2) (hnB : -1 / 2 ≤ nB ∧ nB ≤ -1 / 2 + κ / 2)
  (hA : g ≤ nA * nA + tA * tA - zA * zA) (hB : g ≤ nB * nB + tB * tB - zB * zB) (htA : tA * tA ≤ ρ / 2 * (ρ / 2))
  (htB : tB * tB ≤ ρ / 2 * (ρ / 2)) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ2 : σ * σ = g - 1 / 4)
  (hray : 2 * g ≤ (nA - nB) * (nA - nB) + (tA - tB) * (tA - tB) - (zA - zB) * (zA - zB))
  (hbound : κ / 2 * (κ / 2) + (ρ / 2 - σ) * (ρ / 2 - σ) < 2 * g) : tA * tB < 0
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Tangent.opposite_tangents

/--
info: 'ObeliskV6.Forms.CommonFace.Tangent.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CommonFace.Tangent.floor_bound

/--
info: ObeliskV6.Forms.CommonFace.Tangent.floor_bound {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (r σ ρ : K) (hr : 0 ≤ r) (hr2 : r * r = 3 / 5) (hσ : 0 ≤ σ)
  (hσ2 : σ * σ = 3 / 20) (hρ : 0 ≤ ρ) (hρ2 : ρ * ρ = 3) :
  (1 - r) / 2 * ((1 - r) / 2) + (ρ / 2 - σ) * (ρ / 2 - σ) < 2 * (2 / 5)
-/
#guard_msgs in
#check ObeliskV6.Forms.CommonFace.Tangent.floor_bound
