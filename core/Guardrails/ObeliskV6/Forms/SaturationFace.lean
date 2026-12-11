import ObeliskV6.Forms.SaturationFace

/-! # Guard entries for `ObeliskV6.Forms.SaturationFace`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SaturationFace — `core/ObeliskV6/Forms/SaturationFace.lean` -/

/--
info: 'ObeliskV6.Forms.SaturationFace.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SaturationFace.sq_nn

/--
info: ObeliskV6.Forms.SaturationFace.sq_nn {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (t : K) : 0 ≤ t * t
-/
#guard_msgs in
#check ObeliskV6.Forms.SaturationFace.sq_nn

/--
info: structure ObeliskV6.Forms.SaturationFace.Comp (K : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.SaturationFace.Comp.n : K
  ObeliskV6.Forms.SaturationFace.Comp.t : K
  ObeliskV6.Forms.SaturationFace.Comp.z : K
constructor:
  ObeliskV6.Forms.SaturationFace.Comp.mk {K : Type} (n t z : K) : ObeliskV6.Forms.SaturationFace.Comp K
-/
#guard_msgs in
#print ObeliskV6.Forms.SaturationFace.Comp

/--
info: def ObeliskV6.Forms.SaturationFace.q : {K : Type} → [Lean.Grind.Field K] → ObeliskV6.Forms.SaturationFace.Comp K → K :=
fun {K : Type} [Lean.Grind.Field K] (L : ObeliskV6.Forms.SaturationFace.Comp K) => L.n * L.n + L.t * L.t - L.z * L.z
-/
#guard_msgs in
#print ObeliskV6.Forms.SaturationFace.q

/--
info: def ObeliskV6.Forms.SaturationFace.pr : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.SaturationFace.Comp K → ObeliskV6.Forms.SaturationFace.Comp K → K :=
fun {K : Type} [Lean.Grind.Field K] (L M : ObeliskV6.Forms.SaturationFace.Comp K) => L.n * M.n + L.t * M.t - L.z * M.z
-/
#guard_msgs in
#print ObeliskV6.Forms.SaturationFace.pr

/--
info: def ObeliskV6.Forms.SaturationFace.comb : {K : Type} →
  [Lean.Grind.Field K] →
    K →
      K →
        ObeliskV6.Forms.SaturationFace.Comp K →
          ObeliskV6.Forms.SaturationFace.Comp K → ObeliskV6.Forms.SaturationFace.Comp K :=
fun {K : Type} [Lean.Grind.Field K] (u v : K) (L M : ObeliskV6.Forms.SaturationFace.Comp K) =>
  { n := u * L.n + v * M.n, t := u * L.t + v * M.t, z := u * L.z + v * M.z }
-/
#guard_msgs in
#print ObeliskV6.Forms.SaturationFace.comb

/--
info: def ObeliskV6.Forms.SaturationFace.dif : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.SaturationFace.Comp K →
      ObeliskV6.Forms.SaturationFace.Comp K → ObeliskV6.Forms.SaturationFace.Comp K :=
fun {K : Type} [Lean.Grind.Field K] (L M : ObeliskV6.Forms.SaturationFace.Comp K) =>
  { n := M.n - L.n, t := M.t - L.t, z := M.z - L.z }
-/
#guard_msgs in
#print ObeliskV6.Forms.SaturationFace.dif

/--
info: 'ObeliskV6.Forms.SaturationFace.pencil_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SaturationFace.pencil_min

/--
info: ObeliskV6.Forms.SaturationFace.pencil_min {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (A B : ObeliskV6.Forms.SaturationFace.Comp K) (s : K) :
  ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) *
        ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.comb (1 - s) s A B) -
      (ObeliskV6.Forms.SaturationFace.q A * ObeliskV6.Forms.SaturationFace.q B -
        ObeliskV6.Forms.SaturationFace.pr A B * ObeliskV6.Forms.SaturationFace.pr A B) =
    (s * ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) +
        (ObeliskV6.Forms.SaturationFace.pr A B - ObeliskV6.Forms.SaturationFace.q A)) *
      (s * ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) +
        (ObeliskV6.Forms.SaturationFace.pr A B - ObeliskV6.Forms.SaturationFace.q A))
-/
#guard_msgs in
#check ObeliskV6.Forms.SaturationFace.pencil_min

/--
info: 'ObeliskV6.Forms.SaturationFace.det_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SaturationFace.det_le

/--
info: ObeliskV6.Forms.SaturationFace.det_le {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (A B : ObeliskV6.Forms.SaturationFace.Comp K) (s : K) :
  ObeliskV6.Forms.SaturationFace.q A * ObeliskV6.Forms.SaturationFace.q B -
      ObeliskV6.Forms.SaturationFace.pr A B * ObeliskV6.Forms.SaturationFace.pr A B ≤
    ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) *
      ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.comb (1 - s) s A B)
-/
#guard_msgs in
#check ObeliskV6.Forms.SaturationFace.det_le

/--
info: 'ObeliskV6.Forms.SaturationFace.tangent_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SaturationFace.tangent_cancel

/--
info: ObeliskV6.Forms.SaturationFace.tangent_cancel {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (A B : ObeliskV6.Forms.SaturationFace.Comp K) (lA lB u v : K)
  (huv : u + v = 1) (hnA : A.n = -1 / 2 + lA / 2) (hnB : B.n = -1 / 2 + lB / 2) (ht : u * A.t + v * B.t = 0) :
  ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.comb u v A B) =
    (-1 / 2 + (u * lA + v * lB) / 2) * (-1 / 2 + (u * lA + v * lB) / 2) - (u * A.z + v * B.z) * (u * A.z + v * B.z)
-/
#guard_msgs in
#check ObeliskV6.Forms.SaturationFace.tangent_cancel

/--
info: 'ObeliskV6.Forms.SaturationFace.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SaturationFace.saturation

/--
info: ObeliskV6.Forms.SaturationFace.saturation {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (A B : ObeliskV6.Forms.SaturationFace.Comp K) (lA lB u v : K)
  (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB) (hl2 : u * lA + v * lB < 2)
  (hnA : A.n = -1 / 2 + lA / 2) (hnB : B.n = -1 / 2 + lB / 2) (ht : u * A.t + v * B.t = 0)
  (hD : 0 < ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B)) :
  4 *
        (ObeliskV6.Forms.SaturationFace.q A * ObeliskV6.Forms.SaturationFace.q B -
          ObeliskV6.Forms.SaturationFace.pr A B * ObeliskV6.Forms.SaturationFace.pr A B) ≤
      ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) ∧
    (4 *
          (ObeliskV6.Forms.SaturationFace.q A * ObeliskV6.Forms.SaturationFace.q B -
            ObeliskV6.Forms.SaturationFace.pr A B * ObeliskV6.Forms.SaturationFace.pr A B) =
        ObeliskV6.Forms.SaturationFace.q (ObeliskV6.Forms.SaturationFace.dif A B) →
      lA = 0 ∧ lB = 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.SaturationFace.saturation
