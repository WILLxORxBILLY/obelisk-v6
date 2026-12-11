import ObeliskV6.Forms.TriangleCapacityRealisation

/-! # Guard entries for `ObeliskV6.Forms.TriangleCapacityRealisation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.TriangleCapacityRealisation — `core/ObeliskV6/Forms/TriangleCapacityRealisation.lean` -/

/--
info: def ObeliskV6.Forms.TriangleCapacityRealisation.toTraceless : ObeliskV6.Forms.TriangleCapacity.TL Rat →
  ObeliskV6.Forms.Traceless.Traceless :=
fun (L : ObeliskV6.Forms.TriangleCapacity.TL Rat) => { a := L.a, b := L.b, c := L.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacityRealisation.toTraceless

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.traceless_q_eq_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.traceless_q_eq_sq

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.traceless_q_eq_sq (L : ObeliskV6.Forms.TriangleCapacity.TL Rat) :
  ObeliskV6.Forms.TriangleCapacity.q L = (ObeliskV6.Forms.TriangleCapacityRealisation.toTraceless L).sq
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.traceless_q_eq_sq

/--
info: def ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat : {K : Type} →
  [Ring : Lean.Grind.Field K] → ObeliskV6.Forms.TriangleCapacity.TL K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (L : ObeliskV6.Forms.TriangleCapacity.TL K) =>
  { a := L.a, b := L.b, c := L.c, d := -L.a }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.traceless_pencil_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.traceless_pencil_invariant

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.traceless_pencil_invariant {K : Type} [Lean.Grind.Field K]
  [Lean.Grind.IsCharP K 0] (LA LB : ObeliskV6.Forms.TriangleCapacity.TL K) :
  have D := { a := LB.a - LA.a, b := LB.b - LA.b, c := LB.c - LA.c };
  ObeliskV6.Forms.PencilInvariant.det
        (ObeliskV6.Forms.PencilInvariant.sub (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LB)
          (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LA)) =
      -ObeliskV6.Forms.TriangleCapacity.q D ∧
    ObeliskV6.Forms.PencilInvariant.tr
        (ObeliskV6.Forms.PencilInvariant.mul
          (ObeliskV6.Forms.PencilInvariant.comm (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LA)
            (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LB))
          (ObeliskV6.Forms.PencilInvariant.comm (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LA)
            (ObeliskV6.Forms.TriangleCapacityRealisation.toPencilMat LB))) =
      -2 *
        (4 * ObeliskV6.Forms.TriangleCapacity.q LA * ObeliskV6.Forms.TriangleCapacity.q LB -
          ObeliskV6.Forms.TriangleCapacity.p2 LA LB * ObeliskV6.Forms.TriangleCapacity.p2 LA LB)
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.traceless_pencil_invariant

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.commonFace_q_eq_saturationFace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.commonFace_q_eq_saturationFace

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.commonFace_q_eq_saturationFace {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (a b c : K) :
  have L4 := (a, b, c, -a);
  have C :=
    { n := ObeliskV6.Forms.CommonFace.Coord.nrm L4, t := ObeliskV6.Forms.CommonFace.Coord.tan L4,
      z := ObeliskV6.Forms.CommonFace.Coord.skw L4 };
  ObeliskV6.Forms.SaturationFace.q C = ObeliskV6.Forms.TriangleCapacity.q { a := a, b := b, c := c }
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.commonFace_q_eq_saturationFace

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.pathGate_contrast_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.pathGate_contrast_closure

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.pathGate_contrast_closure {K : Type} [Lean.Grind.Field K]
  [Lean.Grind.IsCharP K 0] (F Q : ObeliskV6.Forms.ContrastComposition.N3 K) (a b c d e f : K)
  (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F) :
  have U := ObeliskV6.Forms.PathTrace.gate a b c 1;
  have V := ObeliskV6.Forms.PathTrace.gate d e f 1;
  have C0 := ObeliskV6.Forms.ContrastComposition.contrast0 F Q;
  have CU := ObeliskV6.Forms.ContrastComposition.contrast F U Q;
  have CV := ObeliskV6.Forms.ContrastComposition.contrast F V Q;
  have CUV := ObeliskV6.Forms.ContrastComposition.contrast F (ObeliskV6.Forms.ContrastComposition.mul3 U V) Q;
  ObeliskV6.Forms.PencilInvariant.smul (ObeliskV6.Forms.PencilInvariant.det C0) CUV =
    ObeliskV6.Forms.PencilInvariant.mul
      (ObeliskV6.Forms.PencilInvariant.mul CU (ObeliskV6.Forms.PencilInvariant.adj C0)) CV
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.pathGate_contrast_closure

/--
info: def ObeliskV6.Forms.TriangleCapacityRealisation.capacity : {K : Type} → [Lean.Grind.Field K] → K → K → K :=
fun {K : Type} [Lean.Grind.Field K] (Astar Bstar : K) => Astar * Bstar
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacityRealisation.capacity

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.capacity_scale_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.capacity_scale_invariant

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.capacity_scale_invariant {K : Type} [Lean.Grind.Field K] (μ Astar Bstar : K)
  (hμ : μ ≠ 0) :
  ObeliskV6.Forms.TriangleCapacityRealisation.capacity (μ * Astar) (Bstar / μ) =
    ObeliskV6.Forms.TriangleCapacityRealisation.capacity Astar Bstar
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.capacity_scale_invariant

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.sheared_capacity_gt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.sheared_capacity_gt_one

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.sheared_capacity_gt_one {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (ρ : K) (hρ : 0 < ρ) (h3 : ρ * ρ = 3) :
  1 < ObeliskV6.Forms.TriangleCapacityRealisation.capacity (1 / 4 + ρ / 2) 1
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.sheared_capacity_gt_one

/--
info: def ObeliskV6.Forms.TriangleCapacityRealisation.pathTable : {K : Type} → [Lean.Grind.Field K] → K → Nat → Nat → K :=
fun {K : Type} [Lean.Grind.Field K] (c : K) (i j : Nat) =>
  if i = 0 then if j = 0 then 1 - c else if j = 2 then c else 0
  else
    if i = 1 then if j = 1 then c else if j = 2 then 1 - c else 0 else if j = 0 then c else if j = 1 then 1 - c else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacityRealisation.pathTable

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.pathTable_stochastic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.pathTable_stochastic

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.pathTable_stochastic {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (c : K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
  (∀ (i j : Nat), i < 3 → j < 3 → 0 ≤ ObeliskV6.Forms.TriangleCapacityRealisation.pathTable c i j) ∧
    ∀ (i : Nat),
      i < 3 →
        ObeliskV6.Forms.TriangleCapacityRealisation.pathTable c i 0 +
              ObeliskV6.Forms.TriangleCapacityRealisation.pathTable c i 1 +
            ObeliskV6.Forms.TriangleCapacityRealisation.pathTable c i 2 =
          1
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.pathTable_stochastic

/--
info: structure ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation {K : Type} [Lean.Grind.Field K] [LE K]
  (LA LB : ObeliskV6.Forms.TriangleCapacity.TL K) (p0 p1 : K × K) : Type
number of parameters: 7
fields:
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q1 : K × K
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q2 : K × K
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q3 : K × K
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.cA : K
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.cB : K
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q1_in_box : -1 ≤ self.q1.fst ∧
      self.q1.fst ≤ 1 ∧ -1 ≤ self.q1.snd ∧ self.q1.snd ≤ 1
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q2_in_box : -1 ≤ self.q2.fst ∧
      self.q2.fst ≤ 1 ∧ -1 ≤ self.q2.snd ∧ self.q2.snd ≤ 1
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.q3_in_box : -1 ≤ self.q3.fst ∧
      self.q3.fst ≤ 1 ∧ -1 ≤ self.q3.snd ∧ self.q3.snd ≤ 1
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.cA_prob : 0 ≤ self.cA ∧ self.cA ≤ 1
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.cB_prob : 0 ≤ self.cB ∧ self.cB ≤ 1
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actA_1 : ObeliskV6.Forms.TriangleCapacity.act
        self.q1.fst self.q1.snd LA =
      ((1 - self.cA) * self.q1.fst + self.cA * self.q3.fst, (1 - self.cA) * self.q1.snd + self.cA * self.q3.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actA_2 : ObeliskV6.Forms.TriangleCapacity.act
        self.q2.fst self.q2.snd LA =
      (self.cA * self.q2.fst + (1 - self.cA) * self.q3.fst, self.cA * self.q2.snd + (1 - self.cA) * self.q3.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actA_3 : ObeliskV6.Forms.TriangleCapacity.act
        self.q3.fst self.q3.snd LA =
      (self.cA * self.q1.fst + (1 - self.cA) * self.q2.fst, self.cA * self.q1.snd + (1 - self.cA) * self.q2.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actB_1 : ObeliskV6.Forms.TriangleCapacity.act
        self.q1.fst self.q1.snd LB =
      ((1 - self.cB) * self.q1.fst + self.cB * self.q3.fst, (1 - self.cB) * self.q1.snd + self.cB * self.q3.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actB_2 : ObeliskV6.Forms.TriangleCapacity.act
        self.q2.fst self.q2.snd LB =
      (self.cB * self.q2.fst + (1 - self.cB) * self.q3.fst, self.cB * self.q2.snd + (1 - self.cB) * self.q3.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.actB_3 : ObeliskV6.Forms.TriangleCapacity.act
        self.q3.fst self.q3.snd LB =
      (self.cB * self.q1.fst + (1 - self.cB) * self.q2.fst, self.cB * self.q1.snd + (1 - self.cB) * self.q2.snd)
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.prep_holds : ∀ (x : K × K),
      x = p0 ∨ x = (-p0.fst, -p0.snd) ∨ x = p1 ∨ x = (-p1.fst, -p1.snd) →
        ∃ (l1 : K),
          ∃ (l2 : K),
            ∃ (l3 : K),
              0 ≤ l1 ∧
                0 ≤ l2 ∧
                  0 ≤ l3 ∧
                    l1 + l2 + l3 = 1 ∧
                      l1 * self.q1.fst + l2 * self.q2.fst + l3 * self.q3.fst = x.fst ∧
                        l1 * self.q1.snd + l2 * self.q2.snd + l3 * self.q3.snd = x.snd
constructor:
  ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation.mk {K : Type} [Lean.Grind.Field K] [LE K]
    {LA LB : ObeliskV6.Forms.TriangleCapacity.TL K} {p0 p1 : K × K} (q1 q2 q3 : K × K) (cA cB : K)
    (q1_in_box : -1 ≤ q1.fst ∧ q1.fst ≤ 1 ∧ -1 ≤ q1.snd ∧ q1.snd ≤ 1)
    (q2_in_box : -1 ≤ q2.fst ∧ q2.fst ≤ 1 ∧ -1 ≤ q2.snd ∧ q2.snd ≤ 1)
    (q3_in_box : -1 ≤ q3.fst ∧ q3.fst ≤ 1 ∧ -1 ≤ q3.snd ∧ q3.snd ≤ 1) (cA_prob : 0 ≤ cA ∧ cA ≤ 1)
    (cB_prob : 0 ≤ cB ∧ cB ≤ 1)
    (actA_1 :
      ObeliskV6.Forms.TriangleCapacity.act q1.fst q1.snd LA =
        ((1 - cA) * q1.fst + cA * q3.fst, (1 - cA) * q1.snd + cA * q3.snd))
    (actA_2 :
      ObeliskV6.Forms.TriangleCapacity.act q2.fst q2.snd LA =
        (cA * q2.fst + (1 - cA) * q3.fst, cA * q2.snd + (1 - cA) * q3.snd))
    (actA_3 :
      ObeliskV6.Forms.TriangleCapacity.act q3.fst q3.snd LA =
        (cA * q1.fst + (1 - cA) * q2.fst, cA * q1.snd + (1 - cA) * q2.snd))
    (actB_1 :
      ObeliskV6.Forms.TriangleCapacity.act q1.fst q1.snd LB =
        ((1 - cB) * q1.fst + cB * q3.fst, (1 - cB) * q1.snd + cB * q3.snd))
    (actB_2 :
      ObeliskV6.Forms.TriangleCapacity.act q2.fst q2.snd LB =
        (cB * q2.fst + (1 - cB) * q3.fst, cB * q2.snd + (1 - cB) * q3.snd))
    (actB_3 :
      ObeliskV6.Forms.TriangleCapacity.act q3.fst q3.snd LB =
        (cB * q1.fst + (1 - cB) * q2.fst, cB * q1.snd + (1 - cB) * q2.snd))
    (prep_holds :
      ∀ (x : K × K),
        x = p0 ∨ x = (-p0.fst, -p0.snd) ∨ x = p1 ∨ x = (-p1.fst, -p1.snd) →
          ∃ (l1 : K),
            ∃ (l2 : K),
              ∃ (l3 : K),
                0 ≤ l1 ∧
                  0 ≤ l2 ∧
                    0 ≤ l3 ∧
                      l1 + l2 + l3 = 1 ∧
                        l1 * q1.fst + l2 * q2.fst + l3 * q3.fst = x.fst ∧
                          l1 * q1.snd + l2 * q2.snd + l3 * q3.snd = x.snd) :
    ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation LA LB p0 p1
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation

/--
info: 'ObeliskV6.Forms.TriangleCapacityRealisation.native_realisation_of_capacity_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacityRealisation.native_realisation_of_capacity_le_one

/--
info: ObeliskV6.Forms.TriangleCapacityRealisation.native_realisation_of_capacity_le_one {K : Type} [Lean.Grind.Field K] [LE K]
  [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0]
  (L0 D : ObeliskV6.Forms.TriangleCapacity.TL K) (sA sB σ ρ w1 w2 v1 v2 : K) (n1 n2 n3 p0 p1 : K × K) (Astar Bstar : K)
  (hρ0 : 0 < ρ) (hρ3 : ρ * ρ = 3) (hw : ObeliskV6.Forms.TriangleCapacity.act w1 w2 L0 = (-(w1 / 2), -(w2 / 2)))
  (hv : ObeliskV6.Forms.TriangleCapacity.act v1 v2 L0 = (v1 / 2, v2 / 2))
  (hwD : ObeliskV6.Forms.TriangleCapacity.act w1 w2 D = (σ * v1, σ * v2))
  (hvD : ObeliskV6.Forms.TriangleCapacity.act v1 v2 D = (σ * w1, σ * w2)) (hqA : 1 / 4 + sA * σ * (sA * σ) ≤ 1)
  (hqB : 1 / 4 + sB * σ * (sB * σ) ≤ 1)
  (hd :
    ∀ (i j : Nat),
      i < 3 →
        j < 3 →
          have V := ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2;
          have Q := [V 1, V 2, V 3];
          have N := [n1, n2, n3];
          (Q.getD j (0, 0)).fst * (N.getD i (0, 0)).fst + (Q.getD j (0, 0)).snd * (N.getD i (0, 0)).snd =
            if i = j then -2 else 1)
  (hspan0 :
    ∃ (α0 : K),
      ∃ (β0 : K),
        p0 =
          (α0 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 1).fst +
              β0 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 2).fst,
            α0 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 1).snd +
              β0 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 2).snd))
  (hspan1 :
    ∃ (α1 : K),
      ∃ (β1 : K),
        p1 =
          (α1 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 1).fst +
              β1 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 2).fst,
            α1 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 1).snd +
              β1 * (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 2).snd))
  (hApos : 0 < Astar) (_hBnn : 0 ≤ Bstar)
  (hVbox :
    ∀ (i : Nat),
      i ∈ [1, 2, 3] →
        -Astar ≤ (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 i).fst ∧
          (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 i).fst ≤ Astar ∧
            -Astar ≤ (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 i).snd ∧
              (ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 i).snd ≤ Astar)
  (hPfacet :
    ∀ (p : K × K),
      p ∈ [p0, p1] →
        ∀ (n : K × K),
          n ∈ [n1, n2, n3] → -Bstar ≤ p.fst * n.fst + p.snd * n.snd ∧ p.fst * n.fst + p.snd * n.snd ≤ Bstar)
  (hcap : ObeliskV6.Forms.TriangleCapacityRealisation.capacity Astar Bstar ≤ 1) :
  Nonempty
    (ObeliskV6.Forms.TriangleCapacityRealisation.NativeRealisation (ObeliskV6.Forms.TriangleCapacity.addS L0 D sA)
      (ObeliskV6.Forms.TriangleCapacity.addS L0 D sB) p0 p1)
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacityRealisation.native_realisation_of_capacity_le_one
