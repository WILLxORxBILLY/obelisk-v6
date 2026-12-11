import ObeliskV6.Forms.TriangleCapacity

/-! # Guard entries for `ObeliskV6.Forms.TriangleCapacity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.TriangleCapacity — `core/ObeliskV6/Forms/TriangleCapacity.lean` -/

/--
info: structure ObeliskV6.Forms.TriangleCapacity.TL (K : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.TriangleCapacity.TL.a : K
  ObeliskV6.Forms.TriangleCapacity.TL.b : K
  ObeliskV6.Forms.TriangleCapacity.TL.c : K
constructor:
  ObeliskV6.Forms.TriangleCapacity.TL.mk {K : Type} (a b c : K) : ObeliskV6.Forms.TriangleCapacity.TL K
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.TL

/--
info: def ObeliskV6.Forms.TriangleCapacity.q : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.TriangleCapacity.TL K → K :=
fun {K : Type} [Lean.Grind.Field K] (L : ObeliskV6.Forms.TriangleCapacity.TL K) => L.a * L.a + L.b * L.c
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.q

/--
info: def ObeliskV6.Forms.TriangleCapacity.p2 : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.TriangleCapacity.TL K → ObeliskV6.Forms.TriangleCapacity.TL K → K :=
fun {K : Type} [Lean.Grind.Field K] (L M : ObeliskV6.Forms.TriangleCapacity.TL K) =>
  2 * L.a * M.a + L.b * M.c + L.c * M.b
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.p2

/--
info: def ObeliskV6.Forms.TriangleCapacity.act : {K : Type} →
  [Lean.Grind.Field K] → K → K → ObeliskV6.Forms.TriangleCapacity.TL K → K × K :=
fun {K : Type} [Lean.Grind.Field K] (x y : K) (L : ObeliskV6.Forms.TriangleCapacity.TL K) =>
  (x * L.a + y * L.c, x * L.b - y * L.a)
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.act

/--
info: def ObeliskV6.Forms.TriangleCapacity.addS : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.TriangleCapacity.TL K →
      ObeliskV6.Forms.TriangleCapacity.TL K → K → ObeliskV6.Forms.TriangleCapacity.TL K :=
fun {K : Type} [Lean.Grind.Field K] (L D : ObeliskV6.Forms.TriangleCapacity.TL K) (s : K) =>
  { a := L.a + s * D.a, b := L.b + s * D.b, c := L.c + s * D.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.addS

/--
info: 'ObeliskV6.Forms.TriangleCapacity.sq_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.sq_rows

/--
info: ObeliskV6.Forms.TriangleCapacity.sq_rows {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (L : ObeliskV6.Forms.TriangleCapacity.TL K) (x y : K) :
  ObeliskV6.Forms.TriangleCapacity.act (ObeliskV6.Forms.TriangleCapacity.act x y L).fst
      (ObeliskV6.Forms.TriangleCapacity.act x y L).snd L =
    (ObeliskV6.Forms.TriangleCapacity.q L * x, ObeliskV6.Forms.TriangleCapacity.q L * y)
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.sq_rows

/--
info: 'ObeliskV6.Forms.TriangleCapacity.anticomm_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.anticomm_rows

/--
info: ObeliskV6.Forms.TriangleCapacity.anticomm_rows {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (L M : ObeliskV6.Forms.TriangleCapacity.TL K) (x y : K) :
  (ObeliskV6.Forms.TriangleCapacity.act (ObeliskV6.Forms.TriangleCapacity.act x y L).fst
            (ObeliskV6.Forms.TriangleCapacity.act x y L).snd M).fst +
        (ObeliskV6.Forms.TriangleCapacity.act (ObeliskV6.Forms.TriangleCapacity.act x y M).fst
            (ObeliskV6.Forms.TriangleCapacity.act x y M).snd L).fst =
      ObeliskV6.Forms.TriangleCapacity.p2 L M * x ∧
    (ObeliskV6.Forms.TriangleCapacity.act (ObeliskV6.Forms.TriangleCapacity.act x y L).fst
            (ObeliskV6.Forms.TriangleCapacity.act x y L).snd M).snd +
        (ObeliskV6.Forms.TriangleCapacity.act (ObeliskV6.Forms.TriangleCapacity.act x y M).fst
            (ObeliskV6.Forms.TriangleCapacity.act x y M).snd L).snd =
      ObeliskV6.Forms.TriangleCapacity.p2 L M * y
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.anticomm_rows

/--
info: 'ObeliskV6.Forms.TriangleCapacity.eigenrows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.eigenrows

/--
info: ObeliskV6.Forms.TriangleCapacity.eigenrows {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (L0 D : ObeliskV6.Forms.TriangleCapacity.TL K) (w1 w2 σ : K) (hσ : σ ≠ 0)
  (hp : ObeliskV6.Forms.TriangleCapacity.p2 L0 D = 0)
  (hw : ObeliskV6.Forms.TriangleCapacity.act w1 w2 L0 = (-(w1 / 2), -(w2 / 2))) :
  have v1 := (ObeliskV6.Forms.TriangleCapacity.act w1 w2 D).fst / σ;
  have v2 := (ObeliskV6.Forms.TriangleCapacity.act w1 w2 D).snd / σ;
  ObeliskV6.Forms.TriangleCapacity.act v1 v2 L0 = (v1 / 2, v2 / 2) ∧
    ObeliskV6.Forms.TriangleCapacity.act w1 w2 D = (σ * v1, σ * v2) ∧
      (σ * σ = ObeliskV6.Forms.TriangleCapacity.q D → ObeliskV6.Forms.TriangleCapacity.act v1 v2 D = (σ * w1, σ * w2))
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.eigenrows

/--
info: def ObeliskV6.Forms.TriangleCapacity.vtx : {K : Type} → [Lean.Grind.Field K] → K → K → K → K → K → Nat → K × K :=
fun {K : Type} [Lean.Grind.Field K] (ρ w1 w2 v1 v2 : K) (i : Nat) =>
  if i = 3 then (w1, w2)
  else
    if i = 1 then (-(w1 / 2) + ρ * v1 / 2, -(w2 / 2) + ρ * v2 / 2) else (-(w1 / 2) - ρ * v1 / 2, -(w2 / 2) - ρ * v2 / 2)
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.vtx

/--
info: 'ObeliskV6.Forms.TriangleCapacity.vertex_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.vertex_action

/--
info: ObeliskV6.Forms.TriangleCapacity.vertex_action {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (L0 D : ObeliskV6.Forms.TriangleCapacity.TL K) (s σ ρ w1 w2 v1 v2 : K) (hρ : ρ * ρ = 3)
  (hw : ObeliskV6.Forms.TriangleCapacity.act w1 w2 L0 = (-(w1 / 2), -(w2 / 2)))
  (hv : ObeliskV6.Forms.TriangleCapacity.act v1 v2 L0 = (v1 / 2, v2 / 2))
  (hwD : ObeliskV6.Forms.TriangleCapacity.act w1 w2 D = (σ * v1, σ * v2))
  (hvD : ObeliskV6.Forms.TriangleCapacity.act v1 v2 D = (σ * w1, σ * w2)) :
  have c := 1 / 2 + s * σ * ρ / 3;
  have L := ObeliskV6.Forms.TriangleCapacity.addS L0 D s;
  have V := ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2;
  ObeliskV6.Forms.TriangleCapacity.act (V 1).fst (V 1).snd L =
      ((1 - c) * (V 1).fst + c * (V 3).fst, (1 - c) * (V 1).snd + c * (V 3).snd) ∧
    ObeliskV6.Forms.TriangleCapacity.act (V 2).fst (V 2).snd L =
        (c * (V 2).fst + (1 - c) * (V 3).fst, c * (V 2).snd + (1 - c) * (V 3).snd) ∧
      ObeliskV6.Forms.TriangleCapacity.act (V 3).fst (V 3).snd L =
        (c * (V 1).fst + (1 - c) * (V 2).fst, c * (V 1).snd + (1 - c) * (V 2).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.vertex_action

/--
info: 'ObeliskV6.Forms.TriangleCapacity.barycentric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.barycentric

/--
info: ObeliskV6.Forms.TriangleCapacity.barycentric {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (q1 q2 q3 n1 n2 n3 : K × K) (α β : K) (hs : q1.fst + q2.fst + q3.fst = 0 ∧ q1.snd + q2.snd + q3.snd = 0)
  (d :
    ∀ (i j : Nat),
      i < 3 →
        j < 3 →
          have Q := [q1, q2, q3];
          have N := [n1, n2, n3];
          (Q.getD j (0, 0)).fst * (N.getD i (0, 0)).fst + (Q.getD j (0, 0)).snd * (N.getD i (0, 0)).snd =
            if i = j then -2 else 1) :
  have x := (α * q1.fst + β * q2.fst, α * q1.snd + β * q2.snd);
  have l := fun (n : K × K) => (1 - (x.fst * n.fst + x.snd * n.snd)) / 3;
  l n1 + l n2 + l n3 = 1 ∧
    l n1 * q1.fst + l n2 * q2.fst + l n3 * q3.fst = x.fst ∧ l n1 * q1.snd + l n2 * q2.snd + l n3 * q3.snd = x.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.barycentric

/--
info: 'ObeliskV6.Forms.TriangleCapacity.scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.scale_invariant

/--
info: ObeliskV6.Forms.TriangleCapacity.scale_invariant {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (μ coord facet : K) (hμ : μ ≠ 0) : μ * coord * (facet / μ) = coord * facet
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.scale_invariant

/--
info: 'ObeliskV6.Forms.TriangleCapacity.sign_swaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.sign_swaps

/--
info: ObeliskV6.Forms.TriangleCapacity.sign_swaps {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (ρ w1 w2 v1 v2 : K) :
  ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 (-v1) (-v2) 1 = ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 2 ∧
    ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 (-v1) (-v2) 2 = ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 1 ∧
      ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 (-v1) (-v2) 3 = ObeliskV6.Forms.TriangleCapacity.vtx ρ w1 w2 v1 v2 3
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.sign_swaps

/--
info: def ObeliskV6.Forms.TriangleCapacity.LAs : ObeliskV6.Forms.TriangleCapacity.TL Rat :=
{ a := -3 / 4, b := -1 / 8, c := 1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.LAs

/--
info: def ObeliskV6.Forms.TriangleCapacity.LBs : ObeliskV6.Forms.TriangleCapacity.TL Rat :=
{ a := -1 / 4, b := -7 / 8, c := -1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.LBs

/--
info: def ObeliskV6.Forms.TriangleCapacity.LAo : ObeliskV6.Forms.TriangleCapacity.TL Rat :=
{ a := -1 / 2, b := 1 / 2, c := 1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.LAo

/--
info: def ObeliskV6.Forms.TriangleCapacity.LBo : ObeliskV6.Forms.TriangleCapacity.TL Rat :=
{ a := -1 / 2, b := -1 / 2, c := -1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Forms.TriangleCapacity.LBo

/--
info: 'ObeliskV6.Forms.TriangleCapacity.sheared_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.sheared_same

/--
info: ObeliskV6.Forms.TriangleCapacity.sheared_same :
  ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LAo = 1 / 2 ∧
    ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LBo = 1 / 2 ∧
      ObeliskV6.Forms.TriangleCapacity.p2 ObeliskV6.Forms.TriangleCapacity.LAo ObeliskV6.Forms.TriangleCapacity.LBo =
          0 ∧
        ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LAs = 1 / 2 ∧
          ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LBs = 1 / 2 ∧
            ObeliskV6.Forms.TriangleCapacity.p2 ObeliskV6.Forms.TriangleCapacity.LAs
                  ObeliskV6.Forms.TriangleCapacity.LBs =
                0 ∧
              ObeliskV6.Forms.TriangleCapacity.q
                    { a := ObeliskV6.Forms.TriangleCapacity.LBs.a - ObeliskV6.Forms.TriangleCapacity.LAs.a,
                      b := ObeliskV6.Forms.TriangleCapacity.LBs.b - ObeliskV6.Forms.TriangleCapacity.LAs.b,
                      c := ObeliskV6.Forms.TriangleCapacity.LBs.c - ObeliskV6.Forms.TriangleCapacity.LAs.c } =
                  1 ∧
                4 *
                      (ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LAs *
                          ObeliskV6.Forms.TriangleCapacity.q ObeliskV6.Forms.TriangleCapacity.LBs -
                        ObeliskV6.Forms.TriangleCapacity.p2 ObeliskV6.Forms.TriangleCapacity.LAs
                              ObeliskV6.Forms.TriangleCapacity.LBs /
                            2 *
                          (ObeliskV6.Forms.TriangleCapacity.p2 ObeliskV6.Forms.TriangleCapacity.LAs
                              ObeliskV6.Forms.TriangleCapacity.LBs /
                            2)) /
                    ObeliskV6.Forms.TriangleCapacity.q
                      { a := ObeliskV6.Forms.TriangleCapacity.LBs.a - ObeliskV6.Forms.TriangleCapacity.LAs.a,
                        b := ObeliskV6.Forms.TriangleCapacity.LBs.b - ObeliskV6.Forms.TriangleCapacity.LAs.b,
                        c := ObeliskV6.Forms.TriangleCapacity.LBs.c - ObeliskV6.Forms.TriangleCapacity.LAs.c } =
                  1
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.sheared_same

/--
info: 'ObeliskV6.Forms.TriangleCapacity.sqrt3_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.sqrt3_gt

/--
info: ObeliskV6.Forms.TriangleCapacity.sqrt3_gt {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (ρ : K) (hρ : 0 < ρ) (h : ρ * ρ = 3) : 3 / 2 < ρ
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.sqrt3_gt

/--
info: 'ObeliskV6.Forms.TriangleCapacity.sheared_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.sheared_capacity

/--
info: ObeliskV6.Forms.TriangleCapacity.sheared_capacity {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (ρ : K) (hρ : 0 < ρ) (h : ρ * ρ = 3) :
  1 < 1 / 4 + ρ / 2 ∧ 1 / 2 < 1 / 4 + ρ / 2 ∧ 1 / 4 + ρ / 2 = (1 + 2 * ρ) / 4 ∧ 4 / (1 + 2 * ρ) = (8 * ρ - 4) / 11
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.sheared_capacity

/--
info: 'ObeliskV6.Forms.TriangleCapacity.orientation_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.orientation_range

/--
info: ObeliskV6.Forms.TriangleCapacity.orientation_range {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (u v ρ : K) (hρ : 0 < ρ) (h3 : ρ * ρ = 3) (hu : 0 ≤ u) (hv : 0 ≤ v)
  (huv : u * u + v * v = 1 / 4) :
  2 * u * (2 * u) ≤ 1 ∧ (u + ρ * v) * (u + ρ * v) ≤ 1 ∧ (3 / 4 ≤ 2 * u * (2 * u) ∨ 3 / 4 ≤ (u + ρ * v) * (u + ρ * v))
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.orientation_range

/--
info: 'ObeliskV6.Forms.TriangleCapacity.orientation_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.TriangleCapacity.orientation_ends

/--
info: ObeliskV6.Forms.TriangleCapacity.orientation_ends {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (ρ : K) (h3 : ρ * ρ = 3) :
  1 / 2 * (1 / 2) + 0 * 0 = 1 / 4 ∧
    2 * (1 / 2) = 1 ∧
      ρ / 4 * (ρ / 4) + 1 / 4 * (1 / 4) = 1 / 4 ∧
        2 * (ρ / 4) = ρ / 2 ∧ ρ / 4 + ρ * (1 / 4) = ρ / 2 ∧ 2 / (1 + ρ / 2) = 8 - 4 * ρ
-/
#guard_msgs in
#check ObeliskV6.Forms.TriangleCapacity.orientation_ends
