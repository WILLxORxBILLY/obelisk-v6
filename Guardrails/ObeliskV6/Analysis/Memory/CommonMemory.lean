import ObeliskV6.Analysis.Memory.CommonMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.CommonMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.CommonMemory — `ObeliskV6/Analysis/Memory/CommonMemory.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.uv_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.uv_lt

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.uv_lt (u v : ℝ) (huv : u ^ 2 + v ^ 2 < 1) : u * v < √(1 - u ^ 2) * √(1 - v ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.uv_lt

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.normal_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.normal_neg

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.normal_neg (u v x y h : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 < 1)
  (hh : 0 < h) (hr : 4 * h ^ 2 ≤ x ^ 2 + y ^ 2) (hx : x ≤ 2 * u * h) (hy : y ≤ 2 * v * h) : √(1 - u ^ 2) * x + u * y ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.normal_neg

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.no_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.no_three

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.no_three (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 < 1)
  (x y h : Fin 3 → ℝ) (hh : ∀ (j : Fin 3), 0 < h j) (hr : ∀ (j : Fin 3), 4 * h j ^ 2 ≤ x j ^ 2 + y j ^ 2)
  (hx : ∀ (j : Fin 3), x j ≤ 2 * u * h j) (hy : ∀ (j : Fin 3), y j ≤ 2 * v * h j) (sx : x 0 + x 1 + x 2 = 0)
  (sy : y 0 + y 1 + y 2 = 0) : False
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.no_three

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.edge

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.edge (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0)
  (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1) (hΔ : 0 < (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0)) (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0)
  (hα : α0 + α1 + α2 = 1) (hax : a = α0 * P0 + α1 * P1 + α2 * P2) (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2) (β0 β1 β2 : ℝ)
  (hb0 : 0 ≤ β0) (hβ : β0 + β1 + β2 = 1) (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2)
  (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
  0 < (Q2 - Q1) * P1 + -(P2 - P1) * Q1 ∧
    4 * ((Q2 - Q1) * P1 + -(P2 - P1) * Q1) ^ 2 ≤ (Q2 - Q1) ^ 2 + (-(P2 - P1)) ^ 2 ∧
      a * (Q2 - Q1) ≤ (Q2 - Q1) * P1 + -(P2 - P1) * Q1 ∧ b * -(P2 - P1) ≤ (Q2 - Q1) * P1 + -(P2 - P1) * Q1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.edge

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.centred_ccw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.centred_ccw

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.centred_ccw (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0) (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1) (n1 : P1 ^ 2 + Q1 ^ 2 ≤ 1)
  (n2 : P2 ^ 2 + Q2 ^ 2 ≤ 1) (hΔ : 0 < (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0)) (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0)
  (ha1 : 0 ≤ α1) (ha2 : 0 ≤ α2) (hα : α0 + α1 + α2 = 1) (hax : a = α0 * P0 + α1 * P1 + α2 * P2)
  (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2) (β0 β1 β2 : ℝ) (hb0 : 0 ≤ β0) (hb1 : 0 ≤ β1) (hb2 : 0 ≤ β2)
  (hβ : β0 + β1 + β2 = 1) (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2) (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
  4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.centred_ccw

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.centred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.centred

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.centred (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0) (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1) (n1 : P1 ^ 2 + Q1 ^ 2 ≤ 1)
  (n2 : P2 ^ 2 + Q2 ^ 2 ≤ 1) (hΔ : (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0) ≠ 0) (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0)
  (ha1 : 0 ≤ α1) (ha2 : 0 ≤ α2) (hα : α0 + α1 + α2 = 1) (hax : a = α0 * P0 + α1 * P1 + α2 * P2)
  (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2) (β0 β1 β2 : ℝ) (hb0 : 0 ≤ β0) (hb1 : 0 ≤ β1) (hb2 : 0 ≤ β2)
  (hβ : β0 + β1 + β2 = 1) (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2) (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
  4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.centred

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.quotient_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.quotient_bound

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.quotient_bound (x1 y1 z1 x2 y2 z2 : ℝ) (hA : 0 < x1 ^ 2 + y1 ^ 2 - z1 ^ 2)
  (hB : 0 < x2 ^ 2 + y2 ^ 2 - z2 ^ 2) (horth : x1 * x2 + y1 * y2 = z1 * z2) (w0 w1 w2 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
  (hw2 : 0 ≤ w2) (hw : w0 + w1 + w2 = 1) (hx1 : x1 = w0 * (1 / 2) + w1 * (1 / 2) + w2 * -1)
  (hy1 : y1 = w0 * (√3 / 2) + w1 * -(√3 / 2) + w2 * 0) (v0 v1 v2 : ℝ) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
  (hv : v0 + v1 + v2 = 1) (hx2 : x2 = v0 * (1 / 2) + v1 * (1 / 2) + v2 * -1)
  (hy2 : y2 = v0 * (√3 / 2) + v1 * -(√3 / 2) + v2 * 0) :
  4 ≤ 1 / (x1 ^ 2 + y1 ^ 2 - z1 ^ 2) + 1 / (x2 ^ 2 + y2 ^ 2 - z2 ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.quotient_bound

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.stochastic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.stochastic_bound

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.stochastic_bound
  (u00 u01 u02 u10 u11 u12 u20 u21 u22 v00 v01 v02 v10 v11 v12 v20 v21 v22 : ℝ)
  (hu : 0 ≤ u00 ∧ 0 ≤ u01 ∧ 0 ≤ u02 ∧ 0 ≤ u10 ∧ 0 ≤ u11 ∧ 0 ≤ u12 ∧ 0 ≤ u20 ∧ 0 ≤ u21 ∧ 0 ≤ u22)
  (hv : 0 ≤ v00 ∧ 0 ≤ v01 ∧ 0 ≤ v02 ∧ 0 ≤ v10 ∧ 0 ≤ v11 ∧ 0 ≤ v12 ∧ 0 ≤ v20 ∧ 0 ≤ v21 ∧ 0 ≤ v22)
  (ru0 : u00 + u01 + u02 = 1) (ru1 : u10 + u11 + u12 = 1) (ru2 : u20 + u21 + u22 = 1) (rv0 : v00 + v01 + v02 = 1)
  (rv1 : v10 + v11 + v12 = 1) (rv2 : v20 + v21 + v22 = 1) (tU : u00 + u11 + u22 = 1) (tV : v00 + v11 + v22 = 1)
  (tUV : u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 + u20 * v02 + u21 * v12 + u22 * v22 = 1)
  (hA : 0 < (u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21) - 1) / 2)
  (hB : 0 < (v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21) - 1) / 2) :
  4 ≤
    1 / ((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21) - 1) / 2) +
      1 / ((v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21) - 1) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.stochastic_bound

/--
info: def ObeliskV6.Analysis.Memory.CommonMemory.gateU : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (a : ℝ) => !![1, 0, 0; 0, a, 0; 0, 0, -a]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemory.gateU

/--
info: def ObeliskV6.Analysis.Memory.CommonMemory.gateV : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (b : ℝ) => !![1, 0, 0; 0, 0, b; 0, b, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemory.gateV

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.common_memory_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.common_memory_bound

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.common_memory_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (W U V : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0) (hU : W * U = ObeliskV6.Analysis.Memory.CommonMemory.gateU a * W)
  (hV : W * V = ObeliskV6.Analysis.Memory.CommonMemory.gateV b * W) (hU0 : ∀ (i j : Fin 3), 0 ≤ U i j)
  (hV0 : ∀ (i j : Fin 3), 0 ≤ V i j) (hU1 : ∀ (j : Fin 3), U 0 j + U 1 j + U 2 j = 1)
  (hV1 : ∀ (j : Fin 3), V 0 j + V 1 j + V 2 j = 1) : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.common_memory_bound

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.boundary_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.boundary_attained

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.boundary_attained (t : ℝ) (h1 : 1 / 3 ≤ t) (h2 : t ≤ 1) :
  have x := (1 + t) / 2;
  have y := (1 - 1 / (3 * t)) / 2;
  (0 ≤ x ∧ 0 ≤ 1 - x ∧ 0 ≤ y ∧ 0 ≤ 1 - y) ∧
    x * y + (1 - x) * (1 - y) = 1 / 3 ∧
      (3 * (x ^ 2 + (1 - x) ^ 2) - 1) / 2 = (1 + 3 * t ^ 2) / 4 ∧
        (3 * (y ^ 2 + (1 - y) ^ 2) - 1) / 2 = (1 + 1 / (3 * t ^ 2)) / 4 ∧
          1 / ((1 + 3 * t ^ 2) / 4) + 1 / ((1 + 1 / (3 * t ^ 2)) / 4) = 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.boundary_attained

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.gateV_mul_gateU_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.gateV_mul_gateU_turn

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.gateV_mul_gateU_turn (a b x z : ℚ) :
  (ObeliskV6.Analysis.Memory.CommonMemory.gateV (↑b : ℝ) * ObeliskV6.Analysis.Memory.CommonMemory.gateU (↑a : ℝ)).mulVec
      ![1, (↑x : ℝ), (↑z : ℝ)] =
    ![1, (↑(Obelisk.Readings.Dynamics.MemoryCost.turn (a * b) (x, z)).1 : ℝ),
      (↑(Obelisk.Readings.Dynamics.MemoryCost.turn (a * b) (x, z)).2 : ℝ)]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.gateV_mul_gateU_turn

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemory.common_equal_implies_turnModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemory.common_equal_implies_turnModel

/--
info: ObeliskV6.Analysis.Memory.CommonMemory.common_equal_implies_turnModel (r : ℚ) (hr : 0 < r)
  (W U V : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0)
  (hU : W * U = ObeliskV6.Analysis.Memory.CommonMemory.gateU (↑r : ℝ) * W)
  (hV : W * V = ObeliskV6.Analysis.Memory.CommonMemory.gateV (↑r : ℝ) * W) (hU0 : ∀ (i j : Fin 3), 0 ≤ U i j)
  (hV0 : ∀ (i j : Fin 3), 0 ≤ V i j) (hU1 : ∀ (j : Fin 3), U 0 j + U 1 j + U 2 j = 1)
  (hV1 : ∀ (j : Fin 3), V 0 j + V 1 j + V 2 j = 1) :
  2 * (r * r) ≤ 1 ∧
    ∃ (x : ℕ → ℚ) (z : ℕ → ℚ) (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 (r * r) (1 / 2) x z P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemory.common_equal_implies_turnModel
