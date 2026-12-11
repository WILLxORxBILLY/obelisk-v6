import ObeliskV6.Analysis.Memory.GramHalf

/-! # Guard entries for `ObeliskV6.Analysis.Memory.GramHalf`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.GramHalf — `ObeliskV6/Analysis/Memory/GramHalf.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.GramHalf.px : ℝ → ℝ → ℝ → ℝ :=
fun (w1 w2 w3 : ℝ) => w3 - w1 / 2 - w2 / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.GramHalf.px

/--
info: def ObeliskV6.Analysis.Memory.GramHalf.py : ℝ → ℝ → ℝ :=
fun (w1 w2 : ℝ) => √3 / 2 * (w1 - w2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.GramHalf.py

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.s3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.s3

/--
info: ObeliskV6.Analysis.Memory.GramHalf.s3 : √3 ^ 2 = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.s3

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.form_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.form_nonneg

/--
info: ObeliskV6.Analysis.Memory.GramHalf.form_nonneg (p q r u1 u2 : ℝ) (ht : 0 ≤ p + r) (hd : q ^ 2 ≤ p * r) :
  0 ≤ p * u1 ^ 2 + 2 * q * u1 * u2 + r * u2 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.form_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.form_trace_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.form_trace_det

/--
info: ObeliskV6.Analysis.Memory.GramHalf.form_trace_det (p q r : ℝ)
  (h : ∀ (c1 c2 : ℝ), 0 ≤ p * c1 ^ 2 + 2 * q * c1 * c2 + r * c2 ^ 2) : 0 ≤ p ∧ 0 ≤ r ∧ q ^ 2 ≤ p * r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.form_trace_det

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.dot3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.dot3

/--
info: ObeliskV6.Analysis.Memory.GramHalf.dot3 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
  1 * ObeliskV6.Analysis.Memory.GramHalf.px w1 w2 w3 + 0 * ObeliskV6.Analysis.Memory.GramHalf.py w1 w2 =
    (3 * w3 - 1) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.dot3

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.dot1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.dot1

/--
info: ObeliskV6.Analysis.Memory.GramHalf.dot1 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
  -1 / 2 * ObeliskV6.Analysis.Memory.GramHalf.px w1 w2 w3 + √3 / 2 * ObeliskV6.Analysis.Memory.GramHalf.py w1 w2 =
    (3 * w1 - 1) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.dot1

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.dot2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.dot2

/--
info: ObeliskV6.Analysis.Memory.GramHalf.dot2 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
  -1 / 2 * ObeliskV6.Analysis.Memory.GramHalf.px w1 w2 w3 + -(√3 / 2) * ObeliskV6.Analysis.Memory.GramHalf.py w1 w2 =
    (3 * w2 - 1) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.dot2

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.vertex_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.vertex_direction

/--
info: ObeliskV6.Analysis.Memory.GramHalf.vertex_direction (w1 w2 w3 v1 v2 v3 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
  (hw : w1 + w2 + w3 = 1) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv : v1 + v2 + v3 = 1) :
  ∃ (u1 : ℝ) (u2 : ℝ),
    u1 ^ 2 + u2 ^ 2 = 1 ∧
      (u1 * ObeliskV6.Analysis.Memory.GramHalf.px w1 w2 w3 + u2 * ObeliskV6.Analysis.Memory.GramHalf.py w1 w2) ^ 2 +
          (u1 * ObeliskV6.Analysis.Memory.GramHalf.px v1 v2 v3 + u2 * ObeliskV6.Analysis.Memory.GramHalf.py v1 v2) ^ 2 ≤
        1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.vertex_direction

/--
info: 'ObeliskV6.Analysis.Memory.GramHalf.gram_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.GramHalf.gram_half

/--
info: ObeliskV6.Analysis.Memory.GramHalf.gram_half (w1 w2 w3 v1 v2 v3 z1 z2 g : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
  (hw3 : 0 ≤ w3) (hw : w1 + w2 + w3 = 1) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv : v1 + v2 + v3 = 1)
  (hg : 1 / 2 < g) :
  ¬∀ (c1 c2 : ℝ),
      g * (c1 ^ 2 + c2 ^ 2) ≤
        (c1 * ObeliskV6.Analysis.Memory.GramHalf.px w1 w2 w3 + c2 * ObeliskV6.Analysis.Memory.GramHalf.px v1 v2 v3) ^
              2 +
            (c1 * ObeliskV6.Analysis.Memory.GramHalf.py w1 w2 + c2 * ObeliskV6.Analysis.Memory.GramHalf.py v1 v2) ^ 2 -
          (c1 * z1 + c2 * z2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.GramHalf.gram_half
