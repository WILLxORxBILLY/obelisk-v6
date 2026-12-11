import ObeliskV6.Analysis.Memory.OptimalWitness

/-! # Guard entries for `ObeliskV6.Analysis.Memory.OptimalWitness`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.OptimalWitness — `ObeliskV6/Analysis/Memory/OptimalWitness.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.tr1 : (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) => T 0 0 + T 1 1 + T 2 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.tr1

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.tr2 : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (S T : Fin 3 → Fin 3 → ℝ) => ∑ i : Fin 3, ∑ j : Fin 3, S i j * T j i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.tr2

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.gq : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (S T : Fin 3 → Fin 3 → ℝ) =>
  (ObeliskV6.Analysis.Memory.OptimalWitness.tr2 S T - 1) / 2 -
    (ObeliskV6.Analysis.Memory.OptimalWitness.tr1 S - 1) * (ObeliskV6.Analysis.Memory.OptimalWitness.tr1 T - 1) / 4
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.gq

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.wt0 : (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) => (T 0 0 + T 1 2 + T 2 1) / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.wt0

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.wt1 : (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) => (T 0 2 + T 1 1 + T 2 0) / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.wt1

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.wt2 : (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) => (T 0 1 + T 1 0 + T 2 2) / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.wt2

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.tw : (Fin 3 → Fin 3 → ℝ) → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) => √3 / 6 * (T 0 0 + 2 * T 0 1 - 2 * T 1 0 - T 1 1 + T 2 0 - T 2 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.tw

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.gq_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.gq_expand

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.gq_expand (S T : Fin 3 → Fin 3 → ℝ)
  (hS : ∀ (i : Fin 3), ∑ j : Fin 3, S i j = 1) (hT : ∀ (i : Fin 3), ∑ j : Fin 3, T i j = 1) :
  ObeliskV6.Analysis.Memory.OptimalWitness.gq S T =
    ObeliskV6.Analysis.Memory.GramHalf.px (ObeliskV6.Analysis.Memory.OptimalWitness.wt0 S)
            (ObeliskV6.Analysis.Memory.OptimalWitness.wt1 S) (ObeliskV6.Analysis.Memory.OptimalWitness.wt2 S) *
          ObeliskV6.Analysis.Memory.GramHalf.px (ObeliskV6.Analysis.Memory.OptimalWitness.wt0 T)
            (ObeliskV6.Analysis.Memory.OptimalWitness.wt1 T) (ObeliskV6.Analysis.Memory.OptimalWitness.wt2 T) +
        ObeliskV6.Analysis.Memory.GramHalf.py (ObeliskV6.Analysis.Memory.OptimalWitness.wt0 S)
            (ObeliskV6.Analysis.Memory.OptimalWitness.wt1 S) *
          ObeliskV6.Analysis.Memory.GramHalf.py (ObeliskV6.Analysis.Memory.OptimalWitness.wt0 T)
            (ObeliskV6.Analysis.Memory.OptimalWitness.wt1 T) -
      ObeliskV6.Analysis.Memory.OptimalWitness.tw S * ObeliskV6.Analysis.Memory.OptimalWitness.tw T
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.gq_expand

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.Stoch : (Fin 3 → Fin 3 → ℝ) → Prop :=
fun (T : Fin 3 → Fin 3 → ℝ) => (∀ (i j : Fin 3), 0 ≤ T i j) ∧ ∀ (i : Fin 3), ∑ j : Fin 3, T i j = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.Stoch

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.gram_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.gram_stochastic

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.gram_stochastic (U V : Fin 3 → Fin 3 → ℝ)
  (hU : ObeliskV6.Analysis.Memory.OptimalWitness.Stoch U) (hV : ObeliskV6.Analysis.Memory.OptimalWitness.Stoch V)
  (g : ℝ) (hg : 1 / 2 < g) :
  ¬∀ (c1 c2 : ℝ),
      g * (c1 ^ 2 + c2 ^ 2) ≤
        c1 ^ 2 * ObeliskV6.Analysis.Memory.OptimalWitness.gq U U +
            2 * c1 * c2 * ObeliskV6.Analysis.Memory.OptimalWitness.gq U V +
          c2 ^ 2 * ObeliskV6.Analysis.Memory.OptimalWitness.gq V V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.gram_stochastic

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.prod_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.prod_far

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.prod_far (a b X h : ℝ) (ha : |a - X| ≤ h) (hb : |b - X| ≤ h) (hX : h ≤ |X|) :
  (|X| - h) ^ 2 ≤ a * b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.prod_far

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.prod_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.prod_near

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.prod_near (a b X h : ℝ) (ha : |a - X| ≤ h) (hb : |b - X| ≤ h) (hX : |X| ≤ h) :
  X ^ 2 - h ^ 2 ≤ a * b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.prod_near

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.det_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.det_bound

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.det_bound (s r u v : ℝ) (hs0 : 0 < s) (hr : 0 ≤ r) (hrs : 4 * r ≤ s)
  (A B : Fin 2 → Fin 2 → ℝ) (hA : |A 0 0 - s| ≤ r ∧ |A 0 1| ≤ r ∧ |A 1 0| ≤ r ∧ |A 1 1 + s| ≤ r)
  (hB : |B 0 0| ≤ r ∧ |B 0 1 - s| ≤ r ∧ |B 1 0 - s| ≤ r ∧ |B 1 1| ≤ r) :
  (s - 2 * r) ^ 2 * (u ^ 2 + v ^ 2) ≤
    -((u * A 0 0 + v * B 0 0) * (u * A 1 1 + v * B 1 1) - (u * A 0 1 + v * B 0 1) * (u * A 1 0 + v * B 1 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.det_bound

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.mul2 : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
fun (X Y : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) => X i 0 * Y 0 j + X i 1 * Y 1 j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.mul2

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.det2 : (Fin 2 → Fin 2 → ℝ) → ℝ :=
fun (X : Fin 2 → Fin 2 → ℝ) => X 0 0 * X 1 1 - X 0 1 * X 1 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.det2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.det2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.det2_mul

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.det2_mul (X Y : Fin 2 → Fin 2 → ℝ) :
  ObeliskV6.Analysis.Memory.OptimalWitness.det2 (ObeliskV6.Analysis.Memory.OptimalWitness.mul2 X Y) =
    ObeliskV6.Analysis.Memory.OptimalWitness.det2 X * ObeliskV6.Analysis.Memory.OptimalWitness.det2 Y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.det2_mul

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.blk : (Fin 3 → Fin 3 → ℝ) → Fin 2 → Fin 2 → ℝ :=
fun (T : Fin 3 → Fin 3 → ℝ) =>
  ![![T 0 0 - T 1 0, T 0 0 + T 0 1 - T 1 0 - T 1 1], ![T 1 0 - T 2 0, T 1 0 + T 1 1 - T 2 0 - T 2 1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.blk

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.phi : ObeliskV6.Analysis.Memory.BoundaryMemory.Model → Fin 2 → Fin 2 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  ![![M.P 0 0 - M.P 1 0, M.P 0 0 + M.P 0 1 - M.P 1 0 - M.P 1 1],
    ![M.P 2 0 - M.P 3 0, M.P 2 0 + M.P 2 1 - M.P 3 0 - M.P 3 1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.phi

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.ymat : ObeliskV6.Analysis.Memory.BoundaryMemory.Model →
  ℝ → Fin 2 → Fin 2 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (l : ℝ) (b c : Fin 2) =>
  ![![M.Q 0 c - M.Q 1 c], ![M.Q 1 c - M.Q 2 c]] b 0 / (2 * l)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.ymat

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.pl : Fin 2 → Fin 4 :=
![0, 2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.pl

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.mi : Fin 2 → Fin 4 :=
![1, 3]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.mi

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.contrast : ObeliskV6.Analysis.Memory.BoundaryMemory.Model →
  ℝ → Fin 3 → Fin 2 → Fin 2 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (l : ℝ) (g : Fin 3) (i c : Fin 2) =>
  (ObeliskV6.Analysis.Memory.BoundaryMemory.pred M (ObeliskV6.Analysis.Memory.OptimalWitness.pl i) g c -
      ObeliskV6.Analysis.Memory.BoundaryMemory.pred M (ObeliskV6.Analysis.Memory.OptimalWitness.mi i) g c) /
    l
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.contrast

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.row3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.row3

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.row3 (T : Fin 3 → Fin 3 → ℝ) (h : ∀ (i : Fin 3), ∑ j : Fin 3, T i j = 1)
  (i : Fin 3) : T i 2 = 1 - T i 0 - T i 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.row3

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.row3P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.row3P

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.row3P (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (h : ∀ (i : Fin 4), ∑ j : Fin 3, M.P i j = 1) (i : Fin 4) : M.P i 2 = 1 - M.P i 0 - M.P i 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.row3P

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.contrast_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.contrast_factor

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.contrast_factor (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) (l : ℝ) (hl : l ≠ 0) (g : Fin 3) :
  ObeliskV6.Analysis.Memory.OptimalWitness.contrast M l g =
    ObeliskV6.Analysis.Memory.OptimalWitness.mul2 (ObeliskV6.Analysis.Memory.OptimalWitness.phi M)
      (ObeliskV6.Analysis.Memory.OptimalWitness.mul2
        (if g = 0 then ![![1, 0], ![0, 1]]
        else ObeliskV6.Analysis.Memory.OptimalWitness.blk (ObeliskV6.Analysis.Memory.BoundaryMemory.gate M g))
        (ObeliskV6.Analysis.Memory.OptimalWitness.ymat M l))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.contrast_factor

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.mul2_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.mul2_id

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.mul2_id (Y : Fin 2 → Fin 2 → ℝ) :
  ObeliskV6.Analysis.Memory.OptimalWitness.mul2 ![![1, 0], ![0, 1]] Y = Y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.mul2_id

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.q2 : (Fin 2 → Fin 2 → ℝ) → ℝ :=
fun (X : Fin 2 → Fin 2 → ℝ) => (X 0 0 + X 1 1) ^ 2 / 4 - ObeliskV6.Analysis.Memory.OptimalWitness.det2 X
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.q2

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.comb : ℝ →
  ℝ → (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
fun (u v : ℝ) (X Y : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) => u * X i j + v * Y i j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.comb

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.q2_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.q2_comb

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.q2_comb (U V : Fin 3 → Fin 3 → ℝ) (hU : ∀ (i : Fin 3), ∑ j : Fin 3, U i j = 1)
  (hV : ∀ (i : Fin 3), ∑ j : Fin 3, V i j = 1) (u v : ℝ) :
  ObeliskV6.Analysis.Memory.OptimalWitness.q2
      (ObeliskV6.Analysis.Memory.OptimalWitness.comb u v (ObeliskV6.Analysis.Memory.OptimalWitness.blk U)
        (ObeliskV6.Analysis.Memory.OptimalWitness.blk V)) =
    u ^ 2 * ObeliskV6.Analysis.Memory.OptimalWitness.gq U U +
        2 * u * v * ObeliskV6.Analysis.Memory.OptimalWitness.gq U V +
      v ^ 2 * ObeliskV6.Analysis.Memory.OptimalWitness.gq V V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.q2_comb

/--
info: def ObeliskV6.Analysis.Memory.OptimalWitness.rs : ℝ → ℝ :=
fun (s : ℝ) => (4 * s + 1 - √(4 * s ^ 2 + 8 * s + 7)) / 6
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalWitness.rs

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.rs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.rs_le

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.rs_le (s r : ℝ) (h : 2 * (s - 2 * r) ^ 2 ≤ (1 + r) ^ 2 + r ^ 2) :
  ObeliskV6.Analysis.Memory.OptimalWitness.rs s ≤ r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.rs_le

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.rs_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.rs_lt

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.rs_lt (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
  ObeliskV6.Analysis.Memory.OptimalWitness.rs s < s / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.rs_lt

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.contrast_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.contrast_close

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.contrast_close (s l e : ℝ) (hl : 0 < l)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (h :
    ∀ (i : Fin 4) (g : Fin 3) (c : Fin 2),
      |ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c -
            ObeliskV6.Analysis.Memory.BoundaryMemory.target s s l i g c| ≤
        e)
  (g : Fin 3) (i c : Fin 2) :
  |ObeliskV6.Analysis.Memory.OptimalWitness.contrast M l g i c -
        ObeliskV6.Analysis.Memory.BoundaryMemory.Ltarget s s g i c| ≤
    2 * e / l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.contrast_close

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.lower_bound

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.lower_bound (s l : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hl : 0 < l)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  l * ObeliskV6.Analysis.Memory.OptimalWitness.rs s / 2 ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.err s s l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.lower_bound

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.dist_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.dist_ge

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.dist_ge (s l : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hl : 0 < l) :
  l * ObeliskV6.Analysis.Memory.OptimalWitness.rs s / 2 ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.dist s s l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.dist_ge

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.rs_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.rs_three_quarters

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.rs_three_quarters :
  ObeliskV6.Analysis.Memory.OptimalWitness.rs (3 / 4) = (8 - √61) / 12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.rs_three_quarters

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.witness_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.witness_lower

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.witness_lower (l : ℝ) (hl : 0 < l) :
  l * (8 - √61) / 24 ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.dist (3 / 4) (3 / 4) l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.witness_lower

/--
info: 'ObeliskV6.Analysis.Memory.OptimalWitness.robust_three_quarters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalWitness.robust_three_quarters

/--
info: ObeliskV6.Analysis.Memory.OptimalWitness.robust_three_quarters (l : ℝ) (hl : 0 < l)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  l / 375 < ObeliskV6.Analysis.Memory.BoundaryMemory.err (3 / 4) (3 / 4) l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalWitness.robust_three_quarters
