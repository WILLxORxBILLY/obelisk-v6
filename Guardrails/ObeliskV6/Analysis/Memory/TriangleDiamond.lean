import ObeliskV6.Analysis.Memory.TriangleDiamond

/-! # Guard entries for `ObeliskV6.Analysis.Memory.TriangleDiamond`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.TriangleDiamond — `ObeliskV6/Analysis/Memory/TriangleDiamond.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.det2 : ℚ × ℚ → ℚ × ℚ → ℚ :=
fun (u w : ℚ × ℚ) => u.1 * w.2 - u.2 * w.1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.det2

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ :=
fun (u w : ℚ × ℚ) => (u.1 - w.1, u.2 - w.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.sub2

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.Edges : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ → ℚ × ℚ → Prop :=
fun (u v w d : ℚ × ℚ) =>
  0 ≤
      ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 v d)
        (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 w d) ∧
    0 ≤
        ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 w d)
          (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 u d) ∧
      0 ≤
        ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 u d)
          (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 v d)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.Edges

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.Inside : ℚ → ℚ × ℚ → ℚ × ℚ → ℚ × ℚ → Prop :=
fun (l : ℚ) (u v w : ℚ × ℚ) =>
  ObeliskV6.Analysis.Memory.TriangleDiamond.Edges u v w (l, 0) ∧
    ObeliskV6.Analysis.Memory.TriangleDiamond.Edges u v w (-l, 0) ∧
      ObeliskV6.Analysis.Memory.TriangleDiamond.Edges u v w (0, l) ∧
        ObeliskV6.Analysis.Memory.TriangleDiamond.Edges u v w (0, -l)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.Inside

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.Box : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Prop :=
fun (a1 b1 a2 b2 a3 b3 : ℚ) =>
  -1 ≤ a1 ∧ a1 ≤ 1 ∧ -1 ≤ b1 ∧ b1 ≤ 1 ∧ -1 ≤ a2 ∧ a2 ≤ 1 ∧ -1 ≤ b2 ∧ b2 ≤ 1 ∧ -1 ≤ a3 ∧ a3 ≤ 1 ∧ -1 ≤ b3 ∧ b3 ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.Box

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minmin

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minmin (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
  (box : ObeliskV6.Analysis.Memory.TriangleDiamond.Box a1 b1 a2 b2 a3 b3)
  (hin : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l (a1, b1) (a2, b2) (a3, b3)) (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l)
  (hx : l ≤ a2 ∨ l ≤ a3) (hy : l ≤ b2 ∨ l ≤ b3) : 0 ≤ l * (2 / 3 - l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minmin

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.rot : ℚ × ℚ → ℚ × ℚ :=
fun (u : ℚ × ℚ) => (-u.2, u.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.rot

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.inside_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.inside_rot

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.inside_rot (l : ℚ) (u v w : ℚ × ℚ)
  (h : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l (ObeliskV6.Analysis.Memory.TriangleDiamond.rot u)
    (ObeliskV6.Analysis.Memory.TriangleDiamond.rot v) (ObeliskV6.Analysis.Memory.TriangleDiamond.rot w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.inside_rot

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.inside_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.inside_cycle

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.inside_cycle (l : ℚ) (u v w : ℚ × ℚ)
  (h : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l v w u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.inside_cycle

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.InSq : ℚ × ℚ → Prop :=
fun (u : ℚ × ℚ) => -1 ≤ u.1 ∧ u.1 ≤ 1 ∧ -1 ≤ u.2 ∧ u.2 ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.InSq

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.insq_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.insq_rot

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.insq_rot (u : ℚ × ℚ) (h : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq u) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.InSq (ObeliskV6.Analysis.Memory.TriangleDiamond.rot u)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.insq_rot

/--
info: structure ObeliskV6.Analysis.Memory.TriangleDiamond.Roles (l : ℚ) (u v w : ℚ × ℚ) : Prop
number of parameters: 4
fields:
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles.maxx : l ≤ u.1 ∨ l ≤ v.1 ∨ l ≤ w.1
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles.minx : u.1 ≤ -l ∨ v.1 ≤ -l ∨ w.1 ≤ -l
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles.maxy : l ≤ u.2 ∨ l ≤ v.2 ∨ l ≤ w.2
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles.miny : u.2 ≤ -l ∨ v.2 ≤ -l ∨ w.2 ≤ -l
constructor:
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles.mk {l : ℚ} {u v w : ℚ × ℚ} (maxx : l ≤ u.1 ∨ l ≤ v.1 ∨ l ≤ w.1)
    (minx : u.1 ≤ -l ∨ v.1 ≤ -l ∨ w.1 ≤ -l) (maxy : l ≤ u.2 ∨ l ≤ v.2 ∨ l ≤ w.2)
    (miny : u.2 ≤ -l ∨ v.2 ≤ -l ∨ w.2 ≤ -l) : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.Roles

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.roles_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.roles_rot

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.roles_rot (l : ℚ) (u v w : ℚ × ℚ)
  (h : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l (ObeliskV6.Analysis.Memory.TriangleDiamond.rot u)
    (ObeliskV6.Analysis.Memory.TriangleDiamond.rot v) (ObeliskV6.Analysis.Memory.TriangleDiamond.rot w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.roles_rot

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.roles_cycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.roles_cycle

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.roles_cycle (l : ℚ) (u v w : ℚ × ℚ)
  (h : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l v w u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.roles_cycle

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.bound_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.bound_first

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.bound_first (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ)
  (hu : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq u) (hv : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq v)
  (hw : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq w)
  (hin : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w)
  (hr : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w) (h1 : u.1 ≤ -l) (h2 : u.2 ≤ -l) : 0 ≤ l * (2 / 3 - l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.bound_first

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.bound_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.bound_corner

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.bound_corner (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ)
  (hu : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq u) (hv : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq v)
  (hw : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq w)
  (hin : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w)
  (hr : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w)
  (hc : u.1 ≤ -l ∧ u.2 ≤ -l ∨ u.1 ≤ -l ∧ l ≤ u.2 ∨ l ≤ u.1 ∧ l ≤ u.2 ∨ l ≤ u.1 ∧ u.2 ≤ -l) : 0 ≤ l * (2 / 3 - l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.bound_corner

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minx

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minx (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ)
  (hu : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq u) (hv : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq v)
  (hw : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq w)
  (hin : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w)
  (hr : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w) (hux : u.1 ≤ -l) : 0 ≤ l * (2 / 3 - l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.bound_minx

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.bound_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.bound_inside

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.bound_inside (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ)
  (hu : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq u) (hv : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq v)
  (hw : ObeliskV6.Analysis.Memory.TriangleDiamond.InSq w)
  (hin : ObeliskV6.Analysis.Memory.TriangleDiamond.Inside l u v w)
  (hr : ObeliskV6.Analysis.Memory.TriangleDiamond.Roles l u v w) : 0 ≤ l * (2 / 3 - l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.bound_inside

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.area0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.area0

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.area0 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.det2
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x1, z1)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x2, z2)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
    w0 *
      ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x1, z1) (x0, z0))
        (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x2, z2) (x0, z0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.area0

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.area1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.area1

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.area1 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.det2
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x2, z2)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x0, z0)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
    w1 *
      ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x1, z1) (x0, z0))
        (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x2, z2) (x0, z0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.area1

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.area2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.area2

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.area2 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
  ObeliskV6.Analysis.Memory.TriangleDiamond.det2
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x0, z0)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x1, z1)
        (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
    w2 *
      ObeliskV6.Analysis.Memory.TriangleDiamond.det2 (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x1, z1) (x0, z0))
        (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x2, z2) (x0, z0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.area2

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.holds3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.holds3

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.holds3 (x z : ℕ → ℚ) (v : ℚ × ℚ)
  (h : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z v) :
  ∃ (w0 : ℚ) (w1 : ℚ) (w2 : ℚ),
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧ v = (w0 * x 0 + w1 * x 1 + w2 * x 2, w0 * z 0 + w1 * z 1 + w2 * z 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.holds3

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.edges_of_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.edges_of_mix

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.edges_of_mix (x z : ℕ → ℚ) (d : ℚ × ℚ)
  (h : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z d) :
  have Δ :=
    ObeliskV6.Analysis.Memory.TriangleDiamond.det2
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x 1, z 1) (x 0, z 0))
      (ObeliskV6.Analysis.Memory.TriangleDiamond.sub2 (x 2, z 2) (x 0, z 0));
  (0 < Δ → ObeliskV6.Analysis.Memory.TriangleDiamond.Edges (x 0, z 0) (x 1, z 1) (x 2, z 2) d) ∧
    (Δ < 0 → ObeliskV6.Analysis.Memory.TriangleDiamond.Edges (x 0, z 0) (x 2, z 2) (x 1, z 1) d)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.edges_of_mix

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.le_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.le_some

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.le_some (w0 w1 w2 x0 x1 x2 c : ℚ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
  (hw : w0 + w1 + w2 = 1) (h : w0 * x0 + w1 * x1 + w2 * x2 = c) : c ≤ x0 ∨ c ≤ x1 ∨ c ≤ x2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.le_some

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.ge_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.ge_some

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.ge_some (w0 w1 w2 x0 x1 x2 c : ℚ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
  (hw : w0 + w1 + w2 = 1) (h : w0 * x0 + w1 * x1 + w2 * x2 = c) : x0 ≤ c ∨ x1 ≤ c ∨ x2 ≤ c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.ge_some

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound (l : ℚ) (hl : 0 < l) (x z : ℕ → ℚ)
  (sq : ∀ i < 3, -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1) (h1 : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (l, 0))
  (h2 : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (-l, 0))
  (h3 : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (0, l))
  (h4 : Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (0, -l)) : l ≤ 2 / 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.triangle_bound

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.triX : ℕ → ℚ :=
fun (i : ℕ) => if i = 0 then -1 else if i = 1 then 1 else -1 / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.triX

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.triZ : ℕ → ℚ :=
fun (i : ℕ) => if i = 0 then -1 else if i = 1 then -1 / 3 else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.triZ

/--
info: def ObeliskV6.Analysis.Memory.TriangleDiamond.wt : ℚ → ℚ → ℚ → ℕ → ℚ :=
fun (u v w : ℚ) (i : ℕ) => if i = 0 then u else if i = 1 then v else w
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.TriangleDiamond.wt

/--
info: 'ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff

/--
info: ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff (l : ℚ) (hl : 0 ≤ l) :
  (∃ (x : ℕ → ℚ) (z : ℕ → ℚ),
      (∀ i < 3, -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1) ∧
        Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (l, 0) ∧
          Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (-l, 0) ∧
            Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (0, l) ∧
              Obelisk.Readings.Dynamics.MemoryCost.Holds 3 x z (0, -l)) ↔
    l ≤ 2 / 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.TriangleDiamond.three_states_iff
