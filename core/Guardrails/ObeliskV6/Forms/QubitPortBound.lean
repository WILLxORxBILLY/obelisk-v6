import ObeliskV6.Forms.QubitPortBound

/-! # Guard entries for `ObeliskV6.Forms.QubitPortBound`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.QubitPortBound — `core/ObeliskV6/Forms/QubitPortBound.lean` -/

/--
info: 'ObeliskV6.Forms.QubitPortBound.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.sq_nn

/--
info: ObeliskV6.Forms.QubitPortBound.sq_nn (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.sq_nn

/--
info: def ObeliskV6.Forms.QubitPortBound.Q4 : (Nat → Nat → Rat) → (Nat → Rat) → Rat :=
fun (g : Nat → Nat → Rat) (x : Nat → Rat) =>
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 +
    2 *
      (g 0 1 * x 0 * x 1 + g 0 2 * x 0 * x 2 + g 0 3 * x 0 * x 3 + g 1 2 * x 1 * x 2 + g 1 3 * x 1 * x 3 +
        g 2 3 * x 2 * x 3)
-/
#guard_msgs in
#print ObeliskV6.Forms.QubitPortBound.Q4

/--
info: 'ObeliskV6.Forms.QubitPortBound.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.pair_bound

/--
info: ObeliskV6.Forms.QubitPortBound.pair_bound (g c x y : Rat) (h1 : -c ≤ g) (h2 : g ≤ c) :
  -(c * (x * x + y * y)) ≤ 2 * g * x * y
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.pair_bound

/--
info: 'ObeliskV6.Forms.QubitPortBound.dominance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.dominance

/--
info: ObeliskV6.Forms.QubitPortBound.dominance (g : Nat → Nat → Rat) (c : Rat) (x : Nat → Rat)
  (hg : ∀ (i j : Nat), -c ≤ g i j ∧ g i j ≤ c) :
  (1 - 3 * c) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) ≤ ObeliskV6.Forms.QubitPortBound.Q4 g x
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.dominance

/--
info: 'ObeliskV6.Forms.QubitPortBound.posdef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.posdef

/--
info: ObeliskV6.Forms.QubitPortBound.posdef (g : Nat → Nat → Rat) (c : Rat) (hc : c < 1 / 3)
  (hg : ∀ (i j : Nat), -c ≤ g i j ∧ g i j ≤ c) (x : Nat → Rat) (hx : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) :
  0 < ObeliskV6.Forms.QubitPortBound.Q4 g x
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.posdef

/--
info: 'ObeliskV6.Forms.QubitPortBound.tetrahedron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.tetrahedron

/--
info: ObeliskV6.Forms.QubitPortBound.tetrahedron (x : Nat → Rat) :
  ObeliskV6.Forms.QubitPortBound.Q4 (fun (x x_1 : Nat) => -1 / 3) x =
      4 / 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) -
        1 / 3 * ((x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3)) ∧
    (ObeliskV6.Forms.QubitPortBound.Q4 (fun (x x_1 : Nat) => -1 / 3) fun (x : Nat) => 1) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.tetrahedron

/--
info: 'ObeliskV6.Forms.QubitPortBound.tetrahedron_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.tetrahedron_psd

/--
info: ObeliskV6.Forms.QubitPortBound.tetrahedron_psd (x : Nat → Rat) :
  0 ≤ ObeliskV6.Forms.QubitPortBound.Q4 (fun (x x_1 : Nat) => -1 / 3) x
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.tetrahedron_psd

/--
info: def ObeliskV6.Forms.QubitPortBound.dot : (Nat → Rat) → (Nat → Rat) → Rat :=
fun (u v : Nat → Rat) => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
-/
#guard_msgs in
#print ObeliskV6.Forms.QubitPortBound.dot

/--
info: def ObeliskV6.Forms.QubitPortBound.det3 : (Nat → Rat) → (Nat → Rat) → (Nat → Rat) → Rat :=
fun (u v w : Nat → Rat) => u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.QubitPortBound.det3

/--
info: 'ObeliskV6.Forms.QubitPortBound.gram_is_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.gram_is_norm

/--
info: ObeliskV6.Forms.QubitPortBound.gram_is_norm (v : Nat → Nat → Rat)
  (hu : ∀ (i : Nat), ObeliskV6.Forms.QubitPortBound.dot (v i) (v i) = 1) (x : Nat → Rat) :
  ObeliskV6.Forms.QubitPortBound.Q4 (fun (i j : Nat) => ObeliskV6.Forms.QubitPortBound.dot (v i) (v j)) x =
    ObeliskV6.Forms.QubitPortBound.dot (fun (k : Nat) => x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k)
      fun (k : Nat) => x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.gram_is_norm

/--
info: 'ObeliskV6.Forms.QubitPortBound.cofactor_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.cofactor_relation

/--
info: ObeliskV6.Forms.QubitPortBound.cofactor_relation (v : Nat → Nat → Rat) (k : Nat) (hk : k < 3) :
  ObeliskV6.Forms.QubitPortBound.det3 (v 1) (v 2) (v 3) * v 0 k -
          ObeliskV6.Forms.QubitPortBound.det3 (v 0) (v 2) (v 3) * v 1 k +
        ObeliskV6.Forms.QubitPortBound.det3 (v 0) (v 1) (v 3) * v 2 k -
      ObeliskV6.Forms.QubitPortBound.det3 (v 0) (v 1) (v 2) * v 3 k =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.cofactor_relation

/--
info: def ObeliskV6.Forms.QubitPortBound.cross : (Nat → Rat) → (Nat → Rat) → Nat → Rat :=
fun (u v : Nat → Rat) (k : Nat) =>
  if k = 0 then u 1 * v 2 - u 2 * v 1 else if k = 1 then u 2 * v 0 - u 0 * v 2 else u 0 * v 1 - u 1 * v 0
-/
#guard_msgs in
#print ObeliskV6.Forms.QubitPortBound.cross

/--
info: 'ObeliskV6.Forms.QubitPortBound.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.expand

/--
info: ObeliskV6.Forms.QubitPortBound.expand (u v w : Nat → Rat) (k : Nat) (hk : k < 3) :
  ObeliskV6.Forms.QubitPortBound.dot (ObeliskV6.Forms.QubitPortBound.cross u v)
        (ObeliskV6.Forms.QubitPortBound.cross u v) *
      w k =
    ObeliskV6.Forms.QubitPortBound.dot (ObeliskV6.Forms.QubitPortBound.cross w v)
            (ObeliskV6.Forms.QubitPortBound.cross u v) *
          u k +
        ObeliskV6.Forms.QubitPortBound.dot (ObeliskV6.Forms.QubitPortBound.cross u w)
            (ObeliskV6.Forms.QubitPortBound.cross u v) *
          v k +
      ObeliskV6.Forms.QubitPortBound.dot w (ObeliskV6.Forms.QubitPortBound.cross u v) *
        ObeliskV6.Forms.QubitPortBound.cross u v k
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.expand

/--
info: 'ObeliskV6.Forms.QubitPortBound.bac_cab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.bac_cab

/--
info: ObeliskV6.Forms.QubitPortBound.bac_cab (u v : Nat → Rat) (k : Nat) (hk : k < 3) :
  ObeliskV6.Forms.QubitPortBound.cross u (ObeliskV6.Forms.QubitPortBound.cross v u) k =
    ObeliskV6.Forms.QubitPortBound.dot u u * v k - ObeliskV6.Forms.QubitPortBound.dot u v * u k
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.bac_cab

/--
info: 'ObeliskV6.Forms.QubitPortBound.det_is_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.det_is_dot

/--
info: ObeliskV6.Forms.QubitPortBound.det_is_dot (u v w : Nat → Rat) :
  ObeliskV6.Forms.QubitPortBound.det3 u v w =
    ObeliskV6.Forms.QubitPortBound.dot w (ObeliskV6.Forms.QubitPortBound.cross u v)
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.det_is_dot

/--
info: 'ObeliskV6.Forms.QubitPortBound.norm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.norm_zero

/--
info: ObeliskV6.Forms.QubitPortBound.norm_zero (u : Nat → Rat) (h : ObeliskV6.Forms.QubitPortBound.dot u u = 0) (k : Nat)
  (hk : k < 3) : u k = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.norm_zero

/--
info: 'ObeliskV6.Forms.QubitPortBound.four_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.four_dependent

/--
info: ObeliskV6.Forms.QubitPortBound.four_dependent (v : Nat → Nat → Rat)
  (hu : ∀ (i : Nat), ObeliskV6.Forms.QubitPortBound.dot (v i) (v i) = 1) :
  ∃ (x : Nat → Rat),
    (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) ∧
      ∀ (k : Nat), k < 3 → x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.four_dependent

/--
info: 'ObeliskV6.Forms.QubitPortBound.one_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.QubitPortBound.one_qubit_bound

/--
info: ObeliskV6.Forms.QubitPortBound.one_qubit_bound (v : Nat → Nat → Rat)
  (hu : ∀ (i : Nat), ObeliskV6.Forms.QubitPortBound.dot (v i) (v i) = 1) (c : Rat) (hc : c < 1 / 3) :
  ¬∀ (i j : Nat),
      i ≠ j → -c ≤ ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ∧ ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ≤ c
-/
#guard_msgs in
#check ObeliskV6.Forms.QubitPortBound.one_qubit_bound
