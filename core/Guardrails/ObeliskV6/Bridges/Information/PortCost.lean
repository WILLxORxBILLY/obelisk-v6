import ObeliskV6.Bridges.Information.PortCost

/-! # Guard entries for `ObeliskV6.Bridges.Information.PortCost`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.PortCost — `core/ObeliskV6/Bridges/Information/PortCost.lean` -/

/--
info: 'ObeliskV6.Bridges.Information.PortCost.matrix_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.matrix_duality

/--
info: ObeliskV6.Bridges.Information.PortCost.matrix_duality (A : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.matrix_duality

/--
info: 'ObeliskV6.Bridges.Information.PortCost.g_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.g_matrix

/--
info: ObeliskV6.Bridges.Information.PortCost.g_matrix (A B : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix = A.trMul B / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.g_matrix

/--
info: 'ObeliskV6.Bridges.Information.PortCost.port_alone_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.port_alone_two

/--
info: ObeliskV6.Bridges.Information.PortCost.port_alone_two (A : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (v : Rat × Rat) : ObeliskV6.Bridges.SharedPortMemory.ap A (ObeliskV6.Bridges.SharedPortMemory.ap A v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.port_alone_two

/--
info: 'ObeliskV6.Bridges.Information.PortCost.shares_one_iff_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.shares_one_iff_g

/--
info: ObeliskV6.Bridges.Information.PortCost.shares_one_iff_g (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) :
  ObeliskV6.Forms.SharedPort.SharesOne A B ↔
    A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero ∧
      (ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix = 1 ∨
        ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix = -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.shares_one_iff_g

/--
info: 'ObeliskV6.Bridges.Information.PortCost.shares_one_iff_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.shares_one_iff_inv

/--
info: ObeliskV6.Bridges.Information.PortCost.shares_one_iff_inv (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix ≠ 1) :
  ObeliskV6.Forms.SharedPort.SharesOne A B ↔
    A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.shares_one_iff_inv

/--
info: 'ObeliskV6.Bridges.Information.PortCost.g_ne_one_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.g_ne_one_of_inv

/--
info: ObeliskV6.Bridges.Information.PortCost.g_ne_one_of_inv {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.inv A B ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.g_ne_one_of_inv

/--
info: def ObeliskV6.Bridges.Information.PortCost.mv : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat × Rat → Rat × Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : Rat × Rat) =>
  (M.a * v.fst + M.b * v.snd, M.c * v.fst + M.d * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.PortCost.mv

/--
info: 'ObeliskV6.Bridges.Information.PortCost.mv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.mv_mul

/--
info: ObeliskV6.Bridges.Information.PortCost.mv_mul (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.mv (M.mul N) v =
    ObeliskV6.Bridges.Information.PortCost.mv M (ObeliskV6.Bridges.Information.PortCost.mv N v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.mv_mul

/--
info: 'ObeliskV6.Bridges.Information.PortCost.ap_mv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.ap_mv

/--
info: ObeliskV6.Bridges.Information.PortCost.ap_mv (A : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.ap A v = ObeliskV6.Bridges.Information.PortCost.mv A.matrix v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.ap_mv

/--
info: 'ObeliskV6.Bridges.Information.PortCost.loop_mv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.loop_mv

/--
info: ObeliskV6.Bridges.Information.PortCost.loop_mv (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
      (ObeliskV6.Bridges.SharedPortMemory.ap B) v =
    ObeliskV6.Bridges.Information.PortCost.mv (A.matrix.mul B.matrix) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.loop_mv

/--
info: 'ObeliskV6.Bridges.Information.PortCost.mv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.mv_one

/--
info: ObeliskV6.Bridges.Information.PortCost.mv_one (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.mv ObeliskV6.Forms.HarmonicQuadruple.M2.one v = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.mv_one

/--
info: 'ObeliskV6.Bridges.Information.PortCost.mv_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.mv_neg_one

/--
info: ObeliskV6.Bridges.Information.PortCost.mv_neg_one (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.mv
      (ObeliskV6.Bridges.Information.MemoryInvariant.neg ObeliskV6.Forms.HarmonicQuadruple.M2.one) v =
    (-v.fst, -v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.mv_neg_one

/--
info: 'ObeliskV6.Bridges.Information.PortCost.neg_neg_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.neg_neg_vec

/--
info: ObeliskV6.Bridges.Information.PortCost.neg_neg_vec (v : Rat × Rat) : (- -v.fst, - -v.snd) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.neg_neg_vec

/--
info: 'ObeliskV6.Bridges.Information.PortCost.pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.pow2

/--
info: ObeliskV6.Bridges.Information.PortCost.pow2 (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.pow
      (ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
        (ObeliskV6.Bridges.SharedPortMemory.ap B))
      2 v =
    ObeliskV6.Bridges.Information.PortCost.mv ((A.matrix.mul B.matrix).mul (A.matrix.mul B.matrix)) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.pow2

/--
info: 'ObeliskV6.Bridges.Information.PortCost.pow3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.pow3

/--
info: ObeliskV6.Bridges.Information.PortCost.pow3 (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.pow
      (ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
        (ObeliskV6.Bridges.SharedPortMemory.ap B))
      3 v =
    ObeliskV6.Bridges.Information.PortCost.mv
      (((A.matrix.mul B.matrix).mul (A.matrix.mul B.matrix)).mul (A.matrix.mul B.matrix)) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.pow3

/--
info: @[reducible] def ObeliskV6.Bridges.Information.PortCost.JointOrbit : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Nat → Rat × Rat → Rat × Rat → Prop :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) (m : Nat) (v : Rat × Rat) =>
  ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Bridges.SharedPortMemory.ap A)
    (ObeliskV6.Bridges.SharedPortMemory.ap B) m v
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.PortCost.JointOrbit

/--
info: 'ObeliskV6.Bridges.Information.PortCost.closed_of_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.closed_of_order

/--
info: ObeliskV6.Bridges.Information.PortCost.closed_of_order (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (m : Nat) (hm : 0 < m)
  (hH :
    ∀ (x : Rat × Rat),
      ObeliskV6.Bridges.SharedPortMemory.pow
          (ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
            (ObeliskV6.Bridges.SharedPortMemory.ap B))
          m x =
        x)
  (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.JointOrbit A B m v v ∧
    (∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B m v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B m v (ObeliskV6.Bridges.SharedPortMemory.ap A x)) ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B m v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B m v (ObeliskV6.Bridges.SharedPortMemory.ap B x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.closed_of_order

/--
info: 'ObeliskV6.Bridges.Information.PortCost.cost_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.cost_three

/--
info: ObeliskV6.Bridges.Information.PortCost.cost_three (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (h : ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 1) (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v v ∧
    (∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v (ObeliskV6.Bridges.SharedPortMemory.ap A x)) ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v (ObeliskV6.Bridges.SharedPortMemory.ap B x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.cost_three

/--
info: 'ObeliskV6.Bridges.Information.PortCost.cost_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.cost_four

/--
info: ObeliskV6.Bridges.Information.PortCost.cost_four (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (h : ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 2) (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v v ∧
    (∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v (ObeliskV6.Bridges.SharedPortMemory.ap A x)) ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v (ObeliskV6.Bridges.SharedPortMemory.ap B x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.cost_four

/--
info: 'ObeliskV6.Bridges.Information.PortCost.cost_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.cost_six

/--
info: ObeliskV6.Bridges.Information.PortCost.cost_six (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (h : ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 3) (v : Rat × Rat) :
  ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v v ∧
    (∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v (ObeliskV6.Bridges.SharedPortMemory.ap A x)) ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v x →
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v (ObeliskV6.Bridges.SharedPortMemory.ap B x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.cost_six

/--
info: 'ObeliskV6.Bridges.Information.PortCost.port_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.PortCost.port_cost

/--
info: ObeliskV6.Bridges.Information.PortCost.port_cost (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) :
  (∀ (v : Rat × Rat),
      ObeliskV6.Bridges.SharedPortMemory.ap A (ObeliskV6.Bridges.SharedPortMemory.ap A v) = v ∧
        ObeliskV6.Bridges.SharedPortMemory.ap B (ObeliskV6.Bridges.SharedPortMemory.ap B v) = v) ∧
    (ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 1 →
        ∀ (v x : Rat × Rat),
          ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v x →
            ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v (ObeliskV6.Bridges.SharedPortMemory.ap A x) ∧
              ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 3 v (ObeliskV6.Bridges.SharedPortMemory.ap B x)) ∧
      (ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 2 →
          ∀ (v x : Rat × Rat),
            ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v x →
              ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v (ObeliskV6.Bridges.SharedPortMemory.ap A x) ∧
                ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 4 v (ObeliskV6.Bridges.SharedPortMemory.ap B x)) ∧
        (ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 3 →
            ∀ (v x : Rat × Rat),
              ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v x →
                ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v (ObeliskV6.Bridges.SharedPortMemory.ap A x) ∧
                  ObeliskV6.Bridges.Information.PortCost.JointOrbit A B 6 v
                    (ObeliskV6.Bridges.SharedPortMemory.ap B x)) ∧
          (ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix ≠ 1 →
            A.comm B ≠ ObeliskV6.Forms.Traceless.Traceless.zero →
              ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix = 0 →
                ∀ (u w : Rat),
                  u ≠ 0 ∨ w ≠ 0 →
                    ¬(ObeliskV6.Forms.SharedPort.Port A u w ∧ ObeliskV6.Forms.SharedPort.Port B u w) →
                      ∀ (n k : Nat),
                        n ≠ k →
                          ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) n
                              (u, w) ≠
                            ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) k
                              (u, w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.PortCost.port_cost
