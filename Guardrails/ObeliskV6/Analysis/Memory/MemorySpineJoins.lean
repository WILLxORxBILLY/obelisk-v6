import ObeliskV6.Analysis.Memory.MemorySpineJoins

/-! # Guard entries for `ObeliskV6.Analysis.Memory.MemorySpineJoins`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.MemorySpineJoins — `ObeliskV6/Analysis/Memory/MemorySpineJoins.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.MemorySpineJoins.spiral_vertices_on_unit_circle_and_rows_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemorySpineJoins.spiral_vertices_on_unit_circle_and_rows_zero

/--
info: ObeliskV6.Analysis.Memory.MemorySpineJoins.spiral_vertices_on_unit_circle_and_rows_zero (k : ℕ) [NeZero k] (qp qm θ : ℝ)
  (j : Fin k) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.nsq (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ)) = 1 ∧
    ObeliskV6.Analysis.Memory.ReflectionMemory.nsq
          (ObeliskV6.Analysis.Memory.ReflectionMemory.rot θ (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ))) =
        1 ∧
      ∑ l : Fin k, ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemorySpineJoins.spiral_vertices_on_unit_circle_and_rows_zero

/--
info: 'ObeliskV6.Analysis.Memory.MemorySpineJoins.approval_separates_and_bits_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemorySpineJoins.approval_separates_and_bits_lower_bound

/--
info: ObeliskV6.Analysis.Memory.MemorySpineJoins.approval_separates_and_bits_lower_bound (s t : Fin 2 × Fin 3) (hst : s ≠ t)
  (n b : ℕ) (f : Fin n → Fin (2 ^ b)) (hf : Function.Injective f) :
  (∃ w ∈ ObeliskV6.Analysis.Memory.MemoryKinds.tests,
      ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run s w) ≠
        ObeliskV6.Analysis.Memory.MemoryKinds.approval.out (ObeliskV6.Analysis.Memory.MemoryKinds.approval.run t w)) ∧
    ¬ObeliskV6.Analysis.Memory.MemoryKinds.approval.Equiv s t ∧ n ≤ 2 ^ b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemorySpineJoins.approval_separates_and_bits_lower_bound

/--
info: 'ObeliskV6.Analysis.Memory.MemorySpineJoins.duality_and_port_holonomy_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.MemorySpineJoins.duality_and_port_holonomy_join

/--
info: ObeliskV6.Analysis.Memory.MemorySpineJoins.duality_and_port_holonomy_join.{u_1, u_2} {m : Type u_1} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), π j ≠ 0) {Γ : Type u_2} [Group Γ] (A B : Subgroup Γ) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π 1 = 1 ∧
    ObeliskV6.Analysis.Memory.PortHolonomy.hol A B ≤ commutator Γ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.MemorySpineJoins.duality_and_port_holonomy_join
