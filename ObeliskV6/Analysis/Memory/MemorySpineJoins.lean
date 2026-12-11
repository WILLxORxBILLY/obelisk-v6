import Obelisk.Readings.Dynamics.Interface
import ObeliskV6.Bridges.Information.MemoryInvariant
import ObeliskV6.Analysis.Memory.MemoryKinds
import ObeliskV6.Analysis.Memory.PortHolonomy
import ObeliskV6.Analysis.Memory.PrepReadoutDuality
import ObeliskV6.Analysis.Memory.ReflectionMemory
import ObeliskV6.Analysis.Memory.SpectralInheritance
import ObeliskV6.Analysis.Memory.SpiralCited
import ObeliskV6.Analysis.Memory.SpiralMemory

/-!
# Spine joins for operational memory, polygon generators, and port holonomy

Mathlib. Connects the operational memory modules in `ObeliskV6.Analysis.Memory.*` to
`Obelisk.Readings.Dynamics.Interface` and `ObeliskV6.Bridges.Information.MemoryInvariant`:

1. `approval_separates_and_bits_lower_bound`: `MemoryKinds.approval` is an explicit `6`-state
   `Obelisk.Dynamics.Component` separated by `MemoryKinds.tests`, while `MemoryKinds.bits_needed`
   enforces `n ≤ 2^b` for any `b`-bit encoding of `n` distinguishable histories.
2. `spiral_vertices_on_unit_circle_and_rows_zero`: every vertex `SpiralMemory.vert k j` has unit
   Euclidean squared norm `ReflectionMemory.nsq (vert k j) = 1`, is rotated by `ReflectionMemory.rot`,
   and `SpiralMemory.gen` has zero row sums (`polygon_generator`), matching the generator hypothesis
   of `SpiralCited.GeneratorSector`.
3. `duality_and_port_holonomy_join`: `PrepReadoutDuality.Di_D` and `D_Di` invert the stationary
   weight matrix `D π`, `PrepReadoutDuality.dualT` preserves the identity matrix `1`, and
   `PortHolonomy.hol A B` lies inside the commutator subgroup `[Γ, Γ]`.
-/

namespace ObeliskV6.Analysis.Memory.MemorySpineJoins

/-- Every vertex of `SpiralMemory.vert k j` sits on the unit circle of `ReflectionMemory.nsq`, is
preserved in norm under `ReflectionMemory.rot`, and `SpiralMemory.gen` has row sums `0`. -/
theorem spiral_vertices_on_unit_circle_and_rows_zero
    (k : ℕ) [NeZero k] (qp qm θ : ℝ) (j : Fin k) :
    ReflectionMemory.nsq (SpiralMemory.vert k j) = 1 ∧
      ReflectionMemory.nsq (ReflectionMemory.rot θ (SpiralMemory.vert k j)) = 1 ∧
      (∑ l, SpiralMemory.gen k qp qm j l = 0) := by
  have h1 : ReflectionMemory.nsq (SpiralMemory.vert k j) = 1 := by
    unfold ReflectionMemory.nsq SpiralMemory.vert
    exact Real.cos_sq_add_sin_sq _
  refine ⟨h1, ?_, SpiralMemory.gen_rows k qp qm j⟩
  rw [ReflectionMemory.nsq_rot, h1]

/-- `MemoryKinds.approval` separates distinct states in `Fin 2 × Fin 3` via `Component.run` and
`Component.Equiv`, and any injective `b`-bit code on `Fin n` satisfies `n ≤ 2 ^ b`. -/
theorem approval_separates_and_bits_lower_bound
    (s t : Fin 2 × Fin 3) (hst : s ≠ t)
    (n b : ℕ) (f : Fin n → Fin (2 ^ b)) (hf : Function.Injective f) :
    (∃ w ∈ MemoryKinds.tests,
      MemoryKinds.approval.out (MemoryKinds.approval.run s w) ≠
        MemoryKinds.approval.out (MemoryKinds.approval.run t w)) ∧
      ¬ MemoryKinds.approval.Equiv s t ∧
      n ≤ 2 ^ b :=
  ⟨MemoryKinds.separated s t hst,
   fun heq => hst (MemoryKinds.approval_index s t heq),
   MemoryKinds.bits_needed n b f hf⟩

/-- `PrepReadoutDuality.dualT` fixes the identity transition matrix `1` for positive weights `π`,
and `PortHolonomy.hol A B` is contained in `commutator Γ`. -/
theorem duality_and_port_holonomy_join
    {m : Type*} [Fintype m] [DecidableEq m] (π : m → ℝ) (hπ : ∀ j, π j ≠ 0)
    {Γ : Type*} [Group Γ] (A B : Subgroup Γ) :
    PrepReadoutDuality.dualT π (1 : Matrix m m ℝ) = 1 ∧
      PortHolonomy.hol A B ≤ commutator Γ := by
  refine ⟨?_, PortHolonomy.hol_le_commutator A B⟩
  unfold PrepReadoutDuality.dualT
  rw [Matrix.transpose_one, Matrix.mul_one, PrepReadoutDuality.Di_D π hπ]

end ObeliskV6.Analysis.Memory.MemorySpineJoins
