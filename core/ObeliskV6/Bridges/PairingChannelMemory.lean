import ObeliskV6.Bridges.ChannelMemory

/-!
# The channel-memory invariant over a characteristic-zero field

Lean core only. **Forced scalar extension (no new choice):** extends the stated two-channel anticommutator identification of `Bridges.ChannelMemory` from `ℚ` to any characteristic-zero field.

This is the scalar extension of `Information.MemoryInvariant`
and `ChannelMemory` from rational entries to an arbitrary characteristic-zero
field. It uses the same `HarmonicQuadruple.M2` matrices and the same coordinate
determinant, trace, commutator, and duality equations. The rational
specialization is proved explicitly below.

For traceless involutions the actual matrix invariant
`tr([X,Z]²) / (2 det(Z-X))` is `2 (1 + tr(XZ)/2)` away from overlap one.
The pairing anticommutator consequently gives `4/(d*d)` whenever `d ≠ 0`
and the two-channel parameter is nondegenerate (`d*d ≠ 1`). No positivity,
Jones theorem, or analytic assumptions enter this algebraic join.
-/

namespace ObeliskV6.Bridges.PairingChannelMemory

open ObeliskV6.Forms.HarmonicQuadruple (M2)

variable {K : Type} [Lean.Grind.Field K]

def sub (A B : M2 K) : M2 K :=
  ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩

def add (A B : M2 K) : M2 K :=
  ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩

def det (A : M2 K) : K := A.a * A.d - A.b * A.c

def trace (A : M2 K) : K := A.a + A.d

def comm (A B : M2 K) : M2 K := sub (A.mul B) (B.mul A)

/-- The actual two-gate memory invariant, using the commutator and separation. -/
def invariant (A B : M2 K) : K :=
  trace ((comm A B).mul (comm A B)) / (2 * det (sub B A))

def overlap (A B : M2 K) : K := trace (A.mul B) / 2

/-- The coordinate equations for a traceless involution. -/
structure Duality (A : M2 K) : Prop where
  traceless : A.d = -A.a
  square : A.a * A.a + A.b * A.c = 1

theorem duality_square {A : M2 K} (hA : Duality A) : A.mul A = M2.one := by
  have ht := hA.traceless
  have hs := hA.square
  simp only [M2.mul, M2.one, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem trace_comm (A B : M2 K) : trace (A.mul B) = trace (B.mul A) := by
  simp only [trace, M2.mul]
  grind

theorem comm_square (A B : M2 K) :
    (comm A B).mul (comm A B) = ⟨-det (comm A B), 0, 0, -det (comm A B)⟩ := by
  simp only [comm, sub, M2.mul, det, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

section CharacteristicZero

variable [Lean.Grind.IsCharP K 0]

theorem invariant_eq (A B : M2 K) :
    invariant A B = -det (comm A B) / det (sub B A) := by
  simp only [invariant, comm_square, trace]
  by_cases h : det (sub B A) = 0
  · rw [h]
    simp [Lean.Grind.Semiring.mul_zero, Lean.Grind.Field.div_zero]
  · grind

theorem duality_det_sub {A B : M2 K} (hA : Duality A) (hB : Duality B) :
    det (sub B A) = 2 * (overlap A B - 1) := by
  have h1 := hA.traceless
  have h2 := hA.square
  have h3 := hB.traceless
  have h4 := hB.square
  simp only [det, sub, overlap, trace, M2.mul]
  grind

theorem duality_comm_det {A B : M2 K} (hA : Duality A) (hB : Duality B) :
    -det (comm A B) = 4 * (overlap A B * overlap A B - 1) := by
  have h1 := hA.traceless
  have h2 := hA.square
  have h3 := hB.traceless
  have h4 := hB.square
  simp only [comm, det, sub, overlap, trace, M2.mul]
  grind

/-- The memory invariant of two dualities is determined by their overlap. -/
theorem duality_invariant {A B : M2 K} (hA : Duality A) (hB : Duality B)
    (h : overlap A B ≠ 1) : invariant A B = 2 * (1 + overlap A B) := by
  rw [invariant_eq, duality_comm_det hA hB, duality_det_sub hA hB]
  have : overlap A B - 1 ≠ 0 := fun e => h (by grind)
  grind

theorem anticomm_overlap (X Z : M2 K) (c : K)
    (h : add (X.mul Z) (Z.mul X) = ⟨2 * c, 0, 0, 2 * c⟩) :
    overlap X Z = c := by
  have htr : trace (add (X.mul Z) (Z.mul X)) = 4 * c := by
    simp only [h, trace]
    grind
  have hsum : trace (add (X.mul Z) (Z.mul X)) =
      trace (X.mul Z) + trace (Z.mul X) := by
    simp only [trace, add]
    grind
  have hc := trace_comm X Z
  simp only [overlap] at *
  grind

/-- Nondegenerate pairing composition supplies both the overlap and the
actual matrix memory invariant. -/
theorem channel_memory (d : K) (hd : d ≠ 0) (X Z : M2 K)
    (hX : Duality X) (hZ : Duality Z)
    (hanti : add (X.mul Z) (Z.mul X) =
      ⟨2 * (2 / (d * d) - 1), 0, 0, 2 * (2 / (d * d) - 1)⟩)
    (hnd : d * d ≠ 1) :
    overlap X Z = 2 / (d * d) - 1 ∧ invariant X Z = 4 / (d * d) := by
  have hdd : d * d ≠ 0 := fun h => hd (by grind)
  have hg := anticomm_overlap X Z (2 / (d * d) - 1) hanti
  have hgne : overlap X Z ≠ 1 := by
    intro h
    apply hnd
    grind
  refine ⟨hg, ?_⟩
  rw [duality_invariant hX hZ hgne, hg]
  grind

end CharacteristicZero

/-! ## Agreement with the original rational definitions and theorem -/

theorem rat_sub (A B : M2 Rat) : sub A B = Information.MemoryInvariant.sub A B := rfl

theorem rat_add (A B : M2 Rat) : add A B = Information.MemoryInvariant.add A B := rfl

theorem rat_det (A : M2 Rat) : det A = ObeliskV6.Forms.HarmonicQuadruple.det A := rfl

theorem rat_trace (A : M2 Rat) : trace A = Information.MemoryInvariant.trace A := rfl

theorem rat_comm (A B : M2 Rat) : comm A B = Information.MemoryInvariant.comm A B := rfl

theorem rat_invariant (A B : M2 Rat) :
    invariant A B = Information.MemoryInvariant.inv A B := rfl

theorem rat_overlap (A B : M2 Rat) :
    overlap A B = Information.MemoryInvariant.g A B := rfl

theorem rat_duality (A : M2 Rat) :
    Duality A ↔ Information.MemoryInvariant.IsDuality A := by
  constructor
  · intro h
    exact ⟨h.traceless, h.square⟩
  · intro h
    exact ⟨h.traceless, h.square⟩

/-- The generic theorem specializes to the existing `ChannelMemory` conclusion,
with nondegeneracy stated directly in the loop parameter. -/
theorem channel_memory_rat (d : Rat) (hd : d ≠ 0) (X Z : M2 Rat)
    (hX : Information.MemoryInvariant.IsDuality X)
    (hZ : Information.MemoryInvariant.IsDuality Z)
    (hanti : Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      ⟨2 * PairingGram.gramC d, 0, 0, 2 * PairingGram.gramC d⟩)
    (hnd : d * d ≠ 1) :
    Information.MemoryInvariant.g X Z = PairingGram.gramC d ∧
      Information.MemoryInvariant.inv X Z = 4 / d ^ 2 := by
  have hc : PairingGram.gramC d = 2 / (d * d) - 1 := by
    rw [PairingGram.gramC_eq d hd]
    grind
  have ha : add (X.mul Z) (Z.mul X) =
      ⟨2 * (2 / (d * d) - 1), 0, 0, 2 * (2 / (d * d) - 1)⟩ := by
    rw [rat_add, hanti, hc]
  have h := channel_memory d hd X Z ((rat_duality X).mpr hX)
    ((rat_duality Z).mpr hZ) ha hnd
  rw [rat_overlap, rat_invariant] at h
  rw [hc]
  exact ⟨h.1, by have := h.2; grind⟩

/-- With the original overlap hypothesis, the rational interface is literally
the result of `ChannelMemory.channel_memory`. -/
theorem original_channel_memory (d : Rat) (hd : d ≠ 0) (X Z : M2 Rat)
    (hX : Duality X) (hZ : Duality Z)
    (hanti : add (X.mul Z) (Z.mul X) =
      ⟨2 * PairingGram.gramC d, 0, 0, 2 * PairingGram.gramC d⟩)
    (hg : overlap X Z ≠ 1) :
    overlap X Z = PairingGram.gramC d ∧ invariant X Z = 4 / d ^ 2 := by
  exact ChannelMemory.channel_memory d hd X Z ((rat_duality X).mp hX)
    ((rat_duality Z).mp hZ) hanti hg

end ObeliskV6.Bridges.PairingChannelMemory
