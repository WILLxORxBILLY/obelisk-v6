import ObeliskV6.Cited.JonesIndex
import ObeliskV6.Bridges.ChannelMemory
import ObeliskV6.Bridges.PairingChannelMemory
import ObeliskV6.Bridges.PairingIsingPositivity
import Init.Grind.Ordered.Field

/-!
# Jones positivity and the two-channel memory invariant

Lean core only. **Stated choice:** transports `Cited.JonesIndex` through the two-channel loop identification `c = 2 / d² − 1`, `𝓘 = 4 / d²` (`Bridges.ChannelMemory`) over an ordered field.

The external Jones classification is an explicit Cited hypothesis. The
transport from its index range to the memory range is proved here. The Ising
all-size positivity witness is proved from the existing exact Gram factorization
and does not use that external hypothesis.

The matrix invariant is connected both to the existing rational ChannelMemory
API and to its proved characteristic-zero field extension. This permits the
positive square root of two without pretending it is rational. The all-size
exact cone certificate uses the constructed Scalar; ordered-field statements
use an explicit positive-root realization and do not construct real numbers.

`CosineSquares` is declared analytic data, interpreted as cos(pi/k)^2. Thus
`secSquared cosSq k` reads sec(pi/k)^2, and the discrete memory branch starts
at k=4 because nondegenerate two-channel composition excludes index one.
-/

namespace ObeliskV6.Bridges.PairingJonesMemory

open ObeliskV6.Cited.JonesIndex
open ObeliskV6.Bridges.PairingIsingPositivity
open Lean.Grind

universe u

section Field
variable {K : Type u} [Field K]

def memoryValue (d : K) : K := 4 / (d * d)

def secSquared (cosSq : CosineSquares K) (k : Nat) : K := 1 / cosSq k

def twoChannelDet (d : K) : K := (d * d) * (d * d - 1)

/-- This polynomial is the determinant of the actual two raw pairing channels. -/
theorem twoChannelDet_eq_loop_gram (d : K) :
    twoChannelDet d =
      (d ^ PairingGram.loops PairingGram.p₁ PairingGram.p₁) *
        (d ^ PairingGram.loops PairingGram.p₂ PairingGram.p₂) -
      (d ^ PairingGram.loops PairingGram.p₁ PairingGram.p₂) *
        (d ^ PairingGram.loops PairingGram.p₁ PairingGram.p₂) := by
  rw [PairingGram.loops_p₁_p₁, PairingGram.loops_p₂_p₂, PairingGram.loops_p₁_p₂]
  simp only [twoChannelDet]
  grind

theorem twoChannelDet_ne_zero_iff (d : K) (hd : d ≠ 0) :
    twoChannelDet d ≠ 0 ↔ d * d ≠ 1 := by
  simp only [twoChannelDet]
  constructor <;> intro h <;> grind

theorem memoryValue_ising (d : K) (h : d * d = 2) : memoryValue d = 2 := by
  simp only [memoryValue, h]
  grind

theorem secSquared_four (cosSq : CosineSquares K) : secSquared cosSq 4 = 2 := by
  simp only [secSquared, cosSq.at_four]
  grind

end Field

section Ordered
variable {K : Type u} [Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

def MemorySpectrum (cosSq : CosineSquares K) (I : K) : Prop :=
  (0 < I ∧ I ≤ 1) ∨ ∃ k : Nat, 4 ≤ k ∧ I = secSquared cosSq k

/-- Positivity at every finite size, together with independent two-channel data. -/
def ConsistentTwoChannel (d : K) : Prop :=
  0 < d ∧ AllSizePositive d ∧ twoChannelDet d ≠ 0

theorem memoryValue_continuous (d : K) (h : 4 ≤ d * d) :
    0 < memoryValue d ∧ memoryValue d ≤ 1 := by
  have h4 : (0 : K) < 4 := by grind
  have hs : 0 < d * d := Std.lt_of_lt_of_le h4 h
  have hi : 0 < (d * d)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hs
  have hp : 0 < (4 : K) * (d * d)⁻¹ := OrderedRing.mul_pos h4 hi
  have hle := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hi)
  have hcancel := Field.mul_inv_cancel (Preorder.ne_of_gt hs)
  simp only [memoryValue, Field.div_eq_mul_inv]
  exact ⟨hp, by rw [hcancel] at hle; exact hle⟩

/-- Algebraic transfer from the Jones index range to the memory range. -/
theorem memorySpectrum_of_index (cosSq : CosineSquares K) (d : K)
    (hd : 0 < d) (hnd : d * d ≠ 1) (hindex : AllowedIndex cosSq (d * d)) :
    MemorySpectrum cosSq (memoryValue d) := by
  rcases hindex with hcontinuous | ⟨k, hk, heq⟩
  · exact .inl (memoryValue_continuous d hcontinuous)
  · have hk4 : 4 ≤ k := by
      apply Classical.byContradiction
      intro h
      have hk3 : k = 3 := by omega
      subst k
      rw [cosSq.at_three] at heq
      have h1 : (4 : K) * (1 / 4) = 1 := by grind
      rw [h1] at heq
      exact hnd heq
    refine .inr ⟨k, hk4, ?_⟩
    have hd0 : d ≠ 0 := Preorder.ne_of_gt hd
    have hc : cosSq k ≠ 0 := by intro hz; rw [hz] at heq; grind
    simp only [memoryValue, secSquared, heq]
    grind

/-- The Jones classification is the visible external premise; the Gram predicate
is the actual all-size loop form, not a numerical range predicate. -/
theorem memory_quantization (cosSq : CosineSquares K)
    (hJones : PositivityRestriction (AllSizePositive (K := K)) cosSq)
    (d : K) (h : ConsistentTwoChannel d) : MemorySpectrum cosSq (memoryValue d) := by
  rcases h with ⟨hd, hp, hn⟩
  exact memorySpectrum_of_index cosSq d hd
    ((twoChannelDet_ne_zero_iff d (Preorder.ne_of_gt hd)).mp hn)
    (hJones d hd hp)

/-- The fourth level is present independently of the external Jones restriction. -/
theorem ising_consistent (d : K) (hd : 0 < d) (hsq : d * d = 2) :
    ConsistentTwoChannel d := by
  refine ⟨hd, ising_allSizePositive_root d hd hsq, ?_⟩
  simp only [twoChannelDet, hsq]
  grind

theorem ising_fourth_level (cosSq : CosineSquares K) (d : K)
    (hd : 0 < d) (hsq : d * d = 2) :
    ConsistentTwoChannel d ∧ memoryValue d = 2 ∧ memoryValue d = secSquared cosSq 4 := by
  exact ⟨ising_consistent d hd hsq, memoryValue_ising d hsq,
    (memoryValue_ising d hsq).trans (secSquared_four cosSq).symm⟩

end Ordered

section RationalChannels

open ObeliskV6.Forms.HarmonicQuadruple (M2 det)
open ObeliskV6.Bridges.Information.MemoryInvariant

/-- The numerical spectrum applies to the existing rational matrix invariant,
using the original `ChannelMemory.channel_memory` theorem. -/
theorem rational_channel_memory_quantization (cosSq : CosineSquares Rat)
    (hJones : PositivityRestriction (AllSizePositive (K := Rat)) cosSq)
    (d : Rat) (h : ConsistentTwoChannel d) (X Z : M2 Rat)
    (hX : IsDuality X) (hZ : IsDuality Z)
    (hanti : add (X.mul Z) (Z.mul X) =
      ⟨2 * PairingGram.gramC d, 0, 0, 2 * PairingGram.gramC d⟩) :
    MemorySpectrum cosSq (inv X Z) := by
  have hd0 : d ≠ 0 := Preorder.ne_of_gt h.1
  have hnd := (twoChannelDet_ne_zero_iff d hd0).mp h.2.2
  have hgC := ChannelMemory.anticomm_trace X Z (PairingGram.gramC d) hanti
  have hg : g X Z ≠ 1 := by
    intro he
    rw [he, PairingGram.gramC_eq d hd0] at hgC
    have hsq : d * d = 1 := by grind
    exact hnd hsq
  have hm := (ChannelMemory.channel_memory d hd0 X Z hX hZ hanti hg).2
  have hv : memoryValue d = 4 / d ^ 2 := by simp only [memoryValue]; grind
  rw [hm, ← hv]
  exact memory_quantization cosSq hJones d h

/-- The original rational channel API can use the squared loop parameter.
This permits index two without requiring a rational square root of two. -/
theorem channel_memory_squared (index : Rat) (h0 : index ≠ 0) (h1 : index ≠ 1)
    (X Z : M2 Rat) (hX : IsDuality X) (hZ : IsDuality Z)
    (hanti : add (X.mul Z) (Z.mul X) =
      ⟨2 * (2 / index - 1), 0, 0, 2 * (2 / index - 1)⟩) :
    inv X Z = 4 / index := by
  have hg := ChannelMemory.anticomm_trace X Z (2 / index - 1) hanti
  have hn : g X Z ≠ 1 := by intro he; rw [he] at hg; grind
  rw [duality_inv hX hZ hn, hg]
  grind

def isingX : M2 Rat := ⟨0, 1, 1, 0⟩

def isingZ : M2 Rat := ⟨1, 0, 0, -1⟩

theorem isingX_duality : IsDuality isingX :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem isingZ_duality : IsDuality isingZ :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem ising_anticommutator :
    add (isingX.mul isingZ) (isingZ.mul isingX) = ⟨0, 0, 0, 0⟩ := by
  decide +kernel

/-- A concrete nondegenerate pair in the existing memory-invariant API. -/
theorem ising_channel_memory : inv isingX isingZ = 2 := by
  have hanti : add (isingX.mul isingZ) (isingZ.mul isingX) =
      ⟨2 * (2 / (2 : Rat) - 1), 0, 0, 2 * (2 / (2 : Rat) - 1)⟩ := by
    decide +kernel
  have h := channel_memory_squared 2 (by decide +kernel) (by decide +kernel)
    isingX isingZ isingX_duality isingZ_duality hanti
  exact h.trans (by decide +kernel)

theorem ising_channel_nondegenerate : det (sub isingZ isingX) = -2 := by
  decide +kernel

end RationalChannels

section MatrixChannels

open ObeliskV6.Forms.HarmonicQuadruple (M2)

variable {K : Type} [Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- The Jones restriction for the actual commutator/separation matrix invariant.
The anticommutator is the same stated channel choice as in `ChannelMemory`. -/
theorem channel_memory_quantization (cosSq : CosineSquares K)
    (hJones : PositivityRestriction (AllSizePositive (K := K)) cosSq)
    (d : K) (h : ConsistentTwoChannel d) (X Z : M2 K)
    (hX : PairingChannelMemory.Duality X) (hZ : PairingChannelMemory.Duality Z)
    (hanti : PairingChannelMemory.add (X.mul Z) (Z.mul X) =
      ⟨2 * (2 / (d * d) - 1), 0, 0, 2 * (2 / (d * d) - 1)⟩) :
    MemorySpectrum cosSq (PairingChannelMemory.invariant X Z) := by
  have hd0 : d ≠ 0 := Preorder.ne_of_gt h.1
  have hnd := (twoChannelDet_ne_zero_iff d hd0).mp h.2.2
  have hm := (PairingChannelMemory.channel_memory d hd0 X Z hX hZ hanti hnd).2
  rw [hm]
  exact memory_quantization cosSq hJones d h

end MatrixChannels

section IsingMatrixWitness

open ObeliskV6.Forms.HarmonicQuadruple (M2)

variable (K : Type) [Field K]

def pauliX : M2 K := ⟨0, 1, 1, 0⟩

def pauliZ : M2 K := ⟨1, 0, 0, -1⟩

theorem pauliX_duality : PairingChannelMemory.Duality (pauliX K) := by
  constructor <;> simp only [pauliX] <;> grind

theorem pauliZ_duality : PairingChannelMemory.Duality (pauliZ K) := by
  constructor <;> simp only [pauliZ] <;> grind

theorem pauli_anticommutator :
    PairingChannelMemory.add ((pauliX K).mul (pauliZ K))
      ((pauliZ K).mul (pauliX K)) = ⟨0, 0, 0, 0⟩ := by
  simp only [pauliX, pauliZ, PairingChannelMemory.add, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem pauli_separation :
    PairingChannelMemory.det (PairingChannelMemory.sub (pauliZ K) (pauliX K)) = -2 := by
  simp only [pauliX, pauliZ, PairingChannelMemory.det, PairingChannelMemory.sub]
  grind

variable [IsCharP K 0]

theorem pauli_pairing_anticommutator (d : K) (hsq : d * d = 2) :
    PairingChannelMemory.add ((pauliX K).mul (pauliZ K))
      ((pauliZ K).mul (pauliX K)) =
        ⟨2 * (2 / (d * d) - 1), 0, 0, 2 * (2 / (d * d) - 1)⟩ := by
  rw [pauli_anticommutator, hsq]
  simp only [M2.mk.injEq]
  refine ⟨?_, True.intro, True.intro, ?_⟩ <;> grind

theorem pauli_memory : PairingChannelMemory.invariant (pauliX K) (pauliZ K) = 2 := by
  have hg : PairingChannelMemory.overlap (pauliX K) (pauliZ K) = 0 := by
    simp only [PairingChannelMemory.overlap, PairingChannelMemory.trace,
      M2.mul, pauliX, pauliZ]
    grind
  have hn : PairingChannelMemory.overlap (pauliX K) (pauliZ K) ≠ 1 := by rw [hg]; grind
  rw [PairingChannelMemory.duality_invariant (pauliX_duality K) (pauliZ_duality K) hn, hg]
  grind

end IsingMatrixWitness

/-- The exact all-size positivity certificate and a concrete matrix-memory
witness, with no Jones, analytic-cosine, or ordered-field hypothesis. -/
theorem ising_exact_witness :
    (∀ (m : Nat) (c : FormalSumK Obelisk.Readings.Pairing.PairingIsing.Scalar m),
      PositiveCone (loopGramAt Obelisk.Readings.Pairing.PairingIsing.Scalar.delta m c c)) ∧
    Information.MemoryInvariant.inv isingX isingZ = 2 ∧
    ObeliskV6.Forms.HarmonicQuadruple.det
      (Information.MemoryInvariant.sub isingZ isingX) = -2 :=
  ⟨loopGramAt_in_cone, ising_channel_memory, ising_channel_nondegenerate⟩

/-- In every positive-root realization, the concrete all-size Ising family
and the actual matrix invariant attain the fourth level, without `hJones`. -/
theorem ising_all_size_memory {K : Type} [Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
    (cosSq : CosineSquares K) (d : K) (hd : 0 < d) (hsq : d * d = 2) :
    ConsistentTwoChannel d ∧
    PairingChannelMemory.add ((pauliX K).mul (pauliZ K))
      ((pauliZ K).mul (pauliX K)) =
        ⟨2 * (2 / (d * d) - 1), 0, 0, 2 * (2 / (d * d) - 1)⟩ ∧
    PairingChannelMemory.invariant (pauliX K) (pauliZ K) = memoryValue d ∧
    PairingChannelMemory.invariant (pauliX K) (pauliZ K) = secSquared cosSq 4 := by
  exact ⟨ising_consistent d hd hsq, pauli_pairing_anticommutator K d hsq,
    (pauli_memory K).trans (memoryValue_ising d hsq).symm,
    (pauli_memory K).trans (secSquared_four cosSq).symm⟩

end ObeliskV6.Bridges.PairingJonesMemory
