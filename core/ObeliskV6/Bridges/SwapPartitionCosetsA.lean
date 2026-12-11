import ObeliskV6.Bridges.SwapPartition

/-!
# Join: the swap partition function on `ε₁ = 0`

Lean core only. Part of `Bridges.SwapPartition`, split off so that each file checks in a few minutes:
for the extension `Ω + ε₁ k₁ + ε₂ k₂ + ε₃ k₃` of `ω` to `Gt` with `ε₁ = 0`, the Dijkgraaf–Witten
partition function of `S¹ × S³/Q₈` is `19` (`32 · Z = 608`), the value `partition_Gt` gives for `Ω`.
One `decide +kernel` for each extension and each block of `26` homomorphisms.
-/
namespace ObeliskV6.Bridges.SwapPartition

theorem coset001_0 : zSum (OmegaPlus 0 0 1) homs0 = 192 := by decide +kernel
theorem coset001_1 : zSum (OmegaPlus 0 0 1) homs1 = 96 := by decide +kernel
theorem coset001_2 : zSum (OmegaPlus 0 0 1) homs2 = 64 := by decide +kernel
theorem coset001_3 : zSum (OmegaPlus 0 0 1) homs3 = 0 := by decide +kernel
theorem coset001_4 : zSum (OmegaPlus 0 0 1) homs4 = 64 := by decide +kernel
theorem coset001_5 : zSum (OmegaPlus 0 0 1) homs5 = 24 := by decide +kernel
theorem coset001_6 : zSum (OmegaPlus 0 0 1) homs6 = 56 := by decide +kernel
theorem coset001_7 : zSum (OmegaPlus 0 0 1) homs7 = 112 := by decide +kernel

theorem partition_coset_001 : thirtytwoZ (OmegaPlus 0 0 1) = 608 := by
  rw [thirtytwoZ_split, coset001_0, coset001_1, coset001_2,
    coset001_3, coset001_4, coset001_5, coset001_6, coset001_7]; rfl

theorem coset010_0 : zSum (OmegaPlus 0 1 0) homs0 = 192 := by decide +kernel
theorem coset010_1 : zSum (OmegaPlus 0 1 0) homs1 = 96 := by decide +kernel
theorem coset010_2 : zSum (OmegaPlus 0 1 0) homs2 = 64 := by decide +kernel
theorem coset010_3 : zSum (OmegaPlus 0 1 0) homs3 = 0 := by decide +kernel
theorem coset010_4 : zSum (OmegaPlus 0 1 0) homs4 = 64 := by decide +kernel
theorem coset010_5 : zSum (OmegaPlus 0 1 0) homs5 = 48 := by decide +kernel
theorem coset010_6 : zSum (OmegaPlus 0 1 0) homs6 = 88 := by decide +kernel
theorem coset010_7 : zSum (OmegaPlus 0 1 0) homs7 = 56 := by decide +kernel

theorem partition_coset_010 : thirtytwoZ (OmegaPlus 0 1 0) = 608 := by
  rw [thirtytwoZ_split, coset010_0, coset010_1, coset010_2,
    coset010_3, coset010_4, coset010_5, coset010_6, coset010_7]; rfl

theorem coset011_0 : zSum (OmegaPlus 0 1 1) homs0 = 192 := by decide +kernel
theorem coset011_1 : zSum (OmegaPlus 0 1 1) homs1 = 96 := by decide +kernel
theorem coset011_2 : zSum (OmegaPlus 0 1 1) homs2 = 64 := by decide +kernel
theorem coset011_3 : zSum (OmegaPlus 0 1 1) homs3 = 0 := by decide +kernel
theorem coset011_4 : zSum (OmegaPlus 0 1 1) homs4 = 64 := by decide +kernel
theorem coset011_5 : zSum (OmegaPlus 0 1 1) homs5 = 24 := by decide +kernel
theorem coset011_6 : zSum (OmegaPlus 0 1 1) homs6 = 56 := by decide +kernel
theorem coset011_7 : zSum (OmegaPlus 0 1 1) homs7 = 112 := by decide +kernel

theorem partition_coset_011 : thirtytwoZ (OmegaPlus 0 1 1) = 608 := by
  rw [thirtytwoZ_split, coset011_0, coset011_1, coset011_2,
    coset011_3, coset011_4, coset011_5, coset011_6, coset011_7]; rfl

end ObeliskV6.Bridges.SwapPartition
