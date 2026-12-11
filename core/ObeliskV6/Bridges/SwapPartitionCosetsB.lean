import ObeliskV6.Bridges.SwapPartition

/-!
# Join: the swap partition function on `ε₁ = 1`

Lean core only. Part of `Bridges.SwapPartition`, split off so that each file checks in a few minutes:
for the extension `Ω + ε₁ k₁ + ε₂ k₂ + ε₃ k₃` of `ω` to `Gt` with `ε₁ = 1`, the Dijkgraaf–Witten
partition function of `S¹ × S³/Q₈` is `19` (`32 · Z = 608`), the value `partition_Gt` gives for `Ω`.
One `decide +kernel` for each extension and each block of `26` homomorphisms.
-/
namespace ObeliskV6.Bridges.SwapPartition

theorem coset100_0 : zSum (OmegaPlus 1 0 0) homs0 = 192 := by decide +kernel
theorem coset100_1 : zSum (OmegaPlus 1 0 0) homs1 = 96 := by decide +kernel
theorem coset100_2 : zSum (OmegaPlus 1 0 0) homs2 = 64 := by decide +kernel
theorem coset100_3 : zSum (OmegaPlus 1 0 0) homs3 = 0 := by decide +kernel
theorem coset100_4 : zSum (OmegaPlus 1 0 0) homs4 = 64 := by decide +kernel
theorem coset100_5 : zSum (OmegaPlus 1 0 0) homs5 = 48 := by decide +kernel
theorem coset100_6 : zSum (OmegaPlus 1 0 0) homs6 = 88 := by decide +kernel
theorem coset100_7 : zSum (OmegaPlus 1 0 0) homs7 = 56 := by decide +kernel

theorem partition_coset_100 : thirtytwoZ (OmegaPlus 1 0 0) = 608 := by
  rw [thirtytwoZ_split, coset100_0, coset100_1, coset100_2,
    coset100_3, coset100_4, coset100_5, coset100_6, coset100_7]; rfl

theorem coset101_0 : zSum (OmegaPlus 1 0 1) homs0 = 192 := by decide +kernel
theorem coset101_1 : zSum (OmegaPlus 1 0 1) homs1 = 96 := by decide +kernel
theorem coset101_2 : zSum (OmegaPlus 1 0 1) homs2 = 64 := by decide +kernel
theorem coset101_3 : zSum (OmegaPlus 1 0 1) homs3 = 0 := by decide +kernel
theorem coset101_4 : zSum (OmegaPlus 1 0 1) homs4 = 64 := by decide +kernel
theorem coset101_5 : zSum (OmegaPlus 1 0 1) homs5 = 24 := by decide +kernel
theorem coset101_6 : zSum (OmegaPlus 1 0 1) homs6 = 56 := by decide +kernel
theorem coset101_7 : zSum (OmegaPlus 1 0 1) homs7 = 112 := by decide +kernel

theorem partition_coset_101 : thirtytwoZ (OmegaPlus 1 0 1) = 608 := by
  rw [thirtytwoZ_split, coset101_0, coset101_1, coset101_2,
    coset101_3, coset101_4, coset101_5, coset101_6, coset101_7]; rfl

theorem coset110_0 : zSum (OmegaPlus 1 1 0) homs0 = 192 := by decide +kernel
theorem coset110_1 : zSum (OmegaPlus 1 1 0) homs1 = 96 := by decide +kernel
theorem coset110_2 : zSum (OmegaPlus 1 1 0) homs2 = 64 := by decide +kernel
theorem coset110_3 : zSum (OmegaPlus 1 1 0) homs3 = 0 := by decide +kernel
theorem coset110_4 : zSum (OmegaPlus 1 1 0) homs4 = 64 := by decide +kernel
theorem coset110_5 : zSum (OmegaPlus 1 1 0) homs5 = 48 := by decide +kernel
theorem coset110_6 : zSum (OmegaPlus 1 1 0) homs6 = 88 := by decide +kernel
theorem coset110_7 : zSum (OmegaPlus 1 1 0) homs7 = 56 := by decide +kernel

theorem partition_coset_110 : thirtytwoZ (OmegaPlus 1 1 0) = 608 := by
  rw [thirtytwoZ_split, coset110_0, coset110_1, coset110_2,
    coset110_3, coset110_4, coset110_5, coset110_6, coset110_7]; rfl

theorem coset111_0 : zSum (OmegaPlus 1 1 1) homs0 = 192 := by decide +kernel
theorem coset111_1 : zSum (OmegaPlus 1 1 1) homs1 = 96 := by decide +kernel
theorem coset111_2 : zSum (OmegaPlus 1 1 1) homs2 = 64 := by decide +kernel
theorem coset111_3 : zSum (OmegaPlus 1 1 1) homs3 = 0 := by decide +kernel
theorem coset111_4 : zSum (OmegaPlus 1 1 1) homs4 = 64 := by decide +kernel
theorem coset111_5 : zSum (OmegaPlus 1 1 1) homs5 = 24 := by decide +kernel
theorem coset111_6 : zSum (OmegaPlus 1 1 1) homs6 = 56 := by decide +kernel
theorem coset111_7 : zSum (OmegaPlus 1 1 1) homs7 = 112 := by decide +kernel

theorem partition_coset_111 : thirtytwoZ (OmegaPlus 1 1 1) = 608 := by
  rw [thirtytwoZ_split, coset111_0, coset111_1, coset111_2,
    coset111_3, coset111_4, coset111_5, coset111_6, coset111_7]; rfl

end ObeliskV6.Bridges.SwapPartition
