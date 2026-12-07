import Obelisk.DiminishingReturns

-- Kernel axioms for the diminishing-returns results on the interior share:
-- monotone and submodular `iotaE`, the antitone marginal contribution, and its caps.
-- Proves consequences of the existing geometry, not empirical applicability.

-- 1. Carved region: unions, monotone, measurable
#print axioms Obelisk.Interior.exprInterior_union
#print axioms Obelisk.Interior.carved_union
#print axioms Obelisk.Interior.carved_mono
#print axioms Obelisk.Interior.carved_inter_subset
#print axioms Obelisk.Interior.carved_measurableSet
#print axioms Obelisk.Interior.carved_empty

-- 2. Monotone: adding expressions cannot shrink the carved region or decrease the share
#print axioms Obelisk.Interior.volume_carved_mono
#print axioms Obelisk.Interior.irv_mono
#print axioms Obelisk.Interior.iotaE_mono
#print axioms Obelisk.Interior.irv_empty
#print axioms Obelisk.Interior.iotaE_empty

-- 3. Submodular: carved volume, interior residual, share
#print axioms Obelisk.Interior.volume_carved_submodular
#print axioms Obelisk.Interior.irv_submodular
#print axioms Obelisk.Interior.iotaE_submodular

-- 4. Diminishing returns and redundancy (point sets)
#print axioms Obelisk.Interior.irv_marginal_antitone_set
#print axioms Obelisk.Interior.iotaE_marginal_antitone_set
#print axioms Obelisk.Interior.irv_marginal_antitone
#print axioms Obelisk.Interior.iotaE_marginal_antitone
#print axioms Obelisk.Interior.iotaE_marginal_nonneg
#print axioms Obelisk.Interior.iotaE_marginal_le_single
#print axioms Obelisk.Interior.iotaE_marginal_eq_zero_of_mem
#print axioms Obelisk.Interior.iotaE_single_le_half
#print axioms Obelisk.Interior.iotaE_marginal_le_half
#print axioms Obelisk.Interior.iotaE_marginal_le_relDep

-- 5. Expression places of a `Placement`, and the `Finset` form
#print axioms Obelisk.Interior.placesOf_mono
#print axioms Obelisk.Interior.placesOf_union_singleton
#print axioms Obelisk.Interior.iotaE_placesOf_mono
#print axioms Obelisk.Interior.iotaE_placesOf_submodular
#print axioms Obelisk.Interior.iotaE_placesOf_marginal_antitone
#print axioms Obelisk.Interior.iotaE_placesOf_marginal_le_relDep
#print axioms Obelisk.Interior.iotaE_marginal_antitone_finset
