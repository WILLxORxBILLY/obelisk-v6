import Obelisk.Heredity

-- Kernel axioms for the heredity module (tracker #51): covered cells add nothing under the tent,
-- the sector and the sweep, and the package's `essential` selection is exact. Candidate-rule facts
-- with proof status only; adopts no definition and selects no drawing rule.
#print axioms Obelisk.Interior.Sec_cone
#print axioms Obelisk.Interior.sweep_cone'
#print axioms Obelisk.Interior.not_mem_Sec_self_of_not_mem_slab
#print axioms Obelisk.Interior.not_mem_sweep_self_of_not_mem_slab
#print axioms Obelisk.Interior.above_apex_not_self
#print axioms Obelisk.Interior.unionRule_insert_of_covered
#print axioms Obelisk.Interior.shadowOf_insert_covered
#print axioms Obelisk.Interior.Sec_insert_covered
#print axioms Obelisk.Interior.sweep_insert_covered
#print axioms Obelisk.Interior.volume_shadowOf_insert_covered
#print axioms Obelisk.Interior.volume_Sec_insert_covered
#print axioms Obelisk.Interior.volume_sweep_insert_covered
#print axioms Obelisk.Interior.shadowOf_replace_covered
#print axioms Obelisk.Interior.Sec_replace_covered
#print axioms Obelisk.Interior.sweep_replace_covered
#print axioms Obelisk.Interior.volume_shadowOf_replace_covered
#print axioms Obelisk.Interior.volume_Sec_replace_covered
#print axioms Obelisk.Interior.volume_sweep_replace_covered
#print axioms Obelisk.Interior.droppedAt
#print axioms Obelisk.Interior.keptCells
#print axioms Obelisk.Interior.coneUnion_hereditary
#print axioms Obelisk.Interior.exists_kept_above
#print axioms Obelisk.Interior.unionRule_keptCells
#print axioms Obelisk.Interior.shadowOf_keptCells
#print axioms Obelisk.Interior.Sec_keptCells
#print axioms Obelisk.Interior.sweep_keptCells
#print axioms Obelisk.Interior.volume_shadowOf_keptCells
#print axioms Obelisk.Interior.volume_Sec_keptCells
#print axioms Obelisk.Interior.volume_sweep_keptCells
#print axioms Obelisk.Interior.towardA_mem_of_starConvex
#print axioms Obelisk.Interior.shadowOf_towardA_subset
#print axioms Obelisk.Interior.Sec_towardA_subset
#print axioms Obelisk.Interior.sweep_towardA_subset
#print axioms Obelisk.Interior.volume_shadowOf_towardA_le
#print axioms Obelisk.Interior.volume_Sec_towardA_le
#print axioms Obelisk.Interior.volume_sweep_towardA_le
