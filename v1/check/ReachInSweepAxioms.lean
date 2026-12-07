import Obelisk.ReachInSweep

-- tracker #80, TC-025. Kernel axioms for the reach-in-sweep module: the straight-down cone (the
-- reach, a proof witness under W-040, not a candidate) lies inside the slid cone (the Minkowski
-- sweep). Candidate-rule and witness facts with proof status only; adopts no definition and
-- selects no drawing rule.
#print axioms Obelisk.Interior.reach_mem_sweep
#print axioms Obelisk.Interior.reach_eq_sweep_last
#print axioms Obelisk.Interior.reach_mem_cone
#print axioms Obelisk.Interior.drawn_reach_subset_sweep
#print axioms Obelisk.Interior.volume_drawn_reach_le_sweep
#print axioms Obelisk.Interior.Cells.drawn_reach_subset_sweep_at
#print axioms Obelisk.Interior.Cells.volume_drawn_reach_le_sweep_at
#print axioms Obelisk.Interior.sweep_not_subset_drawn_reach
