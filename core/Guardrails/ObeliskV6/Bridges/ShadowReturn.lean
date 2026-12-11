import ObeliskV6.Bridges.ShadowReturn

/-! # Guard entries for `ObeliskV6.Bridges.ShadowReturn`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ShadowReturn — `core/ObeliskV6/Bridges/ShadowReturn.lean` -/

/--
info: 'ObeliskV6.Bridges.ShadowReturn.sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.sum_nonneg

/--
info: ObeliskV6.Bridges.ShadowReturn.sum_nonneg (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → 0 ≤ f i) :
  0 ≤ Obelisk.sumTo n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.sum_nonneg

/--
info: 'ObeliskV6.Bridges.ShadowReturn.term_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.term_le_sum

/--
info: ObeliskV6.Bridges.ShadowReturn.term_le_sum (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → 0 ≤ f i) (j : Nat)
  (hj : j < n) : f j ≤ Obelisk.sumTo n f
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.term_le_sum

/--
info: 'ObeliskV6.Bridges.ShadowReturn.sum_eq_zero_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.sum_eq_zero_term

/--
info: ObeliskV6.Bridges.ShadowReturn.sum_eq_zero_term (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → 0 ≤ f i)
  (hs : Obelisk.sumTo n f = 0) (j : Nat) (hj : j < n) : f j = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.sum_eq_zero_term

/--
info: 'ObeliskV6.Bridges.ShadowReturn.sum_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.sum_le_sum

/--
info: ObeliskV6.Bridges.ShadowReturn.sum_le_sum (n : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < n → f i ≤ g i) :
  Obelisk.sumTo n f ≤ Obelisk.sumTo n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.sum_le_sum

/--
info: 'ObeliskV6.Bridges.ShadowReturn.exists_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.exists_pos

/--
info: ObeliskV6.Bridges.ShadowReturn.exists_pos (n : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable)
  (hA : Obelisk.Readings.Dynamics.Stochastic n A) (k : Nat) (hk : k < n) : ∃ (j : Nat), j < n ∧ 0 < A j k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.exists_pos

/--
info: 'ObeliskV6.Bridges.ShadowReturn.entry_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.entry_le_one

/--
info: ObeliskV6.Bridges.ShadowReturn.entry_le_one (n : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable)
  (hA : Obelisk.Readings.Dynamics.Stochastic n A) (i j : Nat) (hi : i < n) (hj : j < n) : A i j ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.entry_le_one

/--
info: 'ObeliskV6.Bridges.ShadowReturn.pigeon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.pigeon

/--
info: ObeliskV6.Bridges.ShadowReturn.pigeon (n : Nat) (m : Nat → Nat) (a : Nat) (ha : a < n)
  (hrange : ∀ (k : Nat), k < n → m k < n ∧ m k ≠ a) (hinj : ∀ (k k' : Nat), k < n → k' < n → m k = m k' → k = k') :
  False
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.pigeon

/--
info: 'ObeliskV6.Bridges.ShadowReturn.return_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.return_support

/--
info: ObeliskV6.Bridges.ShadowReturn.return_support (n : Nat) (G K : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic n G) (hK : Obelisk.Readings.Dynamics.Stochastic n K)
  (hJ : Obelisk.Readings.Dynamics.Joins n K G Obelisk.Readings.Dynamics.idT) (j k : Nat) (hj : j < n) (hk : k < n)
  (hp : 0 < G j k) (i : Nat) : i < n → K i j = if i = k then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.return_support

/--
info: 'ObeliskV6.Bridges.ShadowReturn.return_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.return_injective

/--
info: ObeliskV6.Bridges.ShadowReturn.return_injective (n : Nat) (G K : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic n G) (hK : Obelisk.Readings.Dynamics.Stochastic n K)
  (hJ : Obelisk.Readings.Dynamics.Joins n K G Obelisk.Readings.Dynamics.idT) (j k k' : Nat) (hj : j < n) (hk : k < n)
  (hk' : k' < n) (hp : 0 < G j k) (hp' : 0 < G j k') : k = k'
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.return_injective

/--
info: 'ObeliskV6.Bridges.ShadowReturn.return_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.return_unique

/--
info: ObeliskV6.Bridges.ShadowReturn.return_unique (n : Nat) (G K : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic n G) (hK : Obelisk.Readings.Dynamics.Stochastic n K)
  (hJ : Obelisk.Readings.Dynamics.Joins n K G Obelisk.Readings.Dynamics.idT) (k : Nat) (hk : k < n) (j j' : Nat)
  (hj : j < n) (hj' : j' < n) (hp : 0 < G j k) (hp' : 0 < G j' k) : j = j'
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.return_unique

/--
info: 'ObeliskV6.Bridges.ShadowReturn.return_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.return_column

/--
info: ObeliskV6.Bridges.ShadowReturn.return_column (n : Nat) (G K : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic n G) (hK : Obelisk.Readings.Dynamics.Stochastic n K)
  (hJ : Obelisk.Readings.Dynamics.Joins n K G Obelisk.Readings.Dynamics.idT) (k : Nat) (hk : k < n) :
  ∃ (j : Nat), j < n ∧ G j k = 1 ∧ ∀ (j' : Nat), j' < n → j' ≠ j → G j' k = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.return_column

/--
info: 'ObeliskV6.Bridges.ShadowReturn.no_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.no_return

/--
info: ObeliskV6.Bridges.ShadowReturn.no_return (n : Nat) (G : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic n G) (j k : Nat) (hj : j < n) (hk : k < n) (h0 : 0 < G j k)
  (h1 : G j k < 1) : ¬Obelisk.Readings.Dynamics.DividesFrom n G Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.no_return

/--
info: 'ObeliskV6.Bridges.ShadowReturn.return_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.return_indivisible

/--
info: ObeliskV6.Bridges.ShadowReturn.return_indivisible {τ : Type} [LE τ] (n : Nat)
  (Γ : τ → Obelisk.Readings.Dynamics.ChanceTable) (s t : τ) (hst : s ≤ t)
  (hG : Obelisk.Readings.Dynamics.Stochastic n (Γ s))
  (hret : Obelisk.Readings.Dynamics.TEq n (Γ t) Obelisk.Readings.Dynamics.idT) (j k : Nat) (hj : j < n) (hk : k < n)
  (h0 : 0 < Γ s j k) (h1 : Γ s j k < 1) : Obelisk.Readings.Dynamics.Indivisible n Γ
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.return_indivisible

/--
info: 'ObeliskV6.Bridges.ShadowReturn.flow_return_only_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.flow_return_only_permutation

/--
info: ObeliskV6.Bridges.ShadowReturn.flow_return_only_permutation (G : Obelisk.Readings.Dynamics.ChanceTable)
  (hG : Obelisk.Readings.Dynamics.Stochastic 2 G)
  (h : Obelisk.Readings.Dynamics.DividesFrom 2 G Obelisk.Readings.Dynamics.idT) :
  G 0 0 = 1 ∧ G 0 1 = 0 ∨ G 0 0 = 0 ∧ G 0 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.flow_return_only_permutation

/--
info: 'ObeliskV6.Bridges.ShadowReturn.repS3_no_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.repS3_no_return

/--
info: ObeliskV6.Bridges.ShadowReturn.repS3_no_return :
  ¬Obelisk.Readings.Dynamics.DividesFrom 3
      (ObeliskV6.Bridges.FusionShadow.shadow 3 ObeliskV6.Bridges.FusionShadow.repS3Chi) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.repS3_no_return

/--
info: 'ObeliskV6.Bridges.ShadowReturn.tyKlein_no_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.tyKlein_no_return

/--
info: ObeliskV6.Bridges.ShadowReturn.tyKlein_no_return :
  ¬Obelisk.Readings.Dynamics.DividesFrom 5
      (ObeliskV6.Bridges.FusionShadow.shadow 5 ObeliskV6.Bridges.FusionShadow.tyKleinChi) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.tyKlein_no_return

/--
info: 'ObeliskV6.Bridges.ShadowReturn.defect_no_return_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.defect_no_return_three

/--
info: ObeliskV6.Bridges.ShadowReturn.defect_no_return_three :
  ¬Obelisk.Readings.Dynamics.DividesFrom 8 (ObeliskV6.Bridges.DefectShadow.shadow 3) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.defect_no_return_three

/--
info: 'ObeliskV6.Bridges.ShadowReturn.defect_no_return_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowReturn.defect_no_return_four

/--
info: ObeliskV6.Bridges.ShadowReturn.defect_no_return_four :
  ¬Obelisk.Readings.Dynamics.DividesFrom 16 (ObeliskV6.Bridges.DefectShadow.shadow 4) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowReturn.defect_no_return_four
