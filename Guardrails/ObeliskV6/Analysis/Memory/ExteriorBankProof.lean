import ObeliskV6.Analysis.Memory.ExteriorBankProof

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ExteriorBankProof`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ExteriorBankProof — `ObeliskV6/Analysis/Memory/ExteriorBankProof.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ExteriorBankProof.patch : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry :=
{
  M :=
    {
      P :=
        ![![112200947231 / 200000000000, 5582103341 / 250000000000, 416666850481 / 1000000000000],
          ![6603870657 / 62500000000, 644338253303 / 1000000000000, 49999963237 / 200000000000],
          ![112200947231 / 200000000000, 416666850481 / 1000000000000, 5582103341 / 250000000000],
          ![6603870657 / 62500000000, 49999963237 / 200000000000, 644338253303 / 1000000000000]],
      U :=
        ![![333333333333 / 1000000000000, 0, 666666666667 / 1000000000000],
          ![0, 666666666667 / 1000000000000, 333333333333 / 1000000000000],
          ![666666666667 / 1000000000000, 333333333333 / 1000000000000, 0]],
      V := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
      Q :=
        ![![5719134319 / 7812500000, 5719134319 / 7812500000],
          ![-999997794229 / 1000000000000, 66987150349 / 250000000000],
          ![66987150349 / 250000000000, -999997794229 / 1000000000000]] },
  aL := 33475240403684591108537889583528103955763 / 60000000000000000000000000000000000000000,
  aU := 35806791899034620724821857355545399364237 / 60000000000000000000000000000000000000000,
  bL := 58834224252270707184526421473051611075763 / 60000000000000000000000000000000000000000, bU := 1, il := 0,
  ih := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorBankProof.patch

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_valid

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_valid :
  ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry ObeliskV6.Analysis.Memory.ExteriorCheck.B6
      ObeliskV6.Analysis.Memory.ExteriorBankProof.patch =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_valid

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_ok

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_ok :
  ObeliskV6.Analysis.Memory.ExteriorCheck.patchOK ObeliskV6.Analysis.Memory.ExteriorCheck.clo6
      ObeliskV6.Analysis.Memory.ExteriorCheck.chi6 ObeliskV6.Analysis.Memory.ExteriorBankProof.patch =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.patch_ok

/--
info: def ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1 : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry :=
ObeliskV6.Analysis.Memory.ExteriorBank1a.part ++
  (ObeliskV6.Analysis.Memory.ExteriorBank1b.part ++ ObeliskV6.Analysis.Memory.ExteriorBank1c.part)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1

/--
info: def ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2 : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry :=
ObeliskV6.Analysis.Memory.ExteriorBank2a.part ++
  (ObeliskV6.Analysis.Memory.ExteriorBank2b.part ++
    (ObeliskV6.Analysis.Memory.ExteriorBank2c.part ++ ObeliskV6.Analysis.Memory.ExteriorBank2d.part))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_valid

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_valid :
  ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1.all
      (ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry ObeliskV6.Analysis.Memory.ExteriorCheck.B6) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_valid

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_valid

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_valid :
  ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2.all
      (ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry ObeliskV6.Analysis.Memory.ExteriorCheck.B6) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_valid

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_intervals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_intervals

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_intervals :
  ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1.all
      (ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK ObeliskV6.Analysis.Memory.ExteriorCheck.clo6
        ObeliskV6.Analysis.Memory.ExteriorCheck.chi6) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_intervals

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_intervals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_intervals

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_intervals :
  ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2.all
      (ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK ObeliskV6.Analysis.Memory.ExteriorCheck.clo6
        ObeliskV6.Analysis.Memory.ExteriorCheck.chi6) =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_intervals

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_chain

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_chain :
  ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK ObeliskV6.Analysis.Memory.ExteriorCheck.chi6 (377 / 500)
      ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1 =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain1_chain

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_chain

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_chain :
  ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK (383 / 500) 1 ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2 =
    true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.chain2_chain

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.valid_of_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.valid_of_all

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.valid_of_all (l : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (h : l.all (ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry ObeliskV6.Analysis.Memory.ExteriorCheck.B6) = true)
  (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) (he : e ∈ l) :
  e.toEntry.Valid ObeliskV6.Analysis.Memory.DesignGap.Bext
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.valid_of_all

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.serves_in_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.serves_in_chain

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.serves_in_chain (l : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (lo hi : ℚ)
  (hv : l.all (ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry ObeliskV6.Analysis.Memory.ExteriorCheck.B6) = true)
  (hi' :
    l.all
        (ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK ObeliskV6.Analysis.Memory.ExteriorCheck.clo6
          ObeliskV6.Analysis.Memory.ExteriorCheck.chi6) =
      true)
  (hc : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo hi l = true) (hne : l ≠ []) (a : ℝ) (h1 : (↑lo : ℝ) ≤ a)
  (h2 : a ≤ (↑hi : ℝ)) : ∃ e ∈ l, e.toEntry.Serves a ∧ e.toEntry.Valid ObeliskV6.Analysis.Memory.DesignGap.Bext
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.serves_in_chain

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank : ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.exteriorBank

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central

/--
info: ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central (a' b' ε : ℝ)
  (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999) (hb1 : 0.759363084097707267 ≤ b')
  (hb2 : b' ≤ 0.759363084097707268) (hab : a' * b' = 1 / √3) (hε1 : 4858763021242055e-18 ≤ ε)
  (hε2 : ε ≤ 4858763021242056e-18) (hpeak : ObeliskV6.Analysis.Memory.BoundaryMemory.dist a' b' (1 / 2) = ε)
  (hcen : ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope ε a') :
  ObeliskV6.Analysis.Memory.BoundaryMemory.DesignOptimum
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorBankProof.designOptimum_of_peak_and_central
