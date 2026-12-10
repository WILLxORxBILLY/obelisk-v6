import ObeliskV6.Analysis.Information.CutBits

/-! # Guard entries for `ObeliskV6.Analysis.Information.CutBits`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.CutBits — `ObeliskV6/Analysis/Information/CutBits.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.CutBits.bits_le_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.bits_le_cells

/--
info: ObeliskV6.Analysis.Information.CutBits.bits_le_cells {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) :
  (↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) ≤
      (↑A.card : ℤ) ∧
    (↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) ≤
      (↑Aᶜ.card : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.bits_le_cells

/--
info: def ObeliskV6.Analysis.Information.CutBits.one_bit_nats : ℝ :=
Real.log 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.one_bit_nats

/--
info: 'ObeliskV6.Analysis.Information.CutBits.nats_per_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.nats_per_cell

/--
info: ObeliskV6.Analysis.Information.CutBits.nats_per_cell {S k : ℕ} (hk : 0 < k) (hS : S ≤ k) :
  (↑S : ℝ) * ObeliskV6.Analysis.Information.CutBits.one_bit_nats / (↑k : ℝ) ≤
      ObeliskV6.Analysis.Information.CutBits.one_bit_nats ∧
    ((↑S : ℝ) * ObeliskV6.Analysis.Information.CutBits.one_bit_nats / (↑k : ℝ) =
        ObeliskV6.Analysis.Information.CutBits.one_bit_nats ↔
      S = k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.nats_per_cell

/--
info: def ObeliskV6.Analysis.Information.CutBits.eta : ℝ → ℝ :=
fun (u : ℝ) => ObeliskV6.Analysis.Information.CutBits.one_bit_nats / u
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.eta

/--
info: 'ObeliskV6.Analysis.Information.CutBits.eta_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.eta_def

/--
info: ObeliskV6.Analysis.Information.CutBits.eta_def (u : ℝ) : ObeliskV6.Analysis.Information.CutBits.eta u = Real.log 2 / u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.eta_def

/--
info: 'ObeliskV6.Analysis.Information.CutBits.eta_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.eta_rescale

/--
info: ObeliskV6.Analysis.Information.CutBits.eta_rescale {u c : ℝ} (hu : u ≠ 0) (hc : c ≠ 0) :
  ObeliskV6.Analysis.Information.CutBits.eta (c ^ 2 * u) = ObeliskV6.Analysis.Information.CutBits.eta u / c ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.eta_rescale

/--
info: 'ObeliskV6.Analysis.Information.CutBits.eta_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.eta_onto

/--
info: ObeliskV6.Analysis.Information.CutBits.eta_onto {η : ℝ} (hη : 0 < η) :
  ∃ (u : ℝ), 0 < u ∧ ObeliskV6.Analysis.Information.CutBits.eta u = η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.eta_onto

/--
info: 'ObeliskV6.Analysis.Information.CutBits.quarter_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.quarter_iff

/--
info: ObeliskV6.Analysis.Information.CutBits.quarter_iff {u : ℝ} (hu : 0 < u) :
  ObeliskV6.Analysis.Information.CutBits.eta u = 1 / 4 ↔ u = 4 * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.quarter_iff

/--
info: def ObeliskV6.Analysis.Information.CutBits.cutArea : ℝ → ℕ → ℝ :=
fun (u : ℝ) (k : ℕ) => u * (↑k : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.cutArea

/--
info: 'ObeliskV6.Analysis.Information.CutBits.eta_mul_cutArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.eta_mul_cutArea

/--
info: ObeliskV6.Analysis.Information.CutBits.eta_mul_cutArea {u : ℝ} (hu : u ≠ 0) (k : ℕ) :
  ObeliskV6.Analysis.Information.CutBits.eta u * ObeliskV6.Analysis.Information.CutBits.cutArea u k =
    (↑k : ℝ) * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.eta_mul_cutArea

/--
info: 'ObeliskV6.Analysis.Information.CutBits.cutArea_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.cutArea_rescale

/--
info: ObeliskV6.Analysis.Information.CutBits.cutArea_rescale (u c : ℝ) (k : ℕ) :
  ObeliskV6.Analysis.Information.CutBits.cutArea (c ^ 2 * u) k =
    c ^ 2 * ObeliskV6.Analysis.Information.CutBits.cutArea u k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.cutArea_rescale

/--
info: def ObeliskV6.Analysis.Information.CutBits.pairIdx : (k : ℕ) → Fin (k + k) → Fin k :=
fun (k : ℕ) => Fin.addCases id id
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.pairIdx

/--
info: 'ObeliskV6.Analysis.Information.CutBits.pairIdx_surj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.pairIdx_surj

/--
info: ObeliskV6.Analysis.Information.CutBits.pairIdx_surj (k : ℕ) :
  Function.Surjective (ObeliskV6.Analysis.Information.CutBits.pairIdx k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.pairIdx_surj

/--
info: def ObeliskV6.Analysis.Information.CutBits.pairMap : (k : ℕ) →
  ObeliskV6.Analysis.Information.AreaLawN.V k →ₗ[ZMod 2] ObeliskV6.Analysis.Information.AreaLawN.V (k + k) :=
fun (k : ℕ) => LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) (ObeliskV6.Analysis.Information.CutBits.pairIdx k)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.pairMap

/--
info: def ObeliskV6.Analysis.Information.CutBits.pairs : (k : ℕ) →
  Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V (k + k)) :=
fun (k : ℕ) => (ObeliskV6.Analysis.Information.CutBits.pairMap k).range
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.pairs

/--
info: 'ObeliskV6.Analysis.Information.CutBits.pairs_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.pairs_iso

/--
info: ObeliskV6.Analysis.Information.CutBits.pairs_iso (k : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V (k + k)) :
  v ∈ ObeliskV6.Analysis.Information.CutBits.pairs k →
    ∀ w ∈ ObeliskV6.Analysis.Information.CutBits.pairs k,
      ((ObeliskV6.Analysis.Information.AreaLawN.omega (k + k) :
                ObeliskV6.Analysis.Information.AreaLawN.V (k + k) →
                  ObeliskV6.Analysis.Information.AreaLawN.V (k + k) →ₗ[ZMod 2] ZMod 2)
              v :
            ObeliskV6.Analysis.Information.AreaLawN.V (k + k) → ZMod 2)
          w =
        0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.pairs_iso

/--
info: 'ObeliskV6.Analysis.Information.CutBits.pairs_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.pairs_dim

/--
info: ObeliskV6.Analysis.Information.CutBits.pairs_dim (k : ℕ) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Information.CutBits.pairs k) = k + k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.pairs_dim

/--
info: def ObeliskV6.Analysis.Information.CutBits.sideA : (k : ℕ) → Finset (Fin (k + k)) :=
fun (k : ℕ) => Finset.map (Fin.castAddEmb k) Finset.univ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CutBits.sideA

/--
info: 'ObeliskV6.Analysis.Information.CutBits.sideA_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.sideA_card

/--
info: ObeliskV6.Analysis.Information.CutBits.sideA_card (k : ℕ) : (ObeliskV6.Analysis.Information.CutBits.sideA k).card = k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.sideA_card

/--
info: 'ObeliskV6.Analysis.Information.CutBits.pairs_inf_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.pairs_inf_U

/--
info: ObeliskV6.Analysis.Information.CutBits.pairs_inf_U (k : ℕ) :
  ObeliskV6.Analysis.Information.CutBits.pairs k ⊓
      ObeliskV6.Analysis.Information.AreaLawN.U (k + k) (ObeliskV6.Analysis.Information.CutBits.sideA k) =
    ⊥
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.pairs_inf_U

/--
info: 'ObeliskV6.Analysis.Information.CutBits.bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CutBits.bits_eq

/--
info: ObeliskV6.Analysis.Information.CutBits.bits_eq (k : ℕ) :
  (↑(ObeliskV6.Analysis.Information.CutBits.sideA k).card : ℤ) -
      (↑(Module.finrank (ZMod 2)
            ↥(ObeliskV6.Analysis.Information.CutBits.pairs k ⊓
                ObeliskV6.Analysis.Information.AreaLawN.U (k + k) (ObeliskV6.Analysis.Information.CutBits.sideA k))) :
        ℤ) =
    (↑k : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CutBits.bits_eq
