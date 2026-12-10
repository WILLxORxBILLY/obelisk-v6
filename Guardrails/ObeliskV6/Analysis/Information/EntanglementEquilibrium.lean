import ObeliskV6.Analysis.Information.EntanglementEquilibrium

/-! # Guard entries for `ObeliskV6.Analysis.Information.EntanglementEquilibrium`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.EntanglementEquilibrium — `ObeliskV6/Analysis/Information/EntanglementEquilibrium.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.ent_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.ent_flat

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.ent_flat (N : ℕ) (hN : 0 < N) :
  (ObeliskV6.Analysis.Information.Shannon.ent fun (x : Fin N) => 1 / (↑N : ℝ)) = Real.log (↑N : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.ent_flat

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary {n : ℕ}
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
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) (k : ℕ)
  (hk :
    (↑k : ℤ) = (↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ)) :
  2 * (↑k : ℤ) =
      (↑(Module.finrank (ZMod 2) ↥L) : ℤ) -
          (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) -
        (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n Aᶜ)) : ℤ) ∧
    (ObeliskV6.Analysis.Information.Shannon.ent fun (x : Fin (2 ^ k)) => 1 / (↑(2 ^ k) : ℝ)) = (↑k : ℝ) * Real.log 2 ∧
      ∀ (q : Fin (2 ^ k) → ℝ),
        ∑ i : Fin (2 ^ k), q i = 0 →
          HasDerivAt
            (fun (ε : ℝ) =>
              ObeliskV6.Analysis.Information.Shannon.ent fun (i : Fin (2 ^ k)) => 1 / (↑(2 ^ k) : ℝ) + ε * q i)
            0 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.vacuum_stationary

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_modH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_modH

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_modH.{u_1} {ι : Type u_1} [Fintype ι] {p H : ι → ℝ}
  {β Z : ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-β * H i) / Z) (i : ι) :
  ObeliskV6.Analysis.Information.FirstLaw.modH p i = β * H i + Real.log Z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_modH

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_pos

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_pos.{u_1} {ι : Type u_1} [Fintype ι] {p H : ι → ℝ}
  {β Z : ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-β * H i) / Z) (i : ι) : 0 < p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.gibbs_pos

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.first_law_gibbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.first_law_gibbs

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.first_law_gibbs.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {β Z : ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-β * H i) / Z) (hq : ∑ i : ι, q i = 0) :
  HasDerivAt (fun (ε : ℝ) => ObeliskV6.Analysis.Information.Shannon.ent fun (i : ι) => p i + ε * q i)
    (β * ∑ i : ι, q i * H i) 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.first_law_gibbs

/--
info: def ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen.{u_1} : {ι : Type u_1} →
  [Fintype ι] → ℝ → (ℝ → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ → ℝ :=
fun {ι : Type u_1} [Fintype ι] (η : ℝ) (N : ℝ → ℝ) (p q : ι → ℝ) (ε : ℝ) =>
  η * N ε + ObeliskV6.Analysis.Information.Shannon.ent fun (i : ι) => p i + ε * q i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen_deriv

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen_deriv.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {β Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-β * H i) / Z) (hq : ∑ i : ι, q i = 0)
  (hN : HasDerivAt N δN 0) :
  HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) (η * δN + β * ∑ i : ι, q i * H i) 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen_deriv

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_iff

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_iff.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {β Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-β * H i) / Z) (hq : ∑ i : ι, q i = 0)
  (hN : HasDerivAt N δN 0) :
  HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) 0 0 ↔
    η * δN = -(β * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_iff

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_relation

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_relation.{u_1} {ι : Type u_1} [Fintype ι]
  {p H q : ι → ℝ} {η δN : ℝ} {N : ℝ → ℝ} (hbw : ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi p H)
  (hq : ∑ i : ι, q i = 0) (hN : HasDerivAt N δN 0)
  (hmax :
    ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement
      (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q)) :
  η * δN = -(2 * Real.pi * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_relation

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_bits

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_bits.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {δN : ℝ} {N : ℝ → ℝ} (hbw : ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi p H)
  (hq : ∑ i : ι, q i = 0) (hN : HasDerivAt N δN 0)
  (hmax :
    ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement
      (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen (Real.log 2 / 2) N p q)) :
  Real.log 2 / 2 * δN = -(2 * Real.pi * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_bits

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.cutArea_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.cutArea_matches

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.cutArea_matches (u : ℝ) (k : ℕ) :
  u * (↑(2 * k) : ℝ) / 2 = ObeliskV6.Analysis.Information.CutBits.cutArea u k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.cutArea_matches

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_area

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_area.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {δN u : ℝ} {N : ℝ → ℝ} (hu : u ≠ 0) (hbw : ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi p H)
  (hq : ∑ i : ι, q i = 0) (hN : HasDerivAt N δN 0)
  (hmax :
    ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement
      (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen (Real.log 2 / 2) N p q)) :
  HasDerivAt (fun (ε : ℝ) => u * N ε / 2) (u * δN / 2) 0 ∧
    ObeliskV6.Analysis.Information.CutBits.eta u * (u * δN / 2) = -(2 * Real.pi * ∑ i : ι, q i * H i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.equilibrium_area

/--
info: 'ObeliskV6.Analysis.Information.EntanglementEquilibrium.flat_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntanglementEquilibrium.flat_rigid

/--
info: ObeliskV6.Analysis.Information.EntanglementEquilibrium.flat_rigid.{u_1} {ι : Type u_1} [Fintype ι] {p H q : ι → ℝ}
  {Z η δN : ℝ} {N : ℝ → ℝ} (hZ : 0 < Z) (hp : ∀ (i : ι), p i = Real.exp (-0 * H i) / Z) (hq : ∑ i : ι, q i = 0)
  (hN : HasDerivAt N δN 0) (hη : η ≠ 0)
  (h0 : HasDerivAt (ObeliskV6.Analysis.Information.EntanglementEquilibrium.sgen η N p q) 0 0) : δN = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntanglementEquilibrium.flat_rigid
