import ObeliskV6.Analysis.Information.FirstLaw

/-! # Guard entries for `ObeliskV6.Analysis.Information.FirstLaw`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FirstLaw — `ObeliskV6/Analysis/Information/FirstLaw.lean` -/

/--
info: def ObeliskV6.Analysis.Information.FirstLaw.modH.{u_1} : {ι : Type u_1} → (ι → ℝ) → ι → ℝ :=
fun {ι : Type u_1} (p : ι → ℝ) (i : ι) => -Real.log (p i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FirstLaw.modH

/--
info: def ObeliskV6.Analysis.Information.FirstLaw.energy.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p σ : ι → ℝ) => ∑ i : ι, σ i * ObeliskV6.Analysis.Information.FirstLaw.modH p i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FirstLaw.energy

/--
info: 'ObeliskV6.Analysis.Information.FirstLaw.ent_eq_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FirstLaw.ent_eq_energy

/--
info: ObeliskV6.Analysis.Information.FirstLaw.ent_eq_energy.{u_1} {ι : Type u_1} [Fintype ι] (p : ι → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent p = ObeliskV6.Analysis.Information.FirstLaw.energy p p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FirstLaw.ent_eq_energy

/--
info: 'ObeliskV6.Analysis.Information.FirstLaw.first_law_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FirstLaw.first_law_exact

/--
info: ObeliskV6.Analysis.Information.FirstLaw.first_law_exact.{u_1} {ι : Type u_1} [Fintype ι] {p σ : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hσ : ∀ (i : ι), 0 ≤ σ i) :
  ObeliskV6.Analysis.Information.Shannon.ent σ - ObeliskV6.Analysis.Information.Shannon.ent p -
      (ObeliskV6.Analysis.Information.FirstLaw.energy p σ - ObeliskV6.Analysis.Information.FirstLaw.energy p p) =
    -ObeliskV6.Analysis.Information.Shannon.relEnt σ p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FirstLaw.first_law_exact

/--
info: 'ObeliskV6.Analysis.Information.FirstLaw.first_law_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FirstLaw.first_law_le

/--
info: ObeliskV6.Analysis.Information.FirstLaw.first_law_le.{u_1} {ι : Type u_1} [Fintype ι] {p σ : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hσ : ∀ (i : ι), 0 ≤ σ i) (htot : ∑ i : ι, σ i = ∑ i : ι, p i) :
  ObeliskV6.Analysis.Information.Shannon.ent σ - ObeliskV6.Analysis.Information.Shannon.ent p ≤
    ObeliskV6.Analysis.Information.FirstLaw.energy p σ - ObeliskV6.Analysis.Information.FirstLaw.energy p p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FirstLaw.first_law_le

/--
info: 'ObeliskV6.Analysis.Information.FirstLaw.first_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FirstLaw.first_law

/--
info: ObeliskV6.Analysis.Information.FirstLaw.first_law.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hq : ∑ i : ι, q i = 0) :
  HasDerivAt (fun (ε : ℝ) => ObeliskV6.Analysis.Information.Shannon.ent fun (i : ι) => p i + ε * q i)
      (∑ i : ι, q i * ObeliskV6.Analysis.Information.FirstLaw.modH p i) 0 ∧
    HasDerivAt (fun (ε : ℝ) => ObeliskV6.Analysis.Information.FirstLaw.energy p fun (i : ι) => p i + ε * q i)
      (∑ i : ι, q i * ObeliskV6.Analysis.Information.FirstLaw.modH p i) 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FirstLaw.first_law

/--
info: 'ObeliskV6.Analysis.Information.FirstLaw.flat_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FirstLaw.flat_stationary

/--
info: ObeliskV6.Analysis.Information.FirstLaw.flat_stationary.{u_1} {ι : Type u_1} [Fintype ι] {N : ℝ} (_hN : 0 < N)
  {q : ι → ℝ} (hq : ∑ i : ι, q i = 0) :
  ∑ i : ι, q i * ObeliskV6.Analysis.Information.FirstLaw.modH (fun (x : ι) => 1 / N) i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FirstLaw.flat_stationary
