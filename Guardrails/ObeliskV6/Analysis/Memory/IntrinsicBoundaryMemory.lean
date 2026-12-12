import ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory — `ObeliskV6/Analysis/Memory/IntrinsicBoundaryMemory.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence : (n : ℕ) → Fin (n + 1) → Fin n → ZMod 2 :=
fun (n : ℕ) (k : Fin (n + 1)) (j : Fin n) => if (↑k : ℕ) = (↑j : ℕ) ∨ (↑k : ℕ) = (↑j : ℕ) + 1 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.chainPort : ℕ → Obelisk.ExteriorField.Port ℚ :=
fun (m : ℕ) => { u := 1, v := (↑m : ℚ) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.chainPort

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.flipExcitation : {n : ℕ} →
  Fin n → Obelisk.ExteriorField.Excitation ℚ :=
fun {n : ℕ} (j : Fin n) =>
  { p := ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.chainPort (↑j : ℕ),
    q := ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.chainPort ((↑j : ℕ) + 1) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.flipExcitation

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_wired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_wired

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_wired {n : ℕ} (k : Fin (n + 1))
  (j : Fin n) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence n k j = 1 ↔
    Obelisk.ExteriorField.Wired (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.flipExcitation j)
      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.chainPort (↑k : ℕ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_wired

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_anticomm

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_anticomm {n : ℕ} (k : Fin (n + 1))
  (j : Fin n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence n k j = 1 →
      Obelisk.Readings.Pairing.PairingIsing.bondSign k (Obelisk.Readings.Pairing.PairingIsing.flip j x) =
        -Obelisk.Readings.Pairing.PairingIsing.bondSign k x) ∧
    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence n k j = 0 →
      Obelisk.Readings.Pairing.PairingIsing.bondSign k (Obelisk.Readings.Pairing.PairingIsing.flip j x) =
        Obelisk.Readings.Pairing.PairingIsing.bondSign k x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence_eq_one_iff_anticomm

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace : (n : ℕ) →
  Finset (Fin n) → Submodule (ZMod 2) (Fin n → ZMod 2) :=
fun (n : ℕ) (F : Finset (Fin n)) =>
  { carrier := {u : Fin n → ZMod 2 | ∀ j ∉ F, u j = 0}, add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace : (n : ℕ) →
  Finset (Fin (n + 1)) → Submodule (ZMod 2) (Fin n → ZMod 2) :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) =>
  Submodule.span (ZMod 2)
    ((fun (k : Fin (n + 1)) => ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.isingIncidence n k) ''
      (↑E : Set (Fin (n + 1))))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank : (n : ℕ) → Finset (Fin (n + 1)) → ℕ :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) =>
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace : (n : ℕ) →
  Finset (Fin (n + 1)) → Finset (Fin n) → Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F).prod
    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpaceEquiv : (n : ℕ) →
  (F : Finset (Fin n)) → ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F) ≃ₗ[ZMod 2] ↥F → ZMod 2 :=
fun (n : ℕ) (F : Finset (Fin n)) =>
  {
    toFun := fun (u : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F)) (j : ↥F) =>
      (↑u : Fin n → ZMod 2) (↑j : Fin n),
    map_add' := ⋯, map_smul' := ⋯,
    invFun := fun (f : ↥F → ZMod 2) => ⟨fun (j : Fin n) => if h : j ∈ F then f ⟨j, h⟩ else 0, ⋯⟩, left_inv := ⋯,
    right_inv := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpaceEquiv

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace_finrank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace_finrank (n : ℕ) (F : Finset (Fin n)) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F) = F.card
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace_finrank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_finrank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_finrank (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F) =
    F.card + ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank n E
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_finrank

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.pauliSymp : {n : ℕ} →
  (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2 :=
fun {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) => ∑ j : Fin n, (p.1 j * q.2 j + p.2 j * q.1 j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.pauliSymp

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad : {n : ℕ} →
  (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) → Submodule (ZMod 2) ↥W :=
fun {n : ℕ} (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) =>
  {
    carrier :=
      {p : ↥W |
        ∀ (q : ↥W),
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.pauliSymp (↑p : (Fin n → ZMod 2) × (Fin n → ZMod 2))
              (↑q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) =
            0},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap : (n : ℕ) →
  (E : Finset (Fin (n + 1))) →
    (F : Finset (Fin n)) →
      ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F) →ₗ[ZMod 2]
        Module.Dual (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E) :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  {
    toFun := fun (u : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F)) =>
      {
        toFun := fun (v : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E)) =>
          ∑ j : Fin n, (↑u : Fin n → ZMod 2) j * (↑v : Fin n → ZMod 2) j,
        map_add' := ⋯, map_smul' := ⋯ },
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zToXMap : (n : ℕ) →
  (E : Finset (Fin (n + 1))) →
    (F : Finset (Fin n)) →
      ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E) →ₗ[ZMod 2]
        Module.Dual (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F) :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  {
    toFun := fun (v : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace n E)) =>
      {
        toFun := fun (u : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace n F)) =>
          ∑ j : Fin n, (↑u : Fin n → ZMod 2) j * (↑v : Fin n → ZMod 2) j,
        map_add' := ⋯, map_smul' := ⋯ },
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zToXMap

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank : (n : ℕ) → Finset (Fin (n + 1)) → Finset (Fin n) → ℕ :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap n E F).range
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.rank_zToXMap_eq_incRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.rank_zToXMap_eq_incRank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.rank_zToXMap_eq_incRank (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zToXMap n E F).range =
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.rank_zToXMap_eq_incRank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad_eq_prod

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad_eq_prod (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  Module.finrank (ZMod 2)
      ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F)) =
    Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap n E F).ker +
      Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zToXMap n E F).ker
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad_eq_prod

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits : (n : ℕ) → Finset (Fin (n + 1)) → Finset (Fin n) → ℕ :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits : (n : ℕ) →
  Finset (Fin (n + 1)) → Finset (Fin n) → ℕ :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  F.card + ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank n E -
    2 * ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim : (n : ℕ) →
  Finset (Fin (n + 1)) → Finset (Fin n) → ℕ :=
fun (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) =>
  2 ^
    (F.card + ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank n E -
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_card

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_card (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) : ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F ≤ F.card
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_card

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_checkRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_checkRank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_checkRank (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F ≤
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank n E
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank_le_checkRank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_rad_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_rad_finrank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_rad_finrank (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  Module.finrank (ZMod 2)
      ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F)) =
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits n E F
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_rad_finrank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_symp_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_symp_rank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_symp_rank (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F) -
      Module.finrank (ZMod 2)
        ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.sympRad
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F)) =
    2 * ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits n E F
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_symp_rank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim_eq

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim_eq (n : ℕ) (E : Finset (Fin (n + 1)))
  (F : Finset (Fin n)) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim n E F =
    2 ^ ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits n E F *
      2 ^ ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits n E F
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim_eq

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks : (k : ℕ) → Finset (Fin (k + 1)) :=
fun (k : ℕ) => {m : Fin (k + 1) | 0 < (↑m : ℕ) ∧ (↑m : ℕ) < k}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub : (k : ℕ) → Submodule (ZMod 2) (Fin k → ZMod 2) :=
fun (k : ℕ) => { carrier := {v : Fin k → ZMod 2 | ∑ i : Fin k, v i = 0}, add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_add_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_add_self

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_add_self (x : ZMod 2) : x + x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_add_self

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_eq_zero_or_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_eq_zero_or_one

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zmod2_eq_zero_or_one

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub_finrank

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub_finrank {k : ℕ} (hk : 1 ≤ k) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub k) = k - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub_finrank

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace_internalChecks_eq_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace_internalChecks_eq_even

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace_internalChecks_eq_even (k : ℕ) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace k
      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) =
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.evenSub k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace_internalChecks_eq_even

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.anchored_interval_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.anchored_interval_memory

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.anchored_interval_memory {k : ℕ} (hk : 1 ≤ k)
  (E : Finset (Fin (k + 1))) (F : Finset (Fin k))
  (hInt : ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k ⊆ E) (hAnch : ⟨0, ⋯⟩ ∈ E ∨ ⟨k, ⋯⟩ ∈ E) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.zSpace k E = ⊤ ∧
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank k E = k ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank k E F = F.card ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits k E F = F.card ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits k E F = k - F.card ∧
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim k E F = 2 ^ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.anchored_interval_memory

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_interval_ker_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_interval_ker_const

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_interval_ker_const {k : ℕ} (hk : 1 ≤ k)
  (F : Finset (Fin k)) (u : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace k F))
  (hu :
    u ∈
      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap k
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) F).ker)
  (j : Fin k) : (↑u : Fin k → ZMod 2) j = (↑u : Fin k → ZMod 2) ⟨0, hk⟩
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_interval_ker_const

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_full_flips_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_full_flips_memory

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_full_flips_memory {k : ℕ} (hk : 1 ≤ k) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank k
        (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) =
      k - 1 ∧
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank k
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ =
        k - 1 ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits k
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ =
          k - 1 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits k
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ =
            1 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim k
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ =
              2 ^ k ∧
            ∃ (c : ↥(ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.xSpace k Finset.univ)),
              ((↑c : Fin k → ZMod 2) = fun (x : Fin k) => 1) ∧
                c ∈
                    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap k
                        (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ).ker ∧
                  ∀
                    u ∈
                      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incMap k
                          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) Finset.univ).ker,
                    u = 0 ∨ u = c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_full_flips_memory

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_partial_flips_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_partial_flips_memory

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_partial_flips_memory {k : ℕ} (hk : 1 ≤ k)
  (F : Finset (Fin k)) (hF : F ≠ Finset.univ) :
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank k
        (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) =
      k - 1 ∧
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank k
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) F =
        F.card ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits k
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) F =
          F.card ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits k
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) F =
            k - F.card - 1 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim k
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks k) F =
            2 ^ (k - 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.unanchored_partial_flips_memory

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE : {n m : ℕ} →
  m ≤ n → Finset (Fin (n + 1)) → Finset (Fin (m + 1)) :=
fun {n m : ℕ} (hm : m ≤ n) (E : Finset (Fin (n + 1))) => {k : Fin (m + 1) | ⟨(↑k : ℕ), ⋯⟩ ∈ E}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE : {n m : ℕ} →
  m ≤ n → Finset (Fin (n + 1)) → Finset (Fin (n - m + 1)) :=
fun {n m : ℕ} (hm : m ≤ n) (E : Finset (Fin (n + 1))) => {k : Fin (n - m + 1) | ⟨m + (↑k : ℕ), ⋯⟩ ∈ E}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF : {n m : ℕ} →
  m ≤ n → Finset (Fin n) → Finset (Fin m) :=
fun {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) => {j : Fin m | ⟨(↑j : ℕ), ⋯⟩ ∈ F}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF : {n m : ℕ} →
  m ≤ n → Finset (Fin n) → Finset (Fin (n - m)) :=
fun {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) => {j : Fin (n - m) | ⟨m + (↑j : ℕ), ⋯⟩ ∈ F}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.card_split_F' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.card_split_F

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.card_split_F {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) :
  F.card =
    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF hm F).card +
      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF hm F).card
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.card_split_F

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.split_additivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.split_additivity

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.split_additivity {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < n)
  (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) (hcut : ⟨m, ⋯⟩ ∉ E) :
  have hm := ⋯;
  ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank n E =
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank m
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE hm E) +
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.checkRank (n - m)
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE hm E) ∧
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank n E F =
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank m
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE hm E)
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF hm F) +
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.incRank (n - m)
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE hm E)
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF hm F) ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits n E F =
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits m
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE hm E)
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF hm F) +
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits (n - m)
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE hm E)
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF hm F) ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits n E F =
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits m
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE hm E)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF hm F) +
              ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits (n - m)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE hm E)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF hm F) ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim n E F =
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim m
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftE hm E)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictLeftF hm F) *
              ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim (n - m)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightE hm E)
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictRightF hm F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.split_additivity

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.boundary_anchoring_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.boundary_anchoring_transition

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.boundary_anchoring_transition {n : ℕ} (hn : 1 ≤ n) :
  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits n
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n) Finset.univ =
        n - 1 ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits n
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n) Finset.univ =
          1 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim n
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n) Finset.univ =
          2 ^ n) ∧
    ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits n
          (insert ⟨0, ⋯⟩ (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n)) Finset.univ =
        n ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits n
            (insert ⟨0, ⋯⟩ (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n)) Finset.univ =
          0 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim n
            (insert ⟨0, ⋯⟩ (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks n)) Finset.univ =
          2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.boundary_anchoring_transition

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWord : {n : ℕ} →
  Finset (Fin n) → (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
fun {n : ℕ} (S : Finset (Fin n)) (w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) =>
  (fun (j : Fin n) => if j ∈ S then w.1 j else 0, fun (j : Fin n) => if j ∈ S then w.2 j else 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWord

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWordLinear : {n : ℕ} →
  Finset (Fin n) → (Fin n → ZMod 2) × (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
fun {n : ℕ} (S : Finset (Fin n)) =>
  { toFun := ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWord S, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWordLinear

/--
info: def ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.projWordSpace : {n : ℕ} →
  Finset (Fin n) →
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →
      Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
fun {n : ℕ} (S : Finset (Fin n)) (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) =>
  Submodule.map (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.restrictWordLinear S) W
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.projWordSpace

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_le_split_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_le_split_children

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_le_split_children {n : ℕ} (E : Finset (Fin (n + 1)))
  (F SL SR : Finset (Fin n)) (hdisj : Disjoint SL SR) (hcov : SL ∪ SR = Finset.univ)
  (w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
  w ∈ ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F →
    ∃
      wL ∈
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.projWordSpace SL
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F),
      ∃
        wR ∈
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.projWordSpace SR
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace n E F),
        w = wL + wR
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.wordSpace_le_split_children

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_table

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_table :
  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3 ∅ ∅ = 0 ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3 ∅ ∅ = 0 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3 ∅ ∅ = 1) ∧
    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3 {1} ∅ = 0 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3 {1} ∅ = 1 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3 {1} ∅ = 2) ∧
      (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) ∅ =
            0 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) ∅ =
              2 ∧
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3
                (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) ∅ =
              4) ∧
        (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3 ∅ Finset.univ = 0 ∧
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3 ∅ Finset.univ = 3 ∧
              ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3 ∅ Finset.univ = 8) ∧
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3
                  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
                2 ∧
              ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3
                    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
                  1 ∧
                ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3
                    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
                  8) ∧
            ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3
                  (insert 0 (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3)) Finset.univ =
                3 ∧
              ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3
                    (insert 0 (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3)) Finset.univ =
                  0 ∧
                ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3
                    (insert 0 (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3)) Finset.univ =
                  8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_table

/--
info: 'ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_tree

/--
info: ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_tree :
  (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 1
          (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 1) Finset.univ =
        0 ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 1
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 1) Finset.univ =
          1 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 1
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 1) Finset.univ =
          2) ∧
    (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 2
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 2) Finset.univ =
          1 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 2
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 2) Finset.univ =
            1 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 2
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 2) Finset.univ =
            4) ∧
      ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minQubits 3
            (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
          2 ∧
        ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minClassicalBits 3
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
            1 ∧
          ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.minCarrierDim 3
              (ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.internalChecks 3) Finset.univ =
            8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory.eight_majorana_tree
