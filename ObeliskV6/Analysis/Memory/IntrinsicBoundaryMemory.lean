import Mathlib
import Obelisk.Primitives
import Obelisk.ExteriorField
import Obelisk.SharedPorts
import Obelisk.Readings.Pairing.PairingIsing
import ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence

/-!
# Memory — Intrinsic Boundary-Anchoring and Geometric Memory Law

Mathlib (`ObeliskV6.Analysis.Memory`). Derives the all-`n` physical quantum-memory and
classical-sector law directly from `Obelisk.ExteriorField.Wired` and
`Obelisk.Readings.Pairing.PairingIsing`, without any external Hamiltonian, distance, or
temperature.

## Main results
1. `isingIncidence_eq_one_iff_wired`, `isingIncidence_eq_one_iff_anticomm`:
   The binary incidence matrix `B_{k, j}` between parity checks `k : Fin (n + 1)` and flips
   `j : Fin n` emerges directly from `Obelisk.ExteriorField.Wired` on chain ports, and coincides
   with anticommutation in `Obelisk.Readings.Pairing.PairingIsing`.
2. `wordSpace_finrank`, `wordSpace_rad_finrank`, `wordSpace_symp_rank`, `minCarrierDim_eq`:
   For arbitrary `n`, permitted checks `E : Finset (Fin (n + 1))`, and permitted flips
   `F : Finset (Fin n)`, the symplectic radical of the generated Pauli word space has dimension
   `c_min = a + b - 2 * r` and symplectic rank `2 * r` (`q_min = r`, `d_min = 2 ^ (a + b - r)`).
3. `anchored_interval_memory`, `unanchored_full_flips_memory`, `unanchored_partial_flips_memory`:
   Exact all-`n` geometric component-counting law for anchored (`q = f, c = k - f`) and
   unanchored (`(k - 1, 1)` when all flips are permitted, `(f, k - f - 1)` otherwise) intervals.
4. `split_additivity`:
   For every `n`, every `1 ≤ m < n` with `⟨m, _⟩ ∉ E` splits `checkRank`, `incRank`, `minQubits`,
   and `minClassicalBits` additively and `minCarrierDim` multiplicatively.
5. `boundary_anchoring_transition`:
   For every `n ≥ 1`, opening a single boundary check converts `(n - 1)` qubits + `1` classical
   bit (`∏ X_i`) into `n` qubits + `0` classical bits at constant carrier dimension `2 ^ n`.
6. `wordSpace_le_split_children`, `eight_majorana_table`, `eight_majorana_tree`:
   All-`n` aggregation-tree inclusion `A_parent ⊆ A_L ⊗ A_R` and exact `n = 3` (8-Majorana)
   instantiation.
-/

namespace ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory

open BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma finrank_prod_zmod2 {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    [Module.Finite (ZMod 2) N] :
    Module.finrank (ZMod 2) (M × N) = Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) N :=
  Module.finrank_prod

/-! ## 1. Incidence Matrix from `Obelisk.ExteriorField.Wired` & `PairingIsing` -/

def isingIncidence (n : ℕ) (k : Fin (n + 1)) (j : Fin n) : ZMod 2 :=
  if k.val = j.val ∨ k.val = j.val + 1 then 1 else 0

def chainPort (m : ℕ) : Obelisk.ExteriorField.Port Rat := ⟨1, (m : Rat)⟩

def flipExcitation {n : ℕ} (j : Fin n) : Obelisk.ExteriorField.Excitation Rat :=
  ⟨chainPort j.val, chainPort (j.val + 1)⟩

theorem isingIncidence_eq_one_iff_wired {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    isingIncidence n k j = 1 ↔ Obelisk.ExteriorField.Wired (flipExcitation j) (chainPort k.val) := by
  simp only [isingIncidence, Obelisk.ExteriorField.Wired, Obelisk.ExteriorField.form,
    Obelisk.ExteriorField.bracket, flipExcitation, chainPort]
  constructor
  · intro h
    split_ifs at h with hk
    · rcases hk with hk | hk
      · rw [hk]; ring
      · rw [hk]; push_cast; ring
    · exact absurd h (by decide)
  · intro h
    have hmul : ((k.val : Rat) - (j.val : Rat)) * ((k.val : Rat) - ((j.val + 1 : ℕ) : Rat)) = 0 := by
      simpa [mul_one, one_mul] using h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have hk : k.val = j.val := by exact_mod_cast sub_eq_zero.mp h1
      simp [hk]
    · have hk : k.val = j.val + 1 := by exact_mod_cast sub_eq_zero.mp h2
      simp [hk]

theorem isingIncidence_eq_one_iff_anticomm {n : ℕ} (k : Fin (n + 1)) (j : Fin n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
    (isingIncidence n k j = 1 →
      Obelisk.Readings.Pairing.PairingIsing.bondSign k
        (Obelisk.Readings.Pairing.PairingIsing.flip j x) =
        -(Obelisk.Readings.Pairing.PairingIsing.bondSign k x)) ∧
    (isingIncidence n k j = 0 →
      Obelisk.Readings.Pairing.PairingIsing.bondSign k
        (Obelisk.Readings.Pairing.PairingIsing.flip j x) =
        Obelisk.Readings.Pairing.PairingIsing.bondSign k x) := by
  rw [Obelisk.Readings.Pairing.PairingIsing.bondSign_flip j k x]
  simp only [isingIncidence, Obelisk.Readings.Pairing.PairingIsing.Incident]
  constructor
  · intro h
    split_ifs at h with hk
    · have hi : j.val = k.val ∨ j.val + 1 = k.val := by omega
      simp [hi]
    · exact absurd h (by decide)
  · intro h
    split_ifs at h with hk
    · exact absurd h (by decide)
    · have hi : ¬ (j.val = k.val ∨ j.val + 1 = k.val) := by omega
      simp [hi]

/-! ## 2. Product-Factored Symplectic Rank & Memory Formula (All `n`) -/

def xSpace (n : ℕ) (F : Finset (Fin n)) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { u | ∀ j : Fin n, j ∉ F → u j = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  smul_mem' c _ ha j hj := by simp [ha j hj]

def zSpace (n : ℕ) (E : Finset (Fin (n + 1))) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) ((fun k : Fin (n + 1) => isingIncidence n k) '' (E : Set (Fin (n + 1))))

noncomputable def checkRank (n : ℕ) (E : Finset (Fin (n + 1))) : ℕ :=
  Module.finrank (ZMod 2) (zSpace n E)

def wordSpace (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  (xSpace n F).prod (zSpace n E)

def xSpaceEquiv (n : ℕ) (F : Finset (Fin n)) :
    xSpace n F ≃ₗ[ZMod 2] (F → ZMod 2) where
  toFun u j := u.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun j => if h : j ∈ F then f ⟨j, h⟩ else 0, fun j hj => by simp [hj]⟩
  left_inv u := by
    ext j
    by_cases h : j ∈ F
    · simp [h]
    · simp [h, u.2 j h]
  right_inv f := by
    ext ⟨j, hj⟩
    simp [hj]

theorem xSpace_finrank (n : ℕ) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (xSpace n F) = F.card := by
  rw [(xSpaceEquiv n F).finrank_eq]
  simp

theorem wordSpace_finrank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (wordSpace n E F) = F.card + checkRank n E := by
  let eProd : wordSpace n E F ≃ₗ[ZMod 2] xSpace n F × zSpace n E :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun pq => ⟨(pq.1.1, pq.2.1), ⟨pq.1.2, pq.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eProd.finrank_eq, Module.finrank_prod, xSpace_finrank, checkRank]

def pauliSymp {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  ∑ j : Fin n, (p.1 j * q.2 j + p.2 j * q.1 j)

def sympRad {n : ℕ} (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Submodule (ZMod 2) W where
  carrier := { p : W | ∀ q : W, pauliSymp p.1 q.1 = 0 }
  zero_mem' q := by simp [pauliSymp]
  add_mem' ha hb q := by
    have h := congrArg₂ (· + ·) (ha q) (hb q)
    simpa [pauliSymp, add_mul, Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm] using h
  smul_mem' c _ ha q := by
    have h := congrArg (c * ·) (ha q)
    simpa [pauliSymp, Finset.mul_sum, mul_add, mul_assoc] using h

def incMap (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    xSpace n F →ₗ[ZMod 2] Module.Dual (ZMod 2) (zSpace n E) where
  toFun u :=
    { toFun := fun v => ∑ j : Fin n, u.1 j * v.1 j
      map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_left_comm] }
  map_add' u₁ u₂ := by ext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext v; simp [Finset.mul_sum, mul_assoc]

def zToXMap (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    zSpace n E →ₗ[ZMod 2] Module.Dual (ZMod 2) (xSpace n F) where
  toFun v :=
    { toFun := fun u => ∑ j : Fin n, u.1 j * v.1 j
      map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.mul_sum, mul_assoc] }
  map_add' v₁ v₂ := by ext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext u; simp [Finset.mul_sum, mul_left_comm]

noncomputable def incRank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (incMap n E F))

theorem rank_zToXMap_eq_incRank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (LinearMap.range (zToXMap n E F)) = incRank n E F := by
  let eZ := Module.evalEquiv (ZMod 2) (zSpace n E)
  have hcomp : zToXMap n E F = (incMap n E F).dualMap.comp eZ.toLinearMap := by
    ext v u
    rfl
  rw [hcomp, LinearMap.range_comp, eZ.range, Submodule.map_top]
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range]
  rfl

theorem sympRad_eq_prod (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (sympRad (wordSpace n E F)) =
      Module.finrank (ZMod 2) (LinearMap.ker (incMap n E F)) +
      Module.finrank (ZMod 2) (LinearMap.ker (zToXMap n E F)) := by
  let eProd : wordSpace n E F ≃ₗ[ZMod 2] xSpace n F × zSpace n E :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun pq => ⟨(pq.1.1, pq.2.1), ⟨pq.1.2, pq.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRad : sympRad (wordSpace n E F) ≃ₗ[ZMod 2]
      (LinearMap.ker (incMap n E F) × LinearMap.ker (zToXMap n E F)) :=
    { toFun := fun p =>
        (⟨⟨p.1.1.1, p.1.2.1⟩, by
          rw [LinearMap.mem_ker]
          ext v
          have h := p.2 ⟨(0, v.1), ⟨Submodule.zero_mem _, v.2⟩⟩
          simpa [pauliSymp, incMap] using h⟩,
         ⟨⟨p.1.1.2, p.1.2.2⟩, by
          rw [LinearMap.mem_ker]
          ext u
          have h := p.2 ⟨(u.1, 0), ⟨u.2, Submodule.zero_mem _⟩⟩
          simpa [pauliSymp, zToXMap, mul_comm] using h⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun pq =>
        ⟨⟨(pq.1.1.1, pq.2.1.1), ⟨pq.1.1.2, pq.2.1.2⟩⟩, fun q => by
          have h1 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace n E) => f ⟨q.1.2, q.2.2⟩) pq.1.2
          have h2 := congrArg (fun f : Module.Dual (ZMod 2) (xSpace n F) => f ⟨q.1.1, q.2.1⟩) pq.2.2
          simp only [incMap, zToXMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
          simp only [pauliSymp, Finset.sum_add_distrib]
          rw [h1, zero_add]
          simpa [mul_comm] using h2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eRad.finrank_eq]
  exact finrank_prod_zmod2 (M := LinearMap.ker (incMap n E F)) (N := LinearMap.ker (zToXMap n E F))

noncomputable def minQubits (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) : ℕ :=
  incRank n E F

noncomputable def minClassicalBits (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) : ℕ :=
  F.card + checkRank n E - 2 * incRank n E F

noncomputable def minCarrierDim (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) : ℕ :=
  2 ^ (F.card + checkRank n E - incRank n E F)

theorem incRank_le_card (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    incRank n E F ≤ F.card := by
  have h := LinearMap.finrank_range_add_finrank_ker (incMap n E F)
  rw [xSpace_finrank] at h
  unfold incRank
  omega

theorem incRank_le_checkRank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    incRank n E F ≤ checkRank n E := by
  have h := LinearMap.finrank_range_add_finrank_ker (zToXMap n E F)
  rw [rank_zToXMap_eq_incRank] at h
  unfold checkRank
  omega

theorem wordSpace_rad_finrank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (sympRad (wordSpace n E F)) = minClassicalBits n E F := by
  rw [sympRad_eq_prod]
  have hx := LinearMap.finrank_range_add_finrank_ker (incMap n E F)
  have hz := LinearMap.finrank_range_add_finrank_ker (zToXMap n E F)
  rw [xSpace_finrank] at hx
  rw [rank_zToXMap_eq_incRank] at hz
  have h1 : incRank n E F ≤ F.card := incRank_le_card n E F
  have h2 : incRank n E F ≤ checkRank n E := incRank_le_checkRank n E F
  unfold minClassicalBits checkRank incRank at *
  omega

theorem wordSpace_symp_rank (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    Module.finrank (ZMod 2) (wordSpace n E F) -
      Module.finrank (ZMod 2) (sympRad (wordSpace n E F)) = 2 * minQubits n E F := by
  rw [wordSpace_finrank, wordSpace_rad_finrank, minClassicalBits, minQubits]
  have h1 := incRank_le_card n E F
  have h2 := incRank_le_checkRank n E F
  omega

theorem minCarrierDim_eq (n : ℕ) (E : Finset (Fin (n + 1))) (F : Finset (Fin n)) :
    minCarrierDim n E F = 2 ^ minClassicalBits n E F * 2 ^ minQubits n E F := by
  rw [minCarrierDim, minClassicalBits, minQubits, ← pow_add]
  congr 1
  have h1 := incRank_le_card n E F
  have h2 := incRank_le_checkRank n E F
  omega

/-! ## 3. All-`n` Geometric Component-Counting Law & Split Additivity -/

def internalChecks (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun m : Fin (k + 1) => 0 < m.val ∧ m.val < k)

def evenSub (k : ℕ) : Submodule (ZMod 2) (Fin k → ZMod 2) where
  carrier := { v | ∑ i : Fin k, v i = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin k, (a i + b i) = 0
    rw [Finset.sum_add_distrib]
    change ∑ i, a i = 0 at ha
    change ∑ i, b i = 0 at hb
    rw [ha, hb, add_zero]
  smul_mem' c a ha := by
    change ∑ i : Fin k, c * a i = 0
    rw [← Finset.mul_sum]
    change ∑ i, a i = 0 at ha
    rw [ha, mul_zero]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem evenSub_finrank {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (evenSub k) = k - 1 := by
  let sumMap : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ i : Fin k, v i
      map_add' := fun a b => Finset.sum_add_distrib
      map_smul' := fun c a => by simp [← Finset.mul_sum] }
  have hker : LinearMap.ker sumMap = evenSub k := by
    ext v; rfl
  have hsurj : Function.Surjective sumMap := by
    intro y
    refine ⟨fun i => if i.val = 0 then y else 0, ?_⟩
    change (∑ i : Fin k, if i.val = 0 then y else 0) = y
    rw [Finset.sum_eq_single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [hne]
    · simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hk]
  have hrank := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun] at hrank
  have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  omega

theorem zSpace_internalChecks_eq_even (k : ℕ) :
    zSpace k (internalChecks k) = evenSub k := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨m, hm, rfl⟩
    simp only [Finset.mem_coe, internalChecks, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    change (∑ j : Fin k, isingIncidence k m j) = 0
    have hm1 : m.val - 1 < k := by omega
    have hm2 : m.val < k := hm.2
    have hsplit : ∀ j : Fin k, isingIncidence k m j =
        (if j = ⟨m.val - 1, hm1⟩ then (1 : ZMod 2) else 0) +
        (if j = ⟨m.val, hm2⟩ then (1 : ZMod 2) else 0) := by
      intro j
      simp only [isingIncidence]
      by_cases h1 : j = ⟨m.val - 1, hm1⟩ <;> by_cases h2 : j = ⟨m.val, hm2⟩
      · exfalso; have hmv := hm.1; have heq := congrArg Fin.val (h1.symm.trans h2); dsimp at heq; omega
      · have hjv : j.val = m.val - 1 := congrArg Fin.val h1
        have hmv := hm.1
        rw [if_pos (Or.inr (by omega)), if_pos h1, if_neg h2, add_zero]
      · have hjv : j.val = m.val := congrArg Fin.val h2
        rw [if_pos (Or.inl hjv.symm), if_neg h1, if_pos h2, zero_add]
      · have hjv1 : m.val ≠ j.val := fun h => h2 (Fin.ext h.symm)
        have hjv2 : m.val ≠ j.val + 1 := fun h => h1 (Fin.ext (by dsimp; have := hm.1; omega))
        rw [if_neg (by tauto), if_neg h1, if_neg h2, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact zmod2_add_self 1
  · intro v hv
    by_cases hk0 : k = 0
    · subst hk0
      have hv0 : v = 0 := by ext i; exact Fin.elim0 i
      rw [hv0]; exact Submodule.zero_mem _
    let pref : Fin k → ZMod 2 := fun i => ∑ j : Fin k, if j.val ≤ i.val then v j else 0
    have hv_sum : (∑ j : Fin k, v j) = 0 := hv
    have hpref_last : pref ⟨k - 1, by omega⟩ = 0 := by
      simp only [pref]
      have hle : ∀ j : Fin k, j.val ≤ (⟨k - 1, by omega⟩ : Fin k).val := fun j => by dsimp; omega
      simpa [hle] using hv_sum
    have hrecon : v = ∑ i : Fin (k - 1),
        pref ⟨i.val, by omega⟩ • isingIncidence k ⟨i.val + 1, by omega⟩ := by
      ext j
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin (k - 1),
          (pref ⟨i.val, by omega⟩ • isingIncidence k ⟨i.val + 1, by omega⟩) j =
            if i.val = j.val ∨ i.val + 1 = j.val then pref ⟨i.val, by omega⟩ else 0 := by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, isingIncidence]
        split_ifs with hA hB hB
        · simp
        · omega
        · omega
        · simp
      simp_rw [hterm]
      by_cases hj0 : j.val = 0
      · have hj_fin : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_fin]
        by_cases hk1 : k = 1
        · subst hk1
          have h0 : pref ⟨0, by omega⟩ = 0 := hpref_last
          have hv0 : v ⟨0, by omega⟩ = 0 := by simpa [pref] using h0
          exact hv0
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [if_pos (Or.inl rfl)]
            simp only [pref]
            have hle0 : ∀ x : Fin k, (if x.val ≤ 0 then v x else 0) = if x = ⟨0, by omega⟩ then v x else 0 := by
              intro x
              by_cases hx0 : x = ⟨0, by omega⟩
              · rw [hx0]; simp
              · have hxne : ¬ x.val ≤ 0 := fun h => hx0 (Fin.ext (by omega))
                rw [if_neg hxne, if_neg hx0]
            simp_rw [hle0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          · intro i _ hi
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            rw [if_neg (by omega)]
          · simp [show 0 < k - 1 from by omega]
      · by_cases hjk : j.val = k - 1
        · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · rw [if_pos (Or.inr (by dsimp; omega))]
            have hdiff : pref ⟨j.val - 1, by omega⟩ = pref ⟨k - 1, by omega⟩ + v j := by
              simp only [pref]
              have hsp : ∀ x : Fin k, (if x.val ≤ k - 1 then v x else 0) =
                  (if x.val ≤ j.val - 1 then v x else 0) + (if x = j then v x else 0) := by
                intro x
                have hxle : x.val ≤ k - 1 := by omega
                by_cases hxj : x = j
                · rw [if_pos hxle, hxj, if_neg (by omega), if_pos rfl, zero_add]
                · have hxne : x.val ≠ j.val := fun h => hxj (Fin.ext h)
                  have hlt : x.val ≤ j.val - 1 := by omega
                  rw [if_pos hxle, if_pos hlt, if_neg hxj, add_zero]
              simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              have hv0 : ∑ x : Fin k, (if x.val ≤ j.val - 1 then v x else 0) = pref ⟨j.val - 1, by omega⟩ := rfl
              rw [add_assoc, zmod2_add_self, add_zero]
            rw [hdiff, hpref_last, zero_add]
          · intro i _ hi
            have hine : ¬ (i.val = j.val ∨ i.val + 1 = j.val) := by
              intro h; rcases h with h | h
              · omega
              · exact hi (Fin.ext (by dsimp; omega))
            rw [if_neg hine]
          · simp [show j.val - 1 < k - 1 from by omega]
        · have hj1 : j.val - 1 < k - 1 := by omega
          have hj2 : j.val < k - 1 := by omega
          have hpair : ∀ i : Fin (k - 1),
              (if i.val = j.val ∨ i.val + 1 = j.val then pref ⟨i.val, by omega⟩ else 0) =
              (if i = ⟨j.val - 1, hj1⟩ then pref ⟨j.val - 1, by omega⟩ else 0) +
              (if i = ⟨j.val, hj2⟩ then pref ⟨j.val, by omega⟩ else 0) := by
            intro i
            by_cases h1 : i = ⟨j.val - 1, hj1⟩ <;> by_cases h2 : i = ⟨j.val, hj2⟩
            · exfalso; have heq := congrArg Fin.val (h1.symm.trans h2); dsimp at heq; omega
            · have hiv : i.val = j.val - 1 := congrArg Fin.val h1
              rw [if_pos (Or.inr (by omega)), if_pos h1, if_neg h2, add_zero]
              congr 1; exact Fin.ext hiv
            · have hiv : i.val = j.val := congrArg Fin.val h2
              rw [if_pos (Or.inl hiv), if_neg h1, if_pos h2, zero_add]
              congr 1; exact Fin.ext hiv
            · have hine : ¬ (i.val = j.val ∨ i.val + 1 = j.val) := by
                intro h; rcases h with h | h
                · exact h2 (Fin.ext h)
                · exact h1 (Fin.ext (by dsimp; omega))
              rw [if_neg hine, if_neg h1, if_neg h2, add_zero]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp only [pref]
          have hsp : ∀ x : Fin k, (if x.val ≤ j.val then v x else 0) =
              (if x.val ≤ j.val - 1 then v x else 0) + (if x = j then v x else 0) := by
            intro x
            by_cases hxj : x = j
            · rw [hxj, if_pos (le_refl _), if_neg (by omega), if_pos rfl, zero_add]
            · have hxne : x.val ≠ j.val := fun h => hxj (Fin.ext h)
              by_cases hlt : x.val ≤ j.val - 1
              · have hlt2 : x.val ≤ j.val := by omega
                rw [if_pos hlt2, if_pos hlt, if_neg hxj, add_zero]
              · have hgt2 : ¬ x.val ≤ j.val := by omega
                rw [if_neg hgt2, if_neg hlt, if_neg hxj, add_zero]
          simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hrecon]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨i.val + 1, by omega⟩, ?_, rfl⟩
    simp [internalChecks]
    exact ⟨Nat.zero_lt_succ i.val, by omega⟩

theorem anchored_interval_memory {k : ℕ} (hk : 1 ≤ k) (E : Finset (Fin (k + 1)))
    (F : Finset (Fin k)) (hInt : internalChecks k ⊆ E)
    (hAnch : (⟨0, by omega⟩ : Fin (k + 1)) ∈ E ∨ (⟨k, by omega⟩ : Fin (k + 1)) ∈ E) :
    zSpace k E = ⊤ ∧ checkRank k E = k ∧ incRank k E F = F.card ∧
      minQubits k E F = F.card ∧ minClassicalBits k E F = k - F.card ∧
      minCarrierDim k E F = 2 ^ k := by
  have heven_le : evenSub k ≤ zSpace k E := by
    rw [← zSpace_internalChecks_eq_even]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hInt))
  have hz_top : zSpace k E = ⊤ := by
    have hgt : evenSub k < zSpace k E := by
      refine lt_of_le_of_ne heven_le ?_
      intro heq
      rcases hAnch with h0 | hkE
      · have hmem : isingIncidence k ⟨0, by omega⟩ ∈ evenSub k := by
          rw [heq]; exact Submodule.subset_span ⟨⟨0, by omega⟩, h0, rfl⟩
        have hsum : (∑ j : Fin k, isingIncidence k ⟨0, by omega⟩ j) = 0 := hmem
        have h1 : (∑ j : Fin k, isingIncidence k ⟨0, by omega⟩ j) = 1 := by
          rw [Finset.sum_eq_single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩]
          · simp [isingIncidence]
          · intro j _ hj
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [isingIncidence, hj0.symm]
          · simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hk]
        rw [h1] at hsum; exact absurd hsum (by decide)
      · have hmem : isingIncidence k ⟨k, by omega⟩ ∈ evenSub k := by
          rw [heq]; exact Submodule.subset_span ⟨⟨k, by omega⟩, hkE, rfl⟩
        have hsum : (∑ j : Fin k, isingIncidence k ⟨k, by omega⟩ j) = 0 := hmem
        have h1 : (∑ j : Fin k, isingIncidence k ⟨k, by omega⟩ j) = 1 := by
          rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
          · simp [isingIncidence]; omega
          · intro j _ hj
            have hne1 : k ≠ j.val := by omega
            have hne2 : k ≠ j.val + 1 := fun h => hj (Fin.ext (by dsimp; omega))
            simp [isingIncidence, hne1, hne2]
          · simp [show k - 1 < k from by omega]
        rw [h1] at hsum; exact absurd hsum (by decide)
    have hfin_gt : Module.finrank (ZMod 2) (evenSub k) < Module.finrank (ZMod 2) (zSpace k E) :=
      Submodule.finrank_strictMono hgt
    rw [evenSub_finrank hk] at hfin_gt
    have hle : Module.finrank (ZMod 2) (zSpace k E) ≤ k := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (zSpace k E)
    have htop_dim : Module.finrank (ZMod 2) (zSpace k E) = Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin k → ZMod 2)) := by
      rw [finrank_top, Module.finrank_fin_fun]; omega
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  have hcr : checkRank k E = k := by
    rw [checkRank, hz_top, finrank_top, Module.finrank_fin_fun]
  have hker : LinearMap.ker (incMap k E F) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    rw [Submodule.mem_bot]
    ext j
    have hv : (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) ∈ zSpace k E := by
      rw [hz_top]; trivial
    have h0 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace k E) =>
      f ⟨Pi.single j (1 : ZMod 2), hv⟩) hu
    simpa [incMap, Pi.single_apply] using h0
  have hir : incRank k E F = F.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (incMap k E F)
    rw [xSpace_finrank, hker, finrank_bot, add_zero] at h
    exact h
  have hcard_le : F.card ≤ k := by
    simpa using Finset.card_le_univ F
  refine ⟨hz_top, hcr, hir, hir, ?_, ?_⟩
  · unfold minClassicalBits; rw [hcr, hir]; omega
  · unfold minCarrierDim; rw [hcr, hir, show F.card + k - F.card = k from by omega]

theorem unanchored_interval_ker_const {k : ℕ} (hk : 1 ≤ k) (F : Finset (Fin k))
    (u : xSpace k F) (hu : u ∈ LinearMap.ker (incMap k (internalChecks k) F)) :
    ∀ j : Fin k, u.1 j = u.1 ⟨0, hk⟩ := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < k) → u.1 ⟨i + 1, by omega⟩ = u.1 ⟨i, by omega⟩ := by
    intro i hi
    have hm : isingIncidence k ⟨i + 1, by omega⟩ ∈ zSpace k (internalChecks k) := by
      apply Submodule.subset_span
      refine ⟨⟨i + 1, by omega⟩, ?_, rfl⟩
      simp [internalChecks, hi]
      exact Nat.zero_lt_succ i
    have h0 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace k (internalChecks k)) =>
      f ⟨isingIncidence k ⟨i + 1, by omega⟩, hm⟩) hu
    simp only [incMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hsum : (∑ j : Fin k, u.1 j * isingIncidence k ⟨i + 1, by omega⟩ j) =
        u.1 ⟨i, by omega⟩ + u.1 ⟨i + 1, by omega⟩ := by
      have hsp : ∀ j : Fin k, u.1 j * isingIncidence k ⟨i + 1, by omega⟩ j =
          (if j = ⟨i, by omega⟩ then u.1 ⟨i, by omega⟩ else 0) +
          (if j = ⟨i + 1, by omega⟩ then u.1 ⟨i + 1, by omega⟩ else 0) := by
        intro j
        simp only [isingIncidence]
        by_cases h1 : j = ⟨i, by omega⟩ <;> by_cases h2 : j = ⟨i + 1, by omega⟩
        · exfalso; have heq := congrArg Fin.val (h1.symm.trans h2); dsimp at heq; omega
        · have hjv : j.val = i := congrArg Fin.val h1
          rw [if_pos (Or.inr (by omega)), mul_one, if_pos h1, if_neg h2, add_zero, h1]
        · have hjv : j.val = i + 1 := congrArg Fin.val h2
          rw [if_pos (Or.inl (by omega)), mul_one, if_neg h1, if_pos h2, zero_add, h2]
        · have hjv1 : i + 1 ≠ j.val := fun h => h2 (Fin.ext h.symm)
          have hjv2 : i + 1 ≠ j.val + 1 := fun h => h1 (Fin.ext (by dsimp; omega))
          rw [if_neg (by tauto), mul_zero, if_neg h1, if_neg h2, add_zero]
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum] at h0
    exact (CharTwo.add_eq_zero.mp h0).symm
  intro ⟨jv, hjv⟩
  induction jv with
  | zero => rfl
  | succ m ih =>
    rw [hstep m hjv]
    exact ih (by omega)

theorem unanchored_full_flips_memory {k : ℕ} (hk : 1 ≤ k) :
    checkRank k (internalChecks k) = k - 1 ∧
    incRank k (internalChecks k) Finset.univ = k - 1 ∧
    minQubits k (internalChecks k) Finset.univ = k - 1 ∧
    minClassicalBits k (internalChecks k) Finset.univ = 1 ∧
    minCarrierDim k (internalChecks k) Finset.univ = 2 ^ k ∧
    (∃ c : xSpace k Finset.univ, c.1 = (fun _ => 1) ∧
      c ∈ LinearMap.ker (incMap k (internalChecks k) Finset.univ) ∧
      ∀ u ∈ LinearMap.ker (incMap k (internalChecks k) Finset.univ), u = 0 ∨ u = c) := by
  have hcr : checkRank k (internalChecks k) = k - 1 := by
    rw [checkRank, zSpace_internalChecks_eq_even, evenSub_finrank hk]
  let c : xSpace k Finset.univ := ⟨fun _ => 1, fun j hj => absurd (Finset.mem_univ j) hj⟩
  have hc_mem : c ∈ LinearMap.ker (incMap k (internalChecks k) Finset.univ) := by
    rw [LinearMap.mem_ker]
    ext ⟨v, hv⟩
    rw [zSpace_internalChecks_eq_even] at hv
    have hv_sum : (∑ j : Fin k, v j) = 0 := hv
    simpa [incMap, c] using hv_sum
  have hker_all : ∀ u ∈ LinearMap.ker (incMap k (internalChecks k) Finset.univ), u = 0 ∨ u = c := by
    intro u hu
    have hconst := unanchored_interval_ker_const hk Finset.univ u hu
    rcases zmod2_eq_zero_or_one (u.1 ⟨0, hk⟩) with h0 | h1
    · left; ext j; rw [hconst j, h0]; rfl
    · right; ext j; rw [hconst j, h1]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (incMap k (internalChecks k) Finset.univ)) = 1 := by
    let e1 : LinearMap.ker (incMap k (internalChecks k) Finset.univ) ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => u.1.1 ⟨0, hk⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun a => ⟨a • c, Submodule.smul_mem _ a hc_mem⟩
        left_inv := fun ⟨u, hu⟩ => by
          rcases hker_all u hu with rfl | rfl
          · ext j; simp
          · ext j; simp [c]
        right_inv := fun a => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [c] }
    rw [e1.finrank_eq, Module.finrank_self]
  have hir : incRank k (internalChecks k) Finset.univ = k - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (incMap k (internalChecks k) Finset.univ)
    rw [xSpace_finrank, Finset.card_univ, Fintype.card_fin, hker_dim] at h
    unfold incRank; omega
  refine ⟨hcr, hir, hir, ?_, ?_, ⟨c, rfl, hc_mem, hker_all⟩⟩
  · unfold minClassicalBits; rw [Finset.card_univ, Fintype.card_fin, hcr, hir]; omega
  · unfold minCarrierDim; rw [Finset.card_univ, Fintype.card_fin, hcr, hir]
    congr 1; omega

theorem unanchored_partial_flips_memory {k : ℕ} (hk : 1 ≤ k) (F : Finset (Fin k))
    (hF : F ≠ Finset.univ) :
    checkRank k (internalChecks k) = k - 1 ∧
    incRank k (internalChecks k) F = F.card ∧
    minQubits k (internalChecks k) F = F.card ∧
    minClassicalBits k (internalChecks k) F = k - F.card - 1 ∧
    minCarrierDim k (internalChecks k) F = 2 ^ (k - 1) := by
  have hcr : checkRank k (internalChecks k) = k - 1 := by
    rw [checkRank, zSpace_internalChecks_eq_even, evenSub_finrank hk]
  have hex : ∃ j₀ : Fin k, j₀ ∉ F := by
    by_contra hall
    push_neg at hall
    apply hF
    exact Finset.eq_univ_iff_forall.mpr hall
  rcases hex with ⟨j₀, hj₀⟩
  have hker : LinearMap.ker (incMap k (internalChecks k) F) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    have hconst := unanchored_interval_ker_const hk F u hu
    have hu0 : u.1 j₀ = 0 := u.2 j₀ hj₀
    ext j
    rw [hconst j, ← hconst j₀, hu0]; rfl
  have hir : incRank k (internalChecks k) F = F.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (incMap k (internalChecks k) F)
    rw [xSpace_finrank, hker, finrank_bot, add_zero] at h
    unfold incRank; omega
  have hcard_lt : F.card < k := by
    have hss : F ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hF
    simpa using Finset.card_lt_card hss
  refine ⟨hcr, hir, hir, ?_, ?_⟩
  · unfold minClassicalBits; rw [hcr, hir]; omega
  · unfold minCarrierDim; rw [hcr, hir, show F.card + (k - 1) - F.card = k - 1 from by omega]

/-! ## 4. Block-Diagonal Split Additivity & Boundary-Anchoring Transition -/

def restrictLeftE {n m : ℕ} (hm : m ≤ n) (E : Finset (Fin (n + 1))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun k : Fin (m + 1) => (⟨k.val, by omega⟩ : Fin (n + 1)) ∈ E)

def restrictRightE {n m : ℕ} (hm : m ≤ n) (E : Finset (Fin (n + 1))) : Finset (Fin (n - m + 1)) :=
  Finset.univ.filter (fun k : Fin (n - m + 1) => (⟨m + k.val, by omega⟩ : Fin (n + 1)) ∈ E)

def restrictLeftF {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => (⟨j.val, by omega⟩ : Fin n) ∈ F)

def restrictRightF {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) : Finset (Fin (n - m)) :=
  Finset.univ.filter (fun j : Fin (n - m) => (⟨m + j.val, by omega⟩ : Fin n) ∈ F)

lemma card_split_F {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n)) :
    F.card = (restrictLeftF hm F).card + (restrictRightF hm F).card := by
  let e : { j : Fin n // j ∈ F } ≃
      { j : Fin m // j ∈ restrictLeftF hm F } ⊕ { j : Fin (n - m) // j ∈ restrictRightF hm F } :=
    { toFun := fun ⟨j, hj⟩ =>
        if h : j.val < m then Sum.inl ⟨⟨j.val, h⟩, by simp [restrictLeftF, hj]⟩
        else Sum.inr ⟨⟨j.val - m, by omega⟩, by
          simp [restrictRightF, show m + (j.val - m) = j.val from by omega, hj]⟩
      invFun := fun s => match s with
        | Sum.inl ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, by simp [restrictLeftF] at hj; exact hj⟩
        | Sum.inr ⟨j, hj⟩ => ⟨⟨m + j.val, by omega⟩, by simp [restrictRightF] at hj; exact hj⟩
      left_inv := fun ⟨j, hj⟩ => by
        by_cases h : j.val < m
        · simp [h]
        · simp [h]; exact Fin.ext (by dsimp; omega)
      right_inv := fun s => by
        rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
        · simp [j.isLt]
        · simp [show ¬ m + j.val < m from by omega] }
  have h := Fintype.card_congr e
  simpa [Fintype.card_coe, Fintype.card_sum] using h

theorem split_additivity {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < n)
    (E : Finset (Fin (n + 1))) (F : Finset (Fin n))
    (hcut : (⟨m, by omega⟩ : Fin (n + 1)) ∉ E) :
    let hm : m ≤ n := by omega
    checkRank n E = checkRank m (restrictLeftE hm E) + checkRank (n - m) (restrictRightE hm E) ∧
    incRank n E F = incRank m (restrictLeftE hm E) (restrictLeftF hm F) +
      incRank (n - m) (restrictRightE hm E) (restrictRightF hm F) ∧
    minQubits n E F = minQubits m (restrictLeftE hm E) (restrictLeftF hm F) +
      minQubits (n - m) (restrictRightE hm E) (restrictRightF hm F) ∧
    minClassicalBits n E F = minClassicalBits m (restrictLeftE hm E) (restrictLeftF hm F) +
      minClassicalBits (n - m) (restrictRightE hm E) (restrictRightF hm F) ∧
    minCarrierDim n E F = minCarrierDim m (restrictLeftE hm E) (restrictLeftF hm F) *
      minCarrierDim (n - m) (restrictRightE hm E) (restrictRightF hm F) := by
  intro hm
  let EL := restrictLeftE hm E
  let ER := restrictRightE hm E
  let FL := restrictLeftF hm F
  let FR := restrictRightF hm F
  let joinV : (Fin m → ZMod 2) × (Fin (n - m) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun pq j => if h : j.val < m then pq.1 ⟨j.val, h⟩ else pq.2 ⟨j.val - m, by omega⟩
      map_add' := fun a b => by ext j; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c a => by ext j; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl }
  let splitV : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) × (Fin (n - m) → ZMod 2) :=
    { toFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun i => v ⟨m + i.val, by omega⟩)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hsplit_join : ∀ pq, splitV (joinV pq) = pq := by
    rintro ⟨p, q⟩; ext i
    · simp [splitV, joinV, i.isLt]
    · simp [splitV, joinV, show ¬ m + i.val < m from by omega]
  have hjoin_split : ∀ v, joinV (splitV v) = v := by
    intro v; ext j
    by_cases h : j.val < m
    · simp [joinV, splitV, h]
    · simp [joinV, splitV, h, show m + (j.val - m) = j.val from by omega]
  have hz_mem : ∀ v, v ∈ zSpace n E ↔ (splitV v).1 ∈ zSpace m EL ∧ (splitV v).2 ∈ zSpace (n - m) ER := by
    have hgen_in : ∀ k ∈ E, (splitV (isingIncidence n k)).1 ∈ zSpace m EL ∧
        (splitV (isingIncidence n k)).2 ∈ zSpace (n - m) ER := by
      intro k hk
      have hkne : k.val ≠ m := fun h => hcut (by rwa [show (⟨m, by omega⟩ : Fin (n + 1)) = k from Fin.ext h.symm])
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hL : (splitV (isingIncidence n k)).1 = isingIncidence m ⟨k.val, by omega⟩ := by
          ext i; simp [splitV, isingIncidence]
        have hR : (splitV (isingIncidence n k)).2 = 0 := by
          ext i
          have h1 : k.val ≠ m + i.val := by omega
          have h2 : k.val ≠ m + i.val + 1 := by omega
          simp [splitV, isingIncidence, h1, h2]
        rw [hL, hR]
        refine ⟨Submodule.subset_span ⟨⟨k.val, by omega⟩, ?_, rfl⟩, Submodule.zero_mem _⟩
        simp [EL, restrictLeftE, hk]
      · have hL : (splitV (isingIncidence n k)).1 = 0 := by
          ext i
          have h1 : k.val ≠ i.val := by omega
          have h2 : k.val ≠ i.val + 1 := by omega
          simp [splitV, isingIncidence, h1, h2]
        have hR : (splitV (isingIncidence n k)).2 = isingIncidence (n - m) ⟨k.val - m, by omega⟩ := by
          ext i
          simp only [splitV, isingIncidence]
          by_cases h1 : k.val = m + i.val
          · have h1' : k.val - m = i.val := by omega
            simp [isingIncidence, h1, h1']
          · by_cases h2 : k.val = m + i.val + 1
            · have h2' : k.val - m = i.val + 1 := by omega
              simp [isingIncidence, h2]; omega
            · have h1' : k.val - m ≠ i.val := by omega
              have h2' : k.val - m ≠ i.val + 1 := by omega
              simp [isingIncidence, h1, h2, h1', h2']
        rw [hL, hR]
        refine ⟨Submodule.zero_mem _, Submodule.subset_span ⟨⟨k.val - m, by omega⟩, ?_, rfl⟩⟩
        simp [ER, restrictRightE, show m + (k.val - m) = k.val from by omega, hk]
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro v ⟨k, hk, rfl⟩; exact hgen_in k hk
      · simp
      · intro a b _ _ ha hb; exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      · intro c a _ ha; exact ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩
    · rintro ⟨hvL, hvR⟩
      rw [← hjoin_split v]
      have hjL : joinV ((splitV v).1, 0) ∈ zSpace n E := by
        have hmem : ∀ w ∈ zSpace m EL, joinV (w, 0) ∈ zSpace n E := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro w ⟨k, hk, rfl⟩
            simp only [EL, restrictLeftE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hk
            have heq : joinV (isingIncidence m k, 0) = isingIncidence n ⟨k.val, by omega⟩ := by
              ext j
              by_cases hj : j.val < m
              · simp [joinV, hj, isingIncidence]
              · have hklt : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
                have hkm : k.val ≠ m := fun h => hcut (by
                  have : (⟨k.val, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext h
                  rwa [← this])
                have hne1 : k.val ≠ j.val := by omega
                have hne2 : k.val ≠ j.val + 1 := by omega
                simp [joinV, hj, isingIncidence, hne1, hne2]
            rw [heq]
            exact Submodule.subset_span ⟨⟨k.val, by omega⟩, hk, rfl⟩
          · rw [show ((0 : Fin m → ZMod 2), (0 : Fin (n - m) → ZMod 2)) = 0 from rfl, map_zero]
            exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [show (a + b, (0 : Fin (n - m) → ZMod 2)) = (a, 0) + (b, 0) from by ext <;> simp]
            rw [map_add]; exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [show (c • a, (0 : Fin (n - m) → ZMod 2)) = c • (a, 0) from by ext <;> simp]
            rw [map_smul]; exact Submodule.smul_mem _ c ha
        exact hmem _ hvL
      have hjR : joinV (0, (splitV v).2) ∈ zSpace n E := by
        have hmem : ∀ w ∈ zSpace (n - m) ER, joinV (0, w) ∈ zSpace n E := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro w ⟨k, hk, rfl⟩
            simp only [ER, restrictRightE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hk
            have hkne : k.val ≠ 0 := by
              intro h0
              have : (⟨m, by omega⟩ : Fin (n + 1)) ∈ E := by
                simpa [h0] using hk
              exact hcut this
            have heq : joinV (0, isingIncidence (n - m) k) = isingIncidence n ⟨m + k.val, by omega⟩ := by
              ext j
              by_cases hj : j.val < m
              · have hne1 : m + k.val ≠ j.val := by omega
                have hne2 : m + k.val ≠ j.val + 1 := by omega
                simp [joinV, hj, isingIncidence, hne1, hne2]
              · simp [joinV, hj, isingIncidence]
                by_cases h1 : k.val = j.val - m
                · simp [h1, show m + (j.val - m) = j.val from by omega]
                · by_cases h2 : k.val = j.val - m + 1
                  · simp [h1, h2, show m + (j.val - m + 1) = j.val + 1 from by omega]
                  · simp [h1, h2, show m + k.val ≠ j.val from by omega,
                      show m + k.val ≠ j.val + 1 from by omega]
            rw [heq]
            exact Submodule.subset_span ⟨⟨m + k.val, by omega⟩, hk, rfl⟩
          · rw [show ((0 : Fin m → ZMod 2), (0 : Fin (n - m) → ZMod 2)) = 0 from rfl, map_zero]
            exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [show ((0 : Fin m → ZMod 2), a + b) = (0, a) + (0, b) from by ext <;> simp]
            rw [map_add]; exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [show ((0 : Fin m → ZMod 2), c • a) = c • (0, a) from by ext <;> simp]
            rw [map_smul]; exact Submodule.smul_mem _ c ha
        exact hmem _ hvR
      rw [show splitV v = ((splitV v).1, 0) + (0, (splitV v).2) from by ext <;> simp, map_add]
      exact Submodule.add_mem _ hjL hjR
  let ez : zSpace n E ≃ₗ[ZMod 2] zSpace m EL × zSpace (n - m) ER :=
    { toFun := fun v => (⟨(splitV v.1).1, (hz_mem v.1).mp v.2 |>.1⟩,
        ⟨(splitV v.1).2, (hz_mem v.1).mp v.2 |>.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun pq => ⟨joinV (pq.1.1, pq.2.1), (hz_mem _).mpr (by
        rw [hsplit_join]; exact ⟨pq.1.2, pq.2.2⟩)⟩
      left_inv := fun v => by ext1; exact hjoin_split v.1
      right_inv := fun ⟨p, q⟩ => by
        have h1 := congrArg Prod.fst (hsplit_join (p.1, q.1))
        have h2 := congrArg Prod.snd (hsplit_join (p.1, q.1))
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2) }
  have hcr_eq : checkRank n E = checkRank m EL + checkRank (n - m) ER := by
    rw [checkRank, ez.finrank_eq, Module.finrank_prod]; rfl
  have hx_mem : ∀ u, u ∈ xSpace n F ↔ (splitV u).1 ∈ xSpace m FL ∧ (splitV u).2 ∈ xSpace (n - m) FR := by
    intro u
    constructor
    · intro hu
      refine ⟨fun i hi => hu ⟨i.val, by omega⟩ (by simpa [FL, restrictLeftF] using hi),
        fun i hi => hu ⟨m + i.val, by omega⟩ (by simpa [FR, restrictRightF] using hi)⟩
    · rintro ⟨huL, huR⟩ j hj
      by_cases hjlt : j.val < m
      · exact huL ⟨j.val, hjlt⟩ (by simpa [FL, restrictLeftF] using hj)
      · have heq : (⟨m + (j.val - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        have hj' : (⟨j.val - m, by omega⟩ : Fin (n - m)) ∉ FR := by
          simp [FR, restrictRightF, heq, hj]
        have h := huR ⟨j.val - m, by omega⟩ hj'
        simpa [splitV, heq] using h
  have hdot : ∀ u v : Fin n → ZMod 2,
      (∑ j : Fin n, u j * v j) =
        (∑ i : Fin m, (splitV u).1 i * (splitV v).1 i) +
        (∑ i : Fin (n - m), (splitV u).2 i * (splitV v).2 i) := by
    intro u v
    let eFin : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr i => ⟨m + i.val, by omega⟩
        invFun := fun j => if h : j.val < m then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - m, by omega⟩
        left_inv := fun s => by
          rcases s with i | i
          · simp [i.isLt]
          · simp [show ¬ m + i.val < m from by omega]
        right_inv := fun j => by
          by_cases h : j.val < m
          · simp [h]
          · simp [h]; exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp eFin (fun j => u j * v j), Fintype.sum_sum_type]
    rfl
  let eker : LinearMap.ker (incMap n E F) ≃ₗ[ZMod 2]
      LinearMap.ker (incMap m EL FL) × LinearMap.ker (incMap (n - m) ER FR) :=
    { toFun := fun u =>
        (⟨⟨(splitV u.1.1).1, (hx_mem u.1.1).mp u.1.2 |>.1⟩, by
          rw [LinearMap.mem_ker]
          ext vL
          have hv : joinV (vL.1, 0) ∈ zSpace n E := (hz_mem _).mpr (by
            rw [hsplit_join]; exact ⟨vL.2, Submodule.zero_mem _⟩)
          have h0 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace n E) =>
            f ⟨joinV (vL.1, 0), hv⟩) u.2
          simp only [incMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0 ⊢
          rw [hdot, show (splitV (joinV (vL.1, 0))).1 = vL.1 from congrArg Prod.fst (hsplit_join _),
            show (splitV (joinV (vL.1, 0))).2 = 0 from congrArg Prod.snd (hsplit_join _)] at h0
          simpa using h0⟩,
         ⟨⟨(splitV u.1.1).2, (hx_mem u.1.1).mp u.1.2 |>.2⟩, by
          rw [LinearMap.mem_ker]
          ext vR
          have hv : joinV (0, vR.1) ∈ zSpace n E := (hz_mem _).mpr (by
            rw [hsplit_join]; exact ⟨Submodule.zero_mem _, vR.2⟩)
          have h0 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace n E) =>
            f ⟨joinV (0, vR.1), hv⟩) u.2
          simp only [incMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0 ⊢
          rw [hdot, show (splitV (joinV (0, vR.1))).1 = 0 from congrArg Prod.fst (hsplit_join _),
            show (splitV (joinV (0, vR.1))).2 = vR.1 from congrArg Prod.snd (hsplit_join _)] at h0
          simpa using h0⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun pq =>
        ⟨⟨joinV (pq.1.1.1, pq.2.1.1), (hx_mem _).mpr (by
          rw [hsplit_join]; exact ⟨pq.1.1.2, pq.2.1.2⟩)⟩, by
          rw [LinearMap.mem_ker]
          ext v
          simp only [incMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hdot, show (splitV (joinV (pq.1.1.1, pq.2.1.1))).1 = pq.1.1.1 from
            congrArg Prod.fst (hsplit_join _),
            show (splitV (joinV (pq.1.1.1, pq.2.1.1))).2 = pq.2.1.1 from
            congrArg Prod.snd (hsplit_join _)]
          have h1 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace m EL) =>
            f ⟨(splitV v.1).1, (hz_mem v.1).mp v.2 |>.1⟩) pq.1.2
          have h2 := congrArg (fun f : Module.Dual (ZMod 2) (zSpace (n - m) ER) =>
            f ⟨(splitV v.1).2, (hz_mem v.1).mp v.2 |>.2⟩) pq.2.2
          simp only [incMap, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
          rw [h1, h2, zero_add]⟩
      left_inv := fun u => by ext1; ext1; exact hjoin_split u.1.1
      right_inv := fun ⟨p, q⟩ => by
        have h1 := congrArg Prod.fst (hsplit_join (p.1.1, q.1.1))
        have h2 := congrArg Prod.snd (hsplit_join (p.1.1, q.1.1))
        exact Prod.ext (Subtype.ext (Subtype.ext h1)) (Subtype.ext (Subtype.ext h2)) }
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (incMap n E F)) =
      Module.finrank (ZMod 2) (LinearMap.ker (incMap m EL FL)) +
      Module.finrank (ZMod 2) (LinearMap.ker (incMap (n - m) ER FR)) := by
    rw [eker.finrank_eq]
    exact finrank_prod_zmod2 (M := LinearMap.ker (incMap m EL FL))
      (N := LinearMap.ker (incMap (n - m) ER FR))
  have hrn := LinearMap.finrank_range_add_finrank_ker (incMap n E F)
  have hrl := LinearMap.finrank_range_add_finrank_ker (incMap m EL FL)
  have hrr := LinearMap.finrank_range_add_finrank_ker (incMap (n - m) ER FR)
  rw [xSpace_finrank] at hrn hrl hrr
  have hF_eq := card_split_F hm F
  have hir_eq : incRank n E F = incRank m EL FL + incRank (n - m) ER FR := by
    unfold incRank; dsimp only [EL, ER, FL, FR] at *; omega
  have h1 := incRank_le_card n E F
  have h2 := incRank_le_checkRank n E F
  have h1L := incRank_le_card m EL FL
  have h2L := incRank_le_checkRank m EL FL
  have h1R := incRank_le_card (n - m) ER FR
  have h2R := incRank_le_checkRank (n - m) ER FR
  dsimp only [EL, ER, FL, FR] at *
  refine ⟨hcr_eq, hir_eq, hir_eq, ?_, ?_⟩
  · unfold minClassicalBits; omega
  · unfold minCarrierDim
    rw [← pow_add]
    congr 1
    omega

theorem boundary_anchoring_transition {n : ℕ} (hn : 1 ≤ n) :
    (minQubits n (internalChecks n) Finset.univ = n - 1 ∧
     minClassicalBits n (internalChecks n) Finset.univ = 1 ∧
     minCarrierDim n (internalChecks n) Finset.univ = 2 ^ n) ∧
    (minQubits n (insert ⟨0, by omega⟩ (internalChecks n)) Finset.univ = n ∧
     minClassicalBits n (insert ⟨0, by omega⟩ (internalChecks n)) Finset.univ = 0 ∧
     minCarrierDim n (insert ⟨0, by omega⟩ (internalChecks n)) Finset.univ = 2 ^ n) := by
  have hu := unanchored_full_flips_memory hn
  have ha := anchored_interval_memory hn (insert ⟨0, by omega⟩ (internalChecks n)) Finset.univ
    (Finset.subset_insert _ _) (Or.inl (Finset.mem_insert_self _ _))
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self] at ha
  exact ⟨⟨hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1⟩, ⟨ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩⟩

/-! ## 5. Aggregation-Tree Inclusion & 8-Majorana (`n = 3`) Instantiation -/

def restrictWord {n : ℕ} (S : Finset (Fin n))
    (w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun j => if j ∈ S then w.1 j else 0, fun j => if j ∈ S then w.2 j else 0)

def restrictWordLinear {n : ℕ} (S : Finset (Fin n)) :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun := restrictWord S
  map_add' a b := by ext j <;> simp [restrictWord] <;> split_ifs <;> rfl
  map_smul' c a := by
    ext j <;> simp [restrictWord, smul_eq_mul] <;> split_ifs <;> simp

def projWordSpace {n : ℕ} (S : Finset (Fin n))
    (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  W.map (restrictWordLinear S)

theorem wordSpace_le_split_children {n : ℕ} (E : Finset (Fin (n + 1))) (F : Finset (Fin n))
    (SL SR : Finset (Fin n)) (hdisj : Disjoint SL SR) (hcov : SL ∪ SR = Finset.univ) :
    ∀ w ∈ wordSpace n E F,
      ∃ wL ∈ projWordSpace SL (wordSpace n E F),
      ∃ wR ∈ projWordSpace SR (wordSpace n E F),
        w = wL + wR := by
  intro w hw
  refine ⟨restrictWord SL w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩,
    restrictWord SR w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  ext j
  · have hj : j ∈ SL ∪ SR := by rw [hcov]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj with hL | hR
    · have hnotR : j ∉ SR := Finset.disjoint_left.mp hdisj hL
      simp [restrictWord, hL, hnotR]
    · have hnotL : j ∉ SL := Finset.disjoint_right.mp hdisj hR
      simp [restrictWord, hR, hnotL]
  · have hj : j ∈ SL ∪ SR := by rw [hcov]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj with hL | hR
    · have hnotR : j ∉ SR := Finset.disjoint_left.mp hdisj hL
      simp [restrictWord, hL, hnotR]
    · have hnotL : j ∉ SL := Finset.disjoint_right.mp hdisj hR
      simp [restrictWord, hR, hnotL]

theorem eight_majorana_table :
    (minQubits 3 ∅ ∅ = 0 ∧ minClassicalBits 3 ∅ ∅ = 0 ∧ minCarrierDim 3 ∅ ∅ = 1) ∧
    (minQubits 3 {1} ∅ = 0 ∧ minClassicalBits 3 {1} ∅ = 1 ∧ minCarrierDim 3 {1} ∅ = 2) ∧
    (minQubits 3 (internalChecks 3) ∅ = 0 ∧
      minClassicalBits 3 (internalChecks 3) ∅ = 2 ∧
      minCarrierDim 3 (internalChecks 3) ∅ = 4) ∧
    (minQubits 3 ∅ Finset.univ = 0 ∧
      minClassicalBits 3 ∅ Finset.univ = 3 ∧
      minCarrierDim 3 ∅ Finset.univ = 8) ∧
    (minQubits 3 (internalChecks 3) Finset.univ = 2 ∧
      minClassicalBits 3 (internalChecks 3) Finset.univ = 1 ∧
      minCarrierDim 3 (internalChecks 3) Finset.univ = 8) ∧
    (minQubits 3 (insert 0 (internalChecks 3)) Finset.univ = 3 ∧
      minClassicalBits 3 (insert 0 (internalChecks 3)) Finset.univ = 0 ∧
      minCarrierDim 3 (insert 0 (internalChecks 3)) Finset.univ = 8) := by
  have h00 := unanchored_partial_flips_memory (k := 3) (by norm_num) ∅ (by decide)
  have h01 : minQubits 3 {1} ∅ = 0 ∧ minClassicalBits 3 {1} ∅ = 1 ∧ minCarrierDim 3 {1} ∅ = 2 := by
    have hcr1 : checkRank 3 {1} = 1 := by
      rw [checkRank, zSpace]
      have himg : ((fun k : Fin 4 => isingIncidence 3 k) '' ({1} : Set (Fin 4))) =
          {isingIncidence 3 1} := Set.image_singleton
      have hne : isingIncidence 3 1 ≠ 0 := by
        intro h
        have := congrFun h 0
        simp [isingIncidence] at this
      rw [Finset.coe_singleton, himg, finrank_span_singleton hne]
    have hir0 : incRank 3 {1} ∅ = 0 := by
      have h := incRank_le_card 3 {1} ∅
      simpa using h
    refine ⟨hir0, ?_, ?_⟩
    · unfold minClassicalBits; rw [hcr1, hir0]; simp
    · unfold minCarrierDim; rw [hcr1, hir0]; simp
  have h02 := unanchored_partial_flips_memory (k := 3) (by norm_num) ∅ (by decide)
  have h03 : minQubits 3 ∅ Finset.univ = 0 ∧ minClassicalBits 3 ∅ Finset.univ = 3 ∧
      minCarrierDim 3 ∅ Finset.univ = 8 := by
    have hcr0 : checkRank 3 ∅ = 0 := by
      rw [checkRank, zSpace]; simp
    have hir0 : incRank 3 ∅ Finset.univ = 0 := by
      have h := incRank_le_checkRank 3 ∅ Finset.univ
      rw [hcr0] at h
      omega
    refine ⟨hir0, ?_, ?_⟩
    · unfold minClassicalBits; rw [hcr0, hir0]; simp
    · unfold minCarrierDim; rw [hcr0, hir0]; simp
  have hbt := boundary_anchoring_transition (n := 3) (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, h01, ⟨h02.2.2.1, h02.2.2.2.1, h02.2.2.2.2⟩, h03, hbt.1, hbt.2⟩
  · have hcr0 : checkRank 3 ∅ = 0 := by rw [checkRank, zSpace]; simp
    have hir0 : incRank 3 ∅ ∅ = 0 := by have := incRank_le_card 3 ∅ ∅; simpa using this
    exact hir0
  · have hcr0 : checkRank 3 ∅ = 0 := by rw [checkRank, zSpace]; simp
    have hir0 : incRank 3 ∅ ∅ = 0 := by have := incRank_le_card 3 ∅ ∅; simpa using this
    unfold minClassicalBits; rw [hcr0, hir0]; simp
  · have hcr0 : checkRank 3 ∅ = 0 := by rw [checkRank, zSpace]; simp
    have hir0 : incRank 3 ∅ ∅ = 0 := by have := incRank_le_card 3 ∅ ∅; simpa using this
    unfold minCarrierDim; rw [hcr0, hir0]; simp

theorem eight_majorana_tree :
    (minQubits 1 (internalChecks 1) Finset.univ = 0 ∧
     minClassicalBits 1 (internalChecks 1) Finset.univ = 1 ∧
     minCarrierDim 1 (internalChecks 1) Finset.univ = 2) ∧
    (minQubits 2 (internalChecks 2) Finset.univ = 1 ∧
     minClassicalBits 2 (internalChecks 2) Finset.univ = 1 ∧
     minCarrierDim 2 (internalChecks 2) Finset.univ = 4) ∧
    (minQubits 3 (internalChecks 3) Finset.univ = 2 ∧
     minClassicalBits 3 (internalChecks 3) Finset.univ = 1 ∧
     minCarrierDim 3 (internalChecks 3) Finset.univ = 8) := by
  exact ⟨(boundary_anchoring_transition (n := 1) (by norm_num)).1,
    (boundary_anchoring_transition (n := 2) (by norm_num)).1,
    (boundary_anchoring_transition (n := 3) (by norm_num)).1⟩

end ObeliskV6.Analysis.Memory.IntrinsicBoundaryMemory
