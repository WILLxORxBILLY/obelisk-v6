import ObeliskV6.Bridges.PairingCapWeights
import ObeliskV6.Bridges.PairingPathInsertion

/-!
# The concrete weighted Gram recurrence under a cap

Lean core only. **Forced given the stated normalization choice (`δ² = 2`, weight `invDelta^m`) of
`PairingOperationalJoin`:** the raw pairing states, their Boolean-cube sum, and their exact
level-dependent weight are reduced through actual cap surgery. The fiber
coefficient is two for a shared cup and delta for a nonshared cap; the metric
weight changes these to delta and one respectively.
-/

namespace ObeliskV6.Bridges.PairingGramStep

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Endpoint
open Obelisk.Readings.Pairing.PairingIsing.Coordinates
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingCapWeights
open ObeliskV6.Bridges.PairingPathEvaluation
open ObeliskV6.Bridges.PairingPathInsertion

private theorem bool_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem state_same (m M : Nat) (p q : Pairing)
    (x : Cube (m - 1)) (y : Cube (M - 1))
    (hc : compatible m p x = true ↔ compatible M q y = true)
    (he : evenLeftCount p = evenLeftCount q) :
    pairingState m p x = pairingState M q y := by
  have hb := bool_eq_of_true_iff _ _ hc
  simp only [pairingState, hb, he]

private theorem state_delta (m M : Nat) (p q : Pairing)
    (x : Cube (m - 1)) (y : Cube (M - 1))
    (hc : compatible m p x = true ↔ compatible M q y = true)
    (he : evenLeftCount p = evenLeftCount q + 1) :
    pairingState m p x = delta * pairingState M q y := by
  have hb := bool_eq_of_true_iff _ _ hc
  simp only [pairingState, hb, he, Scalar.pow_succ]
  cases compatible M q y <;> simp <;> grind

private theorem state_zero (m : Nat) (p : Pairing) (x : Cube (m - 1))
    (hc : compatible m p x ≠ true) : pairingState m p x = 0 := by
  cases h : compatible m p x with
  | false => simp [pairingState, h]
  | true => exact False.elim (hc h)

private theorem state_select_delta (m M : Nat) (p q : Pairing)
    (x : Cube (m - 1)) (y : Cube (M - 1)) (b a : Bool)
    (hc : compatible m p x = true ↔ b = a ∧ compatible M q y = true)
    (he : evenLeftCount p = evenLeftCount q + 1) :
    pairingState m p x = if b = a then delta * pairingState M q y else 0 := by
  by_cases hba : b = a
  · rw [ite_eq_left hba]
    apply state_delta m M p q x y _ he
    constructor
    · intro h
      exact (hc.mp h).2
    · intro h
      exact hc.mpr ⟨hba, h⟩
  · rw [ite_eq_right hba]
    apply state_zero
    intro h
    exact hba (hc.mp h).1

private theorem state_even_at {n : Nat} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (r : Nat) (hr : r + 1 < p.length) (heven : r % 2 = 0)
    (x : Cube n) (y : Cube (n + 1))
    (hc : compatible (n + 2) p y = true ↔
      compatible (n + 1) (cap p r) x = true) :
    pairingState (n + 2) p y =
      (if partner p r = r + 1 then delta else 1) *
        pairingState (n + 1) (cap p r) x := by
  by_cases hs : partner p r = r + 1
  · rw [ite_eq_left hs]
    apply state_delta (n + 2) (n + 1) p (cap p r) y x hc
    have h := evenLeftCount_cap_shared p hp hr hs
    simpa only [ite_eq_left heven] using h
  · rw [ite_eq_right hs]
    have hodd : r % 2 ≠ 1 := by omega
    have he := evenLeftCount_cap_nonshared p hp hnc hr hs
    simp only [ite_eq_right hodd, Nat.add_zero] at he
    have hstate := state_same (n + 2) (n + 1) p (cap p r) y x hc he
    grind

private theorem select_sum_left (a : Bool) (u : Scalar) (F : Bool → Scalar) :
    (if false = a then u else 0) * F false +
        (if true = a then u else 0) * F true = u * F a := by
  cases a <;> simp <;> grind

private theorem fiber_even {n : Nat} (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hqNC : nonCrossing q = true) (i : Fin (n + 1))
    (hrp : 2 * i.val + 1 < p.length) (hrq : 2 * i.val + 1 < q.length)
    (hcup : partner p (2 * i.val) = 2 * i.val + 1) (x : Cube n) :
    pairingState (n + 2) p (insert i false x) * pairingState (n + 2) q (insert i false x) +
        pairingState (n + 2) p (insert i true x) * pairingState (n + 2) q (insert i true x) =
      (if partner q (2 * i.val) = 2 * i.val + 1 then (2 : Scalar) else delta) *
        (pairingState (n + 1) (cap p (2 * i.val)) x *
          pairingState (n + 1) (cap q (2 * i.val)) x) := by
  have heven : (2 * i.val) % 2 = 0 := by omega
  have hcount := evenLeftCount_cap_shared p hp hrp hcup
  simp only [ite_eq_left heven] at hcount
  have hstate (b : Bool) :
      pairingState (n + 2) p (insert i b x) =
        if b = evenBit (n + 1) x i.val then
          delta * pairingState (n + 1) (cap p (2 * i.val)) x else 0 :=
    state_select_delta (n + 2) (n + 1) p (cap p (2 * i.val))
      (insert i b x) x b (evenBit (n + 1) x i.val)
      (compatible_even_shared p hp i hrp hcup b x) hcount
  have hqstate := state_even_at q hq hqNC (2 * i.val) hrq heven x
    (insert i (evenBit (n + 1) x i.val) x)
    (compatible_even_anchor q hq hqNC i hrq x)
  rw [hstate false, hstate true]
  rw [select_sum_left (evenBit (n + 1) x i.val)
    (delta * pairingState (n + 1) (cap p (2 * i.val)) x)
    (fun b => pairingState (n + 2) q (insert i b x))]
  rw [hqstate]
  have hd := delta_sq
  by_cases hs : partner q (2 * i.val) = 2 * i.val + 1 <;>
    simp only [hs, ite_true, ite_false] <;> grind

private theorem fiber_odd {n : Nat} (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hqNC : nonCrossing q = true) (i : Fin (n + 1))
    (hrp : (2 * i.val + 1) + 1 < p.length)
    (hrq : (2 * i.val + 1) + 1 < q.length)
    (hcup : partner p (2 * i.val + 1) = (2 * i.val + 1) + 1) (x : Cube n) :
    pairingState (n + 2) p (insert i false x) * pairingState (n + 2) q (insert i false x) +
        pairingState (n + 2) p (insert i true x) * pairingState (n + 2) q (insert i true x) =
      (if partner q (2 * i.val + 1) = (2 * i.val + 1) + 1 then (2 : Scalar) else delta) *
        (pairingState (n + 1) (cap p (2 * i.val + 1)) x *
          pairingState (n + 1) (cap q (2 * i.val + 1)) x) := by
  have hodd : (2 * i.val + 1) % 2 = 1 := by omega
  have hneven : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hcount := evenLeftCount_cap_shared p hp hrp hcup
  simp only [ite_eq_right hneven, Nat.add_zero] at hcount
  have hpstate (b : Bool) : pairingState (n + 2) p (insert i b x) =
      pairingState (n + 1) (cap p (2 * i.val + 1)) x :=
    state_same (n + 2) (n + 1) p (cap p (2 * i.val + 1)) (insert i b x) x
      (compatible_odd_shared p hp i hrp hcup b x) hcount
  rw [hpstate false, hpstate true]
  by_cases hs : partner q (2 * i.val + 1) = (2 * i.val + 1) + 1
  · rw [ite_eq_left hs]
    have hqcount := evenLeftCount_cap_shared q hq hrq hs
    simp only [ite_eq_right hneven, Nat.add_zero] at hqcount
    have hqstate (b : Bool) : pairingState (n + 2) q (insert i b x) =
        pairingState (n + 1) (cap q (2 * i.val + 1)) x :=
      state_same (n + 2) (n + 1) q (cap q (2 * i.val + 1)) (insert i b x) x
        (compatible_odd_shared q hq i hrq hs b x) hqcount
    rw [hqstate false, hqstate true]
    grind
  · rw [ite_eq_right hs]
    have hqcount := evenLeftCount_cap_nonshared q hq hqNC hrq hs
    simp only [ite_eq_left hodd] at hqcount
    have hqstate (b : Bool) : pairingState (n + 2) q (insert i b x) =
        if b = oddChoice q i x then
          delta * pairingState (n + 1) (cap q (2 * i.val + 1)) x else 0 := by
      apply state_select_delta (n + 2) (n + 1) q (cap q (2 * i.val + 1))
        (insert i b x) x b (oddChoice q i x) _ hqcount
      simpa only [and_comm] using compatible_odd_nonshared q hq hqNC i hrq hs b x
    rw [hqstate false, hqstate true]
    cases oddChoice q i x <;> simp <;> grind

private theorem fiber_last {n : Nat} (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hqNC : nonCrossing q = true)
    (hrp : 2 * (n + 1) + 1 < p.length) (hrq : 2 * (n + 1) + 1 < q.length)
    (hcup : partner p (2 * (n + 1)) = 2 * (n + 1) + 1) (x : Cube n) :
    pairingState (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) false x) *
        pairingState (n + 2) q (insert (⟨n, by omega⟩ : Fin (n + 1)) false x) +
      pairingState (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) true x) *
        pairingState (n + 2) q (insert (⟨n, by omega⟩ : Fin (n + 1)) true x) =
      (if partner q (2 * (n + 1)) = 2 * (n + 1) + 1 then (2 : Scalar) else delta) *
        (pairingState (n + 1) (cap p (2 * (n + 1))) x *
          pairingState (n + 1) (cap q (2 * (n + 1))) x) := by
  let i : Fin (n + 1) := ⟨n, by omega⟩
  have heven : (2 * (n + 1)) % 2 = 0 := by omega
  have hcount := evenLeftCount_cap_shared p hp hrp hcup
  simp only [ite_eq_left heven] at hcount
  have hstate (b : Bool) :
      pairingState (n + 2) p (insert i b x) =
        if b = false then delta * pairingState (n + 1) (cap p (2 * (n + 1))) x else 0 :=
    state_select_delta (n + 2) (n + 1) p (cap p (2 * (n + 1)))
      (insert i b x) x b false
      (compatible_last_shared p hp hrp hcup b x) hcount
  have hqstate := state_even_at q hq hqNC (2 * (n + 1)) hrq heven x
    (insert i false x) (compatible_last_anchor q hq hqNC hrq x)
  change pairingState (n + 2) p (insert i false x) *
      pairingState (n + 2) q (insert i false x) +
    pairingState (n + 2) p (insert i true x) *
      pairingState (n + 2) q (insert i true x) = _
  rw [hstate false, hstate true]
  rw [select_sum_left false
    (delta * pairingState (n + 1) (cap p (2 * (n + 1))) x)
    (fun b => pairingState (n + 2) q (insert i b x))]
  rw [hqstate]
  have hd := delta_sq
  by_cases hs : partner q (2 * (n + 1)) = 2 * (n + 1) + 1 <;>
    simp only [hs, ite_true, ite_false] <;> grind

private theorem fiber_exists (n : Nat) (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hqNC : nonCrossing q = true)
    (hpLen : p.length = 2 * (n + 2)) (hqLen : q.length = 2 * (n + 2))
    (r : Nat) (hr : r + 1 < p.length) (hcup : partner p r = r + 1) :
    ∃ i : Fin (n + 1), ∀ x : Cube n,
      pairingState (n + 2) p (insert i false x) * pairingState (n + 2) q (insert i false x) +
          pairingState (n + 2) p (insert i true x) * pairingState (n + 2) q (insert i true x) =
        (if partner q r = r + 1 then (2 : Scalar) else delta) *
          (pairingState (n + 1) (cap p r) x * pairingState (n + 1) (cap q r) x) := by
  have hrq : r + 1 < q.length := by omega
  by_cases heven : r % 2 = 0
  · by_cases hi : r / 2 < n + 1
    · let i : Fin (n + 1) := ⟨r / 2, hi⟩
      have heq : 2 * i.val = r := by dsimp [i]; omega
      refine ⟨i, ?_⟩
      intro x
      have h := fiber_even p q hp hq hqNC i (by omega) (by omega)
        (by simpa only [heq] using hcup) x
      simpa only [heq] using h
    · have heq : r = 2 * (n + 1) := by omega
      refine ⟨⟨n, by omega⟩, ?_⟩
      intro x
      have h := fiber_last p q hp hq hqNC (by omega) (by omega)
        (by simpa only [heq] using hcup) x
      simpa only [heq] using h
  · have hodd : r % 2 = 1 := by omega
    let i : Fin (n + 1) := ⟨r / 2, by omega⟩
    have heq : 2 * i.val + 1 = r := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    intro x
    have h := fiber_odd p q hp hq hqNC i (by omega) (by omega)
      (by simpa only [heq] using hcup) x
    simpa only [heq] using h

/-- The existing weighted pairing Gram obeys cap deletion at every actual cup. -/
theorem pairingGram_cap (n : Nat) (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (_hpNC : nonCrossing p = true) (hqNC : nonCrossing q = true)
    (hpLen : p.length = 2 * (n + 2)) (hqLen : q.length = 2 * (n + 2))
    (r : Nat) (hr : r + 1 < p.length) (hcup : partner p r = r + 1) :
    pairingGram (n + 2) p q =
      (if partner q r = r + 1 then delta else 1) *
        pairingGram (n + 1) (cap p r) (cap q r) := by
  obtain ⟨i, hfiber⟩ := fiber_exists n p q hp hq hqNC hpLen hqLen r hr hcup
  have hfun :
      (fun x : Cube n =>
        pairingState (n + 2) p (insert i false x) * pairingState (n + 2) q (insert i false x) +
          pairingState (n + 2) p (insert i true x) * pairingState (n + 2) q (insert i true x)) =
      (fun x : Cube n => (if partner q r = r + 1 then (2 : Scalar) else delta) *
        (pairingState (n + 1) (cap p r) x * pairingState (n + 1) (cap q r) x)) := by
    funext x
    exact hfiber x
  unfold pairingGram
  change metricWeight (n + 2) * cubeSum (n + 1)
      (fun x => pairingState (n + 2) p x * pairingState (n + 2) q x) =
    (if partner q r = r + 1 then delta else 1) *
      (metricWeight (n + 1) * cubeSum n
        (fun x => pairingState (n + 1) (cap p r) x * pairingState (n + 1) (cap q r) x))
  rw [cubeSum_insert i, ← cubeSum_add, hfun, cubeSum_smul]
  have hweight := metric_step (n + 1)
  have hd := delta_sq
  by_cases hs : partner q r = r + 1 <;>
    simp only [hs, ite_true, ite_false] <;> grind

end ObeliskV6.Bridges.PairingGramStep
