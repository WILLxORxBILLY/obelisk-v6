import ObeliskV6.Bridges.PairingPathInsertion
import ObeliskV6.Bridges.PairingCapWeights
import ObeliskV6.Bridges.PairingIntervalLists

/-!
# Actual interval pairings realize the explicit coordinate basis

An interval cut either introduces a leading cup, or extends the first interval
by inserting an odd cup. The exact shared-cup recurrences identify these raw
partner-list states with the previously constructed invertible basis transform.
**Stated choice:** all normalization factors (`δ² = 2`, `evenLeftCount` weights) are the chosen
coordinates of `PairingOperationalJoin`, identifying raw interval-cut partner lists with the
`PairingIsingBasis` synthesis basis.
-/

namespace ObeliskV6.Bridges.PairingIntervalStates

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Basis
open Obelisk.Readings.Pairing.PairingIsing.Coordinates
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingPathEvaluation
open ObeliskV6.Bridges.PairingPathInsertion
open ObeliskV6.Bridges.PairingCapWeights
open ObeliskV6.Bridges.PairingIntervalLists

/-- A leading odd cup contributes no new scalar and leaves the bit free. -/
theorem pairingState_odd_cup (n : Nat) (p : Pairing)
    (hp : isPairing p = true) (hr : 2 < p.length)
    (hcup : partner p 1 = 2) (b : Bool) (x : Cube n) :
    pairingState (n + 2) p (Endpoint.prepend b x) =
      pairingState (n + 1) (cap p 1) x := by
  have hc : compatible (n + 2) p (Endpoint.prepend b x) = true ↔
      compatible (n + 1) (cap p 1) x = true := by
    simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, insert_zero] using
      compatible_odd_shared p hp (0 : Fin (n + 1)) hr hcup b x
  have he : evenLeftCount p = evenLeftCount (cap p 1) := by
    simpa using evenLeftCount_cap_shared p hp hr hcup
  by_cases h : compatible (n + 1) (cap p 1) x = true
  · have h' := hc.mpr h
    simp only [pairingState, h', h, he, ite_true]
  · have h' : ¬ compatible (n + 2) p (Endpoint.prepend b x) = true :=
      fun h' => h (hc.mp h')
    simp only [pairingState, ite_eq_right h', ite_eq_right h]

/-- A leading even cup selects height zero and contributes one factor delta. -/
theorem pairingState_even_cup (n : Nat) (p : Pairing)
    (hp : isPairing p = true) (hr : 1 < p.length)
    (hcup : partner p 0 = 1) (b : Bool) (x : Cube n) :
    pairingState (n + 2) p (Endpoint.prepend b x) =
      bitFactor true b * pairingState (n + 1) (cap p 0) x := by
  have hc : compatible (n + 2) p (Endpoint.prepend b x) = true ↔
      b = false ∧ compatible (n + 1) (cap p 0) x = true := by
    simpa [evenBit] using
      compatible_even_shared p hp (0 : Fin (n + 1)) hr hcup b x
  have he : evenLeftCount p = evenLeftCount (cap p 0) + 1 := by
    simpa using evenLeftCount_cap_shared p hp hr hcup
  cases b
  · by_cases h : compatible (n + 1) (cap p 0) x = true
    · have h' := hc.mpr ⟨rfl, h⟩
      simp only [pairingState, h', h, he, ite_true, bitFactor, Scalar.pow_succ]
      grind
    · have h' : ¬ compatible (n + 2) p (Endpoint.prepend false x) = true :=
        fun h' => h (hc.mp h').2
      simp only [pairingState, ite_eq_right h', ite_eq_right h, bitFactor]
      grind
  · have h' : ¬ compatible (n + 2) p (Endpoint.prepend true x) = true := by
      intro h'
      have hbad := (hc.mp h').1
      cases hbad
    simp only [pairingState, ite_eq_right h', bitFactor]
    grind

/-- The raw interval matching has exactly the previously constructed basis state. -/
theorem pairingState_intervalPairing (n : Nat) (s x : BitWord n) :
    pairingState (n + 1) (intervalPairing n s) (toCube n x) = state n s x := by
  induction n with
  | zero =>
    cases s
    cases x
    decide +kernel
  | succ n ih =>
    rcases s with ⟨b, s⟩
    rcases x with ⟨c, x⟩
    have hp := intervalPairing_isPairing (n + 1) (b, s)
    have hlen := intervalPairing_length (n + 1) (b, s)
    have hcup := intervalPairing_cup n b s
    have hcap := intervalPairing_cap n b s
    cases b
    · change pairingState (n + 2) (intervalPairing (n + 1) (false, s))
        (Endpoint.prepend c (toCube n x)) = bitFactor false c * state n s x
      have hcup' : partner (intervalPairing (n + 1) (false, s)) 1 = 2 := by
        simpa using hcup
      have hcap' : cap (intervalPairing (n + 1) (false, s)) 1 =
          intervalPairing n s := by simpa using hcap
      rw [pairingState_odd_cup n _ hp (by omega) hcup', hcap', ih]
      simp only [bitFactor]
      grind
    · change pairingState (n + 2) (intervalPairing (n + 1) (true, s))
        (Endpoint.prepend c (toCube n x)) = bitFactor true c * state n s x
      have hcup' : partner (intervalPairing (n + 1) (true, s)) 0 = 1 := by
        simpa using hcup
      have hcap' : cap (intervalPairing (n + 1) (true, s)) 0 =
          intervalPairing n s := by simpa using hcap
      rw [pairingState_even_cup n _ hp (by omega) hcup', hcap', ih]

/-- The same identification in the actual operator-cube coordinates. -/
theorem pairingState_intervalPairing_cube (n : Nat) (s : BitWord n) (x : Cube n) :
    pairingState (n + 1) (intervalPairing n s) x = state n s (ofCube n x) := by
  have h := pairingState_intervalPairing n s (ofCube n x)
  simpa only [toCube_ofCube] using h

/-- Synthesis using actual raw pairing states, with the fixed scalar convention. -/
def intervalSynth (n : Nat) (a : BitWord n → Scalar) (x : Cube n) : Scalar :=
  sumWords n (fun s => a s * pairingState (n + 1) (intervalPairing n s) x)

theorem intervalSynth_eq_synthCube (n : Nat) (a : BitWord n → Scalar) :
    intervalSynth n a = synthCube n a := by
  funext x
  unfold intervalSynth synthCube synth
  apply congrArg (sumWords n)
  funext s
  rw [pairingState_intervalPairing_cube]

/-- Every coordinate vector is an explicitly computed combination of raw pairings. -/
theorem intervalSynth_analyse (n : Nat) (f : Cube n → Scalar) :
    intervalSynth n (analyse n (fun w => f (toCube n w))) = f := by
  rw [intervalSynth_eq_synthCube]
  funext x
  exact synthCube_analyse n f x

/-- The coefficients of an interval-pairing expansion are unique. -/
theorem intervalSynth_unique (n : Nat) (a b : BitWord n → Scalar)
    (h : intervalSynth n a = intervalSynth n b) : a = b := by
  rw [intervalSynth_eq_synthCube, intervalSynth_eq_synthCube] at h
  exact synthCube_unique n a b h

end ObeliskV6.Bridges.PairingIntervalStates
