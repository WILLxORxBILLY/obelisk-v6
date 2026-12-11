import ObeliskV6.Bridges.PairingGramStep
import ObeliskV6.Bridges.PairingGramRecursion
import ObeliskV6.Bridges.PairingCapLoops

/-!
# The all-size Ising pairing Gram identity

Core-only exact algebra. For every two valid noncrossing partner lists on
2*m endpoints, the explicit Boolean-path vectors in PairingOperationalJoin
have weighted Gram entry delta raised to the EXISTING executable loop count.

The chosen coefficients are Scalar = Q[delta] with delta^2 = 2. The vector
pairingState m p is delta^(evenLeftCount p) times the arc-compatibility
indicator, on Cube (m-1); its form has weight invDelta^m. Both the vacuum
and the one-cell case use Cube 0 and are checked separately.

The proof combines the concrete coordinate cap recurrence with the concrete
loop-count recurrence, then applies structural induction on raw matchings.
Neither recurrence nor the desired Gram identity is an external hypothesis.

This is an exact factorization. Choosing delta = +sqrt(2) in the reals makes
its weight positive and therefore gives positive semidefinite loop Gram
matrices. No order or real embedding is added in this core module. The exact
rank and a faithful realization of the full diagram category are separate
claims; neither is asserted by this factorization.
-/

namespace ObeliskV6.Bridges.PairingIsingGram

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingOperationalJoin

/--
The explicit coordinate Gram form equals the actual loop-counting form at
every size, under only validity, noncrossing, and the stated endpoint count.
-/
theorem pairingGram_eq_loop_power (m : Nat) (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hpNC : nonCrossing p = true) (hqNC : nonCrossing q = true)
    (hpLen : p.length = 2 * m) (hqLen : q.length = 2 * m) :
    pairingGram m p q = delta ^ loops p q := by
  refine PairingGramRecursion.nc_cap_induction
    (fun k a b => pairingGram k a b = delta ^ loops a b)
    PairingGramRecursion.gram_zero PairingGramRecursion.gram_one
    ?_ m p q hp hq hpNC hqNC hpLen hqLen
  intro n a b ha hb haNC hbNC haLen hbLen r hr hcup ih
  rw [PairingGramStep.pairingGram_cap n a b ha hb haNC hbNC
    haLen hbLen r hr hcup, ih,
    PairingCapLoops.loops_cap a b ha hb (by omega) r hr hcup]
  by_cases hshared : partner b r = r + 1
  · simp only [ite_eq_left hshared, Scalar.pow_succ]
    grind
  · simp only [ite_eq_right hshared, Nat.add_zero]
    grind

/-- The finite coordinate factorization, with the level weight explicit. -/
theorem loop_gram_factorization (m : Nat) (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hpNC : nonCrossing p = true) (hqNC : nonCrossing q = true)
    (hpLen : p.length = 2 * m) (hqLen : q.length = 2 * m) :
    delta ^ loops p q =
      metricWeight m * Endpoint.cubeSum (m - 1)
        (fun x => pairingState m p x * pairingState m q x) := by
  exact (pairingGram_eq_loop_power m p q hp hq hpNC hqNC hpLen hqLen).symm

/-- Equivalent unweighted form; all powers have natural exponents. -/
theorem unweighted_gram (m : Nat) (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hpNC : nonCrossing p = true) (hqNC : nonCrossing q = true)
    (hpLen : p.length = 2 * m) (hqLen : q.length = 2 * m) :
    Endpoint.cubeSum (m - 1)
        (fun x => pairingState m p x * pairingState m q x) =
      delta ^ (m + loops p q) := by
  have h := pairingGram_eq_loop_power m p q hp hq hpNC hqNC hpLen hqLen
  change invDelta ^ m * Endpoint.cubeSum (m - 1)
    (fun x => pairingState m p x * pairingState m q x) = delta ^ loops p q at h
  have hm := congrArg (fun z : Scalar => delta ^ m * z) h
  have hi := delta_pow_inverse m
  rw [Scalar.pow_add]
  grind

end ObeliskV6.Bridges.PairingIsingGram
