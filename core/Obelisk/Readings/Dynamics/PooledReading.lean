import Obelisk.Readings.Observability
import Obelisk.Readings.Dynamics.Divisible

/-!
# Reading: the pooled reading evolves on its own on the flat rival, and not on the grid

Lean core only. Adds nothing to `Observability` beyond its arena transport law (`L0`, `Lg`) and the
fine pooled reading `R = finePooled n`; this module restates what that law already proves in the
language of `Dynamics.Divisible`.

Kind of map: the transport `Lg` is a **generator** (mass-conserving rates). The statements below are
at the generator level: a reading `R` "closes" when its next value is a function of its present
value, `R L = M R` (strong lumpability, Kemeny–Snell). Closure makes the reading a process of its own
with the semigroup `M^t` (on the generator: `R L^{s+t} = M^t R L^s`), so in particular divisible.
The stochastic-table statement (an exact negative entry in the only candidate divider on the grid,
a non-negative one on the flat rival) is the exact certificate `engine/dynamics/divider.py`.

Proved here:
1. `iterOp_add`: `L^{s+t} = L^t L^s`, by recursion (no law assumed).
2. `flat_reading_semigroup`: on `FlatMeridian(n)`, every `g`, the reading after `s + t` steps is the
   reading's own step `K_ax` applied `t` times to the reading after `s` steps. From
   `flat_iter_autonomous`.
3. `flat_reading_closes`: on `FlatMeridian(n)` the next reading is a function of the present reading
   (`∃ M, R L = M R`).
4. `cone_reading_not_closed`: on the grid `Cone3D(n)`, every `n ≥ 2`, `g = 0`, there are two states
   with the same reading whose next readings differ; hence `cone_no_reading_step`: **no map `M` at
   all**, linear or not, has `R L₀ = M R`. From the first-rung surjectivity
   `cone_first_rung_odd_surjective`.
-/

namespace Obelisk.Readings.Dynamics.PooledReading

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel
open Obelisk.Readings.Observability

/-- The reading restricted to its `n` bins (zero outside). -/
def readBins (n : Nat) (v : Vec) : Nat → Rat := fun b => if b < n then finePooled n v b else 0

theorem iterOp_add (T : Vec → Vec) (s t : Nat) (v : Vec) :
    iterOp T (s + t) v = iterOp T t (iterOp T s v) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, iterOp, iterOp, ih]

/-- **Flat rival: the pooled reading is a semigroup of its own.** -/
theorem flat_reading_semigroup (n : Nat) (g : Rat) (s t : Nat) (v : Vec) (b : Nat) :
    finePooled n (iterOp (Lg false n g) (s + t) v) b =
      iterK1D false n t (finePooled n (iterOp (Lg false n g) s v)) b := by
  rw [iterOp_add]
  exact flat_iter_autonomous n g _ t b

/-- **Flat rival: the next reading is a function of the present reading**, `R L = M R` with
`M = K_ax`. -/
theorem flat_reading_closes (n : Nat) (g : Rat) :
    ∃ M : (Nat → Rat) → Nat → Rat,
      ∀ v k, k < n → finePooled n (Lg false n g v) k = M (readBins n v) k := by
  refine ⟨K1D false n, fun v k _ => ?_⟩
  rw [P3_flat_autonomous]
  exact K1D_congr false n _ _ (fun c hc => by simp [readBins, hc]) k

/-- **Grid: two states with the same reading and different next readings** (every `n ≥ 2`). -/
theorem cone_reading_not_closed (n : Nat) (hn : 2 ≤ n) :
    ∃ v w : Vec, (∀ b, b < n → finePooled n v b = finePooled n w b) ∧
      ∃ k, k < n ∧ finePooled n (L0 true n v) k ≠ finePooled n (L0 true n w) k := by
  obtain ⟨_, hv0, hv⟩ := cone_first_rung_odd_surjective n hn (fun _ => 1)
  obtain ⟨_, hw0, hw⟩ := cone_first_rung_odd_surjective n hn (fun _ => 2)
  refine ⟨oddDiagWitness n (fun _ => 1), oddDiagWitness n (fun _ => 2),
    fun b hb => by rw [hv0 b hb, hw0 b hb], ?_⟩
  apply Classical.byContradiction
  intro hall
  have heq : ∀ k, k < n → coneD n (oddDiagWitness n (fun _ => 1)) k =
      coneD n (oddDiagWitness n (fun _ => 2)) k := by
    intro k hk
    have h := Classical.byContradiction (fun hne => hall ⟨k, hk, hne⟩)
    rw [finePooled_L0_cone_decomp, finePooled_L0_cone_decomp] at h
    have hK : K1D false n (finePooled n (oddDiagWitness n (fun _ => 1))) k =
        K1D false n (finePooled n (oddDiagWitness n (fun _ => 2))) k :=
      K1D_congr false n _ _ (fun c hc => by rw [hv0 c hc, hw0 c hc]) k
    grind
  have h1 := hv 0 (by omega)
  have h2 := hw 0 (by omega)
  have hb := bondCoord_congr (coneD n (oddDiagWitness n (fun _ => 1)))
    (coneD n (oddDiagWitness n (fun _ => 2))) 0 (fun k hk => heq k (by omega))
  rw [h1, h2] at hb
  grind

/-- **Grid: no reading step.** No map `M`, linear or not, has `R L₀ = M R` on `Cone3D(n)`. -/
theorem cone_no_reading_step (n : Nat) (hn : 2 ≤ n) :
    ¬ ∃ M : (Nat → Rat) → Nat → Rat,
      ∀ v k, k < n → finePooled n (L0 true n v) k = M (readBins n v) k := by
  rintro ⟨M, hM⟩
  obtain ⟨v, w, hvw, k, hk, hne⟩ := cone_reading_not_closed n hn
  apply hne
  have hr : readBins n v = readBins n w := by
    funext b; unfold readBins; split
    · exact hvw b (by assumption)
    · rfl
  rw [hM v k hk, hM w k hk, hr]

end Obelisk.Readings.Dynamics.PooledReading
