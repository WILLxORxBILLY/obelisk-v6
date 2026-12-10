import Obelisk.Readings.Obstructions

/-! **Carried into v6** from obelisk-v5 `Obelisk/BlindEvolution.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a discrete step law: a reading blind by a symmetry that commutes with every step stays blind for any number of steps. -/

namespace Obelisk
variable {X A Y : Type}

/-- Apply a single deterministic step a fixed number of times. -/
def evolve (step : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => step (evolve step n x)

theorem evolve_commutes (s step : X → X) (comm : ∀ x, step (s x) = s (step x))
    (n : Nat) (x : X) : evolve step n (s x) = s (evolve step n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evolve, ih, comm]

theorem future_reading_blind (s step : X → X) (read : X → Y)
    (comm : ∀ x, step (s x) = s (step x)) (blind : ∀ x, read (s x) = read x)
    (n : Nat) (x : X) : read (evolve step n (s x)) = read (evolve step n x) := by
  rw [evolve_commutes s step comm, blind]

/-- The policy receives the full history, latest reading first. -/
def transcript (step : A → X → X) (read : X → Y) (policy : List Y → A) :
    Nat → X → List Y → List Y
  | 0, _, history => history
  | n+1, x, history =>
    let seen := read x :: history
    transcript step read policy n (step (policy seen) x) seen

theorem adaptive_transcript_blind (s : X → X) (step : A → X → X) (read : X → Y)
    (policy : List Y → A) (comm : ∀ a x, step a (s x) = s (step a x))
    (blind : ∀ x, read (s x) = read x) (n : Nat) (x : X) (history : List Y) :
    transcript step read policy n (s x) history = transcript step read policy n x history := by
  induction n generalizing x history with
  | zero => rfl
  | succ n ih => simp only [transcript, blind, comm, ih]

/-- A discrepancy superposed on a background evolves independently under an
additive step. This applies, in particular, to a signed mirror transfer. -/
theorem evolve_additive [Add X] (step : X → X)
    (addStep : ∀ u v, step (u+v) = step u + step v) (n : Nat) (x δ : X) :
    evolve step n (x+δ) = evolve step n x + evolve step n δ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evolve, ih, addStep]

theorem later_transfer_visible_iff [Add X] (step : X → X) (read : X → Rat)
    (addStep : ∀ u v, step (u+v) = step u + step v)
    (addRead : ∀ u v, read (u+v) = read u + read v) (x δ : X) :
    (∃ n, 0<n ∧ read (evolve step n (x+δ)) ≠ read (evolve step n x)) ↔
      ∃ n, 0<n ∧ read (evolve step n δ) ≠ 0 := by
  simp only [evolve_additive step addStep, addRead]
  constructor <;> rintro ⟨n,hn,h⟩ <;> exact ⟨n,hn,by grind⟩

section SignedTransfers
variable [Add X] [Neg X]

/-- A symmetric linear sensor ignores the signed odd discrepancy on an arbitrary background,
even when the action at each step is chosen from the observed history. -/
theorem adaptive_odd_transfer_blind (s : X → X) (step : A → X → X)
    (read : X → Rat) (policy : List Rat → A)
    (comm : ∀ a v, step a (s v) = s (step a v))
    (sumStep : ∀ a u v, step a (u+v) = step a u + step a v)
    (negStep : ∀ a v, step a (-v) = -step a v)
    (blind : ∀ v, read (s v) = read v)
    (sumRead : ∀ u v, read (u+v) = read u + read v)
    (negRead : ∀ v, read (-v) = -read v)
    (n : Nat) (x δ : X) (odd : s δ = -δ) (history : List Rat) :
    transcript step read policy n (x+δ) history = transcript step read policy n x history := by
  induction n generalizing x δ history with
  | zero => rfl
  | succ n ih =>
    have h := blind δ
    rw [odd, negRead] at h
    have zero : read δ = 0 := by grind
    have same : read (x+δ) = read x := by rw [sumRead, zero]; grind
    have nextOdd (a : A) : s (step a δ) = -step a δ := by rw [← comm, odd, negStep]
    simp only [transcript, same, sumStep]
    apply ih _ _ (nextOdd _)

theorem evolved_odd_transfer_blind (s step : X → X) (read : X → Rat)
    (comm : ∀ v, step (s v) = s (step v))
    (sumStep : ∀ u v, step (u+v) = step u + step v)
    (negStep : ∀ v, step (-v) = -step v)
    (blind : ∀ v, read (s v) = read v)
    (sumRead : ∀ u v, read (u+v) = read u + read v)
    (negRead : ∀ v, read (-v) = -read v)
    (n : Nat) (x δ : X) (odd : s δ = -δ) :
    read (evolve step n (x+δ)) = read (evolve step n x) := by
  have flip := evolve_commutes Neg.neg step negStep n δ
  have hs := future_reading_blind s step read comm blind n δ
  rw [odd, flip, negRead] at hs
  rw [evolve_additive step sumStep, sumRead]
  grind

end SignedTransfers

end Obelisk
