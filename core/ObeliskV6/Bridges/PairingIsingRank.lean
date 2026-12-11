import ObeliskV6.Bridges.PairingIntervalStates
import ObeliskV6.Bridges.PairingIsingLinear

/-!
# Exact rank and radical of the all-size Ising loop Gram form

Lean core only. **Forced rank and radical over the chosen coefficient ring `Scalar = ℚ[δ]`
(`δ² = 2`) and `PairingOperationalJoin` coordinates:** constructive linear algebra without Mathlib
`finrank`.
The index n means n+1 cells, hence 2*(n+1) endpoints. The actual interval
pairings form a free basis of the loop-row space, indexed by the complete,
duplicate-free list Basis.words n of length 2^n. This is an explicit rank
certificate, with inverse coefficient extraction, without Mathlib finrank.

FormalSum is a finite list of weighted valid noncrossing raw partner lists.
Its loop pairing is the existing executable loop count extended bilinearly.
The Gram radical equals the kernel of the concrete realization. The quotient
by equality of loop rows has explicit inverse maps to Cube n -> Scalar;
addition and scalar multiplication agree with those on formal sums.

No positivity, real embedding, or faithfulness of rectangular diagram maps
is needed or asserted. The separate zero-cell vacuum is not indexed here.
-/

namespace ObeliskV6.Bridges.PairingIsingRank

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Basis
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingIntervalLists
open ObeliskV6.Bridges.PairingIntervalStates
open ObeliskV6.Bridges.PairingIsingLinear

/-- The actual interval partner list, carrying its checked hypotheses. -/
def intervalMatching (n : Nat) (s : BitWord n) : Matching n where
  raw := intervalPairing n s
  valid := intervalPairing_isPairing n s
  nc := intervalPairing_nonCrossing n s
  size := intervalPairing_length n s

theorem intervalMatching_injective (n : Nat) :
    Function.Injective (intervalMatching n) := by
  intro s t h
  exact intervalPairing_injective n (congrArg Matching.raw h)

theorem intervalMatching_state (n : Nat) (s : BitWord n) :
    PairingIsingLinear.state n (intervalMatching n s) = Duality.basisVector n s := by
  funext x
  exact pairingState_intervalPairing_cube n s x

/-- A concrete finite sum of the 2^n interval matchings. -/
def intervalCombination (n : Nat) (a : BitWord n → Scalar) : FormalSum n :=
  (words n).map (fun s => (a s, intervalMatching n s))

private theorem scalar_sum_append (xs ys : List Scalar) :
    Scalar.sum (xs ++ ys) = Scalar.sum xs + Scalar.sum ys := by
  induction xs with
  | nil => simp only [List.nil_append, Scalar.sum]; grind
  | cons a xs ih => simp only [List.cons_append, Scalar.sum, ih]; grind

private theorem sum_words_list (n : Nat) (f : BitWord n → Scalar) :
    Scalar.sum ((words n).map f) = sumWords n f := by
  induction n with
  | zero =>
    change f () + 0 = f ()
    grind
  | succ n ih =>
    change (Bool × BitWord n → Scalar) at f
    change Scalar.sum
      (((words n).map (fun w => (false, w)) ++
        (words n).map (fun w => (true, w))).map f) =
      sumWords n (fun w => f (false, w)) + sumWords n (fun w => f (true, w))
    rw [List.map_append, scalar_sum_append]
    simp only [List.map_map, Function.comp_def]
    rw [ih, ih]

private theorem realize_map {α : Type} (n : Nat) (xs : List α)
    (a : α → Scalar) (p : α → Matching n) (x : Cube n) :
    realize n (xs.map (fun s => (a s, p s))) x =
      Scalar.sum (xs.map (fun s => a s * PairingIsingLinear.state n (p s) x)) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change a s * PairingIsingLinear.state n (p s) x +
      realize n (xs.map (fun t => (a t, p t))) x =
      a s * PairingIsingLinear.state n (p s) x +
        Scalar.sum (xs.map (fun t => a t * PairingIsingLinear.state n (p t) x))
    rw [ih]

theorem realize_intervalCombination (n : Nat) (a : BitWord n → Scalar) :
    realize n (intervalCombination n a) = synthCube n a := by
  funext x
  unfold intervalCombination
  rw [realize_map, sum_words_list]
  change sumWords n (fun s => a s * PairingIsingLinear.state n (intervalMatching n s) x) =
    sumWords n (fun s => a s * Basis.state n s (ofCube n x))
  apply congrArg (sumWords n)
  funext s
  rw [intervalMatching_state]
  rfl

/-- The explicit inverse of interval synthesis on arbitrary coordinate vectors. -/
def coefficients (n : Nat) (f : Cube n → Scalar) : BitWord n → Scalar :=
  analyse n (fun w => f (toCube n w))

theorem realize_coefficients (n : Nat) (f : Cube n → Scalar) :
    realize n (intervalCombination n (coefficients n f)) = f := by
  rw [realize_intervalCombination]
  funext x
  exact synthCube_analyse n f x

theorem interval_coefficients_unique (n : Nat) (a b : BitWord n → Scalar)
    (h : realize n (intervalCombination n a) =
      realize n (intervalCombination n b)) : a = b := by
  rw [realize_intervalCombination, realize_intervalCombination] at h
  exact synthCube_unique n a b h

/-- Equality of all rows of the actual loop-counting Gram kernel. -/
def GramEquivalent (n : Nat) (c d : FormalSum n) : Prop :=
  ∀ q : Matching n, loopEval n c q = loopEval n d q

/-- The full coordinate realization detects precisely equality of loop rows. -/
theorem gramEquivalent_iff_realize_eq (n : Nat) (c d : FormalSum n) :
    GramEquivalent n c d ↔ realize n c = realize n d := by
  constructor
  · intro h
    have hz : (fun x => realize n c x - realize n d x) = (fun _ => 0) := by
      apply (Duality.form_basis_zero_iff n _).mp
      intro s
      rw [← intervalMatching_state n s, Duality.form_sub_left,
        ← loopEval_eq_form, ← loopEval_eq_form]
      have hs := h (intervalMatching n s)
      grind
    funext x
    have hx := congrFun hz x
    grind
  · intro h q
    rw [loopEval_eq_form, loopEval_eq_form, h]

/-- A finite combination is radical when its loop row vanishes. -/
def Radical (n : Nat) (c : FormalSum n) : Prop :=
  ∀ q : Matching n, loopEval n c q = 0

/-- The Gram radical is exactly the kernel, with neither direction assumed. -/
theorem radical_iff_realize_zero (n : Nat) (c : FormalSum n) :
    Radical n c ↔ realize n c = (fun _ => 0) := by
  change GramEquivalent n c [] ↔ realize n c = (fun _ => 0)
  rw [gramEquivalent_iff_realize_eq, realize_nil]

/-- Testing single pairings is equivalent to testing every finite combination. -/
theorem radical_iff_all_loopGram_zero (n : Nat) (c : FormalSum n) :
    Radical n c ↔ ∀ d : FormalSum n, loopGram n c d = 0 := by
  constructor
  · intro h d
    rw [loopGram_eq_form, (radical_iff_realize_zero n c).mp h,
      Duality.form_zero_left]
  · intro h q
    rw [← loopGram_single_right]
    exact h [(1, q)]

theorem gramEquivalent_iff_difference_radical (n : Nat) (c d : FormalSum n) :
    GramEquivalent n c d ↔ Radical n (c ++ scale n (-1) d) := by
  rw [gramEquivalent_iff_realize_eq, radical_iff_realize_zero, realize_sub]
  constructor
  · intro h
    funext x
    have hx := congrFun h x
    grind
  · intro h
    funext x
    have hx := congrFun h x
    grind

/-- Every loop row has unique interval coefficients, computed by `coefficients`. -/
theorem unique_interval_loop_expansion (n : Nat) (c : FormalSum n) :
    GramEquivalent n c (intervalCombination n (coefficients n (realize n c))) ∧
      ∀ a : BitWord n → Scalar,
        GramEquivalent n c (intervalCombination n a) →
          a = coefficients n (realize n c) := by
  constructor
  · apply (gramEquivalent_iff_realize_eq n _ _).mpr
    exact (realize_coefficients n (realize n c)).symm
  · intro a h
    apply interval_coefficients_unique n a (coefficients n (realize n c))
    rw [realize_coefficients]
    exact ((gramEquivalent_iff_realize_eq n _ _).mp h).symm

/--
An explicit exact-rank certificate for the actual loop kernel on 2*(n+1)
endpoints: 2^n distinct interval rows, and unique expansion of every row.
-/
theorem exact_loop_rank (n : Nat) :
    (words n).Nodup ∧
    (∀ w : BitWord n, w ∈ words n) ∧
    (words n).length = 2 ^ n ∧
    Function.Injective (intervalMatching n) ∧
    (∀ c : FormalSum n,
      ∃ a : BitWord n → Scalar,
        GramEquivalent n c (intervalCombination n a) ∧
        ∀ b : BitWord n → Scalar,
          GramEquivalent n c (intervalCombination n b) → b = a) := by
  refine ⟨words_nodup n, words_complete n, words_length n,
    intervalMatching_injective n, ?_⟩
  intro c
  exact ⟨coefficients n (realize n c), unique_interval_loop_expansion n c⟩

/-- Quotient relation defined by the executable loop form itself. -/
def gramSetoid (n : Nat) : Setoid (FormalSum n) where
  r := GramEquivalent n
  iseqv := ⟨fun _ _ => rfl,
    fun h q => (h q).symm,
    fun h₁ h₂ q => (h₁ q).trans (h₂ q)⟩

abbrev GramQuotient (n : Nat) := Quotient (gramSetoid n)

def quotientToCoordinates (n : Nat) : GramQuotient n → (Cube n → Scalar) :=
  Quotient.lift (realize n) (fun c d h => (gramEquivalent_iff_realize_eq n c d).mp h)

def coordinatesToQuotient (n : Nat) (f : Cube n → Scalar) : GramQuotient n :=
  Quotient.mk _ (intervalCombination n (coefficients n f))

theorem quotientToCoordinates_mk (n : Nat) (c : FormalSum n) :
    quotientToCoordinates n (Quotient.mk _ c) = realize n c := rfl

theorem coordinates_round_trip (n : Nat) (f : Cube n → Scalar) :
    quotientToCoordinates n (coordinatesToQuotient n f) = f :=
  realize_coefficients n f

theorem quotient_round_trip (n : Nat) (q : GramQuotient n) :
    coordinatesToQuotient n (quotientToCoordinates n q) = q := by
  refine Quotient.inductionOn q ?_
  intro c
  apply Quotient.sound
  apply (gramEquivalent_iff_realize_eq n _ _).mpr
  exact realize_coefficients n (realize n c)

theorem quotient_coordinates_injective (n : Nat) :
    Function.Injective (quotientToCoordinates n) := by
  intro q r h
  have hi := congrArg (coordinatesToQuotient n) h
  simpa only [quotient_round_trip] using hi

theorem quotient_coordinates_surjective (n : Nat) :
    Function.Surjective (quotientToCoordinates n) := by
  intro f
  exact ⟨coordinatesToQuotient n f, coordinates_round_trip n f⟩

/-- Addition, specified by coordinates and proved to agree with formal addition. -/
def quotientAdd (n : Nat) (q r : GramQuotient n) : GramQuotient n :=
  coordinatesToQuotient n (fun x =>
    quotientToCoordinates n q x + quotientToCoordinates n r x)

def quotientScale (n : Nat) (a : Scalar) (q : GramQuotient n) : GramQuotient n :=
  coordinatesToQuotient n (fun x => a * quotientToCoordinates n q x)

theorem quotientToCoordinates_add (n : Nat) (q r : GramQuotient n) :
    quotientToCoordinates n (quotientAdd n q r) =
      (fun x => quotientToCoordinates n q x + quotientToCoordinates n r x) :=
  coordinates_round_trip n _

theorem quotientToCoordinates_scale (n : Nat) (a : Scalar) (q : GramQuotient n) :
    quotientToCoordinates n (quotientScale n a q) =
      (fun x => a * quotientToCoordinates n q x) :=
  coordinates_round_trip n _

theorem quotientAdd_mk (n : Nat) (c d : FormalSum n) :
    quotientAdd n (Quotient.mk _ c) (Quotient.mk _ d) = Quotient.mk _ (c ++ d) := by
  apply quotient_coordinates_injective n
  rw [quotientToCoordinates_add, quotientToCoordinates_mk,
    quotientToCoordinates_mk, quotientToCoordinates_mk, realize_append]

theorem quotientScale_mk (n : Nat) (a : Scalar) (c : FormalSum n) :
    quotientScale n a (Quotient.mk _ c) = Quotient.mk _ (scale n a c) := by
  apply quotient_coordinates_injective n
  rw [quotientToCoordinates_scale, quotientToCoordinates_mk,
    quotientToCoordinates_mk, realize_scale]

/-- The quotient form is exactly the finite, nondegenerate coordinate form. -/
def quotientForm (n : Nat) (q r : GramQuotient n) : Scalar :=
  Duality.form n (quotientToCoordinates n q) (quotientToCoordinates n r)

theorem quotientForm_mk (n : Nat) (c d : FormalSum n) :
    quotientForm n (Quotient.mk _ c) (Quotient.mk _ d) = loopGram n c d :=
  (loopGram_eq_form n c d).symm

theorem quotientForm_nondegenerate (n : Nat) (q : GramQuotient n)
    (h : ∀ r : GramQuotient n, quotientForm n q r = 0) :
    q = Quotient.mk _ [] := by
  apply quotient_coordinates_injective n
  rw [quotientToCoordinates_mk, realize_nil]
  apply Duality.form_nondegenerate n
  intro v
  have hv := h (coordinatesToQuotient n v)
  simpa only [quotientForm, coordinates_round_trip] using hv

end ObeliskV6.Bridges.PairingIsingRank
