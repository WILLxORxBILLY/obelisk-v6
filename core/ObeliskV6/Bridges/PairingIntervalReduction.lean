import ObeliskV6.Bridges.PairingDiagramState
import ObeliskV6.Bridges.PairingIntervalStates
import ObeliskV6.Bridges.PairingPlanarIdeal
import ObeliskV6.Bridges.PairingDiagramLinear
import ObeliskV6.Bridges.PairingDiagramVacuum

/-!
# Interval-cup reduction modulo the independently generated local relation

The interval words are concrete cup expressions for the raw interval pairings.
The reduction uses only disjoint-cup interchange and the local bent f3 relation;
coordinate evaluation is reserved for identifying the resulting coefficients.
-/

namespace ObeliskV6.Bridges.PairingIntervalReduction

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Basis
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramNormalForm
open ObeliskV6.Bridges.PairingDiagramState
open ObeliskV6.Bridges.PairingIntervalLists
open ObeliskV6.Bridges.PairingPlanarIdeal

/-- True inserts a leading cup; false extends the first interval. -/
def intervalWord : (n : Nat) → BitWord n → CupWord (n + 1)
  | 0, _ => .insert 0 .empty
  | n + 1, (b, s) =>
      .insert ⟨if b then 0 else 1, by cases b <;> simp <;> omega⟩ (intervalWord n s)

theorem decode_intervalWord (n : Nat) (s : BitWord n) :
    decode (intervalWord n s) = intervalPairing n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨b, s⟩
    change insertCup (decode (intervalWord n s)) (if b then 0 else 1) =
      insertCup (intervalPairing n s) (if b then 0 else 1)
    rw [ih]

/-- The syntactic interval words retain the already checked exact basis vectors. -/
theorem intervalWord_state (n : Nat) (s : BitWord n) (x : Cube n) :
    eval (term (intervalWord n s)) initialState (PathCoordinates.vacuumPath n x) =
      state n s (ofCube n x) := by
  rw [cupWord_pairingState, decode_intervalWord]
  exact PairingIntervalStates.pairingState_intervalPairing_cube n s x

abbrev IntervalCombination (n : Nat) := List (Scalar × BitWord n)

def intervalSum (n : Nat) : IntervalCombination n → Term 0 (2 * (n + 1))
  | [] => .zero 0 (2 * (n + 1))
  | (a, s) :: rest => .add (.scale a (term (intervalWord n s))) (intervalSum n rest)

def prefixCombination {n : Nat} (b : Bool) (xs : IntervalCombination n) :
    IntervalCombination (n + 1) := xs.map (fun (a, s) => (a, (b, s)))

def scaleCombination {n : Nat} (a : Scalar) (xs : IntervalCombination n) :
    IntervalCombination n := xs.map (fun (z, s) => (a * z, s))

def prefixCup (n : Nat) (b : Bool) : Term (2 * (n + 1)) (2 * (n + 2)) :=
  .cup (2 * (n + 1)) ⟨if b then 0 else 1, by cases b <;> simp <;> omega⟩

theorem term_intervalWord_succ (n : Nat) (b : Bool) (s : BitWord n) :
    term (intervalWord (n + 1) (b, s)) =
      .comp (prefixCup n b) (term (intervalWord n s)) := rfl

private theorem related_add_zero {n m : Nat} (d : Term n m) :
    Related (.add d (.zero n m)) d :=
  .trans (.add_comm _ _) (.zero_add _)

theorem intervalSum_single (n : Nat) (s : BitWord n) :
    Related (term (intervalWord n s)) (intervalSum n [(1, s)]) := by
  apply Related.symm
  exact .trans (.add_congr (.scale_one _) (.refl _)) (related_add_zero _)

theorem intervalSum_prefix (n : Nat) (b : Bool) (xs : IntervalCombination n) :
    Related (.comp (prefixCup n b) (intervalSum n xs))
      (intervalSum (n + 1) (prefixCombination b xs)) := by
  induction xs with
  | nil => exact .comp_zero_right _
  | cons x xs ih =>
    rcases x with ⟨a, s⟩
    exact .trans (.comp_add_right _ _ _)
      (.add_congr (.comp_scale_right _ _ _) ih)

theorem intervalSum_append (n : Nat) (xs ys : IntervalCombination n) :
    Related (intervalSum n (xs ++ ys)) (.add (intervalSum n xs) (intervalSum n ys)) := by
  induction xs with
  | nil => exact .symm (.zero_add _)
  | cons x xs ih =>
    rcases x with ⟨a, s⟩
    exact .trans (.add_congr (.refl _) ih) (.symm (.add_assoc _ _ _))

theorem intervalSum_scale (n : Nat) (a : Scalar) (xs : IntervalCombination n) :
    Related (.scale a (intervalSum n xs)) (intervalSum n (scaleCombination a xs)) := by
  induction xs with
  | nil => exact .scale_zero_term _
  | cons x xs ih =>
    rcases x with ⟨z, s⟩
    exact .trans (.scale_add _ _ _) (.add_congr (.scale_scale _ _ _) ih)

theorem intervalSum_eq_sumTerms (n : Nat) (xs : IntervalCombination n) :
    intervalSum n xs = PairingDiagramLinear.sumTerms
      (xs.map (fun (a, s) => (a, intervalWord n s))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, s⟩
    simp only [intervalSum, List.map_cons, PairingDiagramLinear.sumTerms,
      PairingDiagramLinear.weightedSum, PairingDiagramLinear.termSum]
    exact congrArg (Term.add (.scale a (term (intervalWord n s)))) ih

private theorem insert_small (n : Nat) (i : Fin (2 * (n + 1) + 1))
    (s : BitWord n) (hi : i.val ≤ 1) :
    ∃ xs : IntervalCombination (n + 1),
      EqMod (term (.insert i (intervalWord n s))) (intervalSum (n + 1) xs) := by
  have hcases : i.val = 0 ∨ i.val = 1 := by omega
  rcases hcases with h | h
  · have heq : i = (⟨0, by omega⟩ : Fin (2 * (n + 1) + 1)) := Fin.ext h
    rw [heq]
    exact ⟨[(1, (true, s))], .ofRelated (intervalSum_single (n + 1) (true, s))⟩
  · have heq : i = (⟨1, by omega⟩ : Fin (2 * (n + 1) + 1)) := Fin.ext h
    rw [heq]
    exact ⟨[(1, (false, s))], .ofRelated (intervalSum_single (n + 1) (false, s))⟩

/-- A later insertion commutes past the first interval cup. -/
theorem interval_insert_commute (n : Nat) (b : Bool) (s : BitWord n)
    (i : Fin (2 * (n + 2) + 1)) (hi : (if b then 0 else 1) + 2 ≤ i.val) :
    ∃ j : Fin (2 * (n + 1) + 1),
      Related (term (.insert i (intervalWord (n + 1) (b, s))))
        (.comp (prefixCup (n + 1) b) (term (.insert j (intervalWord n s)))) := by
  let j : Fin (2 * (n + 1) + 1) := ⟨i.val - 2, by have hi' := i.isLt; omega⟩
  let k : Fin (2 * (n + 1) + 1) :=
    ⟨if b then 0 else 1, by cases b <;> simp <;> omega⟩
  have hkj : k.val ≤ j.val := by dsimp [k, j]; omega
  have hiEq : i = shiftIndex j := by
    apply Fin.ext
    dsimp [shiftIndex, j]
    omega
  refine ⟨j, ?_⟩
  rw [hiEq]
  exact Related.symm (insert_related_comm k j hkj (intervalWord n s))

def obstructionCombination (n : Nat) (s : BitWord n) : IntervalCombination (n + 2) :=
  [(delta, (false, (false, s))), (-1, (true, (false, s))),
    (-1, (false, (true, s))), (delta, (true, (true, s)))]

private def ObstructionLaw : Prop :=
  ∀ (n : Nat) (s : BitWord n),
    EqMod (term (.insert (⟨2, by omega⟩ : Fin (2 * (n + 2) + 1))
      (intervalWord (n + 1) (false, s)))) (intervalSum (n + 2) (obstructionCombination n s))

private theorem obstruction_law : ObstructionLaw := by
  intro n s
  have hp (z : Scalar) (b c : Bool) :
      Related (.comp (.scale z (.comp (prefixCup (n + 1) b) (prefixCup n c)))
          (term (intervalWord n s)))
        (.scale z (term (intervalWord (n + 2) (b, (c, s))))) :=
    .trans (.comp_scale_left _ _ _) (.scale_congr _ (.comp_assoc _ _ _))
  apply EqMod.trans (.ofRelated (.symm (.comp_assoc _ _ _)))
  apply EqMod.trans (.comp_congr (bent_f3 (2 * n + 1)) (.refl (term (intervalWord n s))))
  apply EqMod.ofRelated
  apply Related.trans (.comp_add_left _ _ _)
  apply Related.add_congr (hp delta false false)
  apply Related.trans (.comp_add_left _ _ _)
  apply Related.add_congr (hp (-1) true false)
  apply Related.trans (.comp_add_left _ _ _)
  apply Related.add_congr (hp (-1) false true)
  exact .trans (hp delta true true) (.symm (related_add_zero _))

private theorem insert_interval_reduce_of_local (hlocal : ObstructionLaw)
    (n : Nat) (i : Fin (2 * (n + 1) + 1)) (s : BitWord n) :
    ∃ xs : IntervalCombination (n + 1),
      EqMod (term (.insert i (intervalWord n s))) (intervalSum (n + 1) xs) := by
  induction n with
  | zero =>
    by_cases hi : i.val ≤ 1
    · exact insert_small 0 i s hi
    · cases s
      have hiEq : i = (⟨2, by decide⟩ : Fin 3) := by
        apply Fin.ext
        change i.val = 2
        have hi' := i.isLt
        omega
      rw [hiEq]
      refine ⟨[(1, (true, ()))], .trans ?_ (.ofRelated (intervalSum_single 1 (true, ())))⟩
      exact .ofRelated (.symm (insert_related_comm (m := 0) (0 : Fin 1) (0 : Fin 1) (by decide) .empty))
  | succ n ih =>
    by_cases hi : i.val ≤ 1
    · exact insert_small (n + 1) i s hi
    · rcases s with ⟨b, s⟩
      have hreduce (hbound : (if b then 0 else 1) + 2 ≤ i.val) :
          ∃ xs : IntervalCombination (n + 2),
            EqMod (term (.insert i (intervalWord (n + 1) (b, s))))
              (intervalSum (n + 2) xs) := by
        obtain ⟨j, hj⟩ := interval_insert_commute n b s i hbound
        obtain ⟨xs, hs⟩ := ih j s
        refine ⟨prefixCombination b xs, .trans (.ofRelated hj) ?_⟩
        exact .trans (.comp_congr (.refl _) hs) (.ofRelated (intervalSum_prefix (n + 1) b xs))
      cases b
      · by_cases hi₂ : i.val = 2
        · have hiEq : i = (⟨2, by omega⟩ : Fin (2 * (n + 2) + 1)) := Fin.ext hi₂
          rw [hiEq]
          exact ⟨obstructionCombination n s, hlocal n s⟩
        · apply hreduce
          simp only [Bool.false_eq_true, ite_false]
          omega
      · apply hreduce
        simp only [ite_true]
        omega

private theorem cup_intervalSum_reduce_of_local (hlocal : ObstructionLaw)
    (n : Nat) (i : Fin (2 * (n + 1) + 1)) (xs : IntervalCombination n) :
    ∃ ys : IntervalCombination (n + 1),
      EqMod (.comp (.cup (2 * (n + 1)) i) (intervalSum n xs)) (intervalSum (n + 1) ys) := by
  induction xs with
  | nil => exact ⟨[], .ofRelated (.comp_zero_right _)⟩
  | cons x xs ih =>
    rcases x with ⟨a, s⟩
    obtain ⟨ys, hs⟩ := insert_interval_reduce_of_local hlocal n i s
    obtain ⟨zs, hz⟩ := ih
    refine ⟨scaleCombination a ys ++ zs, .trans (.ofRelated (.comp_add_right _ _ _)) ?_⟩
    apply EqMod.trans
      (.add_congr (.trans (.ofRelated (.comp_scale_right _ _ _)) (.scale_congr a hs)) hz)
    exact .trans (.add_congr (.ofRelated (intervalSum_scale (n + 1) a ys)) (.refl _))
      (.symm (.ofRelated (intervalSum_append (n + 1) (scaleCombination a ys) zs)))

private theorem cupWord_interval_reduce_of_local (hlocal : ObstructionLaw)
    (n : Nat) (w : CupWord (n + 1)) :
    ∃ xs : IntervalCombination n, EqMod (term w) (intervalSum n xs) := by
  induction n with
  | zero =>
    cases w with
    | insert i w =>
      cases w
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst i
      exact ⟨[(1, ())], .ofRelated (intervalSum_single 0 ())⟩
  | succ n ih =>
    cases w with
    | insert i w =>
      obtain ⟨xs, hx⟩ := ih w
      obtain ⟨ys, hy⟩ := cup_intervalSum_reduce_of_local hlocal n i xs
      exact ⟨ys, .trans (.comp_congr (.refl _) hx) hy⟩

def splitCombination {n : Nat} (b : Bool) : IntervalCombination (n + 1) → IntervalCombination n
  | [] => []
  | (a, (c, s)) :: xs =>
      if c = b then (a, s) :: splitCombination b xs else splitCombination b xs

private theorem add_left_comm {n m : Nat} (a b c : Term n m) :
    Related (.add a (.add b c)) (.add b (.add a c)) :=
  .trans (.symm (.add_assoc _ _ _))
    (.trans (.add_congr (.add_comm _ _) (.refl _)) (.add_assoc _ _ _))

/-- Separate the two possible leading interval bits using only linear relations. -/
theorem intervalSum_split (n : Nat) (xs : IntervalCombination (n + 1)) :
    Related (intervalSum (n + 1) xs)
      (.add (.comp (prefixCup n false) (intervalSum n (splitCombination false xs)))
        (.comp (prefixCup n true) (intervalSum n (splitCombination true xs)))) := by
  induction xs with
  | nil =>
    exact .symm (.trans (.add_congr (.comp_zero_right _) (.comp_zero_right _)) (.zero_add _))
  | cons x xs ih =>
    rcases x with ⟨a, b, s⟩
    have hprefix (c : Bool) (ys : IntervalCombination n) :
        Related (.comp (prefixCup n c)
            (.add (.scale a (term (intervalWord n s))) (intervalSum n ys)))
          (.add (.scale a (term (intervalWord (n + 1) (c, s))))
            (.comp (prefixCup n c) (intervalSum n ys))) :=
      .trans (.comp_add_right _ _ _) (.add_congr (.comp_scale_right _ _ _) (.refl _))
    cases b
    · change Related (.add (.scale a (term (intervalWord (n + 1) (false, s))))
        (intervalSum (n + 1) xs))
        (.add (.comp (prefixCup n false)
          (.add (.scale a (term (intervalWord n s)))
            (intervalSum n (splitCombination false xs))))
          (.comp (prefixCup n true) (intervalSum n (splitCombination true xs))))
      exact .trans (.add_congr (.refl _) ih)
        (.trans (.symm (.add_assoc _ _ _))
          (.add_congr (.symm (hprefix false _)) (.refl _)))
    · change Related (.add (.scale a (term (intervalWord (n + 1) (true, s))))
        (intervalSum (n + 1) xs))
        (.add (.comp (prefixCup n false) (intervalSum n (splitCombination false xs)))
          (.comp (prefixCup n true)
            (.add (.scale a (term (intervalWord n s)))
              (intervalSum n (splitCombination true xs)))))
      exact .trans (.add_congr (.refl _) ih)
        (.trans (add_left_comm _ _ _) (.add_congr (.refl _) (.symm (hprefix true _))))

private def totalCoefficient : IntervalCombination 0 → Scalar
  | [] => 0
  | (a, _) :: xs => a + totalCoefficient xs

private theorem intervalSum_zero_collect (xs : IntervalCombination 0) :
    Related (intervalSum 0 xs) (.scale (totalCoefficient xs) (term (intervalWord 0 ()))) := by
  induction xs with
  | nil => exact .symm (.scale_zero _)
  | cons x xs ih =>
    rcases x with ⟨a, s⟩
    cases s
    exact .trans (.add_congr (.refl _) ih) (.symm (.add_scale _ _ _))

theorem eval_prefix_false (n : Nat) (d : Term 0 (2 * (n + 1))) (b : Bool) (x : Cube n) :
    eval (.comp (prefixCup n false) d) initialState
        (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x)) =
      eval d initialState (PathCoordinates.vacuumPath n x) :=
  PathCupCoordinates.cup_odd_zero n false b false x (eval d initialState)

theorem eval_prefix_true (n : Nat) (d : Term 0 (2 * (n + 1))) (b : Bool) (x : Cube n) :
    eval (.comp (prefixCup n true) d) initialState
        (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x)) =
      if b = false then delta * eval d initialState (PathCoordinates.vacuumPath n x) else 0 :=
  PathCupCoordinates.cup_even_zero n false b false x (eval d initialState)

/-- An interval combination with zero coordinates is already zero by the linear presentation. -/
theorem intervalSum_zero_of_coordinates (n : Nat) (xs : IntervalCombination n)
    (hz : ∀ x : Cube n,
      eval (intervalSum n xs) initialState (PathCoordinates.vacuumPath n x) = 0) :
    Related (intervalSum n xs) (.zero 0 (2 * (n + 1))) := by
  induction n with
  | zero =>
    have hcollect := intervalSum_zero_collect xs
    have he := congrFun (eval_related hcollect initialState)
      (PathCoordinates.vacuumPath 0 (fun i => Fin.elim0 i))
    change eval (intervalSum 0 xs) initialState
        (PathCoordinates.vacuumPath 0 (fun i => Fin.elim0 i)) =
      totalCoefficient xs * eval (term (intervalWord 0 ())) initialState
        (PathCoordinates.vacuumPath 0 (fun i => Fin.elim0 i)) at he
    have hstate : eval (term (intervalWord 0 ())) initialState
        (PathCoordinates.vacuumPath 0 (fun i => Fin.elim0 i)) = delta := by
      decide +kernel
    rw [hz, hstate] at he
    have hinv := delta_inv
    have hc : totalCoefficient xs = 0 := by grind
    apply Related.trans hcollect
    rw [hc]
    exact .scale_zero _
  | succ n ih =>
    have hsplit := intervalSum_split n xs
    have hpoint (b : Bool) (x : Cube n) :
        (0 : Scalar) = eval (intervalSum n (splitCombination false xs)) initialState
            (PathCoordinates.vacuumPath n x) +
          (if b = false then delta * eval (intervalSum n (splitCombination true xs)) initialState
            (PathCoordinates.vacuumPath n x) else 0) := by
      have h := congrFun (eval_related hsplit initialState)
        (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x))
      change eval (intervalSum (n + 1) xs) initialState
        (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x)) =
        eval (.comp (prefixCup n false) (intervalSum n (splitCombination false xs))) initialState
          (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x)) +
        eval (.comp (prefixCup n true) (intervalSum n (splitCombination true xs))) initialState
          (PathCoordinates.vacuumPath (n + 1) (Endpoint.prepend b x)) at h
      rw [hz, eval_prefix_false, eval_prefix_true] at h
      exact h
    have hf : ∀ x : Cube n, eval (intervalSum n (splitCombination false xs)) initialState
        (PathCoordinates.vacuumPath n x) = 0 := by
      intro x
      have h := hpoint true x
      simp only [Bool.true_eq_false, ite_false] at h
      grind
    have ht : ∀ x : Cube n, eval (intervalSum n (splitCombination true xs)) initialState
        (PathCoordinates.vacuumPath n x) = 0 := by
      intro x
      have h := hpoint false x
      rw [hf] at h
      simp only [ite_true] at h
      have hinv := inv_delta
      grind
    exact .trans hsplit
      (.trans (.add_congr (.trans (.comp_congr (.refl _) (ih _ hf)) (.comp_zero_right _))
        (.trans (.comp_congr (.refl _) (ih _ ht)) (.comp_zero_right _))) (.zero_add _))

/-- All-position insertion closes on interval combinations modulo the local f3 ideal. -/
theorem insert_interval_reduce (n : Nat) (i : Fin (2 * (n + 1) + 1)) (s : BitWord n) :
    ∃ xs : IntervalCombination (n + 1),
      EqMod (term (.insert i (intervalWord n s))) (intervalSum (n + 1) xs) :=
  insert_interval_reduce_of_local obstruction_law n i s

/-- Every nonempty cup word has a finite interval expansion from syntactic relations. -/
theorem cupWord_interval_reduce (n : Nat) (w : CupWord (n + 1)) :
    ∃ xs : IntervalCombination n, EqMod (term w) (intervalSum n xs) :=
  cupWord_interval_reduce_of_local obstruction_law n w

theorem cupCombination_interval_reduce (n : Nat)
    (c : PairingDiagramLinear.CupCombination (n + 1)) :
    ∃ xs : IntervalCombination n, EqMod (PairingDiagramLinear.sumTerms c) (intervalSum n xs) := by
  induction c with
  | nil => exact ⟨[], .refl _⟩
  | cons x c ih =>
    rcases x with ⟨a, w⟩
    obtain ⟨xs, hx⟩ := cupWord_interval_reduce n w
    obtain ⟨ys, hy⟩ := ih
    refine ⟨scaleCombination a xs ++ ys, ?_⟩
    exact .trans (.add_congr (.scale_congr a hx) hy)
      (.trans (.add_congr (.ofRelated (intervalSum_scale n a xs)) (.refl _))
        (.symm (.ofRelated (intervalSum_append n (scaleCombination a xs) ys))))

/-- Arbitrary vacuum expressions, including caps and sums, reduce to intervals. -/
theorem vacuum_interval_reduce (n : Nat) (t : Term 0 (2 * (n + 1))) :
    ∃ xs : IntervalCombination n, EqMod t (intervalSum n xs) := by
  obtain ⟨c, hc⟩ := PairingDiagramVacuum.vacuum_normalize (n + 1) t
  obtain ⟨xs, hx⟩ := cupCombination_interval_reduce n c
  exact ⟨xs, .trans (.ofRelated hc) hx⟩

/-- The exact kernel in every nonempty even vacuum coordinate space. -/
theorem vacuum_kernel_coordinates (n : Nat) (t : Term 0 (2 * (n + 1))) :
    InIdeal t ↔ ∀ x : Cube n,
      eval t initialState (PathCoordinates.vacuumPath n x) = 0 := by
  constructor
  · intro h x
    exact congrFun (ideal_acts_zero h initialState) (PathCoordinates.vacuumPath n x)
  · intro hz
    obtain ⟨xs, hx⟩ := vacuum_interval_reduce n t
    have hs : ∀ x : Cube n, eval (intervalSum n xs) initialState
        (PathCoordinates.vacuumPath n x) = 0 := by
      intro x
      exact (congrFun (eval_eq_of_EqMod hx initialState)
        (PathCoordinates.vacuumPath n x)).symm.trans (hz x)
    exact .trans hx (.ofRelated (intervalSum_zero_of_coordinates n xs hs))

private def emptyTotal : PairingDiagramLinear.CupCombination 0 → Scalar
  | [] => 0
  | (a, _) :: xs => a + emptyTotal xs

private theorem empty_collect (xs : PairingDiagramLinear.CupCombination 0) :
    Related (PairingDiagramLinear.sumTerms xs) (.scale (emptyTotal xs) (.identity 0)) := by
  induction xs with
  | nil => exact .symm (.scale_zero _)
  | cons x xs ih =>
    rcases x with ⟨a, w⟩
    cases w
    exact .trans (.add_congr (.refl _) ih) (.symm (.add_scale _ _ _))

/-- The zero-endpoint case is ordinary scalar normalization in the presentation. -/
theorem vacuum_zero_kernel (t : Term 0 0)
    (hz : eval t initialState = PathMaps.zeroVec) : Related t (.zero 0 0) := by
  obtain ⟨xs, hx⟩ := PairingDiagramVacuum.vacuum_normalize 0 t
  have hc := empty_collect xs
  have hsum := (eval_related hx initialState).symm.trans hz
  have he := congrFun (eval_related hc initialState) (Charges.Path.nil .one)
  rw [hsum] at he
  change (0 : Scalar) = emptyTotal xs * 1 at he
  have hcoeff : emptyTotal xs = 0 := by grind
  apply Related.trans hx
  apply Related.trans hc
  rw [hcoeff]
  exact .scale_zero _

theorem vacuum_even_kernel (m : Nat) (t : Term 0 (2 * m)) :
    InIdeal t ↔ eval t initialState = PathMaps.zeroVec := by
  constructor
  · intro h
    exact ideal_acts_zero h initialState
  · intro hz
    cases m with
    | zero => exact .ofRelated (vacuum_zero_kernel t hz)
    | succ n =>
      apply (vacuum_kernel_coordinates n t).mpr
      intro x
      exact congrFun hz (PathCoordinates.vacuumPath n x)

/-- All vacuum kernels are exactly the independently generated planar f3 ideal. -/
theorem vacuum_kernel (m : Nat) (t : Term 0 m) :
    InIdeal t ↔ eval t initialState = PathMaps.zeroVec := by
  by_cases heven : m % 2 = 0
  · have hm : m = 2 * (m / 2) := by omega
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, hm⟩
    subst m
    exact vacuum_even_kernel k t
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    subst m
    have ht := PairingDiagramVacuum.vacuum_odd_zero k t
    exact ⟨fun h => ideal_acts_zero h initialState, fun _ => .ofRelated ht⟩

end ObeliskV6.Bridges.PairingIntervalReduction
