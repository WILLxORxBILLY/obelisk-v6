import ObeliskV6.Bridges.PairingDiagramNormalForm

/-!
# Finite sums in the syntactic planar presentation

Lean core only. **Forced linear normalization (no new choice):** finite-sum identities inside the syntactic planar cup-cap quotient of `PairingIsingDiagramSyntax`.

All normalization identities here use the defining linear relations. The
lists are finite formal sums; they are not identified through an operator
representation.
-/

namespace ObeliskV6.Bridges.PairingDiagramLinear

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramNormalForm

instance {n m : Nat} : Trans (@Related n m) (@Related n m) (@Related n m) where
  trans := Related.trans

theorem add_zero {n m : Nat} (t : Term n m) :
    Related (.add t (.zero n m)) t :=
  Related.trans (Related.add_comm _ _) (Related.zero_add _)

def termSum {n m : Nat} : List (Term n m) → Term n m
  | [] => .zero n m
  | t :: ts => .add t (termSum ts)

def weightedSum {n m : Nat} {α : Type} (f : α → Term n m)
    (xs : List (Scalar × α)) : Term n m :=
  termSum (xs.map (fun (a, x) => .scale a (f x)))

abbrev CupCombination (m : Nat) := List (Scalar × CupWord m)

def sumTerms {m : Nat} (c : CupCombination m) : Term 0 (2 * m) :=
  weightedSum term c

def scaleCombination {α : Type} (a : Scalar) (c : List (Scalar × α)) :
    List (Scalar × α) := c.map (fun (b, x) => (a * b, x))

def bindCombination {α β : Type} (c : List (Scalar × α))
    (f : α → List (Scalar × β)) : List (Scalar × β) :=
  c.flatMap (fun (a, x) => scaleCombination a (f x))

theorem termSum_append {n m : Nat} (xs ys : List (Term n m)) :
    Related (termSum (xs ++ ys)) (.add (termSum xs) (termSum ys)) := by
  induction xs with
  | nil => exact Related.symm (Related.zero_add _)
  | cons t ts ih =>
    exact Related.trans (Related.add_congr (Related.refl t) ih)
      (Related.symm (Related.add_assoc _ _ _))

theorem termSum_congr {n m : Nat} {α : Type} (xs : List α)
    (f g : α → Term n m) (h : ∀ x, x ∈ xs → Related (f x) (g x)) :
    Related (termSum (xs.map f)) (termSum (xs.map g)) := by
  induction xs with
  | nil => exact Related.refl _
  | cons x xs ih =>
    apply Related.add_congr (h x (by simp))
    exact ih (fun y hy => h y (by simp [hy]))

theorem scale_termSum {n m : Nat} (a : Scalar) (xs : List (Term n m)) :
    Related (.scale a (termSum xs)) (termSum (xs.map (.scale a))) := by
  induction xs with
  | nil => exact Related.scale_zero_term a
  | cons t ts ih =>
    exact Related.trans (Related.scale_add _ _ _)
      (Related.add_congr (Related.refl _) ih)

theorem comp_termSum_right {n m k : Nat} (d : Term m k)
    (xs : List (Term n m)) :
    Related (.comp d (termSum xs)) (termSum (xs.map (.comp d))) := by
  induction xs with
  | nil => exact Related.comp_zero_right d
  | cons t ts ih =>
    exact Related.trans (Related.comp_add_right _ _ _)
      (Related.add_congr (Related.refl _) ih)

theorem comp_termSum_left {n m k : Nat} (xs : List (Term m k)) (d : Term n m) :
    Related (.comp (termSum xs) d) (termSum (xs.map (fun t => .comp t d))) := by
  induction xs with
  | nil => exact Related.comp_zero_left d
  | cons t ts ih =>
    exact Related.trans (Related.comp_add_left _ _ _)
      (Related.add_congr (Related.refl _) ih)

theorem weightedSum_append {n m : Nat} {α : Type} (f : α → Term n m)
    (xs ys : List (Scalar × α)) :
    Related (weightedSum f (xs ++ ys)) (.add (weightedSum f xs) (weightedSum f ys)) := by
  simp only [weightedSum, List.map_append]
  exact termSum_append _ _

theorem weightedSum_scale {n m : Nat} {α : Type} (f : α → Term n m)
    (a : Scalar) (xs : List (Scalar × α)) :
    Related (.scale a (weightedSum f xs)) (weightedSum f (scaleCombination a xs)) := by
  induction xs with
  | nil => exact Related.scale_zero_term a
  | cons bx xs ih =>
    rcases bx with ⟨b, x⟩
    exact Related.trans (Related.scale_add _ _ _)
      (Related.add_congr (Related.scale_scale _ _ _) ih)

theorem weightedSum_congr {n m : Nat} {α : Type} (xs : List (Scalar × α))
    (f g : α → Term n m) (h : ∀ x, Related (f x) (g x)) :
    Related (weightedSum f xs) (weightedSum g xs) := by
  apply termSum_congr
  intro ax _
  exact Related.scale_congr ax.1 (h ax.2)

theorem comp_weightedSum {n m k : Nat} {α : Type} (d : Term m k)
    (f : α → Term n m) (xs : List (Scalar × α)) :
    Related (.comp d (weightedSum f xs)) (weightedSum (fun x => .comp d (f x)) xs) := by
  induction xs with
  | nil => exact Related.comp_zero_right d
  | cons ax xs ih =>
    rcases ax with ⟨a, x⟩
    exact Related.trans (Related.comp_add_right _ _ _)
      (Related.add_congr (Related.comp_scale_right _ _ _) ih)

theorem weightedSum_bind {n m : Nat} {α β : Type} (f : β → Term n m)
    (xs : List (Scalar × α)) (g : α → List (Scalar × β)) :
    Related (weightedSum (fun x => weightedSum f (g x)) xs)
      (weightedSum f (bindCombination xs g)) := by
  induction xs with
  | nil => exact Related.refl _
  | cons ax xs ih =>
    rcases ax with ⟨a, x⟩
    exact Related.trans
      (Related.add_congr (weightedSum_scale f a (g x)) ih)
      (Related.symm (weightedSum_append f _ _))

theorem weightedSum_single {n m : Nat} {α : Type} (f : α → Term n m)
    (a : Scalar) (x : α) : Related (weightedSum f [(a, x)]) (.scale a (f x)) :=
  add_zero _

theorem sumTerms_append {m : Nat} (c d : CupCombination m) :
    Related (sumTerms (c ++ d)) (.add (sumTerms c) (sumTerms d)) :=
  weightedSum_append term c d

theorem sumTerms_scale {m : Nat} (a : Scalar) (c : CupCombination m) :
    Related (.scale a (sumTerms c)) (sumTerms (scaleCombination a c)) :=
  weightedSum_scale term a c

theorem sumTerms_single {m : Nat} (a : Scalar) (w : CupWord m) :
    Related (sumTerms [(a, w)]) (.scale a (term w)) :=
  weightedSum_single term a w

theorem term_sumTerms_single {m : Nat} (w : CupWord m) :
    Related (term w) (sumTerms [(1, w)]) :=
  Related.symm (Related.trans (sumTerms_single 1 w) (Related.scale_one _))

end ObeliskV6.Bridges.PairingDiagramLinear
