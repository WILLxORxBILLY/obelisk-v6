import Obelisk.EndpointKernel

/-!
# The weight on one pair from weights on bands

Lean core only. Finite sums of rationals; no distance, angle, measure or step in time.

* `all_bands_recover`: the weight on the pair `(i, j)` is a mixed second difference of the weights
  contained in the half-open bands `[a, b)`.
* `mass_from_inner_bands`: the two total profiles and the bands strictly inside the range fix the
  weight on every pair.
* `omitted_band_swap`: leaving out any one band admits two assignments that agree on every other
  band and on both profiles.
* `four_window_blocks`: an identity for four overlapping windows on three successive blocks.

Source: obelisk-v5 `Obelisk/BandInversion.lean` (main, cfbdb4f), unchanged below this header.
-/

namespace Obelisk
/-- Half-open interval [a,b). Unordered entries are outside the ordered table. -/
def containedMass (s : Table) (a b : Nat) : Rat :=
  s.foldr (fun (i,j,w) z => (if a ≤ i ∧ i ≤ j ∧ j < b then w else 0) + z) 0

def massAt (s : Table) (i j : Nat) : Rat :=
  s.foldr (fun (x,y,w) z => (if x = i ∧ y = j then w else 0) + z) 0

/-- The mixed difference includes diagonal cells and the first bin without
an artificial negative index. Repeated entries add their masses. -/
theorem all_bands_recover (s : Table) (i j : Nat) (ordered : i ≤ j) :
    containedMass s i (j+1) - containedMass s (i+1) (j+1)
    - containedMass s i j + containedMass s (i+1) j = massAt s i j := by
  induction s with
  | nil => simp [containedMass, massAt]; grind
  | cons e t ih =>
    obtain ⟨x,y,w⟩ := e
    simp only [containedMass, massAt, List.foldr] at ih ⊢
    grind

/-- Off-diagonal sign convention of ShannonCells, using half-open windows. -/
def intervalCell (s : Nat → Nat → Rat) (i j : Nat) :=
  s i j + s (i+1) (j+1) - s (i+1) j - s i (j+1)

theorem sum_forward_difference (f : Nat → Rat) (L n : Nat) :
    sumTo n (fun i => f (L+i+1) - f (L+i)) = f (L+n) - f L := by
  induction n with
  | zero => simp only [sumTo, Nat.add_zero]; grind
  | succ n ih => simp only [sumTo, ih, Nat.add_succ]; grind

theorem interval_column (s : Nat → Nat → Rat) (empty : ∀ k, s k k = 0) (L n : Nat) :
    sumTo n (fun i => intervalCell s (L+i) (L+n)) =
    s L (L+n) + s (L+n) (L+n+1) - s L (L+n+1) := by
  let f := fun i => s i (L+n+1) - s i (L+n)
  have cell (i : Nat) : intervalCell s (L+i) (L+n) = f (L+i+1) - f (L+i) := by
    unfold intervalCell f; grind
  rw [show (fun i => intervalCell s (L+i) (L+n)) = _ from funext cell, sum_forward_difference f]
  simp only [f, empty]; grind

theorem interval_window_telescopes (s : Nat → Nat → Rat) (empty : ∀ k, s k k = 0) (L n : Nat) :
    sumTo n (fun j => sumTo j (fun i => intervalCell s (L+i) (L+j))) =
      sumTo n (fun j => s (L+j) (L+j+1)) - s L (L+n) := by
  induction n with
  | zero => simp only [sumTo, Nat.add_zero, empty]; grind
  | succ n ih =>
    rw [sumTo, sumTo, ih, interval_column s empty L n]
    simp only [Nat.add_succ]; grind
/-- Off-diagonal interval cells in a half-open window of length n. -/
def windowScore (s : Nat → Nat → Rat) (L n : Nat) : Rat :=
  sumTo n (fun j => sumTo j (fun i => intervalCell s (L+i) (L+j)))

theorem window_diagonal_append (f : Nat → Rat) (L a b : Nat) :
    sumTo (a+b) (fun j => f (L+j)) =
    sumTo a (fun j => f (L+j)) + sumTo b (fun j => f (L+a+j)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumTo]; grind
  | succ b ih =>
    simp only [sumTo, Nat.add_assoc]; grind

/-- Four overlapping windows on three successive blocks. The diagonal terms
cancel, leaving the signed block combination without an entropy assumption. -/
theorem four_window_blocks (s : Nat → Nat → Rat) (empty : ∀ k, s k k = 0) (L a b c : Nat) :
    windowScore s L (a+b+c) - windowScore s L (a+b)
      - windowScore s (L+a) (b+c) + windowScore s (L+a) b =
    s L (L+a+b) + s (L+a) (L+a+b+c) - s (L+a) (L+a+b) - s L (L+a+b+c) := by
  let f := fun j => s j (j+1)
  have score (l n : Nat) : windowScore s l n = sumTo n (fun j => f (l+j)) - s l (l+n) :=
    interval_window_telescopes s empty l n
  simp only [score]
  rw [Nat.add_assoc a b c, window_diagonal_append f L a (b+c), window_diagonal_append f L a b]
  simp only [Nat.add_assoc]; grind

section EndpointProfiles
open EndpointKernel

private theorem band_from_endpoints (n a b : Nat) (s : Table) (hs : fits n s)
    (F G : Nat → Rat)
    (repr : ∀ i j, i ≤ j → j < n →
      (if a ≤ i ∧ j < b then (1 : Rat) else 0) = F i + G j) :
    containedMass s a b = sumTo n (fun k => F k * radialTotal s k + G k * verticalTotal s k) := by
  rw [← separated_reading n F G s hs]
  induction s with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨i,j,w⟩ := e
    have h := hs (i,j,w) (List.mem_cons_self ..)
    have tail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    simp only [containedMass, reading, List.foldr] at tail ⊢
    rw [tail, ← repr i j h.1 h.2]
    have ij : i ≤ j := h.1
    grind

/-- Two endpoint profiles and the windows strictly inside the endpoint range
determine every cell mass, including diagonal cells and repeated entries. -/
theorem mass_from_inner_bands (n : Nat) (s t : Table) (hs : fits n s) (ht : fits n t)
    (profiles : ∀ k, k < n → radialTotal s k = radialTotal t k ∧ verticalTotal s k = verticalTotal t k)
    (inner : ∀ a b, 0 < a → a < b → b < n → containedMass s a b = containedMass t a b)
    (i j : Nat) (ij : i ≤ j) (jn : j < n) : massAt s i j = massAt t i j := by
  have bands (a b : Nat) (bn : b ≤ n) : containedMass s a b = containedMass t a b := by
    by_cases inside : 0 < a ∧ a < b ∧ b < n
    · exact inner a b inside.1 inside.2.1 inside.2.2
    have rep : ∃ F G : Nat → Rat, ∀ i j, i ≤ j → j < n →
        (if a ≤ i ∧ j < b then (1 : Rat) else 0) = F i + G j := by
      by_cases empty : b ≤ a
      · exact ⟨fun _ => 0, fun _ => 0, by intros; grind⟩
      by_cases left : a = 0
      · exact ⟨fun _ => 0, fun j => if j < b then 1 else 0, by intros; grind⟩
      · have right : b = n := by omega
        exact ⟨fun i => if a ≤ i then 1 else 0, fun _ => 0, by intros; grind⟩
    obtain ⟨F,G,h⟩ := rep
    rw [band_from_endpoints n a b s hs F G h, band_from_endpoints n a b t ht F G h]
    have z := sumTo_zero n (fun k =>
      (F k * radialTotal s k + G k * verticalTotal s k) -
      (F k * radialTotal t k + G k * verticalTotal t k)) (by
        intro k hk
        rw [(profiles k hk).1, (profiles k hk).2]; grind)
    rw [← sumTo_sub] at z
    grind
  rw [← all_bands_recover s i j ij, ← all_bands_recover t i j ij,
    bands i (j+1) (by omega), bands (i+1) (j+1) (by omega),
    bands i j (by omega), bands (i+1) j (by omega)]

/-- Removing any one of the proposed windows admits a pair of normalized
positive preparations that agree on every other window and both profiles. -/
theorem omitted_band_swap (n a b : Nat) (ha : 0 < a) (hab : a < b) (hb : b < n) :
    let s : Table := [(a-1,b-1,1/2),(a,b,1/2)]
    let t : Table := [(a-1,b,1/2),(a,b-1,1/2)]
    fits n s ∧ fits n t ∧
    (∀ k, radialTotal s k = radialTotal t k ∧ verticalTotal s k = verticalTotal t k) ∧
    (∀ l r, containedMass s l r - containedMass t l r =
      if l=a ∧ r=b then -(1/2 : Rat) else 0) := by
  dsimp only
  refine ⟨?_, ?_, fun k => swapped_pairs_same_totals _ _ _ _ k _, ?_⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only <;> omega
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only <;> omega
  · intro l r
    simp only [containedMass, List.foldr]
    grind

end EndpointProfiles
end Obelisk
