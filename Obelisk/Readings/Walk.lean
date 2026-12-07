import Obelisk.Pairs

/-!
# Reading: v1's sending rule — a two-heading walk between a cell's endpoints, and arrivals

Lean core only. Carried unchanged from obelisk-v5 `Obelisk/Pairs.lean` (main `cfbdb4f`), the
sections "v1's sending rule" and "Arrivals by bin and step", which v6's `Obelisk/Pairs.lean` does
not keep. This is a reading: it adds a law of motion (a walk with a step rule and two headings),
which the primitives do not give.

* `walk`, `kappa`: the walk and its arrival profile; `walk_mass`, `kappa_sum`: mass is kept.
* `arrivalBy`, `walk_arrival_outside`, `table_told_apart_by_arrivals`: arrivals recorded by bin
  and step separate two tables with equal endpoint totals.
* `arrivalBy_recovers_table`, `walk_arrival_recovers_table`: for any profile with a first nonzero
  step, the arrivals recover the table; `walk_arrival_blind_when_shares_cancel`: not when the two
  shares cancel.
-/

namespace Obelisk

open Lean.Grind

/-! ## v1's sending rule: a two-heading walk along the strip between a cell's endpoints -/

/-- Amounts at strip index `k`: (heading down, heading across). -/
abbrev Amt := Nat → Rat × Rat

/-- After the first step: share `pD` has moved down (index 1), share `pX` across (index 0). -/
def walkInit (pD pX : Rat) : Amt :=
  fun k => if k = 1 then (pD, 0) else if k = 0 then (0, pX) else (0, 0)

/-- One step: switch heading with chance `a`, then move one bin. Down raises the index by one,
across keeps it. -/
def walkStep (a : Rat) (u : Amt) : Amt := fun k =>
  ((if k = 0 then 0 else (1 - a) * (u (k - 1)).1 + a * (u (k - 1)).2),
   (1 - a) * (u k).2 + a * (u k).1)

/-- The state after `t + 1` steps. -/
def walk (a pD pX : Rat) : Nat → Amt
  | 0 => walkInit pD pX
  | t + 1 => walkStep a (walk a pD pX t)

/-- Total at an index, both headings. -/
def tot (u : Amt) (k : Nat) : Rat := (u k).1 + (u k).2

/-- `kappa a pD pX d m`: what a cell whose endpoints are `d` bins apart lands `m` bins along its
strip, counted from its radial bin. For `d = 0` both shares land on the one bin. -/
def kappa (a pD pX : Rat) (d : Nat) : Nat → Rat :=
  match d with
  | 0 => fun m => if m = 0 then pD + pX else 0
  | t + 1 => tot (walk a pD pX t)

theorem walk_support (a pD pX : Rat) (t k : Nat) (hk : t + 1 < k) :
    walk a pD pX t k = (0, 0) := by
  induction t generalizing k with
  | zero =>
    have h1 : k ≠ 1 := by omega
    have h0 : k ≠ 0 := by omega
    simp [walk, walkInit, h1, h0]
  | succ t ih =>
    have h0 : k ≠ 0 := by omega
    have e1 := ih (k - 1) (by omega)
    have e2 := ih k (by omega)
    simp [walk, walkStep, h0, e1, e2]; grind

/-- Nothing lands beyond the vertical bin. -/
theorem kappa_support (a pD pX : Rat) (d m : Nat) (hm : d < m) : kappa a pD pX d m = 0 := by
  cases d with
  | zero =>
    have h0 : m ≠ 0 := by omega
    simp [kappa, h0]
  | succ t =>
    have e := walk_support a pD pX t m (by omega)
    simp [kappa, tot, e]; grind

theorem walkStep_mass (a : Rat) (u : Amt) (n : Nat) :
    sumTo (n + 1) (tot (walkStep a u)) = sumTo n (tot u) + ((1 - a) * (u n).2 + a * (u n).1) := by
  induction n with
  | zero => simp only [sumTo, tot, walkStep]; grind
  | succ n ih =>
    rw [sumTo, ih]
    simp only [sumTo, tot, walkStep, Nat.add_sub_cancel]; grind

/-- The walk loses nothing, for every switching chance. -/
theorem walk_mass (a pD pX : Rat) (t : Nat) : sumTo (t + 2) (tot (walk a pD pX t)) = pD + pX := by
  induction t with
  | zero => simp [sumTo, tot, walk, walkInit]; grind
  | succ t ih =>
    have e := walk_support a pD pX t (t + 2) (by omega)
    rw [show walk a pD pX (t + 1) = walkStep a (walk a pD pX t) from rfl, walkStep_mass, ih, e]
    grind

/-- Every profile has total `pD + pX`. -/
theorem kappa_sum (a pD pX : Rat) (d : Nat) : sumTo (d + 1) (kappa a pD pX d) = pD + pX := by
  cases d with
  | zero => simp [sumTo, kappa]; grind
  | succ t => exact walk_mass a pD pX t

/-- If the two shares have nonzero sum, no profile is identically zero, and it is nonzero
somewhere on the strip `m ≤ d`. -/
theorem kappa_ne_zero (a pD pX : Rat) (hp : pD + pX ≠ 0) (d : Nat) :
    ∃ m, m ≤ d ∧ kappa a pD pX d m ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  have hz : ∀ m, m < d + 1 → kappa a pD pX d m = 0 := fun m hm =>
    Classical.byContradiction fun hne => hno ⟨m, by omega, hne⟩
  have hs := kappa_sum a pD pX d
  rw [sumTo_zero _ _ hz] at hs
  exact hp hs.symm

/-! ## Arrivals by bin and step -/

/-- Arrival at bin `k` and step `s` of a table `e` (radial bin, vertical bin ↦ mass) under a
profile `κ`: a cell with radial bin `i` and endpoints `s` bins apart lands `κ s (k - i)` of its
mass on bin `k`, at step `s`. The step is the endpoint separation by definition. Only entries with
radial bin at most vertical bin are read. -/
def arrivalBy (κ : Nat → Nat → Rat) (e : Nat → Nat → Rat) (k s : Nat) : Rat :=
  sumTo (k + 1) (fun i => κ s (k - i) * e i (i + s))

/-- A single cell `(i, j)` with unit mass. -/
def unitCell (i j : Nat) : Nat → Nat → Rat := fun x y => if x = i ∧ y = j then 1 else 0

/-- Under the walk, a cell lands only on the bins between its two endpoints, and its arrivals are
filed under the step equal to their separation. The first half is the walk's support. The second
half is how `arrivalBy` is defined, for any profile; the geometry behind that definition is
`reaches_surface_iff`. -/
theorem walk_arrival_outside (a pD pX : Rat) (i j k s : Nat)
    (h : s ≠ j - i ∨ k < i ∨ j < k) :
    arrivalBy (kappa a pD pX) (unitCell i j) k s = 0 := by
  apply sumTo_zero
  intro x hx
  by_cases hc : x = i ∧ x + s = j
  · have hsup := kappa_support a pD pX s (k - x)
    rcases h with h | h | h
    · omega
    · omega
    · rw [hsup (by omega)]; grind
  · simp only [unitCell, hc, ite_false]; grind


/-- At bin 2 and step 0, preparation I sends nothing and preparation II sends `(pD + pX) / 2`,
for every switching chance. -/
theorem table_arrival_steps_differ (a pD pX : Rat) :
    arrivalBy (kappa a pD pX) (ofTable prepI) 2 0 = 0 ∧
    arrivalBy (kappa a pD pX) (ofTable prepII) 2 0 = (pD + pX) / 2 := by
  simp [arrivalBy, sumTo, ofTable, prepI, prepII, kappa]; grind

/-- The same two preparations whose endpoint totals agree at every bin (`table_same_totals`) have
different arrival records, provided the two shares have nonzero sum. -/
theorem table_told_apart_by_arrivals (a pD pX : Rat) (hp : pD + pX ≠ 0) :
    ∃ k s, arrivalBy (kappa a pD pX) (ofTable prepI) k s
      ≠ arrivalBy (kappa a pD pX) (ofTable prepII) k s := by
  have h := table_arrival_steps_differ a pD pX
  exact ⟨2, 0, by rw [h.1, h.2]; grind⟩

/-- A profile that is not identically zero has a first nonzero offset. -/
theorem exists_first_nonzero (κ : Nat → Rat) (h : ∃ m, κ m ≠ 0) :
    ∃ m₀, κ m₀ ≠ 0 ∧ ∀ m, m < m₀ → κ m = 0 := by
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hex : ∃ m', m' < m ∧ κ m' ≠ 0
    · obtain ⟨m', hlt, hne⟩ := hex
      exact ih m' hlt hne
    · exact ⟨m, hm, fun m' hlt => Classical.byContradiction fun hne => hex ⟨m', hlt, hne⟩⟩

/-- **Recovery, any profile.** If at every step the profile is not identically zero, two tables
with the same arrival at every bin and step agree at every cell `i ≤ j`. -/
theorem arrivalBy_recovers_table (κ : Nat → Nat → Rat) (hκ : ∀ s, ∃ m, κ s m ≠ 0)
    (e e' : Nat → Nat → Rat) (h : ∀ k s, arrivalBy κ e k s = arrivalBy κ e' k s) :
    ∀ i j, i ≤ j → e i j = e' i j := by
  have key : ∀ s i, e i (i + s) = e' i (i + s) := by
    intro s
    obtain ⟨m₀, hne, hmin⟩ := exists_first_nonzero (κ s) (hκ s)
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      have hk := h (i + m₀) s
      simp only [arrivalBy] at hk
      have hsub := sumTo_sub (i + m₀ + 1) (fun x => κ s (i + m₀ - x) * e x (x + s))
        (fun x => κ s (i + m₀ - x) * e' x (x + s))
      have hsingle := sumTo_single (i + m₀ + 1) i
        (fun x => κ s (i + m₀ - x) * e x (x + s) - κ s (i + m₀ - x) * e' x (x + s)) (by omega)
        (fun x hx hxi => by
          by_cases hlt : x < i
          · have := ih x hlt
            simp only [this]; grind
          · have := hmin (i + m₀ - x) (by omega)
            simp only [this]; grind)
      have hm : i + m₀ - i = m₀ := by omega
      simp only [hm] at hsingle
      grind
  intro i j hij
  have := key (j - i) i
  have hk : i + (j - i) = j := by omega
  rw [hk] at this
  exact this

/-- **Recovery, v1's rule.** If the two shares have nonzero sum then, for every switching chance,
two tables with the same arrival at every bin and step agree at every cell `i ≤ j`. -/
theorem walk_arrival_recovers_table (a pD pX : Rat) (hp : pD + pX ≠ 0) (e e' : Nat → Nat → Rat)
    (h : ∀ k s, arrivalBy (kappa a pD pX) e k s = arrivalBy (kappa a pD pX) e' k s) :
    ∀ i j, i ≤ j → e i j = e' i j :=
  arrivalBy_recovers_table _
    (fun s => let ⟨m, _, hm⟩ := kappa_ne_zero a pD pX hp s; ⟨m, hm⟩) e e' h

/-- The nonzero-sum condition is needed: with `pD + pX = 0` the diagonal cell `(0, 0)` is
invisible at every bin and step. -/
theorem walk_arrival_blind_when_shares_cancel (a pD pX : Rat) (hp : pD + pX = 0) :
    ∀ k s, arrivalBy (kappa a pD pX) (unitCell 0 0) k s = arrivalBy (kappa a pD pX) (fun _ _ => 0) k s := by
  intro k s
  have hz : arrivalBy (kappa a pD pX) (fun _ _ => 0) k s = 0 :=
    sumTo_zero _ _ (fun x _ => by grind)
  rw [hz]
  apply sumTo_zero
  intro x hx
  by_cases hc : x = 0 ∧ x + s = 0
  · have hs : s = 0 := by omega
    have hx0 : x = 0 := hc.1
    by_cases hk : k = 0
    · simp [unitCell, kappa, hs, hx0, hk, hp]
    · simp [unitCell, kappa, hs, hx0, hk]
  · simp only [unitCell, hc, ite_false]; grind

end Obelisk
