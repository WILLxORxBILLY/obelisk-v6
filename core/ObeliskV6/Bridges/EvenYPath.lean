import ObeliskV6.Bridges.EvenYCount

/-!
# On a path of any length, every even-`Y` string is reached

Lean core only. On top of `Bridges.EvenYCount`. On the path `0 − 1 − ⋯ − (n−1)` the generators are
the local `Y` on each cell and, on each edge, `Y_iX_{i+1}` and `X_iY_{i+1}` (`pathG`), as in
`RelationalCoordinate.closure_path` at `n = 3`. The starting strings are those with no `Y` (`noY`,
the local products).

* `path_reaches`: **every string with an even number of `Y`s is reached**, for every `n`. The
  proof pushes a `Y` off the first cell with at most two moves on the first edge (`Y I → Z Y`,
  `Y Y → I Z`, `Y Z → I Y`, `Y X → Y Z → I Y`), then works on the remaining path.
* `path_exact`: with `EvenYCount.reached_even`, the strings reached are **exactly** the even-`Y`
  ones, and there are `(4ⁿ + 2ⁿ)/2` of them (`EvenYCount.even_count`). This is the engine's count
  for a connected graph, now for paths of every length.
-/

namespace ObeliskV6.Bridges.EvenYPath

set_option linter.unusedSimpArgs false

open ObeliskV6.Bridges.EvenYCount

def lI : Bool × Bool := (false, false)
def lX : Bool × Bool := (true, false)
def lZ : Bool × Bool := (false, true)
def lY : Bool × Bool := (true, true)

/-- No `Y` in the string. -/
def noY (u : Str) : Prop := u.all (fun p => !(p.1 && p.2)) = true

/-- The generators of the path on `n` cells. -/
def pathG : Nat → List Str
  | 0 => []
  | 1 => [[lY]]
  | n + 2 => [lY :: lI :: List.replicate n lI, lI :: lY :: List.replicate n lI,
      lY :: lX :: List.replicate n lI, lX :: lY :: List.replicate n lI] ++
      (pathG (n + 1)).map (lI :: ·)

theorem ypar_rep : ∀ n, ypar (List.replicate n lI) = false
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, ypar, ypar_rep n]; rfl

theorem pathG_odd : ∀ n, ∀ g ∈ pathG n, ypar g = true
  | 0 => by simp [pathG]
  | 1 => by simp [pathG, ypar, lY]
  | n + 2 => by
    intro g hg
    simp only [pathG, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hg
    rcases hg with (rfl | rfl | rfl | rfl) | ⟨h, hh, rfl⟩
    · simp only [ypar, ypar_rep]; decide
    · simp only [ypar, ypar_rep]; decide
    · simp only [ypar, ypar_rep]; decide
    · simp only [ypar, ypar_rep]; decide
    · simp only [ypar]; rw [pathG_odd (n + 1) h hh]; rfl

theorem pathG_length : ∀ n, ∀ g ∈ pathG n, g.length = n
  | 0 => by simp [pathG]
  | 1 => by simp [pathG]
  | n + 2 => by
    intro g hg
    simp only [pathG, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hg
    rcases hg with (rfl | rfl | rfl | rfl) | ⟨h, hh, rfl⟩
    · simp
    · simp
    · simp
    · simp
    · simp [pathG_length (n + 1) h hh]

theorem xorS_rep : ∀ w : Str, xorS w (List.replicate w.length lI) = w
  | [] => rfl
  | p :: w => by rw [List.length_cons, List.replicate_succ, xorS, xorS_rep w]; simp [lI]

theorem sympl_rep : ∀ w : Str, sympl w (List.replicate w.length lI) = false
  | [] => rfl
  | p :: w => by rw [List.length_cons, List.replicate_succ, sympl, sympl_rep w]; simp [lI]

theorem xorS_rep' (w : Str) : xorS w (List.replicate w.length (false, false)) = w := xorS_rep w

theorem sympl_rep' (w : Str) : sympl w (List.replicate w.length (false, false)) = false :=
  sympl_rep w

/-- Moves on the rest of the path lift to the longer path with a fixed non-`Y` first letter. -/
theorem lift {n : Nat} (a : Bool × Bool) (ha : (a.1 && a.2) = false) {w : Str}
    (h : Reached (n + 1) noY (pathG (n + 1)) w) :
    Reached (n + 2) noY (pathG (n + 2)) (a :: w) := by
  induction h with
  | base v hv hb =>
    refine Reached.base _ (by simp [hv]) ?_
    obtain ⟨a1, a2⟩ := a
    simp only [noY, List.all_cons, Bool.and_eq_true] at hb ⊢
    refine ⟨?_, hb⟩
    revert ha; cases a1 <;> cases a2 <;> simp
  | step v g _ hg hs ih =>
    have hg' : lI :: g ∈ pathG (n + 2) := by
      simp only [pathG, List.mem_append, List.mem_map]; exact Or.inr ⟨g, hg, rfl⟩
    have := Reached.step _ _ ih hg' (by simp [sympl, hs, lI, xorS_rep', sympl_rep'])
    simpa [xorS, lI, xorS_rep', sympl_rep'] using this

/-- **Every even-`Y` string on a path is reached.** -/
theorem path_reaches : ∀ n (v : Str), v.length = n → ypar v = false →
    Reached n noY (pathG n) v
  | 0, v, hl, _ => Reached.base _ hl (by rw [List.length_eq_zero_iff.1 hl]; rfl)
  | 1, v, hl, hy => by
    obtain ⟨p, rfl⟩ : ∃ p, v = [p] := by
      match v, hl with
      | [p], _ => exact ⟨p, rfl⟩
    refine Reached.base _ hl ?_
    simp only [ypar] at hy
    simp [noY]
    revert hy; cases p.1 <;> cases p.2 <;> simp
  | n + 2, v, hl, hy => by
    match v, hl with
    | p :: q :: rest, hl =>
    have hr : rest.length = n := by simpa using hl
    have good : ∀ a b : Bool × Bool, (a.1 && a.2) = false →
        ypar (a :: b :: rest) = false → Reached (n + 2) noY (pathG (n + 2)) (a :: b :: rest) := by
      intro a b ha hy'
      apply lift a ha
      apply path_reaches (n + 1) _ (by simp [hr])
      simpa [ypar, ha] using hy'
    have mem : ∀ g ∈ [lY :: lI :: List.replicate n lI, lI :: lY :: List.replicate n lI,
        lY :: lX :: List.replicate n lI, lX :: lY :: List.replicate n lI], g ∈ pathG (n + 2) := by
      intro g hg; simp only [pathG, List.mem_append]; exact Or.inl hg
    have mYX := mem (lY :: lX :: List.replicate n lI) (by simp)
    have mXY := mem (lX :: lY :: List.replicate n lI) (by simp)
    have mIY := mem (lI :: lY :: List.replicate n lI) (by simp)
    subst hr
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    cases p1 <;> cases p2
    · exact good _ _ rfl hy
    · exact good _ _ rfl hy
    · exact good _ _ rfl hy
    · -- the first letter is `Y`
      simp only [ypar] at hy
      cases q1 <;> cases q2
      · -- `Y I ← Z Y` by `X Y`
        have h := good lZ lY rfl (by simp [ypar, lZ, lY] at hy ⊢; exact hy)
        have := Reached.step _ _ h mXY (by simp [sympl, sympl_rep, lZ, lX, lY, lI, xorS_rep', sympl_rep'])
        simpa [xorS, xorS_rep, lZ, lX, lY, lI, xorS_rep', sympl_rep'] using this
      · -- `Y Z ← I Y` by `Y X`
        have h := good lI lY rfl (by simp [ypar, lI, lY] at hy ⊢; exact hy)
        have := Reached.step _ _ h mYX (by simp [sympl, sympl_rep, lI, lX, lY, xorS_rep', sympl_rep'])
        simpa [xorS, xorS_rep, lI, lX, lY, xorS_rep', sympl_rep'] using this
      · -- `Y X ← Y Z ← I Y` by `Y X`, then `I Y`
        have h := good lI lY rfl (by simp [ypar, lI, lY] at hy ⊢; exact hy)
        have h2 := Reached.step _ _ h mYX (by simp [sympl, sympl_rep, lI, lX, lY, xorS_rep', sympl_rep'])
        have h3 := Reached.step _ _ h2 mIY (by simp [xorS, xorS_rep, sympl, sympl_rep, lI, lX, lY, xorS_rep', sympl_rep'])
        simpa [xorS, xorS_rep, lI, lX, lY, xorS_rep', sympl_rep'] using h3
      · -- `Y Y ← I Z` by `Y X`
        have h := good lI lZ rfl (by simp [ypar, lI, lZ] at hy ⊢; exact hy)
        have := Reached.step _ _ h mYX (by simp [sympl, sympl_rep, lI, lX, lY, lZ, xorS_rep', sympl_rep'])
        simpa [xorS, xorS_rep, lI, lX, lY, lZ, xorS_rep', sympl_rep'] using this

/-- **Exactly the even-`Y` strings**: on the path, a string of length `n` is reached iff it has an
even number of `Y`s. -/
theorem path_exact (n : Nat) (v : Str) (hl : v.length = n) :
    Reached n noY (pathG n) v ↔ ypar v = false := by
  constructor
  · intro h
    have hb : ∀ u, noY u → ypar u = false := by
      intro u
      induction u with
      | nil => intro _; rfl
      | cons p u ih =>
        intro hu
        simp only [noY, List.all_cons, Bool.and_eq_true] at hu
        simp only [ypar, ih hu.2]
        revert hu; cases p.1 <;> cases p.2 <;> simp
    have h' : Reached n (fun u => ypar u = false) (pathG n) v := by
      clear hl
      induction h with
      | base v hv hn => exact Reached.base v hv (hb v hn)
      | step v g _ hg hs ih => exact Reached.step v g ih hg hs
    exact reached_even (pathG_length n) (pathG_odd n) h'
  · exact path_reaches n v hl

end ObeliskV6.Bridges.EvenYPath
