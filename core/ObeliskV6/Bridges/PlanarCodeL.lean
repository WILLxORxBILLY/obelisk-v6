import ObeliskV6.Bridges.PlanarCode

/-!
# Join: the swap with Hadamard is electric–magnetic duality on the planar code of every distance

Lean core only. `Bridges.PlanarCode` proves the statements below at distance `L = 3` by `decide`;
here they hold for every `L ≥ 2`, with the same edges, swap `Φ` and overlap count.

**The code of distance `L`.** Horizontal edges `h(r, c)`, `r, c < L`; vertical edges `v(r, c)`,
`r, c < L − 1`. The `X` check at vertex `(r, c)` (`r < L`, `c < L − 1`) is on
`h(r, c), h(r, c + 1), v(r − 1, c), v(r, c)`; the `Z` check at plaquette `(r, c)` (`r < L − 1`,
`c < L`) is on `h(r, c), h(r + 1, c), v(r, c − 1), v(r, c)` (each when it exists). `Z̄` is row 0 of
the horizontal edges, `X̄` is column 0.

**Theorems.**
* `phi_X_to_Z`, `phi_Z_to_X`: `Φ` carries the `X` check at `(r, c)` onto the `Z` check at `(c, r)`
  and conversely: equal as lists, edge for edge.
* `phi_logicals`: `Φ` carries `Z̄` onto `X̄` and conversely.
* `css`: every `X` check meets every `Z` check in an even number of edges (for checks in range;
  the bounds used are `c < L − 1` for the vertex and `r' < L − 1` for the plaquette).
* `phi_alone_not_symmetry`: `Φ(X check at (0, 0))` meets the `Z` check at `(0, 1)` in one edge.
* `three_recovered`: at `L = 3` these are `PlanarCode`'s checks.

So, for every distance, `Φ` followed by transversal Hadamard is a symmetry of the code acting as
logical Hadamard (the `e ↔ m` exchange), and `Φ` alone is not.
-/

namespace ObeliskV6.Bridges.PlanarCodeL

open ObeliskV6.Bridges.PlanarCode
open ObeliskV6.Forms.Orthogonal

/-- `X` check at vertex `(r, c)` on the code of distance `L`. -/
def xCheck (L r c : Nat) : List Edge :=
  [hE r c, hE r (c + 1)] ++ (if r > 0 then [vE (r - 1) c] else []) ++
    (if r < L - 1 then [vE r c] else [])

/-- `Z` check at plaquette `(r, c)` on the code of distance `L`. -/
def zCheck (L r c : Nat) : List Edge :=
  [hE r c, hE (r + 1) c] ++ (if c > 0 then [vE r (c - 1)] else []) ++
    (if c < L - 1 then [vE r c] else [])

def zBar (L : Nat) : List Edge := (List.range L).map fun c => hE 0 c
def xBar (L : Nat) : List Edge := (List.range L).map fun r => hE r 0

theorem phi_hE (r c : Nat) : phi (hE r c) = hE c r := rfl
theorem phi_vE (r c : Nat) : phi (vE r c) = vE c r := rfl

/-- **`Φ` carries each `X` check onto a `Z` check.** -/
theorem phi_X_to_Z (L r c : Nat) : (xCheck L r c).map phi = zCheck L c r := by
  unfold xCheck zCheck
  simp only [List.map_append, List.map_cons, List.map_nil, phi_hE]
  congr 1
  · congr 1; split <;> rfl
  · split <;> rfl

/-- **`Φ` carries each `Z` check onto an `X` check.** -/
theorem phi_Z_to_X (L r c : Nat) : (zCheck L r c).map phi = xCheck L c r := by
  unfold xCheck zCheck
  simp only [List.map_append, List.map_cons, List.map_nil, phi_hE]
  congr 1
  · congr 1; split <;> rfl
  · split <;> rfl

theorem phi_logicals (L : Nat) : (zBar L).map phi = xBar L ∧ (xBar L).map phi = zBar L := by
  unfold zBar xBar
  simp only [List.map_map]
  exact ⟨rfl, rfl⟩

/-- Overlap with a list, by membership. -/
theorem overlap_eq (s t : List Edge) : overlap s t = (s.filter fun e => t.contains e).length := rfl

theorem z_contains_h (L r c a b : Nat) :
    (zCheck L r c).contains (hE a b) = true ↔ (a = r ∨ a = r + 1) ∧ b = c := by
  unfold zCheck hE vE
  by_cases h1 : c > 0 <;> by_cases h2 : c < L - 1 <;> simp [h1, h2] <;> omega

theorem z_contains_v (L r c a b : Nat) :
    (zCheck L r c).contains (vE a b) = true ↔
      a = r ∧ ((c > 0 ∧ b = c - 1) ∨ (c < L - 1 ∧ b = c)) := by
  unfold zCheck hE vE
  by_cases h1 : c > 0 <;> by_cases h2 : c < L - 1 <;> simp [h1, h2] <;> omega

/-- The indicator of membership. -/
def ind (t : List Edge) (e : Edge) : Nat := if t.contains e = true then 1 else 0

theorem filter_length_eq (t l : List Edge) :
    (l.filter fun e => t.contains e).length = (l.map (ind t)).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ind]
    by_cases h : t.contains e = true
    · simp only [h, ↓reduceIte, List.length_cons, ih]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]; omega

/-- **The code is CSS: every `X` check meets every `Z` check in an even number of edges.** -/
theorem css (L r c r' c' : Nat) (hc : c < L - 1) (hr' : r' < L - 1) : overlap (xCheck L r c) (zCheck L r' c') % 2 = 0 := by
  rw [overlap_eq, filter_length_eq]
  unfold xCheck
  have e1 := z_contains_h L r' c' r c
  have e2 := z_contains_h L r' c' r (c + 1)
  have e3 := z_contains_v L r' c' (r - 1) c
  have e4 := z_contains_v L r' c' r c
  by_cases a1 : r > 0 <;> by_cases a2 : r < L - 1 <;>
    simp only [a1, a2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ind] <;>
    (repeat' split) <;> (simp only [e1, e2, e3, e4] at *) <;> omega
/-- **`Φ` alone is not a symmetry**: `Φ` of the `X` check at `(0, 0)` shares one edge with the `Z`
check at `(0, 1)`. -/
theorem phi_alone_not_symmetry (L : Nat) (hL : 2 ≤ L) :
    overlap ((xCheck L 0 0).map phi) (zCheck L 0 1) % 2 = 1 := by
  rw [phi_X_to_Z]
  unfold overlap zCheck hE vE
  by_cases h : 0 < L - 1
  · by_cases h' : 1 < L - 1
    · simp [h, h']
    · simp [h, h']
  · omega

theorem three_recovered (r c : Nat) :
    xCheck 3 r c = PlanarCode.xCheck r c ∧ zCheck 3 r c = PlanarCode.zCheck r c :=
  ⟨rfl, rfl⟩

end ObeliskV6.Bridges.PlanarCodeL
