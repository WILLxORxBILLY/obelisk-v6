import ObeliskV6.Forms.Orthogonal

/-!
# Join: the swap with Hadamard is electric–magnetic duality on the planar code

Lean core only. Finite lists of edges; every statement is closed by `decide`.

**The code.** The planar surface code of distance `L = 3` (Bravyi–Kitaev), in the layout of v3
`engine/quantum/surface_code.py`: qubits on horizontal edges `h(r, c)`, `0 ≤ r, c < 3`, and
vertical edges `v(r, c)`, `0 ≤ r, c < 2`, 13 in all. `X` checks (vertices) at `(r, c)`, `r < 3`,
`c < 2`, on `h(r, c), h(r, c+1), v(r−1, c), v(r, c)`; `Z` checks (plaquettes) at `(r, c)`, `r < 2`,
`c < 3`, on `h(r, c), h(r+1, c), v(r, c−1), v(r, c)` (each when it exists). `Z̄` is row 0 of the
horizontal edges, `X̄` is column 0.

**The swap.** `Φ` acts on an edge by `Forms.Orthogonal.exch` on its coordinates, `(r, c) ↦ (c, r)`.
By `Bridges.Exchange.exch_is_swap` this `exch` is, on the grid, the swap of the two setpoints of
`Obelisk/Geometry.lean`: the exchange of the two fields.

**Proved.**
* `css`: every `X` check meets every `Z` check in an even number of edges (`H_X H_Zᵀ = 0`).
* `phi_X_to_Z`, `phi_Z_to_X`: `Φ` carries the support of every `X` check onto the support of a
  `Z` check, and conversely. So `Φ` followed by transversal Hadamard (which turns `X` into `Z`)
  sends every stabilizer generator to a stabilizer generator: it is a symmetry of the code.
* `phi_logicals`: `Φ` carries `Z̄`'s support onto `X̄`'s: with Hadamard, `Φ` acts as logical
  Hadamard, the exchange `e ↔ m` of the ℤ/2 toric code's anyons.
* `phi_alone_not_symmetry`: `Φ` alone is not a symmetry: the `X`-type operator on the image of
  the first `X` check anticommutes with a `Z` check (they share one edge).

So, on the lattice, the exchange of the two fields is electric–magnetic duality of the bulk
`Z(Vec_{ℤ/2})`, and only together with Hadamard. At `n = 2` `Bridges.Exchange` already shows the
exchange swaps the two Lagrangians `e` and `m`; this is the same statement on a lattice model.

Sources: v3 `theory/lenses/bit-fold-surface-code.md` §1 (corrected 5 Dec 2026): the reflection
"maps the rows of H_X into the row space of H_Z" and, with Hadamard, is "a code automorphism that
implements logical Hadamard" (Moussa 2016; Breuckmann–Burton 2022, cited, not proved here).
-/
namespace ObeliskV6.Bridges.PlanarCode

open ObeliskV6.Forms.Orthogonal

/-- An edge: `false` for horizontal `h(r, c)`, `true` for vertical `v(r, c)`. -/
abbrev Edge := Bool × (Nat × Nat)

def hE (r c : Nat) : Edge := (false, (r, c))
def vE (r c : Nat) : Edge := (true, (r, c))

/-- `X` check at vertex `(r, c)`, `r < 3`, `c < 2`. -/
def xCheck (r c : Nat) : List Edge :=
  [hE r c, hE r (c + 1)] ++ (if r > 0 then [vE (r - 1) c] else []) ++
    (if r < 2 then [vE r c] else [])

/-- `Z` check at plaquette `(r, c)`, `r < 2`, `c < 3`. -/
def zCheck (r c : Nat) : List Edge :=
  [hE r c, hE (r + 1) c] ++ (if c > 0 then [vE r (c - 1)] else []) ++
    (if c < 2 then [vE r c] else [])

def xChecks : List (List Edge) :=
  [xCheck 0 0, xCheck 0 1, xCheck 1 0, xCheck 1 1, xCheck 2 0, xCheck 2 1]

def zChecks : List (List Edge) :=
  [zCheck 0 0, zCheck 0 1, zCheck 0 2, zCheck 1 0, zCheck 1 1, zCheck 1 2]

def zBar : List Edge := [hE 0 0, hE 0 1, hE 0 2]
def xBar : List Edge := [hE 0 0, hE 1 0, hE 2 0]

/-- The swap on an edge: `exch` on its coordinates. -/
def phi (e : Edge) : Edge := (e.1, exch e.2)

def overlap (s t : List Edge) : Nat := (s.filter (fun e => t.contains e)).length

/-- Same set of edges. -/
def sameSet (s t : List Edge) : Bool :=
  s.all (fun e => t.contains e) && t.all (fun e => s.contains e)

theorem css : xChecks.all (fun s => zChecks.all (fun t => overlap s t % 2 == 0)) = true := by
  decide

theorem phi_X_to_Z :
    xChecks.all (fun s => zChecks.any (fun t => sameSet (s.map phi) t)) = true := by
  decide

theorem phi_Z_to_X :
    zChecks.all (fun s => xChecks.any (fun t => sameSet (s.map phi) t)) = true := by
  decide

theorem phi_logicals : sameSet (zBar.map phi) xBar = true ∧ sameSet (xBar.map phi) zBar = true := by
  decide

/-- `Φ` alone: the `X`-type operator on `Φ(xCheck 0 0)` shares exactly one edge with a `Z` check,
so it anticommutes with that check and is not in the stabilizer group. -/
theorem phi_alone_not_symmetry :
    zChecks.any (fun t => overlap ((xCheck 0 0).map phi) t % 2 == 1) = true := by
  decide

end ObeliskV6.Bridges.PlanarCode
