import ObeliskV6.Cocycles.SpinRing

/-!
# Join: the four distinctions as four states: a merge that cannot exist, a Yang–Baxter map, a
braiding, the toric code's block, and holonomy as memory

Lean core only; every statement is closed by `decide` or a short case split.

**The choice this file makes.** `Obelisk.Distinctions` puts *is, is not, both, neither* on a
projective line with two exchanges: `exchIs` (`is ↔ is not`, fixing *both* and *neither*) and
`exchBoth` (`both ↔ neither`, fixing *is* and *is not*). Here the same four are read as Boolean
pairs (two rails): *is* `= (1,0)`, *is not* `= (0,1)`, *both* `= (1,1)`, *neither* `= (0,0)`, with
`d₁ (x, y) = (y, x)` and `d₂ (x, y) = (¬y, ¬x)`, which act as `exchIs` and `exchBoth` do
(`dualities_match`). The lattice order (meet and join) is an added structure, not in the
invariants; everything below holds under it.

**1. No merge respects both dualities** (`no_equivariant_merge`). A commutative binary merge `m` with
`m (d x) (d y) = d (m x y)` for `d = d₁` and `d = d₂` does not exist: `m(is, is not)` would be fixed by
`d₁` (so *both* or *neither*) and by `d₂` (so *is* or *is not*).

**2. The two-faced merge is a Yang–Baxter map.** `R(x, y) = (x ⊓ y, x ⊔ y)`:
`R_is_isNot`: it sends `(is, is not)` to `(neither, both)`, one duality's pair to the other's;
`R_idempotent`, `R_conserves` (each rail's occupation), `R_not_injective`, and `R_yang_baxter`:
`R₁₂ R₂₃ R₁₂ = R₂₃ R₁₂ R₂₃` on all 64 triples (the set-theoretic Yang–Baxter equation; that meet and
join of a distributive lattice satisfy it is a known fact, here checked on four elements).
`R_loses_one`: on the 10 unordered pairs it has 9 outputs; the one lost distinction is
`{is, is not}` against `{both, neither}`.

**3. A reversible braiding: the dihedral quandle `R₄`.** Label *is* `= 0`, *neither* `= 1`,
*is not* `= 2`, *both* `= 3`; `s_x(y) = 2x − y mod 4`, `B(x, y) = (s_x y, x)`.
`B_invertible`, `B_braid` (the braid relation on 64 triples), `B_order` (`B² ≠ 1`, `B⁴ = 1`),
`hopf_colourings` (8 pairs with `B²(x, y) = (x, y)`, against 16 for the unlink). `inner_is_klein`:
the maps `s_x` are only four, `{1, s₀, s₁, s₀s₁}`: `s₁ = d₁` (*is* `↔` *is not*), `s₀ = d₂`
(*both* `↔` *neither*), and `s₀s₁` both at once; they commute. So the braiding's inner group is
the Klein four-group of the two dualities, commuting as maps of the four states: the projective
Klein group of `Bridges.SignedWords`, whose linear lift has the sign `ω` (`XZ = −ZX`).
`B_equivariant`: `B` commutes with both dualities.

**4. Why "neither = vacuum" is blocked.** Send *neither, is, is not, both* to the toric code's
`1, e, m, f` (fusion: `xor` of the rails). `d₂` moves *neither* (`d2_moves_unit`), so it cannot be a
symmetry of the fusion (a fusion symmetry fixes the unit); `d₁` fixes *neither* and *both* and swaps
*is* and *is not*: it is `e ↔ m`, the symmetry `Bridges.PlanarCode` realises on the lattice
(`d1_is_em`). And the merge is idempotent (`join(is, is) = is`) while fusion is not
(`e ⊗ e = 1`) (`merge_not_fusion`). So only one of the two dualities is a toric-code symmetry.

**5. Holonomy as memory.** `holonomy_gauge_invariant`: on a ring, changing the edge bits by a
coboundary leaves the round-trip `xor` unchanged (from `Cocycles.SpinRing`); so a step that
preserves the holonomy carries it through any number of steps with no record kept: the memory is
in the present state, as the sign round a cycle. On the sandwich it is the linking sign of the
surfaces (`Bridges.OneFormSandwich`): the phase of `X` taken round `Z`.
-/
namespace ObeliskV6.Bridges.FourStates

/-- A state: two rails. -/
abbrev S := Bool × Bool

def isS : S := (true, false)
def isNotS : S := (false, true)
def bothS : S := (true, true)
def neitherS : S := (false, false)

def all4 : List S := [neitherS, isS, isNotS, bothS]

def d1 (p : S) : S := (p.2, p.1)
def d2 (p : S) : S := (!p.2, !p.1)

theorem dualities_match :
    d1 isS = isNotS ∧ d1 isNotS = isS ∧ d1 bothS = bothS ∧ d1 neitherS = neitherS ∧
    d2 bothS = neitherS ∧ d2 neitherS = bothS ∧ d2 isS = isS ∧ d2 isNotS = isNotS := by
  decide

/-! ## 1. No equivariant commutative merge -/

theorem no_equivariant_merge (m : S → S → S) (hc : ∀ x y, m x y = m y x)
    (h1 : ∀ x y, m (d1 x) (d1 y) = d1 (m x y)) (h2 : ∀ x y, m (d2 x) (d2 y) = d2 (m x y)) : False := by
  have hu1 : m isS isNotS = d1 (m isS isNotS) := by
    have e := h1 isS isNotS
    have c := hc isNotS isS
    exact c.symm.trans e
  have hu2 : m isS isNotS = d2 (m isS isNotS) := h2 isS isNotS
  generalize m isS isNotS = u at hu1 hu2
  obtain ⟨a, b⟩ := u
  cases a <;> cases b <;> simp [d1, d2] at hu1 hu2

/-! ## 2. The two-faced merge -/

def meet (p q : S) : S := (p.1 && q.1, p.2 && q.2)
def join (p q : S) : S := (p.1 || q.1, p.2 || q.2)
def R (p q : S) : S × S := (meet p q, join p q)

def R12 (t : S × S × S) : S × S × S := let r := R t.1 t.2.1; (r.1, r.2, t.2.2)
def R23 (t : S × S × S) : S × S × S := let r := R t.2.1 t.2.2; (t.1, r.1, r.2)

def triples : List (S × S × S) :=
  all4.flatMap fun a => all4.flatMap fun b => all4.map fun c => (a, b, c)

def bv (b : Bool) : Nat := if b then 1 else 0

theorem R_is_isNot : R isS isNotS = (neitherS, bothS) := by decide

theorem R_idempotent : all4.all (fun p => all4.all fun q =>
    R (R p q).1 (R p q).2 == R p q) = true := by decide

theorem R_conserves : all4.all (fun p => all4.all fun q =>
    bv (R p q).1.1 + bv (R p q).2.1 == bv p.1 + bv q.1 &&
    bv (R p q).1.2 + bv (R p q).2.2 == bv p.2 + bv q.2) = true := by decide

theorem R_not_injective : R isS isNotS = R neitherS bothS ∧ (isS, isNotS) ≠ (neitherS, bothS) := by
  decide

theorem R_yang_baxter : triples.all (fun t => R12 (R23 (R12 t)) == R23 (R12 (R23 t))) = true := by
  decide

/-- The 10 unordered pairs and their 9 distinct outputs. -/
def unordered : List (S × S) :=
  [(neitherS, neitherS), (neitherS, isS), (neitherS, isNotS), (neitherS, bothS), (isS, isS),
   (isS, isNotS), (isS, bothS), (isNotS, isNotS), (isNotS, bothS), (bothS, bothS)]

theorem R_loses_one : (unordered.map (fun p => R p.1 p.2)).eraseDups.length = 9 ∧
    unordered.length = 10 := by
  decide

/-! ## 3. The dihedral quandle `R₄` -/

/-- Labels: *is* `0`, *neither* `1`, *is not* `2`, *both* `3`. -/
def sq4 (x y : Nat) : Nat := (2 * x + 4 - y % 4) % 4

def Bq (p : Nat × Nat) : Nat × Nat := (sq4 p.1 p.2, p.1)
def Bqinv (p : Nat × Nat) : Nat × Nat := (p.2, sq4 p.2 p.1)

def L4 : List Nat := [0, 1, 2, 3]
def pairs4 : List (Nat × Nat) := L4.flatMap fun a => L4.map fun b => (a, b)

theorem B_invertible : pairs4.all (fun p => Bqinv (Bq p) == p && Bq (Bqinv p) == p) = true := by
  decide

def B12 (t : Nat × Nat × Nat) : Nat × Nat × Nat := let r := Bq (t.1, t.2.1); (r.1, r.2, t.2.2)
def B23 (t : Nat × Nat × Nat) : Nat × Nat × Nat := let r := Bq (t.2.1, t.2.2); (t.1, r.1, r.2)

theorem B_braid :
    (L4.flatMap fun a => L4.flatMap fun b => L4.map fun c => (a, b, c)).all
      (fun t => B12 (B23 (B12 t)) == B23 (B12 (B23 t))) = true := by
  decide

theorem B_order : pairs4.any (fun p => Bq (Bq p) != p) = true ∧
    pairs4.all (fun p => Bq (Bq (Bq (Bq p))) == p) = true := by
  decide

theorem hopf_colourings : (pairs4.filter (fun p => Bq (Bq p) == p)).length = 8 ∧
    pairs4.length = 16 := by
  decide

/-- The dualities in these labels: `d₁ = s₁` swaps *is* `0` and *is not* `2`; `d₂ = s₀` swaps
*neither* `1` and *both* `3`. -/
def q1 (y : Nat) : Nat := sq4 1 y
def q2 (y : Nat) : Nat := sq4 0 y

theorem inner_is_klein :
    q1 0 = 2 ∧ q1 2 = 0 ∧ q1 1 = 1 ∧ q1 3 = 3 ∧ q2 1 = 3 ∧ q2 3 = 1 ∧ q2 0 = 0 ∧ q2 2 = 2 ∧
    L4.all (fun x => L4.all fun y => sq4 x y == sq4 (x % 2) y) = true ∧
    L4.all (fun y => q1 (q2 y) == q2 (q1 y)) = true := by
  decide

theorem B_equivariant :
    pairs4.all (fun p => Bq (q1 p.1, q1 p.2) == (q1 (Bq p).1, q1 (Bq p).2) &&
      Bq (q2 p.1, q2 p.2) == (q2 (Bq p).1, q2 (Bq p).2)) = true := by
  decide

/-! ## 4. The toric code's block -/

/-- Toric fusion: `xor` of the rails, with *neither* the unit. -/
def fuse (p q : S) : S := (xor p.1 q.1, xor p.2 q.2)

theorem d2_moves_unit : d2 neitherS ≠ neitherS := by decide

theorem d1_is_em :
    d1 neitherS = neitherS ∧ d1 bothS = bothS ∧ d1 isS = isNotS ∧
    all4.all (fun p => all4.all fun q => d1 (fuse p q) == fuse (d1 p) (d1 q)) = true := by
  decide

theorem merge_not_fusion : join isS isS = isS ∧ fuse isS isS = neitherS := by decide

/-! ## 5. Holonomy as memory -/

open ObeliskV6.Cocycles.SpinRing in
theorem holonomy_gauge_invariant (e v : Nat → Bool) (m : Nat) (hm : 0 < m) :
    holonomy (fun i => e i ^^ (v i ^^ v ((i + 1) % m))) m = holonomy e m := by
  have hcob : RingCoboundary (fun i => (fun i => e i ^^ (v i ^^ v ((i + 1) % m))) i ^^ e i) m :=
    ⟨v, fun i _ => by
      show ((e i ^^ (v i ^^ v ((i + 1) % m))) ^^ e i) = (v i ^^ v ((i + 1) % m))
      cases e i <;> cases v i <;> cases v ((i + 1) % m) <;> rfl⟩
  exact (ring_same_iff _ _ m hm).mp hcob

end ObeliskV6.Bridges.FourStates
