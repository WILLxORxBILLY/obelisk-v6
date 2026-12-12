import ObeliskV6.Bridges.ToricAction

/-!
# Join: the gauge law of markings on a graph

Lean core only. Continues `Bridges.ToricAction` (the toric code's electric and magnetic surfaces
and the mirror `e ↔ m` acting on them). A marking is a `ℤ/2` label on each edge of a finite graph
(the electric surface's Wilson lines cut by the edges); a gauge change is a `ℤ/2` label on each
vertex, acting by `z ↦ z + δg`, `(δg)(e) = g(a) + g(b)` for an edge `e = {a, b}`.

**Choice.** The graph is a list of edges `(a, b)` on the vertices `0, …, N − 1`, unoriented
(over `ℤ/2` an orientation changes nothing). A walk from `a` to `b` with holonomy `p`
(`Walk z a b p`) is a sequence of edges, each sharing an endpoint with the next, and `p` is the sum
of the marks on its edges.

* `walk_gauge`: a gauge change moves the holonomy of a walk from `a` to `b` by `g(a) + g(b)`;
  `closed_gauge_invariant`: holonomies of closed walks are gauge invariant.
* `exact_iff`: on a connected graph a marking is a pure gauge (`z = δg`) exactly when every closed
  walk has holonomy `0`. `gauge_equivalent_iff`: two markings differ by a gauge change exactly
  when the closed-walk holonomies of their difference vanish: holonomies are a complete
  invariant of the gauge orbit.
* `delta_kernel`: on a connected graph `δg = δg'` exactly when `g' = g` or `g' = g + 1`: the
  gauge group acts through a quotient by `ℤ/2` (one per component), the `|V| − c` of
  `|E| = (|V| − c) + b₁`.
-/

namespace ObeliskV6.Bridges.GraphGauge

/-- The graph: edges `(a, b)` by index. -/
structure Graph where
  N : Nat
  edges : List (Nat × Nat)
  valid : ∀ e, e ∈ edges → e.1 < N ∧ e.2 < N

variable (G : Graph)

/-- The edge `i` joins `a` and `b` (either way round). -/
def Joins (i a b : Nat) : Prop :=
  ∃ h : i < G.edges.length, (G.edges[i] = (a, b) ∨ G.edges[i] = (b, a))

/-- A walk from `a` to `b` with holonomy `p` for the marking `z`. -/
inductive Walk (z : Nat → Bool) (a : Nat) : Nat → Bool → Prop
  | nil : Walk z a a false
  | cons {b c : Nat} {p : Bool} (i : Nat) : Walk z a b p → Joins G i b c → Walk z a c (p ^^ z i)

/-- `(δg)(i) = g(a) + g(b)` for the edge `i = (a, b)`. -/
def delta (g : Nat → Bool) (i : Nat) : Bool :=
  match G.edges[i]? with
  | some e => g e.1 ^^ g e.2
  | none => false

theorem delta_joins (g : Nat → Bool) {i a b : Nat} (h : Joins G i a b) :
    delta G g i = (g a ^^ g b) := by
  obtain ⟨hi, he | he⟩ := h
  · simp only [delta, List.getElem?_eq_getElem hi, he]
  · simp only [delta, List.getElem?_eq_getElem hi, he]
    cases g a <;> cases g b <;> rfl

/-- The marking moved by a gauge change. -/
def gauge (z : Nat → Bool) (g : Nat → Bool) : Nat → Bool := fun i => z i ^^ delta G g i

/-- **A gauge change moves a walk's holonomy by `g(a) + g(b)`.** -/
theorem walk_gauge (z g : Nat → Bool) {a b : Nat} {p : Bool} (w : Walk G z a b p) :
    Walk G (gauge G z g) a b (p ^^ g a ^^ g b) := by
  induction w with
  | nil => simp only [Bool.xor_self, Bool.false_xor]; exact Walk.nil
  | @cons b c p i w hj ih =>
    have := Walk.cons i ih hj
    simp only [gauge, delta_joins G g hj] at this
    have e : (p ^^ g a ^^ g b ^^ (z i ^^ (g b ^^ g c))) = (p ^^ z i ^^ g a ^^ g c) := by
      cases p <;> cases g a <;> cases g b <;> cases g c <;> cases z i <;> rfl
    rw [e] at this; exact this

theorem closed_gauge_invariant (z g : Nat → Bool) {a : Nat} {p : Bool} (w : Walk G z a a p) :
    Walk G (gauge G z g) a a p := by
  have := walk_gauge G z g w
  rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this

/-- On a pure gauge the holonomy of a walk is `g(a) + g(b)`. -/
theorem walk_pure (g : Nat → Bool) {a b : Nat} {p : Bool} (w : Walk G (delta G g) a b p) :
    p = (g a ^^ g b) := by
  induction w with
  | nil => simp
  | @cons b c p i w hj ih =>
    rw [ih, delta_joins G g hj]
    cases g a <;> cases g b <;> cases g c <;> rfl

theorem joins_symm {i a b : Nat} (h : Joins G i a b) : Joins G i b a := by
  obtain ⟨hi, he | he⟩ := h
  · exact ⟨hi, Or.inr he⟩
  · exact ⟨hi, Or.inl he⟩

theorem walk_append (z : Nat → Bool) {a b c : Nat} {p q : Bool} (w : Walk G z a b p)
    (w' : Walk G z b c q) : Walk G z a c (p ^^ q) := by
  induction w' with
  | nil => simpa using w
  | @cons c d q i w' hj ih =>
    have := Walk.cons i ih hj
    rwa [Bool.xor_assoc] at this

theorem walk_reverse (z : Nat → Bool) {a b : Nat} {p : Bool} (w : Walk G z a b p) :
    Walk G z b a p := by
  induction w with
  | nil => exact Walk.nil
  | @cons b c p i w hj ih =>
    have one : Walk G z c b (false ^^ z i) := Walk.cons i Walk.nil (joins_symm G hj)
    have := walk_append G z one ih
    simp only [Bool.false_xor] at this
    rwa [Bool.xor_comm] at this

/-- Walks exist for every marking along the same edges. -/
theorem walk_any (z z' : Nat → Bool) {a b : Nat} {p : Bool} (w : Walk G z a b p) :
    ∃ q, Walk G z' a b q := by
  induction w with
  | nil => exact ⟨false, Walk.nil⟩
  | @cons b c p i w hj ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, Walk.cons i hq hj⟩

/-- Connected: every vertex is reached from `0`. -/
def Connected : Prop := ∀ v, v < G.N → ∃ p, Walk G (fun _ => false) 0 v p

/-- **Pure gauge iff every closed walk has holonomy `0`** (connected graph). -/
theorem exact_iff (hc : Connected G) (z : Nat → Bool) :
    (∃ g : Nat → Bool, ∀ i, i < G.edges.length → z i = delta G g i) ↔
      (∀ a p, Walk G z a a p → p = false) := by
  constructor
  · rintro ⟨g, hg⟩ a p w
    have w' : Walk G (delta G g) a a p := by
      have key : ∀ {a b p}, Walk G z a b p → Walk G (delta G g) a b p := by
        intro a b p w
        induction w with
        | nil => exact Walk.nil
        | @cons b c p i w hj ih =>
          have := Walk.cons i ih hj
          rwa [← hg i hj.1] at this
      exact key w
    rw [walk_pure G g w']; simp
  · intro hz
    -- path independence from `0`
    have indep : ∀ v p q, Walk G z 0 v p → Walk G z 0 v q → p = q := by
      intro v p q w1 w2
      have := hz 0 _ (walk_append G z w1 (walk_reverse G z w2))
      revert this; cases p <;> cases q <;> simp
    let g : Nat → Bool := fun v =>
      @dite _ (∃ p, Walk G z 0 v p) (Classical.propDecidable _) (fun h => Classical.choose h)
        (fun _ => false)
    have hg : ∀ v p, Walk G z 0 v p → g v = p := by
      intro v p w
      have h : ∃ p, Walk G z 0 v p := ⟨p, w⟩
      show @dite _ (∃ p, Walk G z 0 v p) (Classical.propDecidable _) (fun h => Classical.choose h)
        (fun _ => false) = p
      rw [dite_cond_eq_true (eq_true h)]
      exact indep v _ _ (Classical.choose_spec h) w
    refine ⟨g, fun i hi => ?_⟩
    have he := G.valid _ (List.getElem_mem hi)
    have hj : Joins G i G.edges[i].1 G.edges[i].2 := ⟨hi, Or.inl rfl⟩
    obtain ⟨p0, w0⟩ := hc _ he.1
    obtain ⟨pa, wa⟩ := walk_any G _ z w0
    have wb := Walk.cons i wa hj
    rw [delta_joins G g hj, hg _ _ wa, hg _ _ wb]
    cases pa <;> cases z i <;> rfl

/-- **Holonomies classify gauge orbits**: `z'` is a gauge change of `z` exactly when every
closed walk of `z + z'` has holonomy `0`. -/
theorem gauge_equivalent_iff (hc : Connected G) (z z' : Nat → Bool) :
    (∃ g : Nat → Bool, ∀ i, i < G.edges.length → z' i = gauge G z g i) ↔
      (∀ a p, Walk G (fun i => z i ^^ z' i) a a p → p = false) := by
  rw [← exact_iff G hc]
  constructor
  · rintro ⟨g, hg⟩; refine ⟨g, fun i hi => ?_⟩
    rw [hg i hi]; simp only [gauge]; cases z i <;> cases delta G g i <;> rfl
  · rintro ⟨g, hg⟩; refine ⟨g, fun i hi => ?_⟩
    have := hg i hi; simp only [gauge, ← this]; cases z i <;> cases z' i <;> rfl

/-- **The kernel of `δ`** (connected graph): `δg = δg'` exactly when `g' = g` or `g' = g + 1`
on the vertices. -/
theorem delta_kernel (hc : Connected G) (g g' : Nat → Bool) :
    (∀ i, i < G.edges.length → delta G g i = delta G g' i) ↔
      ((∀ v, v < G.N → g' v = g v) ∨ (∀ v, v < G.N → g' v = !g v)) := by
  let h : Nat → Bool := fun v => g v ^^ g' v
  have hdelta : ∀ i, delta G h i = (delta G g i ^^ delta G g' i) := by
    intro i; simp only [delta, h]
    generalize G.edges[i]? = o
    cases o with
    | none => rfl
    | some e =>
      show (g e.1 ^^ g' e.1 ^^ (g e.2 ^^ g' e.2)) = ((g e.1 ^^ g e.2) ^^ (g' e.1 ^^ g' e.2))
      cases g e.1 <;> cases g e.2 <;> cases g' e.1 <;> cases g' e.2 <;> rfl
  -- `h` is constant along walks when `δh = 0`
  have const : (∀ i, i < G.edges.length → delta G h i = false) →
      ∀ v, v < G.N → h v = h 0 := by
    intro hz v hv
    obtain ⟨p, w⟩ := hc v hv
    obtain ⟨q, w'⟩ := walk_any G _ (delta G h) w
    have hq : q = false := by
      have key : ∀ {a b p}, Walk G (delta G h) a b p → p = false := by
        intro a b p w
        induction w with
        | nil => rfl
        | @cons b c p i w hj ih => rw [ih, hz i hj.1]; rfl
      exact key w'
    have := walk_pure G h w'
    rw [hq] at this
    revert this; cases h 0 <;> cases h v <;> simp
  constructor
  · intro hk
    have hz : ∀ i, i < G.edges.length → delta G h i = false := by
      intro i hi; rw [hdelta, hk i hi]; simp
    have hc' := const hz
    cases h0 : h 0
    · left; intro v hv; have := hc' v hv; rw [h0] at this; simp only [h] at this
      revert this; cases g v <;> cases g' v <;> simp
    · right; intro v hv; have := hc' v hv; rw [h0] at this; simp only [h] at this
      revert this; cases g v <;> cases g' v <;> simp
  · rintro (hk | hk) i hi
    · have he := G.valid _ (List.getElem_mem hi)
      simp only [delta, List.getElem?_eq_getElem hi, hk _ he.1, hk _ he.2]
    · have he := G.valid _ (List.getElem_mem hi)
      simp only [delta, List.getElem?_eq_getElem hi, hk _ he.1, hk _ he.2]
      cases g G.edges[i].1 <;> cases g G.edges[i].2 <;> rfl

end ObeliskV6.Bridges.GraphGauge
