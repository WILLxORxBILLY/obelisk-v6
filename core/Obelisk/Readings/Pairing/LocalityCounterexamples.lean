
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. Counter-instances to `Readings.Locality`: what fails when its hypotheses are dropped. -/

/-!
# Counter-instances to `Locality.lean`

Verbatim copy of the definitions and theorems of `Readings/Locality.lean` (not edited, not imported,
because it is not a module of the lake package), followed by counter-instances.
Lean core, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples

/-! ## Verbatim copy -/

structure LocalAlgebra (S : Type) (Op : Type) where
  zero : Op
  add : Op → Op → Op
  br : Op → Op → Op
  SuppIn : Op → (S → Prop) → Prop
  mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ s, X s → Y s) → SuppIn a Y
  zero_supp : ∀ X : S → Prop, SuppIn zero X
  add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X
  br_supp : ∀ {a b : Op} {X Y : S → Prop},
    SuppIn a X → SuppIn b Y → SuppIn (br a b) (fun s => X s ∨ Y s)
  br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
    SuppIn a X → SuppIn b Y → (∀ s, ¬ (X s ∧ Y s)) → br a b = zero

variable {S Op : Type}

def nbhd (adj : S → S → Prop) (X : S → Prop) : S → Prop :=
  fun s => X s ∨ ∃ t, X t ∧ adj t s

def ball (adj : S → S → Prop) : Nat → (S → Prop) → (S → Prop)
  | 0, X => X
  | k + 1, X => nbhd adj (ball adj k X)

def IsLocal (adj : S → S → Prop) (T : S → Prop) : Prop :=
  ∀ s t, T s → T t → s = t ∨ adj s t

def ad (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) : Op :=
  H.foldr (fun t acc => A.add (A.br t.1 a) acc) A.zero

def adPow (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) : Nat → Op → Op
  | 0, a => a
  | k + 1, a => ad A H (adPow A H k a)

theorem ad_supp (A : LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
    A.SuppIn (ad A H a) (nbhd adj X) := by
  induction H with
  | nil => exact A.zero_supp _
  | cons t H ih =>
    have ht := hH t (by simp)
    have ih' := ih (fun u hu => hH u (List.mem_cons_of_mem _ hu))
    show A.SuppIn (A.add (A.br t.1 a) (ad A H a)) (nbhd adj X)
    refine A.add_supp ?_ ih'
    by_cases hm : ∃ s, t.2 s ∧ X s
    · obtain ⟨u, hu, hx⟩ := hm
      refine A.mono (A.br_supp ht.1 ha) ?_
      intro s hs
      cases hs with
      | inl h =>
        cases ht.2 u s hu h with
        | inl e => exact Or.inl (e ▸ hx)
        | inr e => exact Or.inr ⟨u, hx, e⟩
      | inr h => exact Or.inl h
    · have hz : A.br t.1 a = A.zero :=
        A.br_disjoint ht.1 ha (fun s hs => hm ⟨s, hs⟩)
      rw [hz]
      exact A.zero_supp _

theorem adPow_supp (A : LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
    A.SuppIn (adPow A H k a) (ball adj k X) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact ad_supp A adj H hH _ _ ih

/-! ## A. Degenerate instances: all axioms hold, the theorem says nothing -/

/-- A1. Every operator is supported everywhere (including on `∅`); the bracket is constantly zero. -/
def trivialAlg (S Op : Type) (z : Op) (plus : Op → Op → Op) : LocalAlgebra S Op where
  zero := z
  add := plus
  br := fun _ _ => z
  SuppIn := fun _ _ => True
  mono := fun _ _ => trivial
  zero_supp := fun _ => trivial
  add_supp := fun _ _ => trivial
  br_supp := fun _ _ => trivial
  br_disjoint := fun _ _ _ => rfl

/-- In A1 the conclusion of `adPow_supp` holds with the EMPTY set and any `k`: no information. -/
theorem trivialAlg_cone_empty (z : Op) (plus : Op → Op → Op) (H : List (Op × (S → Prop)))
    (a : Op) (k : Nat) :
    (trivialAlg S Op z plus).SuppIn (adPow (trivialAlg S Op z plus) H k a) (fun _ => False) :=
  trivial

/-- But A1 is the only way to get "supported everywhere": in ANY instance, if every operator is
supported on every set, the bracket is identically zero. So the axioms cannot be satisfied
trivially while keeping non-trivial dynamics. -/
theorem allSupp_forces_abelian (A : LocalAlgebra S Op) (h : ∀ a X, A.SuppIn a X) (a b : Op) :
    A.br a b = A.zero :=
  A.br_disjoint (h a fun _ => False) (h b fun _ => False) (fun _ hs => hs.1)

/-- A2. The other direction: only `0` has any support at all, while the bracket is a maximally
non-local product. All axioms hold, because they only ever talk about supported operators. -/
def onlyZeroAlg (S : Type) : LocalAlgebra S Int where
  zero := 0
  add := (· + ·)
  br := (· * ·)
  SuppIn := fun a _ => a = 0
  mono := fun ha _ => ha
  zero_supp := fun _ => rfl
  add_supp := fun ha hb => by simp [ha, hb]
  br_supp := fun ha _ => by simp [ha]
  br_disjoint := fun ha _ _ => by simp [ha]

/-- In A2 the bracket is non-zero on unsupported operators, and nothing in `LocalAlgebra` says that
`SuppIn` is the *actual* support of an operator; it can be any sub-relation closed under the rules. -/
theorem onlyZeroAlg_br_nonzero : (onlyZeroAlg Nat).br 2 3 ≠ (onlyZeroAlg Nat).zero := by
  decide

/-! ## B. A non-degenerate instance in which the cone is attained exactly -/

/-- The free support model: an operator is a list of sites, the bracket is the union when the
two overlap and zero otherwise. -/
def listAlg : LocalAlgebra Nat (List Nat) where
  zero := []
  add := (· ++ ·)
  br := fun a b => if a.any (fun s => b.contains s) then a ++ b else []
  SuppIn := fun a X => ∀ s, s ∈ a → X s
  mono := fun ha hXY s hs => hXY s (ha s hs)
  zero_supp := fun _ s hs => by simp at hs
  add_supp := fun ha hb s hs => by
    rcases List.mem_append.mp hs with h | h
    · exact ha s h
    · exact hb s h
  br_supp := by
    intro a b X Y ha hb s hs
    change s ∈ (if a.any (fun s => b.contains s) then a ++ b else []) at hs
    split at hs
    · rcases List.mem_append.mp hs with h | h
      · exact Or.inl (ha s h)
      · exact Or.inr (hb s h)
    · simp at hs
  br_disjoint := by
    intro a b X Y ha hb hXY
    show (if a.any (fun s => b.contains s) then a ++ b else []) = []
    split
    · next h =>
      exfalso
      obtain ⟨s, hs, hb'⟩ := List.any_eq_true.mp h
      exact hXY s ⟨ha s hs, hb s (by simpa using hb')⟩
    · rfl

/-- Path graph on `Nat`. -/
def chainAdj (t s : Nat) : Prop := s = t + 1 ∨ t = s + 1

/-- Nearest-neighbour Hamiltonian on `0 … n`. -/
def chainH (n : Nat) : List (List Nat × (Nat → Prop)) :=
  (List.range n).map (fun i => ([i, i + 1], fun s => s = i ∨ s = i + 1))

theorem chainH_ok (n : Nat) :
    ∀ t, t ∈ chainH n → listAlg.SuppIn t.1 t.2 ∧ IsLocal chainAdj t.2 := by
  intro t ht
  simp only [chainH, List.mem_map, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  constructor
  · intro s hs
    simpa using hs
  · intro s u hs hu
    rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> simp [chainAdj]

/-- The theorem applies to this instance. -/
theorem chain_cone (k : Nat) :
    listAlg.SuppIn (adPow listAlg (chainH 10) k [0]) (ball chainAdj k (fun s => s = 0)) :=
  adPow_supp listAlg chainAdj (chainH 10) (chainH_ok 10) [0] (fun s => s = 0)
    (fun s hs => by simpa using hs) k

theorem ball2_not3 : ¬ ball chainAdj 2 (fun s => s = 0) 3 := by
  simp only [ball, nbhd, chainAdj]
  intro h
  rcases h with (h | ⟨t, h, ht⟩) | ⟨u, (h | ⟨t, h, ht⟩), hu⟩ <;> omega

/-- Tightness: after 3 commutators the support is NOT inside the 2-step ball. So in this
instance the bound is attained and the statement has content. -/
theorem chain_cone_tight :
    ¬ listAlg.SuppIn (adPow listAlg (chainH 10) 3 [0]) (ball chainAdj 2 (fun s => s = 0)) := by
  intro h
  exact ball2_not3 (h 3 (by decide))

/-! ## C. `IsLocal` places no bound on how many sites a term touches or how dense `adj` is -/

/-- With the complete graph, every term (the whole space included) is local ... -/
theorem complete_local (T : S → Prop) : IsLocal (fun _ _ => True) T :=
  fun _ _ _ _ => Or.inr trivial

/-- ... and one step out from any non-empty set is everything: the cone is the whole space. -/
theorem complete_ball_one (X : S → Prop) (x : S) (hx : X x) (s : S) :
    ball (fun _ _ => True) 1 X s :=
  Or.inr ⟨x, hx, trivial⟩

/-- C2. Adding a pairing (e.g. a mirror `σ`) to `adj` puts each site and its partner one step
apart, however far apart they are in the geometry. -/
theorem paired_ball_one (adj : S → S → Prop) (σ : S → S) (x : S) :
    ball (fun t s => adj t s ∨ s = σ t) 1 (fun s => s = x) (σ x) :=
  Or.inr ⟨x, rfl, Or.inr rfl⟩

/-- C3. On the path graph, a three-site term `{0,1,2}` (range 2, e.g. a next-nearest coupling)
is NOT `IsLocal`: `IsLocal` demands a clique, not bounded range. -/
theorem triple_not_local : ¬ IsLocal chainAdj (fun s => s = 0 ∨ s = 1 ∨ s = 2) := by
  intro h
  rcases h 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) with h | h
  · omega
  · unfold chainAdj at h; omega

end ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples

