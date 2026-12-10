/-!
# Reading: a local Hamiltonian

Lean core only. **This file adds two things the invariants do not give:** a Hamiltonian (a list
of terms, each acting on a set of sites) and a relation saying which sites touch. It uses no
distance and no clock. It does not import `Obelisk/Primitives.lean`: which of Obelisk's sites touch is not
chosen here, so nothing in this file is yet a statement about the two fields.

What it proves, for any such Hamiltonian in which every term acts on sites that pairwise touch:

* `ad_supp`: one commutator with the Hamiltonian widens an operator's support by at most one step.
* `adPow_supp`: `k` nested commutators reach at most `k` steps.
* `outside_cone_commutes`: anything supported beyond `k` steps commutes with the `k`-th nested
  commutator. This is the exact, time-free core of the Lieb–Robinson bound.
* `cone_spectator`, `transcript_eq`: two states that agree on every operator supported within
  `K` steps of an observable give the same readings of its first `K` nested commutators.

Source: obelisk-v5 workspace file `lemmas/locality/SupportSpectator.lean` (6 Dec 2026), proofs
unchanged; namespace renamed.
-/
namespace Obelisk.Readings.Locality

/-- What "operators with supports" must satisfy. `SuppIn a X` reads "a acts only on X". -/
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

/-- One step out: `X` together with every site touching `X`. -/
def nbhd (adj : S → S → Prop) (X : S → Prop) : S → Prop :=
  fun s => X s ∨ ∃ t, X t ∧ adj t s

/-- `k` steps out. -/
def ball (adj : S → S → Prop) : Nat → (S → Prop) → (S → Prop)
  | 0, X => X
  | k + 1, X => nbhd adj (ball adj k X)

/-- A term is local when any two of its sites coincide or touch. -/
def IsLocal (adj : S → S → Prop) (T : S → Prop) : Prop :=
  ∀ s t, T s → T t → s = t ∨ adj s t

/-- `[H, a]` for a Hamiltonian given as a list of (term, where it lives). -/
def ad (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) : Op :=
  H.foldr (fun t acc => A.add (A.br t.1 a) acc) A.zero

/-- `k` nested commutators with `H`. -/
def adPow (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) : Nat → Op → Op
  | 0, a => a
  | k + 1, a => ad A H (adPow A H k a)

/-- One commutator with a local Hamiltonian widens the support by at most one step. -/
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

/-- **The cone, sharp and clock-free.** `k` commutators reach at most `k` steps. -/
theorem adPow_supp (A : LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
    A.SuppIn (adPow A H k a) (ball adj k X) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact ad_supp A adj H hH _ _ ih

/-- **Outside the cone nothing is felt.** Anything living beyond `k` steps commutes exactly
with the `k`-th nested commutator. -/
theorem outside_cone_commutes (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
    (hfar : ∀ s, ¬ (ball adj k X s ∧ Y s)) :
    A.br (adPow A H k a) b = A.zero :=
  A.br_disjoint (adPow_supp A adj H hH a X ha k) hb hfar

variable {S Op St : Type}

theorem ball_mono (adj : S → S → Prop) (X : S → Prop) :
    ∀ {k K : Nat}, k ≤ K → ∀ s, ball adj k X s → ball adj K X s := by
  intro k K hkK
  induction hkK with
  | refl => exact fun _ h => h
  | step _ ih => exact fun s h => Or.inl (ih s h)

/-- States that agree within `K` steps of `X` give the same readings through step `K`. -/
theorem cone_spectator (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
    (hagree : ∀ b, A.SuppIn b (ball adj K X) → read ψ b = read φ b) :
    ∀ k, k ≤ K → read ψ (adPow A H k a) = read φ (adPow A H k a) :=
  fun k hk => hagree _ (A.mono (adPow_supp A adj H hH a X ha k) (ball_mono adj X hk))

/-- The same, for a whole transcript list. -/
def transcript (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) (read : St → Op → Int)
    (ψ : St) (a : Op) : Nat → List Int
  | 0 => [read ψ a]
  | k + 1 => transcript A H read ψ a k ++ [read ψ (adPow A H (k + 1) a)]

theorem transcript_eq (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
    (hagree : ∀ b, A.SuppIn b (ball adj K X) → read ψ b = read φ b) :
    ∀ k, k ≤ K → transcript A H read ψ a k = transcript A H read φ a k := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact congrArg (fun x => [x]) (cone_spectator A adj H hH read ψ φ a X ha K hagree 0 hk)
  | succ k ih =>
    intro hk
    simp only [transcript]
    rw [ih (by omega), cone_spectator A adj H hH read ψ φ a X ha K hagree (k + 1) hk]

end Obelisk.Readings.Locality
