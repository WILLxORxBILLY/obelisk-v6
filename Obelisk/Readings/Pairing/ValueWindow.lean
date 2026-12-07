
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. Exchange gated by value windows: a light cone on the commutativity graph; the relay needs touching. -/

/-!
# a local Hamiltonian spreads support one step per commutator

The exact, clock-free core of the Lieb–Robinson bound. Sites carry only a "touches" relation
`adj` (no distance, no angle). Operators carry a support predicate. The Hamiltonian is a list of
terms, each living on a set of mutually touching sites. Then the k-th nested commutator of the
Hamiltonian with `a` is supported in the k-step neighbourhood of `a`'s support, and so commutes
with everything supported outside it.

Lean core, no Mathlib. Not in the library.
-/
namespace ObeliskPairing.ValueWindow.Locality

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

end ObeliskPairing.ValueWindow.Locality


/-!
# Value-window rule (both halves)

A cell at depth `d` may hold upper setpoint `y` when `d ≤ y` and `q*y ≤ p*d` (ρ = p/q).
A swap between depths `d` and `e` is a *legal exchange*: two distinct values `a ≠ b`, with
`d` holding `a`, `e` holding `b`, and both the start and the result admissible.

* `legal_iff_window`: a legal exchange exists **iff** `q*(d+1) ≤ p*e`, `q*(e+1) ≤ p*d`,
  `q*(d+1) ≤ p*d`, `q*(e+1) ≤ p*e`, i.e. `q·(max+1) ≤ p·min`. Order and integer ratios only.
* `window_touches`: the window relation implies `touches` (so it refines the ρ-cone).
* `relay_needs_touch`: a value shared by three depths forces the outer two to touch.
* `window_cone`: with swap terms on window-related pairs, k commutators stay in the k-ball of the
  window relation — a tighter cone than `cell_cone`.
-/
namespace ObeliskPairing.ValueWindow.ValueWindow
open ObeliskPairing.ValueWindow.Locality

structure Ratio where
  p : Nat
  q : Nat
  q_pos : 0 < q
  q_le_p : q ≤ p

def Adm (r : Ratio) (d y : Nat) : Prop := d ≤ y ∧ r.q * y ≤ r.p * d

def touches (r : Ratio) (x u : Nat) : Prop := r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x

/-- A legal exchange of two distinct upper setpoints between depths `d` and `e`. -/
def LegalSwap (r : Ratio) (d e : Nat) : Prop :=
  ∃ a b, a ≠ b ∧ Adm r d a ∧ Adm r e b ∧ Adm r d b ∧ Adm r e a

/-- The value-window relation: `q·(max d e + 1) ≤ p·min d e`, written without min/max. -/
def Window (r : Ratio) (d e : Nat) : Prop :=
  r.q * (d + 1) ≤ r.p * e ∧ r.q * (e + 1) ≤ r.p * d ∧
  r.q * (d + 1) ≤ r.p * d ∧ r.q * (e + 1) ≤ r.p * e

theorem qmono (r : Ratio) {a b : Nat} (h : a ≤ b) : r.q * a ≤ r.q * b := Nat.mul_le_mul_left _ h

/-- **Upper half**: a legal exchange forces the window inequality. -/
theorem legal_to_window (r : Ratio) (d e : Nat) (h : LegalSwap r d e) : Window r d e := by
  obtain ⟨a, b, hab, ⟨hda, hqa⟩, ⟨heb, hqb⟩, ⟨hdb, hqb'⟩, ⟨hea, hqa'⟩⟩ := h
  -- the larger of a, b is ≥ max d e + 1
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · -- a < b: b ≥ a+1 ≥ d+1, e+1
    have h1 : d + 1 ≤ b := by omega
    have h2 : e + 1 ≤ b := by omega
    exact ⟨Nat.le_trans (qmono r h1) hqb, Nat.le_trans (qmono r h2) hqb',
           Nat.le_trans (qmono r h1) hqb', Nat.le_trans (qmono r h2) hqb⟩
  · have h1 : d + 1 ≤ a := by omega
    have h2 : e + 1 ≤ a := by omega
    exact ⟨Nat.le_trans (qmono r h1) hqa', Nat.le_trans (qmono r h2) hqa,
           Nat.le_trans (qmono r h1) hqa, Nat.le_trans (qmono r h2) hqa'⟩

/-- **Lower half**: the window inequality gives a legal exchange (values `m` and `m+1`,
`m = max d e`). -/
theorem window_to_legal (r : Ratio) (d e : Nat) (h : Window r d e) : LegalSwap r d e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq : ∀ y, r.q * y ≤ r.q * (y + 1) := fun y => qmono r (Nat.le_succ y)
  by_cases hde : d ≤ e
  · refine ⟨e, e + 1, by omega, ⟨hde, ?_⟩, ⟨by omega, h4⟩, ⟨by omega, h2⟩, ⟨Nat.le_refl e, ?_⟩⟩
    · exact Nat.le_trans (hq e) h2
    · exact Nat.le_trans (hq e) h4
  · refine ⟨d, d + 1, by omega, ⟨Nat.le_refl d, ?_⟩, ⟨by omega, h1⟩, ⟨by omega, h3⟩, ⟨by omega, ?_⟩⟩
    · exact Nat.le_trans (hq d) h3
    · exact Nat.le_trans (hq d) h1

/-- **The value-window rule.** -/
theorem legal_iff_window (r : Ratio) (d e : Nat) : LegalSwap r d e ↔ Window r d e :=
  ⟨legal_to_window r d e, window_to_legal r d e⟩

/-- The window relation refines `touches`. -/
theorem window_touches (r : Ratio) {d e : Nat} (h : Window r d e) : touches r d e :=
  ⟨Nat.le_trans (qmono r (Nat.le_succ d)) h.1, Nat.le_trans (qmono r (Nat.le_succ e)) h.2.1⟩

/-- Relay half (`PairingCounterexamples.relay_needs_touch`, restated): a value admissible at three depths
forces the outer two to touch. -/
theorem relay_needs_touch (r : Ratio) (d e f y : Nat)
    (hd : Adm r d y) (_he : Adm r e y) (hf : Adm r f y) : touches r d f :=
  ⟨Nat.le_trans (qmono r hd.1) hf.2, Nat.le_trans (qmono r hf.1) hd.2⟩

theorem window_symm (r : Ratio) {d e : Nat} (h : Window r d e) : Window r e d :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- A two-site swap term on a window pair is local for the window relation. -/
theorem swap_local (r : Ratio) (d e : Nat) (h : Window r d e) :
    IsLocal (Window r) (fun s => s = d ∨ s = e) := by
  intro s t hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h
  · exact Or.inr (window_symm r h)
  · exact Or.inl rfl

/-- **Tighter cone.** If every term sits on a window pair, k commutators stay in the k-ball of the
window relation, which lies inside the ρ-ball since `Window ⊆ touches`. -/
theorem window_cone {Op : Type} (r : Ratio) (A : LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal (Window r) t.2)
    (a : Op) (X : Nat → Prop) (ha : A.SuppIn a X) (k : Nat) :
    A.SuppIn (adPow A H k a) (ball (Window r) k X) :=
  adPow_supp A (Window r) H hH a X ha k

theorem window_ball_sub_touch_ball (r : Ratio) (X : Nat → Prop) :
    ∀ k s, ball (Window r) k X s → ball (touches r) k X s := by
  intro k
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro s h
    rcases h with h | ⟨t, ht, hts⟩
    · exact Or.inl (ih s h)
    · exact Or.inr ⟨t, ih t ht, window_touches r hts⟩

/-! ## Checks against the computed cases -/

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩
def rho3 : Ratio := ⟨3, 1, by decide, by decide⟩

-- The instance of `PauliInstance`, depths 2, 3, 5 at ρ = 2: 2–3 and 3–5 swap, 2–5 does not.
theorem w_2_3 : Window rho2 2 3 := by unfold Window; decide
theorem w_3_5 : Window rho2 3 5 := by unfold Window; decide
theorem nw_2_5 : ¬ Window rho2 2 5 := by unfold Window; decide
-- Depths 1, 2, 3 at ρ = 3: 1 and 3 touch but cannot swap (one shared value only).
theorem t_1_3 : touches rho3 1 3 := by unfold touches; decide
theorem nw_1_3 : ¬ Window rho3 1 3 := by unfold Window; decide

end ObeliskPairing.ValueWindow.ValueWindow

