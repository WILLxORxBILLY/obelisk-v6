
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. Counter-instances to the pairing and spectator files. -/

/-!
# Counter-instances to `pairings/Pairings.lean`, `pairings/Spectator.lean`, `SupportSpectator.lean`

Self-contained (definitions copied verbatim where noted; the reviewed files are not edited and
not imported). Lean core, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.PairingCounterexamples.PairingCounterexamples

/-! ## 1. the cell-site model windows: a middle cell relays only between cells that already touch
(copied from `../Cells.lean`: `Ratio`, `Cell`, `Bounded`, `touches`) -/

structure Ratio where
  p : Nat
  q : Nat
  q_pos : 0 < q
  q_le_p : q ≤ p

structure Cell where
  x : Nat
  y : Nat

def Bounded (r : Ratio) (c : Cell) : Prop := c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
def touches (r : Ratio) (x u : Nat) : Prop := r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x

/-- One upper setpoint admissible at two depths forces those depths to touch. -/
theorem common_value_touches (r : Ratio) {d f y : Nat}
    (hd : Bounded r ⟨d, y⟩) (hf : Bounded r ⟨f, y⟩) : touches r d f :=
  ⟨Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hd.1) hf.2,
   Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hf.1) hd.2⟩

/-- **Relay lemma.** The swap windows `W(d,e)` and `W(e,f)` at a middle cell `e` share a value
only if `d` and `f` already touch. So a two-swap relay d → e → f through a common setpoint never
reaches a site that is two `touches`-steps away and not one. -/
theorem relay_needs_touch (r : Ratio) (d e f : Nat)
    (h : ∃ y, (Bounded r ⟨d, y⟩ ∧ Bounded r ⟨e, y⟩) ∧ (Bounded r ⟨e, y⟩ ∧ Bounded r ⟨f, y⟩)) :
    touches r d f :=
  let ⟨_, ⟨hd, _⟩, ⟨_, hf⟩⟩ := h
  common_value_touches r hd hf

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩

/-- In The instance of `PauliInstance` (depths 2, 3, 5): 5 is two steps from 2, not one. -/
theorem not_touch_2_5 : ¬ touches rho2 2 5 :=
  fun h => absurd (h.2 : 1 * 5 ≤ 2 * 2) (by decide)

/-! ## 2. Endpoint qubits (copied verbatim from `pairings/Spectator.lean` §2, §4) -/

abbrev L := Fin 16
abbrev State := L → L → Int
abbrev Term := Int × L × L

def dot (a b : L) : Bool :=
  let c := a.val &&& b.val
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3
def sgn (b : Bool) : Int := if b then -1 else 1
def kap (a b c d : L) : Int := sgn (dot b c) - sgn (dot d a)
def step (H : List Term) (ρ : State) : State := fun x z =>
  (H.map (fun t => t.1 * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) *
    ρ (t.2.1 ^^^ x) (t.2.2 ^^^ z))).sum
def read (O : List Term) (ρ : State) : Int :=
  (O.map (fun t => t.1 * sgn (dot t.2.2 t.2.1) * ρ t.2.1 t.2.2)).sum
def ofList (T : List Term) : State := fun x z =>
  (T.map (fun t => if t.2.1 = x ∧ t.2.2 = z then t.1 else 0)).sum

def LA : List Term := [(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3),
  (1, 3, 12), (-1, 3, 15), (-1, 12, 0), (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0),
  (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
def LB : List Term := [(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5),
  (1, 5, 10), (-1, 5, 15), (-1, 10, 0), (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0),
  (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
def LC : List Term := [(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6),
  (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6), (1, 9, 9), (-1, 9, 15), (1, 15, 0),
  (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
def rA : State := ofList LA
def rB : State := ofList LB
def rC : State := ofList LC

def swap2 (m : L) : List Term := [(1, 0, 0), (1, m, 0), (-1, m, m), (1, 0, m)]
def Zq (m : L) : List Term := [(1, 0, m)]
def portZ0 : List Term := Zq 1
def Hpure : List Term := swap2 6

/-- `k` undriven ticks (equal to `PairingSpectator`'s `tr` with drive `0 · D`). -/
def it (H : List Term) : Nat → State → State
  | 0, ρ => ρ
  | k + 1, ρ => step H (it H k ρ)
def tr (H O : List Term) (ρ : State) (k : Nat) : Int := read O (it H k ρ)

/-! ## 3. `Hpure_blind_AB` is blindness by commutation, not by symmetry -/

/-- The pure re-pairing `2SWAP₁₂` commutes with the port `Z₀`: `[Hpure, Z₀] = 0` exactly. -/
theorem Hpure_port_commutes : ∀ x z : L, step Hpure (ofList portZ0) x z = 0 := by
  decide +kernel

/-- Hence it is blind to every pairing, including (03)(12), which no relabelling of 1,2 reaches. -/
theorem Hpure_blind_all : ∀ k, k ≤ 4 →
    tr Hpure portZ0 rA k = 0 ∧ tr Hpure portZ0 rB k = 0 ∧ tr Hpure portZ0 rC k = 0 := by
  decide +kernel

/-! ## 4. Support form vs symmetry form (copied `nbhd`, `ball` from `Locality.lean`) -/

def nbhd {S : Type} (adj : S → S → Prop) (X : S → Prop) : S → Prop :=
  fun s => X s ∨ ∃ t, X t ∧ adj t s
def ball {S : Type} (adj : S → S → Prop) : Nat → (S → Prop) → (S → Prop)
  | 0, X => X
  | k + 1, X => nbhd adj (ball adj k X)
def IsLocal {S : Type} (adj : S → S → Prop) (T : S → Prop) : Prop :=
  ∀ s t, T s → T t → s = t ∨ adj s t

/-- Touch graph of `Hsep = X₀X₃ + Z₃ + 2SWAP₁₂ + Z₁`: edges 0–3 and 1–2. -/
def adjSep (t s : Nat) : Prop :=
  (t = 0 ∧ s = 3) ∨ (t = 3 ∧ s = 0) ∨ (t = 1 ∧ s = 2) ∨ (t = 2 ∧ s = 1)

theorem sep_terms_local :
    IsLocal adjSep (fun s => s = 0 ∨ s = 3) ∧ IsLocal adjSep (fun s => s = 1 ∨ s = 2) := by
  constructor <;> (intro s t hs ht; unfold adjSep; omega)

/-- **The cone of the port saturates at {0,3} for every K.** -/
theorem ball_sep : ∀ K s, ball adjSep K (fun s => s = 0) s → s = 0 ∨ s = 3 := by
  intro K
  induction K with
  | zero => intro s h; exact Or.inl h
  | succ K ih =>
    intro s h
    rcases h with h | ⟨t, ht, hts⟩
    · exact ih s h
    · rcases ih t ht with h1 | h1 <;> (unfold adjSep at hts; omega)

/-- (01)(23) and (02)(13) agree on every Pauli string supported on endpoints {0,3}. -/
theorem marg_AB_03 : ∀ x z : L, x.val &&& 6 = 0 → z.val &&& 6 = 0 → rA x z = rB x z := by
  decide +kernel

/-- (03)(12) does not: coefficient of `Z₀Z₃`. -/
theorem marg_C_03 : rA 0 9 = 0 ∧ rC 0 9 = -1 := by decide +kernel

/-- Touch graph of `Hsym = 2SWAP₀₁ + 2SWAP₀₂ + Z₁ + Z₂`: edges 0–1, 0–2. -/
def adjSym (t s : Nat) : Prop :=
  (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) ∨ (t = 0 ∧ s = 2) ∨ (t = 2 ∧ s = 0)

theorem ball_sym_has_1 : ball adjSym 1 (fun s => s = 0) 1 := Or.inr ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- A and B differ on `Z₀Z₁`, an operator inside the 1-ball of the port under `Hsym`. So the
support form's hypothesis fails for `Hsym` at `K = 1`, although `Hsym_blind_AB` (
symmetry form) proves blindness. The two forms are incomparable. -/
theorem marg_AB_01_differ : rA 0 3 = -1 ∧ rB 0 3 = 0 := by decide +kernel

/-! ## 5. The converse needs a symmetry-breaking field, not just an exchange touching the port -/

/-- `2SWAP₀₁` alone couples the port to endpoint 1, yet is blind between (01)(23) and (02)(13):
the singlet is a SWAP eigenvector and B's {0,1} marginal is maximally mixed. -/
theorem swap01_alone_blind : ∀ k, k ≤ 4 →
    tr (swap2 3) portZ0 rA k = 0 ∧ tr (swap2 3) portZ0 rB k = 0 := by
  decide +kernel

end ObeliskPairing.PairingCounterexamples.PairingCounterexamples

