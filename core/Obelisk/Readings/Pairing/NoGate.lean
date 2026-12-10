
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. No Hermitian operator implements the `ρ`-gated swap on endpoint singlet states. -/

/-!
# No Hermitian gate: the ρ-gated swap cannot be a Hermitian operator on endpoint states

The argument, formalised. If `T` is Hermitian, `T σ = σ'` and `T τ = 0`, then
`⟨τ, σ'⟩ = ⟨τ, T σ⟩ = ⟨T τ, σ⟩ = ⟨0, σ⟩ = 0`. So `⟨τ, σ'⟩ ≠ 0` rules out every such `T`
(`no_hermitian_gate`, any scalar type, any form, no linearity assumed).

Instance (definitions copied from `SingletBridge.lean`, not imported): four cells, depths 3–6, uppers
5–8, ρ = 2. Pairing `π ↦ Psi π`, product of singlets on `(L_k, U_{π k})`. Exactly 10 pairings are
admissible (`P10_adm`, `P10_complete`); every two of them have nonzero overlap
(`overlaps_nonzero`); a legal swap keeps a configuration in the list (`legal_closed`). Hence for
every pair of cells `i, j`, every legal `σ` and every illegal `τ`, no Hermitian `T` maps
`Psi σ ↦ Psi (σ ∘ (i j))` and `Psi τ ↦ 0` (`no_gate_instance`). Witness: `no_gate_01`.

Lean core, no Mathlib, no `sorry`. Kernel evaluations: inner products of 256-entry vectors only.
-/
namespace ObeliskPairing.NoGate.NoGate

/-! ## 1. Abstract statement -/

/-- **No Hermitian gate.** For any pairing `ip` (values in any type `R` with a chosen zero), a
map `T` that is Hermitian for `ip` cannot send `σ` to `σ'` and `τ` to a null vector `z` when
`⟨τ, σ'⟩ ≠ 0`. -/
theorem no_hermitian_gate {V R : Type} (ip : V → V → R) (r0 : R) (z : V)
    (hz : ∀ y, ip z y = r0) (T : V → V) (herm : ∀ x y, ip (T x) y = ip x (T y))
    (σ σ' τ : V) (hov : ip τ σ' ≠ r0) : ¬ (T σ = σ' ∧ T τ = z) := by
  intro ⟨h1, h2⟩
  apply hov
  rw [← h1, ← herm, h2, hz]

/-! ## 2. Copied from `SingletBridge.lean` -/

structure Ratio where
  p : Nat
  q : Nat
  q_pos : 0 < q
  q_le_p : q ≤ p

structure Cell where
  x : Nat
  y : Nat

def Bounded (r : Ratio) (c : Cell) : Prop := c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x

instance (r : Ratio) (c : Cell) : Decidable (Bounded r c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩

def sg (a b : Bool) : Int := if a = b then 0 else if b then 1 else -1

def prodL : List Int → Int
  | [] => 1
  | a :: l => a * prodL l

def tswap {n : Nat} (i j k : Fin n) : Fin n := if k = i then j else if k = j then i else k

def Psi (n : Nat) (π : Fin n → Fin n) (lo up : Fin n → Bool) : Int :=
  prodL ((List.finRange n).map (fun k => sg (lo k) (up (π k))))

def d4 (k : Fin 4) : Nat := [3, 4, 5, 6].getD k.val 0
def u4 (k : Fin 4) : Nat := [5, 6, 7, 8].getD k.val 0
def ofL (l : List (Fin 4)) (k : Fin 4) : Fin 4 := l.getD k.val 0
def bits (b : Fin 16) (k : Fin 4) : Bool := b.val.testBit k.val

/-! ## 3. Endpoint vectors, the form, legality on list-coded pairings -/

abbrev Vec := Fin 16 → Fin 16 → Int

def sumF (f : Fin 16 → Int) : Int := ((List.finRange 16).map f).sum

/-- The standard real inner product on the 256 endpoint basis states `(lo, up)`. -/
def ipV (f g : Vec) : Int := sumF (fun lo => sumF (fun up => f lo up * g lo up))

def zeroV : Vec := fun _ _ => 0

theorem sum_map_zero {α : Type} (f : α → Int) :
    ∀ l : List α, (∀ t ∈ l, f t = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h t (by simp), sum_map_zero f l (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

theorem ipV_zero (y : Vec) : ipV zeroV y = 0 :=
  sum_map_zero _ _ (fun _ _ => sum_map_zero _ _ (fun _ _ => Int.zero_mul _))

/-- Endpoint state of the pairing coded by the list `l` (`π k = l[k]`). -/
def vec (l : List (Fin 4)) : Vec := fun lo up => Psi 4 (ofL l) (bits lo) (bits up)

def admL (l : List (Fin 4)) : Bool :=
  (List.finRange 4).all (fun k => decide (Bounded rho2 ⟨d4 k, u4 (ofL l k)⟩))

/-- `Legal` of `Bridge.lean`: cells `i, j` may exchange upper setpoints. -/
def legalL (i j : Fin 4) (l : List (Fin 4)) : Bool :=
  decide (Bounded rho2 ⟨d4 i, u4 (ofL l j)⟩) && decide (Bounded rho2 ⟨d4 j, u4 (ofL l i)⟩)

/-- `σ ∘ (i j)`. -/
def swapL (i j : Fin 4) (l : List (Fin 4)) : List (Fin 4) :=
  (List.finRange 4).map (fun k => ofL l (tswap i j k))

/-! ## 4. Kernel facts about the instance -/

def P10 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 0, 2]]

theorem P10_adm : P10.all admL = true := by decide +kernel

/-- The list is complete: every admissible bijection is in it. -/
theorem P10_complete : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → admL [a, b, c, d] = true →
    [a, b, c, d] ∈ P10 := by decide +kernel

/-- A legal swap keeps an admissible pairing admissible (in `P10`). -/
theorem legal_closed : ∀ i j : Fin 4, ∀ l ∈ P10, legalL i j l = true → swapL i j l ∈ P10 := by
  decide +kernel

/-- **Every two admissible pairing states overlap** (100 inner products, none zero). -/
theorem overlaps_nonzero : P10.all (fun a => P10.all (fun b => ipV (vec a) (vec b) != 0)) = true := by
  decide +kernel

/-- The swap of cells 0, 1 is legal on `σ = id` and illegal on `τ = (1 2)`; `⟨τ, σ∘(0 1)⟩ = 4`. -/
theorem witness_01 : legalL 0 1 [0, 1, 2, 3] = true ∧ legalL 0 1 [0, 2, 1, 3] = false ∧
    ipV (vec [0, 2, 1, 3]) (vec (swapL 0 1 [0, 1, 2, 3])) = 4 := by decide +kernel

/-- The other gated pairs (both legal and illegal configurations exist): (0 2), (1 3), (2 3). -/
theorem witness_rest :
    legalL 0 2 [0, 2, 1, 3] = true ∧ legalL 0 2 [0, 1, 2, 3] = false ∧
    legalL 1 3 [0, 1, 2, 3] = true ∧ legalL 1 3 [1, 0, 2, 3] = false ∧
    legalL 2 3 [0, 1, 2, 3] = true ∧ legalL 2 3 [1, 2, 0, 3] = false := by decide +kernel

/-! ## 5. Conclusion on the instance -/

def Herm (T : Vec → Vec) : Prop := ∀ x y, ipV (T x) y = ipV x (T y)

theorem overlap_ne (a b : List (Fin 4)) (ha : a ∈ P10) (hb : b ∈ P10) : ipV (vec a) (vec b) ≠ 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp overlaps_nonzero a ha) b hb
  simpa using h

/-- **No Hermitian ρ-gated swap, any pair of cells.** For admissible `σ` legal for `(i j)` and
admissible `τ` illegal for `(i j)`, no Hermitian `T` maps `Psi σ ↦ Psi (σ∘(i j))`, `Psi τ ↦ 0`. -/
theorem no_gate_instance (i j : Fin 4) (σ τ : List (Fin 4)) (hσ : σ ∈ P10) (hτ : τ ∈ P10)
    (hl : legalL i j σ = true) (_hil : legalL i j τ = false) (T : Vec → Vec) (hT : Herm T) :
    ¬ (T (vec σ) = vec (swapL i j σ) ∧ T (vec τ) = zeroV) :=
  no_hermitian_gate ipV 0 zeroV ipV_zero T hT _ _ _
    (overlap_ne τ (swapL i j σ) hτ (legal_closed i j σ hσ hl))

/-- The explicit witness: cells 0, 1, `σ = id`, `τ = (1 2)`. -/
theorem no_gate_01 (T : Vec → Vec) (hT : Herm T) :
    ¬ (T (vec [0, 1, 2, 3]) = vec (swapL 0 1 [0, 1, 2, 3]) ∧ T (vec [0, 2, 1, 3]) = zeroV) :=
  no_hermitian_gate ipV 0 zeroV ipV_zero T hT _ _ _ (by rw [witness_01.2.2]; decide)

end ObeliskPairing.NoGate.NoGate

