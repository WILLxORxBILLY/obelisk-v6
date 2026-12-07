
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. A test model (formal candidate bridge, not a choice of law): locked registers carry the gate. -/

/-!
# FORMAL CANDIDATE BRIDGE: locked registers carry the gate (a test model, not a choice of law)

Each configuration `σ` gets the locked state `|r_σ⟩ ⊗ |ψ_σ⟩`. Registers are orthonormal: the
register space has one basis vector per configuration, so a full vector is `C → S → Int`
(register index × spin index). A locked move changes register and spins together.

* (a) `lk_orth`: locked states of different configurations are orthogonal, whatever the spin
  overlap, so `no_hermitian_gate`'s hypothesis `⟨τ, σ'⟩ ≠ 0` fails. `gated_symm`, `gated_lk`: the
  ρ-gated swap on locked states is symmetric, sends a legal `lk σ` to `N · lk (m σ)` and an illegal
  one to `0`.
* (b) `locked_reading`, `locked_transcript`: if `H` maps the locked span into itself, every
  reading `⟨a| H^j O H^(k−j) |b⟩` of a port `1_reg ⊗ O` is `Σ_σ α_σ β_σ ⟨ψ_σ|O|ψ_σ⟩`: no term
  `⟨ψ_σ|ψ_σ'⟩` with `σ ≠ σ'`.
* (c) Instance: four-qubit singlets (01)(23), (02)(13), two-state register. Locked: mixture.
  With one slip term (ungated `SWAP₁₂` on the spins, no register move) the span is left and a
  reading equals the spin overlap `⟨ψ_A|ψ_B⟩ = 2 = 4 · 1/2`.

Integer coefficients, real symmetric form (no conjugation). Lean core, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.Locked.Locked

/-! ## 1. Finite sums -/

theorem sum_map_zero {α : Type} (f : α → Int) :
    ∀ l : List α, (∀ t ∈ l, f t = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h t (by simp), sum_map_zero f l (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

theorem sum_map_mul {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, (l.map (fun t => c * f t)).sum = c * (l.map f).sum
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, sum_map_mul c f l, Int.mul_add]

theorem perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## 2. Register ⊗ spin vectors -/

section General
variable {C S : Type} [DecidableEq C]

/-- Spin inner product over the enumeration `ss`. -/
def ipS (ss : List S) (u v : S → Int) : Int := (ss.map fun s => u s * v s).sum

/-- Full inner product: registers `cs` orthonormal, spins `ss`. -/
def ip (cs : List C) (ss : List S) (f g : C → S → Int) : Int :=
  (cs.map fun r => ipS ss (f r) (g r)).sum

/-- Locked state `|r_σ⟩ ⊗ |ψ_σ⟩`. -/
def lk (ψ : C → S → Int) (σ : C) : C → S → Int := fun r s => if r = σ then ψ σ s else 0

/-- `Σ_σ α_σ |r_σ⟩|ψ_σ⟩`. -/
def Comb (ψ : C → S → Int) (α : C → Int) : C → S → Int := fun r s => α r * ψ r s

def InSpan (ψ : C → S → Int) (x : C → S → Int) : Prop := ∃ α, x = Comb ψ α

/-- Port `1_reg ⊗ O`. -/
def port (O : (S → Int) → (S → Int)) (x : C → S → Int) : C → S → Int := fun r => O (x r)

theorem ipS_smul_left (ss : List S) (c : Int) (u v : S → Int) :
    ipS ss (fun s => c * u s) v = c * ipS ss u v := by
  unfold ipS; rw [← sum_map_mul]
  apply congrArg List.sum; apply List.map_congr_left; intro s _
  exact Int.mul_assoc _ _ _

theorem ipS_smul_right (ss : List S) (c : Int) (u v : S → Int) :
    ipS ss u (fun s => c * v s) = c * ipS ss u v := by
  unfold ipS; rw [← sum_map_mul]
  apply congrArg List.sum; apply List.map_congr_left; intro s _
  exact Int.mul_left_comm _ _ _

theorem ipS_comm (ss : List S) (u v : S → Int) : ipS ss u v = ipS ss v u := by
  unfold ipS
  apply congrArg List.sum; apply List.map_congr_left; intro s _
  exact Int.mul_comm _ _

theorem ipS_zero_right (ss : List S) (u : S → Int) : ipS ss u (fun _ => 0) = 0 :=
  sum_map_zero _ _ (fun _ _ => Int.mul_zero _)

/-! ## 3. (a) Orthogonality and the gated swap -/

/-- **Locked states of distinct configurations are orthogonal**, for any spin states. -/
theorem lk_orth (cs : List C) (ss : List S) (ψ : C → S → Int) {σ σ' : C} (hne : σ ≠ σ') :
    ip cs ss (lk ψ σ) (lk ψ σ') = 0 := by
  unfold ip
  apply sum_map_zero; intro r _
  unfold ipS
  apply sum_map_zero; intro s _
  show (if r = σ then ψ σ s else 0) * (if r = σ' then ψ σ' s else 0) = 0
  by_cases h1 : r = σ
  · have h2 : ¬ r = σ' := fun e => hne (h1.symm.trans e)
    simp [h2]
  · simp [h1]

/-- Spin overlap of the component of `x` on register `σ` with `ψ_σ`. -/
def coef (ss : List S) (ψ : C → S → Int) (x : C → S → Int) (σ : C) : Int := ipS ss (ψ σ) (x σ)

/-- The ρ-gated locked swap: `m` the swap of configurations, `g r` "the move into `r` is legal". -/
def gated (ss : List S) (ψ : C → S → Int) (m : C → C) (g : C → Bool) (x : C → S → Int) :
    C → S → Int := fun r s => (if g r then coef ss ψ x (m r) else 0) * ψ r s

theorem gated_inSpan (ss : List S) (ψ : C → S → Int) (m : C → C) (g : C → Bool)
    (x : C → S → Int) : InSpan ψ (gated ss ψ m g x) :=
  ⟨fun r => if g r then coef ss ψ x (m r) else 0, rfl⟩

/-- **The gated swap is symmetric** when `m` is an involution permuting the registers and the
gate is symmetric (legal one way iff legal the other). -/
theorem gated_symm (cs : List C) (ss : List S) (ψ : C → S → Int) (m : C → C) (g : C → Bool)
    (hm : ∀ r, m (m r) = r) (hg : ∀ r, g (m r) = g r) (hperm : (cs.map m).Perm cs)
    (x y : C → S → Int) :
    ip cs ss (gated ss ψ m g x) y = ip cs ss x (gated ss ψ m g y) := by
  have e1 : ip cs ss (gated ss ψ m g x) y =
      (cs.map fun r => (if g r then coef ss ψ x (m r) else 0) * coef ss ψ y r).sum := by
    unfold ip; apply congrArg List.sum; apply List.map_congr_left; intro r _
    show ipS ss (fun s => (if g r then coef ss ψ x (m r) else 0) * ψ r s) (y r) =
      (if g r then coef ss ψ x (m r) else 0) * ipS ss (ψ r) (y r)
    rw [ipS_smul_left]
  have e2 : ip cs ss x (gated ss ψ m g y) =
      (cs.map fun r => (if g r then coef ss ψ y (m r) else 0) * coef ss ψ x r).sum := by
    unfold ip; apply congrArg List.sum; apply List.map_congr_left; intro r _
    show ipS ss (x r) (fun s => (if g r then coef ss ψ y (m r) else 0) * ψ r s) =
      (if g r then coef ss ψ y (m r) else 0) * ipS ss (ψ r) (x r)
    rw [ipS_smul_right, ipS_comm ss (x r)]
  rw [e1, e2]
  refine Eq.trans ?_
    (perm_sum (hperm.map (fun r => (if g r then coef ss ψ y (m r) else 0) * coef ss ψ x r)))
  rw [List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro r _
  show (if g r then coef ss ψ x (m r) else 0) * coef ss ψ y r =
    (if g (m r) then coef ss ψ y (m (m r)) else 0) * coef ss ψ x (m r)
  rw [hg, hm]
  cases g r <;> simp [Int.mul_comm]

theorem coef_lk (ss : List S) (ψ : C → S → Int) (m : C → C) (hm : ∀ r, m (m r) = r)
    (σ r : C) : coef ss ψ (lk ψ σ) (m r) = if r = m σ then ipS ss (ψ σ) (ψ σ) else 0 := by
  unfold coef lk
  by_cases h : r = m σ
  · subst h
    rw [hm]
    simp
  · have e : ¬ m r = σ := fun e => h (by rw [← e, hm])
    simp only [e, h, ite_false]
    exact ipS_zero_right ss _

/-- **The gated swap on a locked state:** legal ↦ `N · lk (m σ)`, illegal ↦ `0`
(`N = ⟨ψ_σ|ψ_σ⟩`). -/
theorem gated_lk (ss : List S) (ψ : C → S → Int) (m : C → C) (g : C → Bool)
    (hm : ∀ r, m (m r) = r) (σ : C) :
    gated ss ψ m g (lk ψ σ) =
      fun r s => (if g (m σ) then ipS ss (ψ σ) (ψ σ) else 0) * lk ψ (m σ) r s := by
  funext r s
  unfold gated
  rw [coef_lk ss ψ m hm σ r]
  unfold lk
  by_cases h : r = m σ
  · subst h; simp
  · simp [h]

/-! ## 4. (b) Readings in the locked span are mixtures -/

def Hpow {X : Type} (H : X → X) : Nat → X → X
  | 0, x => x
  | k + 1, x => H (Hpow H k x)

theorem Hpow_succ' {X : Type} (H : X → X) : ∀ k x, Hpow H (k + 1) x = Hpow H k (H x)
  | 0, _ => rfl
  | k + 1, x => by
    show H (Hpow H (k + 1) x) = H (Hpow H k (H x))
    rw [Hpow_succ' H k x]

theorem span_iter (ψ : C → S → Int) (H : (C → S → Int) → (C → S → Int))
    (hspan : ∀ x, InSpan ψ x → InSpan ψ (H x)) : ∀ k x, InSpan ψ x → InSpan ψ (Hpow H k x)
  | 0, _, hx => hx
  | k + 1, x, hx => hspan _ (span_iter ψ H hspan k x hx)

/-- **Diagonal reading.** Between two locked combinations the port sees only
`⟨ψ_σ|O|ψ_σ⟩`, weighted by `α_σ β_σ`. -/
theorem diag_reading (cs : List C) (ss : List S) (ψ : C → S → Int) (O : (S → Int) → (S → Int))
    (hO : ∀ (c : Int) (u : S → Int), O (fun s => c * u s) = fun s => c * O u s)
    (α β : C → Int) :
    ip cs ss (Comb ψ α) (port O (Comb ψ β)) =
      (cs.map fun r => α r * β r * ipS ss (ψ r) (O (ψ r))).sum := by
  unfold ip; apply congrArg List.sum; apply List.map_congr_left; intro r _
  show ipS ss (fun s => α r * ψ r s) (O (fun s => β r * ψ r s)) =
    α r * β r * ipS ss (ψ r) (O (ψ r))
  rw [hO, ipS_smul_left, ipS_smul_right, Int.mul_assoc]

/-- **(b), Heisenberg-split form.** `H` preserves the locked span: `⟨H^j a, O H^(k−j) b⟩` is a
sum of diagonal readings, for every `k` and `j`. -/
theorem locked_reading (cs : List C) (ss : List S) (ψ : C → S → Int)
    (O : (S → Int) → (S → Int))
    (hO : ∀ (c : Int) (u : S → Int), O (fun s => c * u s) = fun s => c * O u s)
    (H : (C → S → Int) → (C → S → Int)) (hspan : ∀ x, InSpan ψ x → InSpan ψ (H x))
    (a b : C → S → Int) (ha : InSpan ψ a) (hb : InSpan ψ b) (k j : Nat) :
    ∃ α β : C → Int, Hpow H j a = Comb ψ α ∧ Hpow H (k - j) b = Comb ψ β ∧
      ip cs ss (Hpow H j a) (port O (Hpow H (k - j) b)) =
        (cs.map fun r => α r * β r * ipS ss (ψ r) (O (ψ r))).sum := by
  obtain ⟨α, hα⟩ := span_iter ψ H hspan j a ha
  obtain ⟨β, hβ⟩ := span_iter ψ H hspan (k - j) b hb
  exact ⟨α, β, hα, hβ, by rw [hα, hβ]; exact diag_reading cs ss ψ O hO α β⟩

theorem herm_shift (cs : List C) (ss : List S) (H : (C → S → Int) → (C → S → Int))
    (hH : ∀ x y, ip cs ss (H x) y = ip cs ss x (H y)) :
    ∀ j x y, ip cs ss (Hpow H j x) y = ip cs ss x (Hpow H j y)
  | 0, _, _ => rfl
  | j + 1, x, y => by
    show ip cs ss (H (Hpow H j x)) y = _
    rw [hH, herm_shift cs ss H hH j x (H y), ← Hpow_succ']

/-- **(b), matrix-element form.** For symmetric `H` preserving the locked span:
`⟨a| H^j O H^(k−j) |b⟩ = Σ_σ α_σ β_σ ⟨ψ_σ|O|ψ_σ⟩`. -/
theorem locked_transcript (cs : List C) (ss : List S) (ψ : C → S → Int)
    (O : (S → Int) → (S → Int))
    (hO : ∀ (c : Int) (u : S → Int), O (fun s => c * u s) = fun s => c * O u s)
    (H : (C → S → Int) → (C → S → Int)) (hspan : ∀ x, InSpan ψ x → InSpan ψ (H x))
    (hH : ∀ x y, ip cs ss (H x) y = ip cs ss x (H y))
    (a b : C → S → Int) (ha : InSpan ψ a) (hb : InSpan ψ b) (k j : Nat) :
    ∃ α β : C → Int, Hpow H j a = Comb ψ α ∧ Hpow H (k - j) b = Comb ψ β ∧
      ip cs ss a (Hpow H j (port O (Hpow H (k - j) b))) =
        (cs.map fun r => α r * β r * ipS ss (ψ r) (O (ψ r))).sum := by
  obtain ⟨α, β, h1, h2, h3⟩ := locked_reading cs ss ψ O hO H hspan a b ha hb k j
  exact ⟨α, β, h1, h2, by rw [← herm_shift cs ss H hH]; exact h3⟩

end General

/-! ## 5. (c) Instance: four endpoint qubits, two pairings, a two-state register -/

def sg (a b : Bool) : Int := if a = b then 0 else if b then 1 else -1
def bit (s : Fin 16) (q : Nat) : Bool := s.val.testBit q

/-- (01)(23), unnormalised (norm² 4). -/
def psiA (s : Fin 16) : Int := sg (bit s 0) (bit s 1) * sg (bit s 2) (bit s 3)
/-- (02)(13). -/
def psiB (s : Fin 16) : Int := sg (bit s 0) (bit s 2) * sg (bit s 1) (bit s 3)
def psi (c : Fin 2) : Fin 16 → Int := if c = 0 then psiA else psiB

def cs2 : List (Fin 2) := List.finRange 2
def ss16 : List (Fin 16) := List.finRange 16

theorem spin_overlap : ipS ss16 psiA psiA = 4 ∧ ipS ss16 psiB psiB = 4 ∧
    ipS ss16 psiA psiB = 2 := by decide +kernel

/-- Port `Z₀Z₁` on the spins. -/
def zz (s : Fin 16) : Int := if bit s 0 = bit s 1 then 1 else -1
def Oz (u : Fin 16 → Int) : Fin 16 → Int := fun s => zz s * u s
theorem Oz_hom (c : Int) (u : Fin 16 → Int) : Oz (fun s => c * u s) = fun s => c * Oz u s :=
  funext fun _ => Int.mul_left_comm _ _ _

theorem spin_readings : ipS ss16 psiA (Oz psiA) = -4 ∧ ipS ss16 psiB (Oz psiB) = 0 ∧
    ipS ss16 psiA (Oz psiB) = -2 := by decide +kernel

def m2 (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0
def g2 (_ : Fin 2) : Bool := true
theorem m2_inv : ∀ r, m2 (m2 r) = r := by decide
theorem m2_perm : (cs2.map m2).Perm cs2 := by decide +kernel

/-- Locked Hamiltonian: the gated swap A ↔ B (register and spins move together). -/
def Hl (x : Fin 2 → Fin 16 → Int) : Fin 2 → Fin 16 → Int := gated ss16 psi m2 g2 x

theorem Hl_symm (x y : Fin 2 → Fin 16 → Int) : ip cs2 ss16 (Hl x) y = ip cs2 ss16 x (Hl y) :=
  gated_symm cs2 ss16 psi m2 g2 m2_inv (fun _ => rfl) m2_perm x y

theorem locked_orth_inst : ip cs2 ss16 (lk psi 0) (lk psi 1) = 0 := lk_orth cs2 ss16 psi (by decide)

/-- **Locked: every reading is a mixture** of `⟨ψ_A|Z₀Z₁|ψ_A⟩ = −4` and `⟨ψ_B|Z₀Z₁|ψ_B⟩ = 0`;
the off-diagonal `⟨ψ_A|Z₀Z₁|ψ_B⟩ = −2` never enters. All `k`, `j`. -/
theorem locked_mixture_inst (a b : Fin 2 → Fin 16 → Int) (ha : InSpan psi a) (hb : InSpan psi b)
    (k j : Nat) :
    ∃ α β : Fin 2 → Int, Hpow Hl j a = Comb psi α ∧ Hpow Hl (k - j) b = Comb psi β ∧
      ip cs2 ss16 a (Hpow Hl j (port Oz (Hpow Hl (k - j) b))) =
        (cs2.map fun r => α r * β r * ipS ss16 (psi r) (Oz (psi r))).sum :=
  locked_transcript cs2 ss16 psi Oz Oz_hom Hl (fun x _ => gated_inSpan ss16 psi m2 g2 x)
    Hl_symm a b ha hb k j

def aAB : Fin 2 → Fin 16 → Int := Comb psi (fun _ => 1)

/-- Check at `k = 1`: `⟨A+B| Z₀Z₁ H |A+B⟩ = −16 = 4·(−4) + 4·0` (no `−2` term). -/
theorem locked_value : ip cs2 ss16 aAB (port Oz (Hl aAB)) = -16 := by decide +kernel

/-- **Slip term:** ungated `SWAP₁₂` on the spins, register untouched. -/
def sw12 (s : Fin 16) : Fin 16 := if bit s 1 = bit s 2 then s else s ^^^ 6
def Hs (x : Fin 2 → Fin 16 → Int) : Fin 2 → Fin 16 → Int := fun r s => x r (sw12 s)
def Ht (x : Fin 2 → Fin 16 → Int) : Fin 2 → Fin 16 → Int := fun r s => Hl x r s + Hs x r s

theorem slip_moves_spin : (fun s => psiA (sw12 s)) = psiB := by
  funext s; revert s; decide +kernel

/-- The slip leaves the locked span: `(Hl + Hs)|r_A ψ_A⟩` has a `|r_A⟩|ψ_B⟩` part. -/
theorem slip_leaves_span : ¬ InSpan psi (Ht (lk psi 0)) := by
  intro ⟨α, h⟩
  have h2 : Ht (lk psi 0) 0 12 = α 0 * psi 0 12 := congrFun (congrFun h 0) 12
  have e1 : Ht (lk psi 0) 0 12 = 1 := by decide +kernel
  have e2 : psi 0 12 = 0 := by decide +kernel
  rw [e1, e2, Int.mul_zero] at h2
  exact absurd h2 (by decide)

/-- **Angle visible only with a slip term.** Locked: `⟨r_Aψ_A|H|r_Aψ_A⟩ = 0`. With the slip it is
`2 = ⟨ψ_A|ψ_B⟩ = ‖ψ‖²·(1/2)`, and at port `Z₀Z₁` it is `−2 = ⟨ψ_A|Z₀Z₁|ψ_B⟩`, the off-diagonal
term the locked readings never contain. At `A+B`, port `Z₀Z₁`: −16 locked, −20 with slip. -/
theorem slip_sees_overlap :
    ip cs2 ss16 (lk psi 0) (Hl (lk psi 0)) = 0 ∧
    ip cs2 ss16 (lk psi 0) (Ht (lk psi 0)) = 2 ∧
    ip cs2 ss16 (lk psi 0) (port Oz (Ht (lk psi 0))) = -2 ∧
    ip cs2 ss16 aAB (port Oz (Ht aAB)) = -20 := by decide +kernel

end ObeliskPairing.Locked.Locked

