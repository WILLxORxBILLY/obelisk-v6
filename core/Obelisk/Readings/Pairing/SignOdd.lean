import Obelisk.Readings.Ceiling

/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. Sign-odd readings of pairings. -/

/-!
# Sign-odd zeros and odd-step zeros by transposition (four endpoint qubits)

Definitions of §0 are copied verbatim from `../pairings/Spectator.lean` (labels `X^x Z^z`,
`step ρ = [H, ρ]` without `i`, `read` ∝ `tr(O ρ)`, `sys` = driven transcript).

* §2 `odd_reading_zero`: abstract. A map commuting with step, drive and addition, fixing the
  state, under which the reading is odd, forces every reading of every driven run to be 0.
* §3 `chi_odd_transcript`: label instance for a sign character `χ(x,z) = (-1)^{u·x + v·z}`
  (global `Z`-conjugation `u = 1111`, global `X`-conjugation `v = 1111`).
* §4 `transpose_odd_zero`, `transpose_even_zero`: transposition acts by `(-1)^{x·z}` and
  reverses commutators, so a symmetric `H` and state give zero odd-step readings of a symmetric
  port and zero even-step readings of an antisymmetric port. General proofs, induction on `k`.
* §5–6 instances; `decide +kernel` is used only on label identities and depth ≤ 2 values.

Lean core, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.SignOdd.SignOdd
open Obelisk.Ceiling

/-! ## 0. Endpoint model (verbatim from `Spectator.lean`) -/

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
def sys (H O : List Term) (D : State) : Sys State Int Int where
  step := step H
  inj u := fun x z => u * D x z
  add f g := fun x z => f x z + g x z
  read := read O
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
def portX0 : List Term := [(1, 1, 0)]

/-- Port `W₀ = X₀Z₀` (= `-iY₀`, real antisymmetric). -/
def portW0 : List Term := [(1, 1, 1)]

/-! ## 1. Label facts and list sums -/

theorem dot_xor_left : ∀ a b c : L, dot (a ^^^ b) c = (dot a c ^^ dot b c) := by decide +kernel
theorem dot_comm : ∀ a b : L, dot a b = dot b a := by decide +kernel
theorem dot_xor_right (a b c : L) : dot a (b ^^^ c) = (dot a b ^^ dot a c) := by
  rw [dot_comm, dot_xor_left, dot_comm b, dot_comm c]
theorem xor_cancel : ∀ a x : L, a ^^^ (a ^^^ x) = x := by decide +kernel

theorem sum_map_mul {α : Type} (s : Int) (f : α → Int) :
    ∀ l : List α, (l.map (fun t => s * f t)).sum = s * (l.map f).sum
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, sum_map_mul s f l, Int.mul_add]

theorem sum_map_zero {α : Type} (f : α → Int) :
    ∀ l : List α, (∀ t ∈ l, f t = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h t (by simp), sum_map_zero f l (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

/-! ## 2. Abstract sign-odd lemma (any system, any drive sequence) -/

/-- **Sign-odd lemma.** If `V` commutes with the step, fixes every drive, respects addition, fixes
the initial state, and the reading is odd under `V`, then every reading is `0`. -/
theorem odd_reading_zero {S U : Type} (σ : Sys S U Int) (V : S → S)
    (hstep : ∀ x, V (σ.step x) = σ.step (V x)) (hinj : ∀ u, V (σ.inj u) = σ.inj u)
    (hadd : ∀ x y, V (σ.add x y) = σ.add (V x) (V y))
    (hread : ∀ x, σ.read (V x) = - σ.read x) (x : S) (hx : V x = x) (us : List U) :
    σ.read (σ.run x us) = 0 := by
  have hc : ∀ (us : List U) (y : S), V (σ.run y us) = σ.run (V y) us := by
    intro us
    induction us with
    | nil => intro y; rfl
    | cons u us ih => intro y; simp only [Sys.run]; rw [ih, hadd, hstep, hinj]
  have h := hread (σ.run x us)
  rw [hc, hx] at h
  omega

/-! ## 3. Sign maps on labels -/

/-- Multiply each coefficient by `χ(x,z)`. -/
def Sg (χ : L → L → Int) (ρ : State) : State := fun x z => χ x z * ρ x z

/-- **Key step identity.** If, for each term, `χ(x,z)·κ = ε·χ(a⊕x,b⊕z)·κ`, then
`χ · [H, ρ] = ε · [H, χ·ρ]` coefficientwise. -/
theorem step_sign (χ : L → L → Int) (ε : Int) (H : List Term)
    (hH : ∀ t ∈ H, ∀ x z : L, χ x z * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) =
      ε * (χ (t.2.1 ^^^ x) (t.2.2 ^^^ z) * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z)))
    (ρ : State) (x z : L) : χ x z * step H ρ x z = ε * step H (Sg χ ρ) x z := by
  unfold step
  rw [← sum_map_mul, ← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, a, b⟩ ht
  have h : χ x z * kap a b (a ^^^ x) (b ^^^ z) =
      ε * (χ (a ^^^ x) (b ^^^ z) * kap a b (a ^^^ x) (b ^^^ z)) := hH _ ht x z
  show χ x z * (c * kap a b (a ^^^ x) (b ^^^ z) * ρ (a ^^^ x) (b ^^^ z)) =
    ε * (c * kap a b (a ^^^ x) (b ^^^ z) * (χ (a ^^^ x) (b ^^^ z) * ρ (a ^^^ x) (b ^^^ z)))
  generalize χ x z = p at h ⊢
  generalize kap a b (a ^^^ x) (b ^^^ z) = K at h ⊢
  generalize χ (a ^^^ x) (b ^^^ z) = q at h ⊢
  generalize ρ (a ^^^ x) (b ^^^ z) = r
  calc p * (c * K * r) = c * (p * K) * r := by ac_rfl
    _ = c * (ε * (q * K)) * r := by rw [h]
    _ = ε * (c * K * (q * r)) := by ac_rfl

theorem read_odd (χ : L → L → Int) (O : List Term) (hO : ∀ t ∈ O, χ t.2.1 t.2.2 = -1)
    (ρ : State) : read O (Sg χ ρ) = - read O ρ := by
  unfold read
  rw [← Int.neg_one_mul, ← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, a, b⟩ ht
  have hc : χ a b = -1 := hO _ ht
  show c * sgn (dot b a) * (χ a b * ρ a b) = -1 * (c * sgn (dot b a) * ρ a b)
  rw [hc, Int.mul_left_comm]

/-- Sign character `χ(x,z) = (-1)^{u·x + v·z}`. `chi 15 0` is conjugation by `Z⊗4` (sign per
`X` factor); `chi 0 15` is conjugation by `X⊗4` (sign per `Z` factor). -/
def chi (u v : L) : L → L → Int := fun x z => sgn (dot u x ^^ dot v z)

theorem chi_mul (u v a b x z : L) : chi u v (a ^^^ x) (b ^^^ z) = chi u v a b * chi u v x z := by
  unfold chi
  rw [dot_xor_right, dot_xor_right]
  generalize dot u a = p; generalize dot u x = q; generalize dot v b = r; generalize dot v z = w
  cases p <;> cases q <;> cases r <;> cases w <;> decide

theorem chi_hH (u v : L) (H : List Term) (hH : ∀ t ∈ H, chi u v t.2.1 t.2.2 = 1) :
    ∀ t ∈ H, ∀ x z : L, chi u v x z * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) =
      1 * (chi u v (t.2.1 ^^^ x) (t.2.2 ^^^ z) * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z)) := by
  intro t ht x z
  rw [chi_mul, hH t ht, Int.one_mul, Int.one_mul]

abbrev fixedBy (χ : L → L → Int) (ρ : State) : Prop := ∀ x z : L, χ x z * ρ x z = ρ x z

/-- **Sign-odd lemma on the endpoint qubits.** `χ` fixes every term of `H`, the drive and the
state, and flips every port term: every reading of every driven run is `0`. -/
theorem chi_odd_transcript (u v : L) (H O : List Term) (D ρ : State)
    (hH : ∀ t ∈ H, chi u v t.2.1 t.2.2 = 1) (hO : ∀ t ∈ O, chi u v t.2.1 t.2.2 = -1)
    (hD : fixedBy (chi u v) D) (hρ : fixedBy (chi u v) ρ) (us : List Int) :
    read O ((sys H O D).run ρ us) = 0 :=
  odd_reading_zero (sys H O D) (Sg (chi u v))
    (fun r => funext fun x => funext fun z => by
      show chi u v x z * step H r x z = step H (Sg (chi u v) r) x z
      rw [step_sign (chi u v) 1 H (chi_hH u v H hH) r x z, Int.one_mul])
    (fun w => funext fun x => funext fun z => by
      show chi u v x z * (w * D x z) = w * D x z
      rw [Int.mul_left_comm, hD])
    (fun f g => funext fun x => funext fun z => Int.mul_add _ _ _)
    (fun r => read_odd (chi u v) O hO r)
    ρ (funext fun x => funext fun z => hρ x z) us

/-! ## 4. Transposition: `(X^x Z^z)ᵀ = (-1)^{x·z} X^x Z^z`, and `[A,B]ᵀ = -[Aᵀ,Bᵀ]` -/

def tau : L → L → Int := fun x z => sgn (dot x z)

/-- The commutator identity behind `[A,B]ᵀ = -[Aᵀ,Bᵀ]`, on labels. -/
theorem tau_kap' (a b x z : L) :
    tau (a ^^^ x) (b ^^^ z) * kap a b x z = -(tau a b * tau x z * kap a b x z) := by
  unfold tau kap
  rw [dot_xor_left, dot_xor_right, dot_xor_right, dot_comm a z, dot_comm x b]
  generalize dot a b = p; generalize dot z a = q; generalize dot b x = r
  generalize dot x z = w
  cases p <;> cases q <;> cases r <;> cases w <;> decide

theorem tau_kap (a b x z : L) : tau x z * kap a b (a ^^^ x) (b ^^^ z) =
    -(tau a b * (tau (a ^^^ x) (b ^^^ z) * kap a b (a ^^^ x) (b ^^^ z))) := by
  have h := tau_kap' a b (a ^^^ x) (b ^^^ z)
  rw [xor_cancel, xor_cancel] at h
  rw [h, Int.mul_assoc]

theorem tau_hH (H : List Term) (hH : ∀ t ∈ H, tau t.2.1 t.2.2 = 1) :
    ∀ t ∈ H, ∀ x z : L, tau x z * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) =
      -1 * (tau (t.2.1 ^^^ x) (t.2.2 ^^^ z) * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z)) := by
  intro t ht x z
  rw [tau_kap, hH t ht, Int.one_mul, Int.neg_one_mul]

/-- `k` undriven ticks. -/
def it (H : List Term) : Nat → State → State
  | 0, ρ => ρ
  | k + 1, ρ => step H (it H k ρ)

def tr (H O : List Term) (ρ : State) (k : Nat) : Int := read O (it H k ρ)

def Eig (χ : L → L → Int) (s : Int) (ρ : State) : Prop := ∀ x z : L, χ x z * ρ x z = s * ρ x z

theorem step_smul (H : List Term) (s : Int) (ρ : State) (x z : L) :
    step H (fun x z => s * ρ x z) x z = s * step H ρ x z := by
  unfold step
  rw [← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, a, b⟩ _
  show c * kap a b (a ^^^ x) (b ^^^ z) * (s * ρ (a ^^^ x) (b ^^^ z)) =
    s * (c * kap a b (a ^^^ x) (b ^^^ z) * ρ (a ^^^ x) (b ^^^ z))
  exact Int.mul_left_comm _ _ _

theorem step_eig (χ : L → L → Int) (ε : Int) (H : List Term)
    (hH : ∀ t ∈ H, ∀ x z : L, χ x z * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) =
      ε * (χ (t.2.1 ^^^ x) (t.2.2 ^^^ z) * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z)))
    (s : Int) (ρ : State) (hρ : Eig χ s ρ) : Eig χ (ε * s) (step H ρ) := by
  intro x z
  rw [step_sign χ ε H hH ρ x z]
  have e : Sg χ ρ = fun x z => s * ρ x z := funext fun x => funext fun z => hρ x z
  rw [e, step_smul, Int.mul_assoc]

theorem it_eig (χ : L → L → Int) (ε : Int) (H : List Term)
    (hH : ∀ t ∈ H, ∀ x z : L, χ x z * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) =
      ε * (χ (t.2.1 ^^^ x) (t.2.2 ^^^ z) * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z)))
    (s : Int) (ρ : State) (hρ : Eig χ s ρ) : ∀ k, Eig χ (ε ^ k * s) (it H k ρ)
  | 0 => by
    show Eig χ (ε ^ 0 * s) ρ
    rw [Int.pow_zero, Int.one_mul]; exact hρ
  | k + 1 => by
    have h := step_eig χ ε H hH _ _ (it_eig χ ε H hH s ρ hρ k)
    show Eig χ (ε ^ (k + 1) * s) (step H (it H k ρ))
    rw [Int.pow_succ, Int.mul_comm (ε ^ k) ε, Int.mul_assoc]; exact h

theorem read_zero_of_eig (χ : L → L → Int) (O : List Term) (η s : Int) (ρ : State)
    (hO : ∀ t ∈ O, χ t.2.1 t.2.2 = η) (hρ : Eig χ s ρ)
    (hη : η = 1 ∨ η = -1) (hs : s = 1 ∨ s = -1) (hne : η ≠ s) : read O ρ = 0 := by
  unfold read
  apply sum_map_zero
  rintro ⟨c, a, b⟩ ht
  have hc : χ a b = η := hO _ ht
  have h := hρ a b
  rw [hc] at h
  have h0 : ρ a b = 0 := by
    rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> omega
  show c * sgn (dot b a) * ρ a b = 0
  rw [h0, Int.mul_zero]

theorem neg_one_pow (k : Nat) :
    ((-1 : Int) ^ k = 1 ∧ k % 2 = 0) ∨ ((-1 : Int) ^ k = -1 ∧ k % 2 = 1) := by
  induction k with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Int.pow_succ]
    rcases ih with ⟨h, hk⟩ | ⟨h, hk⟩
    · exact Or.inr ⟨by rw [h]; decide, by omega⟩
    · exact Or.inl ⟨by rw [h]; decide, by omega⟩

/-- **Odd-step zeros.** Transpose-invariant `H`, port and state: every odd-step reading is 0. -/
theorem transpose_odd_zero (H O : List Term) (ρ : State)
    (hH : ∀ t ∈ H, tau t.2.1 t.2.2 = 1) (hO : ∀ t ∈ O, tau t.2.1 t.2.2 = 1)
    (hρ : fixedBy tau ρ) (k : Nat) (hk : k % 2 = 1) : tr H O ρ k = 0 := by
  have he := it_eig tau (-1) H (tau_hH H hH) 1 ρ (fun x z => by rw [hρ, Int.one_mul]) k
  rcases neg_one_pow k with ⟨_, hk'⟩ | ⟨h, _⟩
  · omega
  · rw [h] at he
    exact read_zero_of_eig tau O 1 (-1 * 1) _ hO he (Or.inl rfl) (Or.inr rfl) (by decide)

/-- **Even-step zeros.** Same, with an antisymmetric port: every even-step reading is 0. -/
theorem transpose_even_zero (H O : List Term) (ρ : State)
    (hH : ∀ t ∈ H, tau t.2.1 t.2.2 = 1) (hO : ∀ t ∈ O, tau t.2.1 t.2.2 = -1)
    (hρ : fixedBy tau ρ) (k : Nat) (hk : k % 2 = 0) : tr H O ρ k = 0 := by
  have he := it_eig tau (-1) H (tau_hH H hH) 1 ρ (fun x z => by rw [hρ, Int.one_mul]) k
  rcases neg_one_pow k with ⟨h, _⟩ | ⟨_, hk'⟩
  · rw [h] at he
    exact read_zero_of_eig tau O (-1) (1 * 1) _ hO he (Or.inr rfl) (Or.inl rfl) (by decide)
  · omega

/-! ## 5. Instances: sign-odd -/

/-- Exchange-only Hamiltonian: a sum of `2SWAP` terms on masks `ms`. -/
def exH (ms : List L) : List Term := ms.flatMap swap2

theorem swap2_chars : ∀ m : L, dot 15 m = false →
    ∀ t ∈ swap2 m, chi 15 0 t.2.1 t.2.2 = 1 ∧ chi 0 15 t.2.1 t.2.2 = 1 := by decide +kernel

theorem exH_fixed (ms : List L) (hms : ∀ m ∈ ms, dot 15 m = false) :
    ∀ t ∈ exH ms, chi 15 0 t.2.1 t.2.2 = 1 ∧ chi 0 15 t.2.1 t.2.2 = 1 := by
  intro t ht
  obtain ⟨m, hm, htm⟩ := List.mem_flatMap.mp ht
  exact swap2_chars m (hms m hm) t htm

theorem rA_fixed : fixedBy (chi 15 0) rA ∧ fixedBy (chi 0 15) rA ∧ fixedBy tau rA := by
  decide +kernel
theorem rB_fixed : fixedBy (chi 15 0) rB ∧ fixedBy (chi 0 15) rB ∧ fixedBy tau rB := by
  decide +kernel
theorem rC_fixed : fixedBy (chi 15 0) rC ∧ fixedBy (chi 0 15) rC ∧ fixedBy tau rC := by
  decide +kernel

theorem pairing_fixed (ρ : State) (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) :
    fixedBy (chi 15 0) ρ ∧ fixedBy (chi 0 15) ρ ∧ fixedBy tau ρ := by
  rcases hρ with rfl | rfl | rfl
  · exact rA_fixed
  · exact rB_fixed
  · exact rC_fixed

theorem ports_odd : (∀ t ∈ portX0, chi 15 0 t.2.1 t.2.2 = -1) ∧
    (∀ t ∈ portW0, chi 15 0 t.2.1 t.2.2 = -1) ∧ (∀ t ∈ portZ0, chi 0 15 t.2.1 t.2.2 = -1) := by
  decide +kernel

/-- **Exchange-only boundary Hamiltonians are blind at one-endpoint ports.** For any sum of `2SWAP`s on even
masks (every `2SWAP_ij`), any of the three singlet pairings, any drive fixed by both global
conjugations (e.g. none), and every drive sequence: ports `X₀`, `W₀`, `Z₀` read 0. -/
theorem exchange_blind (ms : List L) (hms : ∀ m ∈ ms, dot 15 m = false) (ρ : State)
    (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) (D : State)
    (hD : fixedBy (chi 15 0) D ∧ fixedBy (chi 0 15) D) (us : List Int) :
    read portX0 ((sys (exH ms) portX0 D).run ρ us) = 0 ∧
    read portW0 ((sys (exH ms) portW0 D).run ρ us) = 0 ∧
    read portZ0 ((sys (exH ms) portZ0 D).run ρ us) = 0 := by
  have hf := pairing_fixed ρ hρ
  refine ⟨?_, ?_, ?_⟩
  · exact chi_odd_transcript 15 0 _ _ D ρ (fun t ht => (exH_fixed ms hms t ht).1)
      ports_odd.1 hD.1 hf.1 us
  · exact chi_odd_transcript 15 0 _ _ D ρ (fun t ht => (exH_fixed ms hms t ht).1)
      ports_odd.2.1 hD.1 hf.1 us
  · exact chi_odd_transcript 0 15 _ _ D ρ (fun t ht => (exH_fixed ms hms t ht).2)
      ports_odd.2.2 hD.2 hf.2.1 us

/-- `Z₀ · 2SWAP₁₂` (matrix product checked in `expected.py`). -/
def ZSW12 : List Term := [(1, 0, 1), (1, 6, 1), (-1, 6, 7), (1, 0, 7)]
/-- Coupled boundary Hamiltonian: `Z₀·2SWAP₁₂ + 2SWAP₀₁ + Z₁`. -/
def Hcoup : List Term := ZSW12 ++ swap2 3 ++ Zq 2

theorem Hcoup_fixed : ∀ t ∈ Hcoup, chi 15 0 t.2.1 t.2.2 = 1 := by decide +kernel

/-- **The coupled boundary Hamiltonian is blind at `X₀` and `W₀`** (every pairing, drive sequence, fixed drive). -/
theorem coupling_blind (ρ : State) (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) (D : State)
    (hD : fixedBy (chi 15 0) D) (us : List Int) :
    read portX0 ((sys Hcoup portX0 D).run ρ us) = 0 ∧
    read portW0 ((sys Hcoup portW0 D).run ρ us) = 0 :=
  ⟨chi_odd_transcript 15 0 _ _ D ρ Hcoup_fixed ports_odd.1 hD (pairing_fixed ρ hρ).1 us,
   chi_odd_transcript 15 0 _ _ D ρ Hcoup_fixed ports_odd.2.1 hD (pairing_fixed ρ hρ).1 us⟩

theorem zero_drive_fixed (χ : L → L → Int) : fixedBy χ (fun _ _ => 0) :=
  fun _ _ => Int.mul_zero _

/-- Not vacuous: the ports do not commute with these boundary Hamiltonians. -/
theorem exchange_port_moves : ¬ ∀ x z : L, step (exH [3, 5, 10, 12]) (ofList portX0) x z = 0 := by
  decide +kernel
theorem Hcoup_port_moves : ¬ ∀ x z : L, step Hcoup (ofList portX0) x z = 0 := by decide +kernel
/-- Not vacuous: the coupled boundary Hamiltonian's `Z₀` reading (not covered, `Z₀` is even under `chi 15 0`)
is nonzero and pairing-dependent at depth 2. -/
theorem Hcoup_Z0_sees : tr Hcoup portZ0 rA 2 = 0 ∧ tr Hcoup portZ0 rB 2 = 8 := by decide +kernel

/-! ## 6. Instances: transposition -/

def Hdep : List Term := swap2 3 ++ Zq 2
/-- Port `X₀W₁`: real antisymmetric. -/
def portX0W1 : List Term := [(1, 3, 2)]

theorem Hdep_sym : ∀ t ∈ Hdep, tau t.2.1 t.2.2 = 1 := by decide +kernel
theorem Hcoup_sym : ∀ t ∈ Hcoup, tau t.2.1 t.2.2 = 1 := by decide +kernel
theorem portZ0_sym : ∀ t ∈ portZ0, tau t.2.1 t.2.2 = 1 := by decide +kernel
theorem portX0W1_anti : ∀ t ∈ portX0W1, tau t.2.1 t.2.2 = -1 := by decide +kernel

/-- `2SWAP₀₁ + Z₁`, port `Z₀`: every odd-step reading is 0, for all three pairings. -/
theorem Hdep_Z0_odd_zero (ρ : State) (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) (k : Nat)
    (hk : k % 2 = 1) : tr Hdep portZ0 ρ k = 0 :=
  transpose_odd_zero Hdep portZ0 ρ Hdep_sym portZ0_sym (pairing_fixed ρ hρ).2.2 k hk

/-- Same boundary Hamiltonian, antisymmetric port `X₀W₁`: every even-step reading is 0. -/
theorem Hdep_X0W1_even_zero (ρ : State) (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) (k : Nat)
    (hk : k % 2 = 0) : tr Hdep portX0W1 ρ k = 0 :=
  transpose_even_zero Hdep portX0W1 ρ Hdep_sym portX0W1_anti (pairing_fixed ρ hρ).2.2 k hk

/-- Coupled boundary Hamiltonian, port `Z₀`: odd-step readings vanish. -/
theorem Hcoup_Z0_odd_zero (ρ : State) (hρ : ρ = rA ∨ ρ = rB ∨ ρ = rC) (k : Nat)
    (hk : k % 2 = 1) : tr Hcoup portZ0 ρ k = 0 :=
  transpose_odd_zero Hcoup portZ0 ρ Hcoup_sym portZ0_sym (pairing_fixed ρ hρ).2.2 k hk

/-- Not vacuous: the surviving parities are nonzero. -/
theorem Hdep_survivors : tr Hdep portZ0 rA 2 = -8 ∧ tr Hdep portX0W1 rA 1 = -2 := by
  decide +kernel

end ObeliskPairing.SignOdd.SignOdd

