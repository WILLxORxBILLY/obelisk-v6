
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. The support form of the spectator lemma applied to pairing states. -/

/-!
# The support-form spectator lemma, applied to the separated Hamiltonian `Hsep`

Four endpoint qubits; a pairing is a product of two singlets. `Hsep = X₀X₃ + Z₃ + 2·SWAP₁₂ + Z₁`
(`2·SWAP = 1 + XX − WW + ZZ`, `W = XZ`). Port `Z₀`. Algebra: the integer Pauli algebra on 4
qubits (§1–4, copied from `PauliInstance.lean`, five axioms proved there for every `n`).

* **Adjacency** `adj`: `0–3` and `1–2` (symmetric), nothing else. Every term of `Hsep` is local
  for it, and the `K`-ball of `{0}` is `{0,3}` for every `K ≥ 1` (`ball_03`, `ball_reaches_3`).
* **Reading** `read ψ b = 4 · tr(b ρ_ψ)`, with the state given by its Pauli expansion
  `16 ρ = Σ c_L P_L`, so `tr(b ρ) = Σ_L c_L b_L (−1)^{z_L·x_L}` (integer, kernel-computable).
* **Agreement** (`agree_AB`): (01)(23) and (02)(13) have the same marginal on `{0,3}` (both
  maximally mixed), so they agree on every operator supported in `{0,3}`.
* **Hence** (`Hsep_blind_AB`, `Hsep_transcripts_AB`): identical port transcripts at every step,
  via `cone_spectator` / `transcript_eq` (copied from `../SupportSpectator.lean`). No symmetry used.
* **Contrast** (`Hsep_sees_C`): (03)(12) reads −16 at step 2, against 0 for (01)(23).

Lean core only, no `sorry`.
-/
namespace ObeliskPairing.SupportApplied.SupportApplied

/-! ## 1. Copied from `Locality.lean` -/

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

section Copied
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

theorem outside_cone_commutes (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
    (hfar : ∀ s, ¬ (ball adj k X s ∧ Y s)) :
    A.br (adPow A H k a) b = A.zero :=
  A.br_disjoint (adPow_supp A adj H hH a X ha k) hb hfar

end Copied

/-! ## 2. Finite sums over `0 ≤ k < N`, and over the `2^n × 2^n` box of Pauli labels -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, F => sumRange k F + F k

theorem sumRange_eq_zero {N : Nat} {F : Nat → Int} (h : ∀ k, k < N → F k = 0) :
    sumRange N F = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show sumRange N F + F N = 0
    rw [ih (fun k hk => h k (by omega)), h N (by omega)]
    rfl

theorem exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int} (h : sumRange N F ≠ 0) :
    ∃ k, k < N ∧ F k ≠ 0 := by
  induction N with
  | zero => exact absurd rfl h
  | succ N ih =>
    by_cases hN : F N = 0
    · have h' : sumRange N F ≠ 0 := by
        intro h0
        apply h
        show sumRange N F + F N = 0
        rw [h0, hN]
        rfl
      obtain ⟨k, hk, hF⟩ := ih h'
      exact ⟨k, by omega, hF⟩
    · exact ⟨N, by omega, hN⟩

theorem sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int} (h : ∀ k, k ≠ k0 → F k = 0) :
    sumRange N F = if k0 < N then F k0 else 0 := by
  induction N with
  | zero =>
    show (0 : Int) = if k0 < 0 then F k0 else 0
    rw [if_neg (Nat.not_lt_zero k0)]
  | succ N ih =>
    show sumRange N F + F N = _
    rw [ih]
    by_cases hk : N = k0
    · subst hk
      rw [if_neg (Nat.lt_irrefl N), if_pos (Nat.lt_succ_self N)]
      exact Int.zero_add _
    · rw [h N hk]
      by_cases hlt : k0 < N
      · rw [if_pos hlt, if_pos (by omega)]
        exact Int.add_zero _
      · rw [if_neg hlt, if_neg (by omega)]
        rfl

def boxSum (n : Nat) (F : Nat → Nat → Int) : Int :=
  sumRange (2 ^ n) (fun x => sumRange (2 ^ n) (fun z => F x z))

theorem boxSum_eq_zero {n : Nat} {F : Nat → Nat → Int}
    (h : ∀ x z, x < 2 ^ n → z < 2 ^ n → F x z = 0) : boxSum n F = 0 :=
  sumRange_eq_zero (fun x hx => sumRange_eq_zero (fun z hz => h x z hx hz))

theorem exists_ne_zero_of_boxSum {n : Nat} {F : Nat → Nat → Int} (h : boxSum n F ≠ 0) :
    ∃ x z, x < 2 ^ n ∧ z < 2 ^ n ∧ F x z ≠ 0 := by
  obtain ⟨x, hx, h1⟩ := exists_ne_zero_of_sumRange h
  obtain ⟨z, hz, h2⟩ := exists_ne_zero_of_sumRange h1
  exact ⟨x, z, hx, hz, h2⟩

theorem boxSum_single {n : Nat} (x0 z0 : Nat) {F : Nat → Nat → Int}
    (h : ∀ x z, ¬ (x = x0 ∧ z = z0) → F x z = 0) :
    boxSum n F = if x0 < 2 ^ n ∧ z0 < 2 ^ n then F x0 z0 else 0 := by
  unfold boxSum
  rw [sumRange_single (F := fun x => sumRange (2 ^ n) (fun z => F x z)) x0
    (fun x hx => sumRange_eq_zero (fun z _ => h x z (fun e => hx e.1)))]
  rw [sumRange_single (F := fun z => F x0 z) z0 (fun z hz => h x0 z (fun e => hz e.2))]
  by_cases hx : x0 < 2 ^ n
  · by_cases hz : z0 < 2 ^ n
    · rw [if_pos hx, if_pos hz, if_pos ⟨hx, hz⟩]
    · rw [if_pos hx, if_neg hz, if_neg (fun e => hz e.2)]
  · rw [if_neg hx, if_neg (fun e => hx e.1)]

theorem ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [h0]

/-! ## 3. Pauli strings: labels, commutation sign, operators -/

/-- Parity of `|a ∧ b|` over the `n` sites. -/
def dot (n a b : Nat) : Bool :=
  (List.range n).foldl (fun acc i => acc ^^ (a.testBit i && b.testBit i)) false

theorem foldl_xor_const (a b : Nat) (h : ∀ i, (a.testBit i && b.testBit i) = false) :
    ∀ (l : List Nat) (acc : Bool),
      l.foldl (fun acc i => acc ^^ (a.testBit i && b.testBit i)) acc = acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons i l ih =>
    intro acc
    simp only [List.foldl_cons, h i, Bool.xor_false]
    exact ih acc

theorem dot_eq_false {n a b : Nat} (h : ∀ i, (a.testBit i && b.testBit i) = false) :
    dot n a b = false :=
  foldl_xor_const a b h _ false

def sgn (b : Bool) : Int := if b then -1 else 1

/-- Commutator structure constant: `[X^x Z^z, X^x' Z^z'] = kap · X^(x⊕x') Z^(z⊕z')`. -/
def kap (n x z x' z' : Nat) : Int := sgn (dot n z x') - sgn (dot n z' x)

/-- An operator on `n` qubits: integer coefficients on the Pauli labels `(x, z) ∈ [0,2^n)²`. -/
structure Op (n : Nat) where
  coeff : Nat → Nat → Int
  inBox : ∀ x z, coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n

theorem Op.ext' {n : Nat} {f g : Op n} (h : ∀ x z, f.coeff x z = g.coeff x z) : f = g := by
  cases f with
  | mk cf bf =>
    cases g with
    | mk cg bg =>
      have e : cf = cg := funext fun x => funext fun z => h x z
      subst e
      rfl

theorem xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

variable {n : Nat}

def opZero (n : Nat) : Op n := ⟨fun _ _ => 0, fun _ _ h => absurd rfl h⟩

def opAdd (f g : Op n) : Op n :=
  ⟨fun x z => f.coeff x z + g.coeff x z, fun x z h => by
    by_cases hf : f.coeff x z = 0
    · rw [hf, Int.zero_add] at h
      exact g.inBox x z h
    · exact f.inBox x z hf⟩

/-- Summand of the coefficient of `(x, z)` in `[f, g]`: left string `(x1, z1)`, right string
`(x1 ⊕ x, z1 ⊕ z)`. -/
def brTerm (n : Nat) (f g : Op n) (x z x1 z1 : Nat) : Int :=
  f.coeff x1 z1 * g.coeff (x1 ^^^ x) (z1 ^^^ z) * kap n x1 z1 (x1 ^^^ x) (z1 ^^^ z)

/-- The commutator `[f, g] = fg - gf`. -/
def opBr (f g : Op n) : Op n :=
  ⟨fun x z => boxSum n (brTerm n f g x z), fun x z h => by
    obtain ⟨x1, z1, -, -, h1⟩ := exists_ne_zero_of_boxSum h
    obtain ⟨hf, hg, -⟩ := ne_zero_of_mul3 h1
    have b1 := f.inBox _ _ hf
    have b2 := g.inBox _ _ hg
    have hx := Nat.xor_lt_two_pow b1.1 b2.1
    have hz := Nat.xor_lt_two_pow b1.2 b2.2
    rw [xor_xor_cancel] at hx hz
    exact ⟨hx, hz⟩⟩

/-- The string `(x, z)` acts nontrivially on site `i`. -/
def Acts (x z i : Nat) : Prop := x.testBit i = true ∨ z.testBit i = true

/-- Real support: every string with a nonzero coefficient acts only on `X`. -/
def OpSupp (f : Op n) (X : Nat → Prop) : Prop :=
  ∀ x z, f.coeff x z ≠ 0 → ∀ i, Acts x z i → X i

theorem acts_split (x z x1 z1 i : Nat) (h : Acts x z i) :
    Acts x1 z1 i ∨ Acts (x1 ^^^ x) (z1 ^^^ z) i := by
  unfold Acts at *
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases hx1 : x1.testBit i <;> cases hz1 : z1.testBit i <;> cases hx : x.testBit i <;>
    cases hz : z.testBit i <;> simp_all

theorem and_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
    (ha : ∀ i, a.testBit i = true → X i) (hb : ∀ i, b.testBit i = true → Y i)
    (hXY : ∀ s, ¬ (X s ∧ Y s)) (i : Nat) : (a.testBit i && b.testBit i) = false := by
  cases h1 : a.testBit i with
  | false => rfl
  | true =>
    cases h2 : b.testBit i with
    | false => rfl
    | true => exact absurd ⟨ha i h1, hb i h2⟩ (hXY i)

theorem opAdd_supp {f g : Op n} {X : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g X) :
    OpSupp (opAdd f g) X := by
  intro x z h i hi
  by_cases h1 : f.coeff x z = 0
  · have h2 : g.coeff x z ≠ 0 := by
      intro h2
      apply h
      show f.coeff x z + g.coeff x z = 0
      rw [h1, h2]
      rfl
    exact hg x z h2 i hi
  · exact hf x z h1 i hi

theorem opBr_supp {f g : Op n} {X Y : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g Y) :
    OpSupp (opBr f g) (fun s => X s ∨ Y s) := by
  intro x z h i hi
  obtain ⟨x1, z1, -, -, h1⟩ := exists_ne_zero_of_boxSum (F := brTerm n f g x z) h
  obtain ⟨h1f, h1g, -⟩ := ne_zero_of_mul3 h1
  cases acts_split x z x1 z1 i hi with
  | inl hP => exact Or.inl (hf _ _ h1f i hP)
  | inr hQ => exact Or.inr (hg _ _ h1g i hQ)

theorem opBr_disjoint {f g : Op n} {X Y : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g Y)
    (hXY : ∀ s, ¬ (X s ∧ Y s)) : opBr f g = opZero n := by
  apply Op.ext'
  intro x z
  show boxSum n (brTerm n f g x z) = 0
  apply boxSum_eq_zero
  intro x1 z1 _ _
  unfold brTerm
  by_cases h1 : f.coeff x1 z1 = 0
  · rw [h1]; simp
  by_cases h2 : g.coeff (x1 ^^^ x) (z1 ^^^ z) = 0
  · rw [h2]; simp
  have hP := hf _ _ h1
  have hQ := hg _ _ h2
  have d1 : dot n z1 (x1 ^^^ x) = false :=
    dot_eq_false (and_false_of_disjoint (fun i hi => hP i (Or.inr hi))
      (fun i hi => hQ i (Or.inl hi)) hXY)
  have d2 : dot n (z1 ^^^ z) x1 = false :=
    dot_eq_false (and_false_of_disjoint (fun i hi => hQ i (Or.inr hi))
      (fun i hi => hP i (Or.inl hi)) (fun s hs => hXY s ⟨hs.2, hs.1⟩))
  simp [kap, d1, d2]

/-! ## 4. The instance -/

def pauli (n : Nat) : LocalAlgebra Nat (Op n) where
  zero := opZero n
  add := opAdd
  br := opBr
  SuppIn := OpSupp
  mono := fun ha hXY x z h i hi => hXY i (ha x z h i hi)
  zero_supp := fun _ _ _ h => absurd rfl h
  add_supp := opAdd_supp
  br_supp := opBr_supp
  br_disjoint := opBr_disjoint

/-- `c · X^x0 Z^z0` (zero if the label is outside the `n`-qubit box). -/
def single (n : Nat) (c : Int) (x0 z0 : Nat) : Op n :=
  ⟨fun x z => if x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n then c else 0, fun x z h => by
    by_cases hc : x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n
    · obtain ⟨rfl, rfl, h1, h2⟩ := hc
      exact ⟨h1, h2⟩
    · rw [if_neg hc] at h
      exact absurd rfl h⟩

theorem single_supp (c : Int) (x0 z0 : Nat) : OpSupp (single n c x0 z0) (Acts x0 z0) := by
  intro x z h i hi
  by_cases hc : x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n
  · obtain ⟨rfl, rfl, -, -⟩ := hc
    exact hi
  · exact absurd (if_neg hc) h

/-- Commutator with a single string on the left, in closed form. -/
theorem opBr_single_coeff (c : Int) (x0 z0 : Nat) (g : Op n) (x z : Nat) :
    (opBr (single n c x0 z0) g).coeff x z =
      if x0 < 2 ^ n ∧ z0 < 2 ^ n then
        c * g.coeff (x0 ^^^ x) (z0 ^^^ z) * kap n x0 z0 (x0 ^^^ x) (z0 ^^^ z)
      else 0 := by
  show boxSum n (brTerm n (single n c x0 z0) g x z) = _
  rw [boxSum_single x0 z0 (fun x1 z1 hne => by
    have e : (single n c x0 z0).coeff x1 z1 = 0 :=
      if_neg (fun h => hne ⟨h.1, h.2.1⟩)
    unfold brTerm
    rw [e]
    simp)]
  by_cases h : x0 < 2 ^ n ∧ z0 < 2 ^ n
  · rw [if_pos h, if_pos h]
    unfold brTerm
    have e : (single n c x0 z0).coeff x0 z0 = c := if_pos ⟨rfl, rfl, h.1, h.2⟩
    rw [e]
  · rw [if_neg h, if_neg h]

/-- The bracket is not identically zero: `[X, Z] = 2 XZ` on one qubit. -/
theorem br_not_trivial : (pauli 1).br (single 1 1 1 0) (single 1 1 0 1) ≠ (pauli 1).zero := by
  intro h
  have e := congrArg (fun f : Op 1 => f.coeff 1 1) h
  change (opBr (single 1 1 1 0) (single 1 1 0 1)).coeff 1 1 = 0 at e
  rw [opBr_single_coeff] at e
  revert e
  decide


/-! ## 5. Support form of the spectator lemma (copied from `../SupportSpectator.lean`) -/

section SupportForm
variable {S O St : Type}

theorem ball_mono (adj : S → S → Prop) (X : S → Prop) :
    ∀ {k K : Nat}, k ≤ K → ∀ s, ball adj k X s → ball adj K X s := by
  intro k K hkK
  induction hkK with
  | refl => exact fun _ h => h
  | step _ ih => exact fun s h => Or.inl (ih s h)

theorem cone_spectator (A : LocalAlgebra S O) (adj : S → S → Prop)
    (H : List (O × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (read : St → O → Int) (ψ φ : St) (a : O) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
    (hagree : ∀ b, A.SuppIn b (ball adj K X) → read ψ b = read φ b) :
    ∀ k, k ≤ K → read ψ (adPow A H k a) = read φ (adPow A H k a) :=
  fun k hk => hagree _ (A.mono (adPow_supp A adj H hH a X ha k) (ball_mono adj X hk))

def transcript (A : LocalAlgebra S O) (H : List (O × (S → Prop))) (read : St → O → Int)
    (ψ : St) (a : O) : Nat → List Int
  | 0 => [read ψ a]
  | k + 1 => transcript A H read ψ a k ++ [read ψ (adPow A H (k + 1) a)]

theorem transcript_eq (A : LocalAlgebra S O) (adj : S → S → Prop)
    (H : List (O × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (read : St → O → Int) (ψ φ : St) (a : O) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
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

end SupportForm

/-! ## 6. The adjacency, the Hamiltonian `Hsep`, the port -/

/-- Endpoints 0 and 3 touch; endpoints 1 and 2 touch; nothing else. -/
def adj (s t : Nat) : Prop := (s = 0 ∧ t = 3) ∨ (s = 3 ∧ t = 0) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 1)

instance (s t : Nat) : Decidable (adj s t) := inferInstanceAs (Decidable (_ ∨ _))
instance (x z i : Nat) : Decidable (Acts x z i) := inferInstanceAs (Decidable (_ ∨ _))

/-- `Hsep` as labelled terms `(c, x, z)` = `c · X^x Z^z`:
`X₀X₃`, `Z₃`, and `2·SWAP₁₂ = 1 + X₁X₂ − W₁W₂ + Z₁Z₂`, and `Z₁`. -/
def Lsep : List (Int × Nat × Nat) :=
  [(1, 9, 0), (1, 0, 8), (1, 0, 0), (1, 6, 0), (-1, 6, 6), (1, 0, 6), (1, 0, 2)]

def tm (p : Int × Nat × Nat) : Op 4 × (Nat → Prop) :=
  (single 4 p.1 p.2.1 p.2.2, Acts p.2.1 p.2.2)

def Hsep : List (Op 4 × (Nat → Prop)) := Lsep.map tm

theorem acts_lt {x z i : Nat} (hx : x < 16) (hz : z < 16) (h : Acts x z i) : i < 4 := by
  apply Nat.lt_of_not_le
  intro h4
  have big : 16 ≤ 2 ^ i :=
    Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4)
  rcases h with h | h
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx big)] at h
    exact absurd h (by decide)
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz big)] at h
    exact absurd h (by decide)

theorem Lsep_local : ∀ p ∈ Lsep, p.2.1 < 16 ∧ p.2.2 < 16 ∧
    ∀ s t : Fin 4, Acts p.2.1 p.2.2 s.val → Acts p.2.1 p.2.2 t.val → s.val = t.val ∨ adj s.val t.val := by
  decide +kernel

theorem Hsep_local : ∀ t, t ∈ Hsep → (pauli 4).SuppIn t.1 t.2 ∧ IsLocal adj t.2 := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  refine ⟨single_supp p.1 p.2.1 p.2.2, ?_⟩
  obtain ⟨hx, hz, hl⟩ := Lsep_local p hp
  intro s u hs hu
  exact hl ⟨s, acts_lt hx hz hs⟩ ⟨u, acts_lt hx hz hu⟩ hs hu

/-- The port: `Z₀`. -/
def Z0 : Op 4 := single 4 1 0 (2 ^ 0)

theorem Z0_supp : OpSupp Z0 (fun s => s = 0) := by
  intro x z h i hi
  have := single_supp (n := 4) 1 0 (2 ^ 0) x z h i hi
  rcases this with h1 | h1
  · rw [Nat.zero_testBit] at h1
    exact absurd h1 (by decide)
  · rw [Nat.testBit_two_pow] at h1
    exact (of_decide_eq_true h1).symm

/-- **The cone of the port never leaves `{0,3}`.** -/
theorem ball_03 : ∀ k s, ball adj k (fun s => s = 0) s → s = 0 ∨ s = 3 := by
  intro k
  induction k with
  | zero => intro s h; exact Or.inl h
  | succ k ih =>
    intro s h
    rcases h with h | ⟨t, ht, hts⟩
    · exact ih s h
    · have := ih t ht
      unfold adj at hts
      omega

/-- …and it really reaches endpoint 3 (the ball is exactly `{0,3}` from step 1 on). -/
theorem ball_reaches_3 : ball adj 1 (fun s => s = 0) 3 := Or.inr ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-! ## 7. Singlet pairings and the reading -/

abbrev St := List (Int × Nat × Nat)

/-- `16 ρ` for pairing (01)(23), as `(c, x, z)` terms. -/
def LA : St := [(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3),
  (1, 3, 12), (-1, 3, 15), (-1, 12, 0), (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0),
  (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
/-- Pairing (02)(13). -/
def LB : St := [(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5),
  (1, 5, 10), (-1, 5, 15), (-1, 10, 0), (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0),
  (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
/-- Pairing (03)(12). -/
def LC : St := [(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6),
  (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6), (1, 9, 9), (-1, 9, 15), (1, 15, 0),
  (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]

/-- `4 · tr(f ρ_ψ)` for an operator with coefficient function `f`. -/
def readF (ψ : St) (f : Nat → Nat → Int) : Int :=
  4 * (ψ.map (fun t => t.1 * sgn (dot 4 t.2.2 t.2.1) * f t.2.1 t.2.2)).sum

/-- **The reading**: four times the expectation value of `b` in the pairing state `ψ`. -/
def read (ψ : St) (b : Op 4) : Int := readF ψ b.coeff

/-- The label acts only on endpoints 0 and 3 (among 0..3). -/
def on03 (x z : Nat) : Bool :=
  !x.testBit 1 && !x.testBit 2 && !z.testBit 1 && !z.testBit 2

theorem coeff_zero_off03 {b : Op 4} (hb : OpSupp b (fun s => s = 0 ∨ s = 3)) {x z : Nat}
    (hoff : on03 x z = false) : b.coeff x z = 0 := by
  by_cases hc : b.coeff x z = 0
  · exact hc
  · exfalso
    have hs := hb x z hc
    have h1 : ¬ Acts x z 1 := fun h => by have := hs 1 h; omega
    have h2 : ¬ Acts x z 2 := fun h => by have := hs 2 h; omega
    unfold Acts at h1 h2
    unfold on03 at hoff
    cases a1 : x.testBit 1 <;> cases a2 : x.testBit 2 <;> cases a3 : z.testBit 1 <;>
      cases a4 : z.testBit 2 <;> simp_all

theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ t, t ∈ l → p t = false → f t = 0) : (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    cases hp : p a with
    | true => simp [List.filter_cons, hp, ih']
    | false =>
      have h0 := h a (by simp) hp
      simp [List.filter_cons, hp, ih', h0]

/-- A reading of an operator living on `{0,3}` sees only the `{0,3}` part of the state. -/
theorem read_filter {b : Op 4} (hb : OpSupp b (fun s => s = 0 ∨ s = 3)) (ψ : St) :
    read ψ b = read (ψ.filter (fun t => on03 t.2.1 t.2.2)) b := by
  unfold read readF
  congr 1
  exact sum_filter ψ _ _ (fun t _ hp => by
    show t.1 * sgn (dot 4 t.2.2 t.2.1) * b.coeff t.2.1 t.2.2 = 0
    rw [coeff_zero_off03 hb hp, Int.mul_zero])

/-- **Equal marginals on `{0,3}`**: for both (01)(23) and (02)(13) only the identity survives. -/
theorem filter_A : LA.filter (fun t => on03 t.2.1 t.2.2) = [(1, 0, 0)] := by decide +kernel
theorem filter_B : LB.filter (fun t => on03 t.2.1 t.2.2) = [(1, 0, 0)] := by decide +kernel
/-- (03)(12) keeps its singlet on `{0,3}`. -/
theorem filter_C : LC.filter (fun t => on03 t.2.1 t.2.2) =
    [(1, 0, 0), (-1, 0, 9), (-1, 9, 0), (1, 9, 9)] := by decide +kernel

/-- **The agreement hypothesis**, for every `K`. -/
theorem agree_AB (K : Nat) :
    ∀ b, (pauli 4).SuppIn b (ball adj K (fun s => s = 0)) → read LA b = read LB b := by
  intro b hb
  have h03 : OpSupp b (fun s => s = 0 ∨ s = 3) := (pauli 4).mono hb (ball_03 K)
  rw [read_filter h03 LA, read_filter h03 LB, filter_A, filter_B]

/-- The hypothesis is not met trivially: off `{0,3}` the two states differ (`Z₀Z₁`: −4 vs 0). -/
theorem states_differ_off03 :
    read LA (single 4 1 0 3) = -4 ∧ read LB (single 4 1 0 3) = 0 := by decide +kernel

/-! ## 8. Blindness by support, and the contrast -/

/-- **Blind at every step, by the cone alone.** -/
theorem Hsep_blind_AB (k : Nat) :
    read LA (adPow (pauli 4) Hsep k Z0) = read LB (adPow (pauli 4) Hsep k Z0) :=
  cone_spectator (pauli 4) adj Hsep Hsep_local read LA LB Z0 (fun s => s = 0) Z0_supp k
    (agree_AB k) k (Nat.le_refl k)

/-- **Whole transcripts agree through every `K`.** -/
theorem Hsep_transcripts_AB (K : Nat) :
    transcript (pauli 4) Hsep read LA Z0 K = transcript (pauli 4) Hsep read LB Z0 K :=
  transcript_eq (pauli 4) adj Hsep Hsep_local read LA LB Z0 (fun s => s = 0) Z0_supp K
    (agree_AB K) K (Nat.le_refl K)

/-- Coefficients of `[H, a]` for `H` a list of labelled terms, without the box sum. -/
def adF (n : Nat) (L : List (Int × Nat × Nat)) (a : Nat → Nat → Int) (x z : Nat) : Int :=
  L.foldr (fun p acc =>
    (if p.2.1 < 2 ^ n ∧ p.2.2 < 2 ^ n then
      p.1 * a (p.2.1 ^^^ x) (p.2.2 ^^^ z) * kap n p.2.1 p.2.2 (p.2.1 ^^^ x) (p.2.2 ^^^ z)
    else 0) + acc) 0

def adPowF (n : Nat) (L : List (Int × Nat × Nat)) : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, a => a
  | k + 1, a => adF n L (adPowF n L k a)

theorem ad_coeff (L : List (Int × Nat × Nat)) (a : Op 4) (x z : Nat) :
    (ad (pauli 4) (L.map tm) a).coeff x z = adF 4 L a.coeff x z := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (opBr (single 4 p.1 p.2.1 p.2.2) a).coeff x z
        + (ad (pauli 4) (L.map tm) a).coeff x z = _
    rw [opBr_single_coeff, ih]
    rfl

theorem adPow_coeff (L : List (Int × Nat × Nat)) (k : Nat) (a : Op 4) :
    (adPow (pauli 4) (L.map tm) k a).coeff = adPowF 4 L k a.coeff := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x z
    show (ad (pauli 4) (L.map tm) (adPow (pauli 4) (L.map tm) k a)).coeff x z
      = adF 4 L (adPowF 4 L k a.coeff) x z
    rw [ad_coeff, ih]

/-- **Contrast.** (03)(12) is seen at step 2: −16 against 0. -/
theorem Hsep_sees_C :
    read LA (adPow (pauli 4) Hsep 2 Z0) = 0 ∧ read LC (adPow (pauli 4) Hsep 2 Z0) = -16 := by
  unfold read Hsep
  rw [adPow_coeff]
  decide +kernel

end ObeliskPairing.SupportApplied.SupportApplied

