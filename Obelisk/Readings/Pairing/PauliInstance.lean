
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. A concrete local algebra (integer Pauli strings on `n` qubits) satisfying the axioms of `Readings.Locality`, so those theorems are not empty. -/

/-!
# A concrete, non-degenerate instance of `LocalAlgebra`: integer Pauli algebra on `n` qubits

Operators are integer combinations of the `4^n` Pauli strings `X^x Z^z` on `n` sites (`x`, `z`
are bit masks, `x, z < 2^n`), stored as their coefficient function. Since the strings are a basis,
two operators are equal exactly when their coefficients are equal, so `=` is genuine operator
equality and `SuppIn` is genuine support (the operator is a combination of strings acting only on
`X`). The bracket is the matrix commutator written in this basis:
`X^x Z^z · X^x' Z^z' = (-1)^(z·x') X^(x⊕x') Z^(z⊕z')`, so
`[P, Q] = ((-1)^(z·x') - (-1)^(z'·x)) (P ⊕ Q)`.

What is simplified: we use the real basis `X^x Z^z` (so `XZ = -iY`) instead of the Hermitian
Paulis, and integer coefficients, which avoids complex numbers. This is the same algebra over
`ℚ(i)`; over `ℤ` it is the lattice spanned by the strings. The identification of the structure
constant `kap` with 2^n × 2^n matrix multiplication is *not* proved in Lean; it is checked
numerically in `check_structure_constants.py`.

The definitions of §1 are copied verbatim from `Readings/Locality.lean` (not imported).
Lean core only, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.PauliInstance.LocalityInstance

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

/-! ## 5. Nearest-neighbour chain `H = Σ_i (X_i X_{i+1} + Z_i Z_{i+1})` -/

def adj (s t : Nat) : Prop := t = s + 1 ∨ s = t + 1

def edgeMask (i : Nat) : Nat := 2 ^ i ||| 2 ^ (i + 1)

theorem testBit_edgeMask (i s : Nat) : (edgeMask i).testBit s = true → s = i ∨ s = i + 1 := by
  intro h
  simp [edgeMask, Nat.testBit_or, Nat.testBit_two_pow] at h
  omega

def chainLabels (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 1)).flatMap (fun i => [(edgeMask i, 0), (0, edgeMask i)])

def term (n : Nat) (p : Nat × Nat) : Op n × (Nat → Prop) := (single n 1 p.1 p.2, Acts p.1 p.2)

def chainH (n : Nat) : List (Op n × (Nat → Prop)) := (chainLabels n).map (term n)

theorem chainH_local (n : Nat) :
    ∀ t, t ∈ chainH n → (pauli n).SuppIn t.1 t.2 ∧ IsLocal adj t.2 := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  refine ⟨single_supp 1 p.1 p.2, ?_⟩
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hp
  have key : ∀ u, Acts p.1 p.2 u → u = i ∨ u = i + 1 := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rcases hu with hu | hu
      · exact testBit_edgeMask i u hu
      · simp [Nat.zero_testBit] at hu
    · rcases hu with hu | hu
      · simp [Nat.zero_testBit] at hu
      · exact testBit_edgeMask i u hu
  intro s u hs hu
  have h1 := key s hs
  have h2 := key u hu
  unfold adj
  omega

/-- Two overlapping chain terms do not commute: `[X_0 X_1, Z_1 Z_2] ≠ 0` on 3 qubits. -/
theorem chain_terms_noncommuting :
    (pauli 3).br (single 3 1 (edgeMask 0) 0) (single 3 1 0 (edgeMask 1)) ≠ (pauli 3).zero := by
  intro h
  have e := congrArg (fun f : Op 3 => f.coeff (edgeMask 0) (edgeMask 1)) h
  change (opBr (single 3 1 (edgeMask 0) 0) (single 3 1 0 (edgeMask 1))).coeff
    (edgeMask 0) (edgeMask 1) = 0 at e
  rw [opBr_single_coeff] at e
  revert e
  decide

/-- The seed `Z_0`. -/
def zOp (n : Nat) : Op n := single n 1 0 (2 ^ 0)

theorem zOp_supp (n : Nat) : OpSupp (zOp n) (fun s => s = 0) := by
  intro x z h i hi
  have := single_supp (n := n) 1 0 (2 ^ 0) x z h i hi
  rcases this with h1 | h1
  · rw [Nat.zero_testBit] at h1
    exact absurd h1 (by decide)
  · rw [Nat.testBit_two_pow] at h1
    exact (of_decide_eq_true h1).symm

theorem ball_zero_iff (k s : Nat) : ball adj k (fun s => s = 0) s ↔ s ≤ k := by
  induction k generalizing s with
  | zero => show s = 0 ↔ s ≤ 0; omega
  | succ k ih =>
    show (ball adj k _ s ∨ ∃ t, ball adj k _ t ∧ adj t s) ↔ s ≤ k + 1
    constructor
    · rintro (h | ⟨t, ht, hts⟩)
      · have := (ih s).mp h; omega
      · have := (ih t).mp ht; unfold adj at hts; omega
    · intro h
      by_cases hs : s ≤ k
      · exact Or.inl ((ih s).mpr hs)
      · exact Or.inr ⟨k, (ih k).mpr (Nat.le_refl k), by unfold adj; omega⟩

/-- **The cone on the chain** (any `n`, any `k`): `ad_H^k Z_0` acts only on sites `0..k`. -/
theorem chain_cone (n k : Nat) :
    OpSupp (adPow (pauli n) (chainH n) k (zOp n)) (fun s => s ≤ k) :=
  (pauli n).mono
    (adPow_supp (pauli n) adj (chainH n) (chainH_local n) (zOp n) (fun s => s = 0)
      (zOp_supp n) k)
    (fun s hs => (ball_zero_iff k s).mp hs)

/-- Anything acting only beyond site `k` commutes exactly with `ad_H^k Z_0`. -/
theorem chain_outside_commutes (n k : Nat) (b : Op n) (hb : OpSupp b (fun s => k < s)) :
    opBr (adPow (pauli n) (chainH n) k (zOp n)) b = opZero n :=
  outside_cone_commutes (pauli n) adj (chainH n) (chainH_local n) (zOp n) b
    (fun s => s = 0) (fun s => k < s) (zOp_supp n) hb k
    (fun s hs => by have := (ball_zero_iff k s).mp hs.1; have := hs.2; omega)

/-! ## 6. The bound is attained: a fast evaluator and the front of the light cone -/

/-- Coefficients of `[H, a]` for `H` a sum of unit strings, without the box sum. -/
def adF (n : Nat) (L : List (Nat × Nat)) (a : Nat → Nat → Int) (x z : Nat) : Int :=
  L.foldr (fun p acc =>
    (if p.1 < 2 ^ n ∧ p.2 < 2 ^ n then
      (if kap n p.1 p.2 (p.1 ^^^ x) (p.2 ^^^ z) = 0 then 0
       else kap n p.1 p.2 (p.1 ^^^ x) (p.2 ^^^ z) * a (p.1 ^^^ x) (p.2 ^^^ z))
    else 0) + acc) 0

theorem one_mul_kap (v k : Int) : 1 * v * k = if k = 0 then 0 else k * v := by
  by_cases h : k = 0
  · rw [if_pos h, h, Int.mul_zero]
  · rw [if_neg h, Int.one_mul, Int.mul_comm]

def adPowF (n : Nat) (L : List (Nat × Nat)) : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, a => a
  | k + 1, a => adF n L (adPowF n L k a)

theorem ad_coeff (L : List (Nat × Nat)) (a : Op n) (x z : Nat) :
    (ad (pauli n) (L.map (term n)) a).coeff x z = adF n L a.coeff x z := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (opBr (single n 1 p.1 p.2) a).coeff x z
        + (ad (pauli n) (L.map (term n)) a).coeff x z = _
    rw [opBr_single_coeff, ih, one_mul_kap]
    rfl

theorem adPow_coeff (L : List (Nat × Nat)) (k : Nat) (a : Op n) :
    ∀ x z, (adPow (pauli n) (L.map (term n)) k a).coeff x z = adPowF n L k a.coeff x z := by
  induction k with
  | zero => intro x z; rfl
  | succ k ih =>
    intro x z
    show (ad (pauli n) (L.map (term n)) (adPow (pauli n) (L.map (term n)) k a)).coeff x z
      = adF n L (adPowF n L k a.coeff) x z
    rw [ad_coeff]
    have e : (adPow (pauli n) (L.map (term n)) k a).coeff = adPowF n L k a.coeff :=
      funext fun x => funext fun z => ih x z
    rw [e]

/-- The front string after `k` commutators: `X` on `0..k`, `Z` on `0..k-1` (k odd) or the
reverse (k even). It touches site `k`. -/
def front (k : Nat) : Nat × Nat :=
  if k % 2 = 1 then (2 ^ (k + 1) - 1, 2 ^ k - 1) else (2 ^ k - 1, 2 ^ (k + 1) - 1)

theorem front_acts (k : Nat) : Acts (front k).1 (front k).2 k := by
  unfold front Acts
  split <;> simp [Nat.testBit_two_pow_sub_one]

/-! Exact front coefficients on the 6-site chain, `±2^k`, computed by the kernel. -/
theorem front_coeff_1 : adPowF 6 (chainLabels 6) 1 (zOp 6).coeff (front 1).1 (front 1).2 = 2 := by
  decide +kernel
theorem front_coeff_2 : adPowF 6 (chainLabels 6) 2 (zOp 6).coeff (front 2).1 (front 2).2 = -4 := by
  decide +kernel
theorem front_coeff_3 : adPowF 6 (chainLabels 6) 3 (zOp 6).coeff (front 3).1 (front 3).2 = -8 := by
  decide +kernel
theorem front_coeff_4 : adPowF 6 (chainLabels 6) 4 (zOp 6).coeff (front 4).1 (front 4).2 = 16 := by
  decide +kernel
theorem front_coeff_5 : adPowF 6 (chainLabels 6) 5 (zOp 6).coeff (front 5).1 (front 5).2 = 32 := by
  decide +kernel

theorem front_ne_zero (k : Nat) (hk1 : 1 ≤ k) (hk6 : k < 6) :
    (adPow (pauli 6) (chainH 6) k (zOp 6)).coeff (front k).1 (front k).2 ≠ 0 := by
  unfold chainH
  rw [adPow_coeff]
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [front_coeff_1]; decide
  · rw [front_coeff_2]; decide
  · rw [front_coeff_3]; decide
  · rw [front_coeff_4]; decide
  · rw [front_coeff_5]; decide

/-- **The bound is attained.** On the 6-site chain, for every `k = 1..5`, `ad_H^k Z_0` is *not*
supported in the `(k-1)`-ball: the cone `ball adj k` of `adPow_supp` cannot be tightened. -/
theorem chain_cone_sharp :
    ∀ k, 1 ≤ k → k < 6 →
      ¬ OpSupp (adPow (pauli 6) (chainH 6) k (zOp 6)) (ball adj (k - 1) (fun s => s = 0)) := by
  intro k hk1 hk6 hs
  have := (ball_zero_iff (k - 1) k).mp (hs _ _ (front_ne_zero k hk1 hk6) k (front_acts k))
  omega

/-! ## 7. Stretch: two regions meeting along a boundary -/

section Boundary
variable {S O : Type}

/-- **Crossing only through the boundary.** `L` is one region, everything not in `L` the other.
`B` separates them: a site of `L` that touches a site outside `L` lies in `B`. If `a` starts in
`L`, and the first `k` cones (`ball j`, `j < k`) avoid `B`, then `ad_H^k a` still lives in `L`. -/
theorem crossing_only_through_boundary (A : LocalAlgebra S O) (adj : S → S → Prop)
    (H : List (O × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (L B : S → Prop) (hsep : ∀ s t, L s → adj s t → L t ∨ B s)
    (a : O) (X : S → Prop) (ha : A.SuppIn a X) (hXL : ∀ s, X s → L s) (k : Nat)
    (hclear : ∀ j, j < k → ∀ s, ball adj j X s → ¬ B s) :
    A.SuppIn (adPow A H k a) L := by
  have inL : ∀ s, ball adj k X s → L s := by
    induction k with
    | zero => exact hXL
    | succ k ih =>
      intro s hs
      have ih' := ih (fun j hj => hclear j (by omega))
      cases hs with
      | inl h => exact ih' s h
      | inr h =>
        obtain ⟨t, ht, hts⟩ := h
        cases hsep t s (ih' t ht) hts with
        | inl e => exact e
        | inr e => exact absurd e (hclear k (by omega) t ht)
  exact A.mono (adPow_supp A adj H hH a X ha k) inL

/-- Contrapositive form: if `ad_H^k a` is felt by an operator `b` living in the other region,
then some earlier cone `ball j X`, `j < k`, already touched the boundary. -/
theorem felt_across_needs_boundary (A : LocalAlgebra S O) (adj : S → S → Prop)
    (H : List (O × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (L B R : S → Prop) (hsep : ∀ s t, L s → adj s t → L t ∨ B s)
    (hLR : ∀ s, ¬ (L s ∧ R s))
    (a b : O) (X : S → Prop) (ha : A.SuppIn a X) (hXL : ∀ s, X s → L s) (hb : A.SuppIn b R)
    (k : Nat) (hfelt : A.br (adPow A H k a) b ≠ A.zero) :
    ¬ ∀ j, j < k → ∀ s, ball adj j X s → ¬ B s := fun hclear =>
  hfelt (A.br_disjoint
    (crossing_only_through_boundary A adj H hH L B hsep a X ha hXL k hclear) hb hLR)

end Boundary

/-- On the chain, cut after site `m`: left region `s ≤ m`, boundary `{m}`. Up to `m`
commutators, `ad_H^k Z_0` stays in the left region. -/
theorem chain_stays_left (n m k : Nat) (hk : k ≤ m) :
    OpSupp (adPow (pauli n) (chainH n) k (zOp n)) (fun s => s ≤ m) :=
  crossing_only_through_boundary (pauli n) adj (chainH n) (chainH_local n)
    (fun s => s ≤ m) (fun s => s = m)
    (fun s t hs hst => by unfold adj at hst; omega)
    (zOp n) (fun s => s = 0) (zOp_supp n) (fun s hs => by omega) k
    (fun j hj s hs => by have := (ball_zero_iff j s).mp hs; omega)

/-- And one more commutator does cross: with `m = 2` on 6 sites, `ad_H^3 Z_0` acts on the right
region. The boundary is reached at step `m` and crossed at step `m + 1`, not before. -/
theorem chain_crosses_at_m_plus_one :
    ¬ OpSupp (adPow (pauli 6) (chainH 6) 3 (zOp 6)) (fun s => s ≤ 2) := by
  intro hs
  apply chain_cone_sharp 3 (by decide) (by decide)
  exact (pauli 6).mono hs (fun s h => (ball_zero_iff 2 s).mpr h)

end ObeliskPairing.PauliInstance.LocalityInstance

