
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. Pairing states of cells on the Pauli instance; supports and spectators. -/

/-!
# Pairings: a concrete `LocalAlgebra` in which operators act on the upper setpoints of cells

**Model.** Three cells at depths 2, 3, 5 (aspect bound ρ = 2). Each cell's state is its upper
setpoint `y ∈ {2,…,9}`, stored as `y − 2` in three qubits (cell `c` owns qubits `3c, 3c+1, 3c+2`).
Operators are integer combinations of the Pauli strings on these 9 qubits (§1–4, copied from
`PauliInstance.lean`, where the five axioms are proved for every `n`). Supports are
then pulled back to *cells* named by depth (§5, `comap`), so `SuppIn a X` reads "a acts only on
the setpoints of the cells whose depths are in X".

**Swap term** between cells `i, j`: `Σ_{a,b ∈ W} |b⟩⟨a|_i ⊗ |a⟩⟨b|_j` (scaled by 64), where `W` is
the list of setpoints admissible at both depths (`x ≤ y ≤ ρx`). It exchanges the two upper
setpoints when both results are admissible and gives zero otherwise. This is the full product of
site states: injectivity of the pairing is not imposed (so `br_disjoint` is untouched); that swap
terms preserve the multiset of setpoints is not proved here.

The Pauli expansion of the swap term is checked against its matrix in `check_swap_term.py`
(exact, 0 mismatches); Lean does not prove that identification. Lean core only, no `sorry`.
-/
namespace ObeliskPairing.Pairings.Pairings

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


/-! ## 5. Pulling supports back along a map of sites -/

/-- Any map `f` of sites turns a local algebra on `S` into one on `T`: `a` acts on `X ⊆ T` when
it acts only on sites `s` with `f s ∈ X`. -/
def comap {S T O : Type} (A : LocalAlgebra S O) (f : S → T) : LocalAlgebra T O where
  zero := A.zero
  add := A.add
  br := A.br
  SuppIn a X := A.SuppIn a (fun s => X (f s))
  mono ha h := A.mono ha (fun s hs => h (f s) hs)
  zero_supp _ := A.zero_supp _
  add_supp ha hb := A.add_supp ha hb
  br_supp ha hb := A.br_supp ha hb
  br_disjoint ha hb h := A.br_disjoint ha hb (fun s hs => h (f s) hs)

/-! ## 6. Cells (copied from `../Cells.lean`) -/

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

def touches (r : Ratio) (x u : Nat) : Prop := r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x

theorem touches_symm (r : Ratio) {x u : Nat} (h : touches r x u) : touches r u x := ⟨h.2, h.1⟩

theorem swap_term_local (r : Ratio) (x u : Nat) (h : touches r x u) :
    IsLocal (touches r) (fun s => s = x ∨ s = u) := by
  intro s t hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h
  · exact Or.inr (touches_symm r h)
  · exact Or.inl rfl

def Cone (r : Ratio) (k x0 u : Nat) : Prop :=
  r.q ^ k * x0 ≤ r.p ^ k * u ∧ r.q ^ k * u ≤ r.p ^ k * x0

theorem grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
    q ^ (k + 1) * a ≤ p ^ (k + 1) * c :=
  calc q ^ (k + 1) * a = q * (q ^ k * a) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ q * (p ^ k * b) := Nat.mul_le_mul (Nat.le_refl _) h1
    _ = p ^ k * (q * b) := by ac_rfl
    _ ≤ p ^ k * (p * c) := Nat.mul_le_mul (Nat.le_refl _) h2
    _ = p ^ (k + 1) * c := by rw [Nat.pow_succ]; ac_rfl

theorem grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
    q ^ (k + 1) * a ≤ p ^ (k + 1) * c :=
  calc q ^ (k + 1) * a = q ^ k * (q * a) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ q ^ k * (p * b) := Nat.mul_le_mul (Nat.le_refl _) h1
    _ = p * (q ^ k * b) := by ac_rfl
    _ ≤ p * (p ^ k * c) := Nat.mul_le_mul (Nat.le_refl _) h2
    _ = p ^ (k + 1) * c := by rw [Nat.pow_succ]; ac_rfl

theorem ball_in_cone (r : Ratio) (x0 : Nat) :
    ∀ k u, ball (touches r) k (fun s => s = x0) u → Cone r k x0 u := by
  intro k
  induction k with
  | zero =>
    intro u h
    have e : u = x0 := h
    subst e
    exact ⟨by simp, by simp⟩
  | succ k ih =>
    intro u h
    have hpq : ∀ z, r.q * z ≤ r.p * z := fun z => Nat.mul_le_mul r.q_le_p (Nat.le_refl z)
    rcases h with h | ⟨t, ht, htu⟩
    · have c := ih u h
      exact ⟨grow1 c.1 (hpq u), grow2 (hpq u) c.2⟩
    · have c := ih t ht
      exact ⟨grow1 c.1 htu.1, grow2 htu.2 c.2⟩

theorem cell_cone {Op : Type} (r : Ratio) (A : LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal (touches r) t.2)
    (a : Op) (x0 : Nat) (ha : A.SuppIn a (fun s => s = x0)) (k : Nat) :
    A.SuppIn (adPow A H k a) (Cone r k x0) :=
  A.mono (adPow_supp A (touches r) H hH a _ ha k) (ball_in_cone r x0 k)

/-! ## 7. Three cells, their setpoints in qubits, and the swap terms -/

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩

/-- Depth of cell `c` (cells 0, 1, 2 at depths 2, 3, 5). -/
def depthOf : Nat → Nat
  | 0 => 2
  | 1 => 3
  | _ => 5

/-- The cell (named by its depth) that owns qubit `q`. -/
def cellOf (q : Nat) : Nat := depthOf (q / 3)

/-- **The instance**: Pauli algebra on 9 qubits, supports read on cells named by depth. -/
def cellAlg : LocalAlgebra Nat (Op 9) := comap (pauli 9) cellOf

/-- Upper setpoints in `{2,…,9}` admissible at both depths `d` and `e`. -/
def shared (r : Ratio) (d e : Nat) : List Nat :=
  ((List.range 8).map (· + 2)).filter
    (fun y => decide (Bounded r ⟨d, y⟩) && decide (Bounded r ⟨e, y⟩))

theorem shared_01 : shared rho2 2 3 = [3, 4] := by decide
theorem shared_12 : shared rho2 3 5 = [5, 6] := by decide
/-- Cells at depths 2 and 5 share no admissible setpoint: no legal swap between them. -/
theorem shared_02 : shared rho2 2 5 = [] := by decide

/-- Pauli coefficient (×2) of the one-qubit matrix unit `|u⟩⟨v|` on the string `X^xb Z^zb`. -/
def eb (ub vb xb zb : Bool) : Int :=
  if xb = (ub ^^ vb) then (if zb then (if vb then -1 else 1) else 1) else 0

/-- Coefficient (×8) of `|u⟩⟨v|` on cell `c` (setpoints coded as `y − 2` in 3 bits). -/
def siteFac (c u v x z : Nat) : Int :=
  eb ((u - 2).testBit 0) ((v - 2).testBit 0) (x.testBit (3 * c)) (z.testBit (3 * c)) *
  eb ((u - 2).testBit 1) ((v - 2).testBit 1) (x.testBit (3 * c + 1)) (z.testBit (3 * c + 1)) *
  eb ((u - 2).testBit 2) ((v - 2).testBit 2) (x.testBit (3 * c + 2)) (z.testBit (3 * c + 2))

/-- Coefficient of `64 Σ_{a,b∈W} |b⟩⟨a|_i ⊗ |a⟩⟨b|_j` on `X^x Z^z` (the factor on the third
cell is the identity, so the string must vanish there: the mask `M`). -/
def unitsCoeff (i j : Nat) (W : List Nat) (x z : Nat) : Int :=
  W.foldr (fun a acc => W.foldr (fun b acc' => siteFac i b a x z * siteFac j a b x z + acc') acc) 0

def swapOp (i j : Nat) (W : List Nat) (M : Nat) : Op 9 :=
  ⟨fun x z => if x < 2 ^ 9 ∧ z < 2 ^ 9 ∧ x &&& M = 0 ∧ z &&& M = 0 then unitsCoeff i j W x z
    else 0, fun x z h => by
    by_cases hc : x < 2 ^ 9 ∧ z < 2 ^ 9 ∧ x &&& M = 0 ∧ z &&& M = 0
    · exact ⟨hc.1, hc.2.1⟩
    · rw [if_neg hc] at h
      exact absurd rfl h⟩

/-- The swap between the cells at depths 2 and 3 (qubits 6–8 idle). -/
def T01 : Op 9 := swapOp 0 1 (shared rho2 2 3) 448
/-- The swap between the cells at depths 3 and 5 (qubits 0–2 idle). -/
def T12 : Op 9 := swapOp 1 2 (shared rho2 3 5) 7

theorem swapOp_supp (i j : Nat) (W : List Nat) (M : Nat) :
    OpSupp (swapOp i j W M) (fun q => q < 9 ∧ M.testBit q = false) := by
  intro x z h q hq
  have hc : x < 2 ^ 9 ∧ z < 2 ^ 9 ∧ x &&& M = 0 ∧ z &&& M = 0 := by
    by_cases hc : x < 2 ^ 9 ∧ z < 2 ^ 9 ∧ x &&& M = 0 ∧ z &&& M = 0
    · exact hc
    · exact absurd (if_neg hc) h
  have key : ∀ y : Nat, y &&& M = 0 → y.testBit q = true → M.testBit q = false := by
    intro y hy hb
    have e := congrArg (fun w => w.testBit q) hy
    simp only [Nat.testBit_and, Nat.zero_testBit, hb, Bool.true_and] at e
    exact e
  have small : ∀ y : Nat, y < 2 ^ 9 → y.testBit q = true → q < 9 := by
    intro y hy hb
    apply Nat.lt_of_not_le
    intro h9
    have : y.testBit q = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) h9))
    rw [this] at hb
    exact absurd hb (by decide)
  rcases hq with hb | hb
  · exact ⟨small x hc.1 hb, key x hc.2.2.1 hb⟩
  · exact ⟨small z hc.2.1 hb, key z hc.2.2.2 hb⟩

theorem cells_448 : ∀ q : Fin 9, (448 : Nat).testBit q.val = false →
    cellOf q.val = 2 ∨ cellOf q.val = 3 := by decide
theorem cells_7 : ∀ q : Fin 9, (7 : Nat).testBit q.val = false →
    cellOf q.val = 3 ∨ cellOf q.val = 5 := by decide

theorem T01_supp : cellAlg.SuppIn T01 (fun s => s = 2 ∨ s = 3) :=
  (pauli 9).mono (swapOp_supp 0 1 _ 448) (fun q hq => cells_448 ⟨q, hq.1⟩ hq.2)

theorem T12_supp : cellAlg.SuppIn T12 (fun s => s = 3 ∨ s = 5) :=
  (pauli 9).mono (swapOp_supp 1 2 _ 7) (fun q hq => cells_7 ⟨q, hq.1⟩ hq.2)

/-- The swap Hamiltonian on the three cells: one swap per pair that shares admissible setpoints. -/
def Hswap : List (Op 9 × (Nat → Prop)) :=
  [(T01, fun s => s = 2 ∨ s = 3), (T12, fun s => s = 3 ∨ s = 5)]

theorem Hswap_local : ∀ t, t ∈ Hswap → cellAlg.SuppIn t.1 t.2 ∧ IsLocal (touches rho2) t.2 := by
  intro t ht
  simp only [Hswap, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨T01_supp, swap_term_local rho2 2 3 ⟨by decide, by decide⟩⟩
  · exact ⟨T12_supp, swap_term_local rho2 3 5 ⟨by decide, by decide⟩⟩

/-- `Z` on qubit 0: an operator reading the lowest bit of the setpoint of the depth-2 cell. -/
def Z0 : Op 9 := single 9 1 0 (2 ^ 0)

theorem Z0_supp : cellAlg.SuppIn Z0 (fun s => s = 2) := by
  intro x z h q hq
  have := single_supp (n := 9) 1 0 (2 ^ 0) x z h q hq
  rcases this with h1 | h1
  · rw [Nat.zero_testBit] at h1
    exact absurd h1 (by decide)
  · rw [Nat.testBit_two_pow] at h1
    have e : 0 = q := of_decide_eq_true h1
    subst e
    rfl

/-- **The cone on cells, instantiated.** `k` commutators of `Z0` with the swap Hamiltonian act
only on cells whose depth is within a factor `2^k` of 2. -/
theorem pairing_cone (k : Nat) : cellAlg.SuppIn (adPow cellAlg Hswap k Z0) (Cone rho2 k 2) :=
  cell_cone rho2 cellAlg Hswap Hswap_local Z0 2 Z0_supp k

/-- After one commutator nothing acts on the depth-5 cell (outside the factor-2 cone). -/
theorem one_step_misses_depth5 :
    cellAlg.SuppIn (adPow cellAlg Hswap 1 Z0) (fun s => s ≠ 5) :=
  cellAlg.mono (pairing_cone 1) (fun s hs e => by subst e; exact absurd hs.2 (by decide))

/-- **Non-degenerate.** The swap does not commute with `Z0`: the commutator has coefficient `−4`
on the string `X^27 Z^1`, which flips qubit 3, a setpoint bit of the depth-3 cell. -/
theorem swap_Z0_coeff : (cellAlg.br Z0 T01).coeff 27 1 = -4 := by
  show (opBr (single 9 1 0 (2 ^ 0)) T01).coeff 27 1 = -4
  rw [opBr_single_coeff]
  decide

theorem swap_Z0_nonzero : cellAlg.br Z0 T01 ≠ cellAlg.zero := by
  intro h
  have e : (cellAlg.br Z0 T01).coeff 27 1 = 0 := congrArg (fun f : Op 9 => f.coeff 27 1) h
  rw [swap_Z0_coeff] at e
  exact absurd e (by decide)

/-- The nonzero string acts on the depth-3 cell: the commutator really reaches the partner. -/
theorem swap_Z0_reaches_partner : Acts 27 1 3 ∧ cellOf 3 = 3 := ⟨Or.inl (by decide), by decide⟩

end ObeliskPairing.Pairings.Pairings

