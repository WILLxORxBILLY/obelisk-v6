
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. The Majorana pairing model gets the locality lemmas of the singlet model. Its "45°" and "60°" are the angles between pairing states (squared overlaps ½ and ¼), not the slope of the boundary. -/

/-!
# the 45° (Majorana) model gets the locality lemmas of the 60° (singlet) model

Majorana operators `g₀ … g_{n-1}` (`g_i² = 1`, `g_i g_j = −g_j g_i`). A **string** `g^m` is the
ordered product `g_{i₁} ⋯ g_{i_k}` (`i₁ < ⋯ < i_k`, the set bits of the mask `m`). Strings
multiply as `g^a g^b = (−1)^{cross(a,b)} g^{a⊕b}`, where `cross(a,b)` counts pairs `i ∈ a, j ∈ b`,
`j < i`. Hence `[g^a, g^b] = kap · g^{a⊕b}` with `kap = (−1)^{cross(a,b)} − (−1)^{cross(b,a)}`.

* **Sites are Majorana modes** (each Majorana is one endpoint of a pairing). A coarser choice,
  sites = complex-fermion pairs `{2k, 2k+1}`, is obtained by pulling supports back; not done here.
* **Operators are EVEN strings with integer coefficients** (the real Clifford algebra, as the
  Pauli instance uses `XZ` instead of `Y`). Factors of `i` live in the *states* and in the
  physical reading: the Hermitian bilinear is `i·g_a g_b`, a physical quadratic Hamiltonian is
  `H = i·h` with `h` integer, and `ad_H^k (i g₀g₄) = i^{k+1} ad_h^k (g₀g₄)`, so equal/unequal
  transcripts under `h` are equal/unequal under `H`.
* `[g^a, g^b] = 0` for disjoint `a, b` iff one of them is even (`kap_eq_zero`,
  `kap_ne_zero_of_odd`). So `br_disjoint` holds for even operators (`maj`) and fails for the full
  algebra (`no_full_instance`): the restriction to even is necessary.

Proved: §3 sign identities in general `n` (bilinearity ⇒ the product is associative; the swap
identity). Not proved in Lean: that these structure constants equal Jordan–Wigner matrices (checked
in `check_majorana.py`, 0 mismatches for n = 4, 6). §1 and the support spectator are copied
verbatim from `Readings/Locality.lean` and `../SupportSpectator.lean`; sums from
`PauliInstance.lean`. Lean core only, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.Majorana.Majorana

/-! ## 1. Copied from `Locality.lean` and `SupportSpectator.lean` (not imported) -/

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
variable {S Op St : Type}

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

theorem ball_mono (adj : S → S → Prop) (X : S → Prop) :
    ∀ {k K : Nat}, k ≤ K → ∀ s, ball adj k X s → ball adj K X s := by
  intro k K hkK
  induction hkK with
  | refl => exact fun _ h => h
  | step _ ih => exact fun s h => Or.inl (ih s h)

/-- **Spectator, support form** (copied statement). -/
theorem cone_spectator (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
    (hagree : ∀ b, A.SuppIn b (ball adj K X) → read ψ b = read φ b) :
    ∀ k, k ≤ K → read ψ (adPow A H k a) = read φ (adPow A H k a) :=
  fun k hk => hagree _ (A.mono (adPow_supp A adj H hH a X ha k) (ball_mono adj X hk))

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

end Copied

/-! ## 2. Finite sums (copied from `PauliInstance.lean`) -/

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

theorem ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [h0]

theorem xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ## 3. The Majorana sign: parity, crossing number, and the two identities that matter -/

/-- Parity of the number of Majoranas in the mask `m` (bits `< n`). -/
def par : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, m => par k m ^^ m.testBit k

/-- Parity of `#{(i, j) : i ∈ a, j ∈ b, j < i}`: the sign of `g^a g^b = ± g^{a⊕b}`. -/
def cross : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => cross k a b ^^ (a.testBit k && par k b)

/-- Parity of `|a ∧ b|` (shared Majoranas). -/
def dot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => dot k a b ^^ (a.testBit k && b.testBit k)

def sgn (b : Bool) : Int := if b then -1 else 1

/-- `[g^a, g^b] = kap n a b · g^{a⊕b}`. -/
def kap (n a b : Nat) : Int := sgn (cross n a b) - sgn (cross n b a)

theorem par_xor (a b : Nat) : ∀ n, par n (a ^^^ b) = (par n a ^^ par n b)
  | 0 => rfl
  | k + 1 => by
    show (par k (a ^^^ b) ^^ (a ^^^ b).testBit k) =
      ((par k a ^^ a.testBit k) ^^ (par k b ^^ b.testBit k))
    rw [par_xor a b k, Nat.testBit_xor]
    cases par k a <;> cases par k b <;> cases a.testBit k <;> cases b.testBit k <;> rfl

theorem cross_xor_left (a b c : Nat) : ∀ n, cross n (a ^^^ b) c = (cross n a c ^^ cross n b c)
  | 0 => rfl
  | k + 1 => by
    show (cross k (a ^^^ b) c ^^ ((a ^^^ b).testBit k && par k c)) =
      ((cross k a c ^^ (a.testBit k && par k c)) ^^ (cross k b c ^^ (b.testBit k && par k c)))
    rw [cross_xor_left a b c k, Nat.testBit_xor]
    cases cross k a c <;> cases cross k b c <;> cases a.testBit k <;> cases b.testBit k <;>
      cases par k c <;> rfl

theorem cross_xor_right (a b c : Nat) : ∀ n, cross n a (b ^^^ c) = (cross n a b ^^ cross n a c)
  | 0 => rfl
  | k + 1 => by
    show (cross k a (b ^^^ c) ^^ (a.testBit k && par k (b ^^^ c))) =
      ((cross k a b ^^ (a.testBit k && par k b)) ^^ (cross k a c ^^ (a.testBit k && par k c)))
    rw [cross_xor_right a b c k, par_xor]
    cases cross k a b <;> cases cross k a c <;> cases a.testBit k <;> cases par k b <;>
      cases par k c <;> rfl

/-- **Associativity of the string product**: `(g^a g^b) g^c` and `g^a (g^b g^c)` carry the same
sign (the cocycle identity). With `cross(e_i,e_i) = false` and `generators_anticommute` this makes
the integer span of strings the Clifford algebra on `n` generators. -/
theorem assoc_sign (n a b c : Nat) :
    (cross n a b ^^ cross n (a ^^^ b) c) = (cross n b c ^^ cross n a (b ^^^ c)) := by
  rw [cross_xor_left, cross_xor_right]
  cases cross n a b <;> cases cross n a c <;> cases cross n b c <;> rfl

/-- **The swap identity**: `cross(a,b) + cross(b,a) + |a∧b| ≡ |a|·|b| (mod 2)`. -/
theorem cross_swap (a b : Nat) :
    ∀ n, (cross n a b ^^ cross n b a ^^ dot n a b) = (par n a && par n b)
  | 0 => rfl
  | k + 1 => by
    show ((cross k a b ^^ (a.testBit k && par k b)) ^^ (cross k b a ^^ (b.testBit k && par k a))
        ^^ (dot k a b ^^ (a.testBit k && b.testBit k))) =
      ((par k a ^^ a.testBit k) && (par k b ^^ b.testBit k))
    have ih := cross_swap a b k
    revert ih
    cases cross k a b <;> cases cross k b a <;> cases dot k a b <;> cases par k a <;>
      cases par k b <;> cases a.testBit k <;> cases b.testBit k <;> decide

theorem dot_eq_false {a b : Nat} (h : ∀ i, (a.testBit i && b.testBit i) = false) :
    ∀ n, dot n a b = false
  | 0 => rfl
  | k + 1 => by
    show (dot k a b ^^ (a.testBit k && b.testBit k)) = false
    rw [dot_eq_false h k, h k]
    rfl

/-- **Disjoint strings commute when one is even.** -/
theorem kap_eq_zero {n a b : Nat} (hd : dot n a b = false)
    (he : par n a = false ∨ par n b = false) : kap n a b = 0 := by
  have k := cross_swap a b n
  have hp : (par n a && par n b) = false := by
    rcases he with h | h <;> rw [h] <;> cases par n a <;> cases par n b <;> rfl
  rw [hd, hp] at k
  unfold kap
  revert k
  cases cross n a b <;> cases cross n b a <;> decide

/-- **Disjoint odd strings anticommute**: their commutator is `±2 g^{a⊕b} ≠ 0`. -/
theorem kap_ne_zero_of_odd {n a b : Nat} (hd : dot n a b = false)
    (ha : par n a = true) (hb : par n b = true) : kap n a b ≠ 0 := by
  have k := cross_swap a b n
  rw [hd, ha, hb] at k
  unfold kap
  revert k
  cases cross n a b <;> cases cross n b a <;> decide

/-- The generators: `g_i² = +1` and `g_i g_j = −g_j g_i` (checked for `n = 6`, all `i, j`). -/
theorem generators_square : ∀ i : Fin 6, cross 6 (2 ^ i.val) (2 ^ i.val) = false := by
  decide +kernel
theorem generators_anticommute : ∀ i j : Fin 6, i ≠ j →
    (cross 6 (2 ^ i.val) (2 ^ j.val) ^^ cross 6 (2 ^ j.val) (2 ^ i.val)) = true := by
  decide +kernel

/-! ## 4. The instance: even Majorana strings, sites = modes -/

/-- An even operator on `n` Majoranas: integer coefficients on even masks `< 2^n`. -/
structure Op (n : Nat) where
  coeff : Nat → Int
  inBox : ∀ m, coeff m ≠ 0 → m < 2 ^ n
  even : ∀ m, coeff m ≠ 0 → par n m = false

theorem Op.ext' {n : Nat} {f g : Op n} (h : ∀ m, f.coeff m = g.coeff m) : f = g := by
  cases f with
  | mk cf bf ef =>
    cases g with
    | mk cg bg eg =>
      have e : cf = cg := funext h
      subst e
      rfl

variable {n : Nat}

def opZero (n : Nat) : Op n := ⟨fun _ => 0, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

def opAdd (f g : Op n) : Op n :=
  ⟨fun m => f.coeff m + g.coeff m,
   fun m h => by
     by_cases hf : f.coeff m = 0
     · rw [hf, Int.zero_add] at h
       exact g.inBox m h
     · exact f.inBox m hf,
   fun m h => by
     by_cases hf : f.coeff m = 0
     · rw [hf, Int.zero_add] at h
       exact g.even m h
     · exact f.even m hf⟩

/-- Summand of the coefficient of `g^m` in `[f, g]`: left string `m1`, right string `m1 ⊕ m`. -/
def brTerm (n : Nat) (f g : Nat → Int) (m m1 : Nat) : Int :=
  f m1 * g (m1 ^^^ m) * kap n m1 (m1 ^^^ m)

/-- The commutator `[f, g] = fg − gf`. Even times even is even (`par_xor`). -/
def opBr (f g : Op n) : Op n :=
  ⟨fun m => sumRange (2 ^ n) (brTerm n f.coeff g.coeff m),
   fun m h => by
     obtain ⟨m1, -, h1⟩ := exists_ne_zero_of_sumRange h
     obtain ⟨hf, hg, -⟩ := ne_zero_of_mul3 h1
     have hx := Nat.xor_lt_two_pow (f.inBox _ hf) (g.inBox _ hg)
     rw [xor_xor_cancel] at hx
     exact hx,
   fun m h => by
     obtain ⟨m1, -, h1⟩ := exists_ne_zero_of_sumRange h
     obtain ⟨hf, hg, -⟩ := ne_zero_of_mul3 h1
     have e := par_xor m1 (m1 ^^^ m) n
     rw [xor_xor_cancel, f.even _ hf, g.even _ hg] at e
     exact e⟩

/-- Real support: every string with a nonzero coefficient uses only Majoranas in `X`. -/
def OpSupp (f : Op n) (X : Nat → Prop) : Prop :=
  ∀ m, f.coeff m ≠ 0 → ∀ i, m.testBit i = true → X i

theorem bit_split (m m1 i : Nat) (hi : m.testBit i = true) :
    m1.testBit i = true ∨ (m1 ^^^ m).testBit i = true := by
  rw [Nat.testBit_xor, hi]
  cases m1.testBit i <;> simp

theorem opAdd_supp {f g : Op n} {X : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g X) :
    OpSupp (opAdd f g) X := by
  intro m h i hi
  by_cases h1 : f.coeff m = 0
  · have h2 : g.coeff m ≠ 0 := by
      intro h2
      apply h
      show f.coeff m + g.coeff m = 0
      rw [h1, h2]
      rfl
    exact hg m h2 i hi
  · exact hf m h1 i hi

theorem opBr_supp {f g : Op n} {X Y : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g Y) :
    OpSupp (opBr f g) (fun s => X s ∨ Y s) := by
  intro m h i hi
  obtain ⟨m1, -, h1⟩ := exists_ne_zero_of_sumRange (F := brTerm n f.coeff g.coeff m) h
  obtain ⟨h1f, h1g, -⟩ := ne_zero_of_mul3 h1
  cases bit_split m m1 i hi with
  | inl hP => exact Or.inl (hf _ h1f i hP)
  | inr hQ => exact Or.inr (hg _ h1g i hQ)

theorem dot_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
    (ha : ∀ i, a.testBit i = true → X i) (hb : ∀ i, b.testBit i = true → Y i)
    (hXY : ∀ s, ¬ (X s ∧ Y s)) (n : Nat) : dot n a b = false :=
  dot_eq_false (fun i => by
    cases h1 : a.testBit i with
    | false => rfl
    | true =>
      cases h2 : b.testBit i with
      | false => rfl
      | true => exact absurd ⟨ha i h1, hb i h2⟩ (hXY i)) n

/-- **`br_disjoint` for even operators**: uses `kap_eq_zero` with the left string even. -/
theorem opBr_disjoint {f g : Op n} {X Y : Nat → Prop} (hf : OpSupp f X) (hg : OpSupp g Y)
    (hXY : ∀ s, ¬ (X s ∧ Y s)) : opBr f g = opZero n := by
  apply Op.ext'
  intro m
  show sumRange (2 ^ n) (brTerm n f.coeff g.coeff m) = 0
  apply sumRange_eq_zero
  intro m1 _
  unfold brTerm
  by_cases h1 : f.coeff m1 = 0
  · rw [h1]; simp
  by_cases h2 : g.coeff (m1 ^^^ m) = 0
  · rw [h2]; simp
  have hd := dot_false_of_disjoint (hf _ h1) (hg _ h2) hXY n
  rw [kap_eq_zero hd (Or.inl (f.even _ h1))]
  simp

/-- **The even Majorana algebra is a `LocalAlgebra`** (all five axioms). -/
def maj (n : Nat) : LocalAlgebra Nat (Op n) where
  zero := opZero n
  add := opAdd
  br := opBr
  SuppIn := OpSupp
  mono := fun ha hXY m h i hi => hXY i (ha m h i hi)
  zero_supp := fun _ _ h => absurd rfl h
  add_supp := opAdd_supp
  br_supp := opBr_supp
  br_disjoint := opBr_disjoint

/-- `c · g^m0` (zero if `m0` is odd or outside the box). -/
def single (n : Nat) (c : Int) (m0 : Nat) : Op n :=
  ⟨fun m => if m = m0 ∧ m0 < 2 ^ n ∧ par n m0 = false then c else 0,
   fun m h => by
     by_cases hc : m = m0 ∧ m0 < 2 ^ n ∧ par n m0 = false
     · obtain ⟨rfl, h1, -⟩ := hc
       exact h1
     · rw [if_neg hc] at h
       exact absurd rfl h,
   fun m h => by
     by_cases hc : m = m0 ∧ m0 < 2 ^ n ∧ par n m0 = false
     · obtain ⟨rfl, -, h2⟩ := hc
       exact h2
     · rw [if_neg hc] at h
       exact absurd rfl h⟩

theorem single_supp (c : Int) (m0 : Nat) :
    OpSupp (single n c m0) (fun i => m0.testBit i = true) := by
  intro m h i hi
  by_cases hc : m = m0 ∧ m0 < 2 ^ n ∧ par n m0 = false
  · obtain ⟨rfl, -, -⟩ := hc
    exact hi
  · exact absurd (if_neg hc) h

theorem opBr_single_coeff (c : Int) (m0 : Nat) (g : Op n) (m : Nat) :
    (opBr (single n c m0) g).coeff m =
      if m0 < 2 ^ n ∧ par n m0 = false then
        c * g.coeff (m0 ^^^ m) * kap n m0 (m0 ^^^ m)
      else 0 := by
  show sumRange (2 ^ n) (brTerm n (single n c m0).coeff g.coeff m) = _
  rw [sumRange_single m0 (fun m1 hne => by
    have e : (single n c m0).coeff m1 = 0 := if_neg (fun h => hne h.1)
    unfold brTerm
    rw [e]
    simp)]
  by_cases h : m0 < 2 ^ n ∧ par n m0 = false
  · rw [if_pos h.1, if_pos h]
    unfold brTerm
    rw [show (single n c m0).coeff m0 = c from if_pos ⟨rfl, h.1, h.2⟩]
  · rw [if_neg h]
    by_cases hlt : m0 < 2 ^ n
    · rw [if_pos hlt]
      unfold brTerm
      rw [show (single n c m0).coeff m0 = 0 from if_neg (fun e => h ⟨e.2.1, e.2.2⟩)]
      simp
    · rw [if_neg hlt]

/-- The bracket is not trivial: `[g₀g₁, g₁g₂] = 2 g₀g₂` (they share mode 1). -/
theorem br_not_trivial : (opBr (single 4 1 3) (single 4 1 6)).coeff 5 = 2 := by
  rw [opBr_single_coeff]
  decide +kernel

/-! ## 5. The restriction to even is necessary -/

/-- All strings, odd included. -/
structure FOp (n : Nat) where
  coeff : Nat → Int
  inBox : ∀ m, coeff m ≠ 0 → m < 2 ^ n

def fZero (n : Nat) : FOp n := ⟨fun _ => 0, fun _ h => absurd rfl h⟩

def fBr (f g : FOp n) : FOp n :=
  ⟨fun m => sumRange (2 ^ n) (brTerm n f.coeff g.coeff m),
   fun m h => by
     obtain ⟨m1, -, h1⟩ := exists_ne_zero_of_sumRange h
     obtain ⟨hf, hg, -⟩ := ne_zero_of_mul3 h1
     have hx := Nat.xor_lt_two_pow (f.inBox _ hf) (g.inBox _ hg)
     rw [xor_xor_cancel] at hx
     exact hx⟩

def FSupp (f : FOp n) (X : Nat → Prop) : Prop :=
  ∀ m, f.coeff m ≠ 0 → ∀ i, m.testBit i = true → X i

def fsingle (n : Nat) (m0 : Nat) : FOp n :=
  ⟨fun m => if m = m0 ∧ m0 < 2 ^ n then 1 else 0, fun m h => by
    by_cases hc : m = m0 ∧ m0 < 2 ^ n
    · obtain ⟨rfl, h1⟩ := hc
      exact h1
    · rw [if_neg hc] at h
      exact absurd rfl h⟩

theorem fsingle_supp (m0 : Nat) : FSupp (fsingle n m0) (fun i => m0.testBit i = true) := by
  intro m h i hi
  by_cases hc : m = m0 ∧ m0 < 2 ^ n
  · obtain ⟨rfl, -⟩ := hc
    exact hi
  · exact absurd (if_neg hc) h

/-- `[g₀, g₁] = 2 g₀g₁` although `g₀` lives on mode 0 and `g₁` on mode 1. -/
theorem odd_pair_commutator : (fBr (fsingle 4 1) (fsingle 4 2)).coeff 3 = 2 := by
  decide +kernel

/-- **No `LocalAlgebra` has the full Majorana bracket and support**: `br_disjoint` would force
`[g₀, g₁] = 0`. (In general: `kap_ne_zero_of_odd`.) -/
theorem no_full_instance :
    ¬ ∃ A : LocalAlgebra Nat (FOp 4), A.zero = fZero 4 ∧ A.br = fBr ∧ A.SuppIn = FSupp := by
  intro ⟨A, hz, hb, hs⟩
  have h0 : A.SuppIn (fsingle 4 1) (fun i => i = 0) := by
    rw [hs]
    intro m h i hi
    have e := fsingle_supp (n := 4) 1 m h i hi
    cases i with
    | zero => rfl
    | succ j =>
      rw [Nat.testBit_succ] at e
      exact absurd e (by simp)
  have h1 : A.SuppIn (fsingle 4 2) (fun i => i = 1) := by
    rw [hs]
    intro m h i hi
    have e := fsingle_supp (n := 4) 2 m h i hi
    match i, e with
    | 0, e => exact absurd e (by decide)
    | 1, _ => rfl
    | j + 2, e =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at e
      exact absurd e (by simp)
  have e := A.br_disjoint h0 h1 (fun s hs' => by omega)
  rw [hb, hz] at e
  have e3 := congrArg (fun f : FOp 4 => f.coeff 3) e
  change (fBr (fsingle 4 1) (fsingle 4 2)).coeff 3 = (fZero 4).coeff 3 at e3
  rw [odd_pair_commutator] at e3
  exact absurd e3 (by decide)

/-! ## 6. States: Gaussian-integer coefficient lists, `ρ = 2^{-n/2} Σ c_m g^m`

A state is a list of `(Re c, Im c, m)`. Since `g^m g^m = sgn(cross m m)`, `tr g^m = 0` for
`m ≠ 0`: `⟨g^m⟩ = sgn(cross m m) · c_m` and `tr(ρ ρ') = 2^{-n/2} Σ_m c_m c'_m sgn(cross m m)`. -/

abbrev MSt := List (Int × Int × Nat)

def gsum (l : List (Int × Int)) : Int × Int := ((l.map Prod.fst).sum, (l.map Prod.snd).sum)

/-- Coefficient `c_L` of `g^L`. -/
def coefC (ψ : MSt) (L : Nat) : Int × Int :=
  gsum ((ψ.filter (fun t => t.2.2 == L)).map (fun t => (t.1, t.2.1)))

/-- Coefficient of `g^L` in the product `(Σ c_x g^x)(Σ c'_y g^y)`. -/
def gprod (n : Nat) (ψ φ : MSt) (L : Nat) : Int × Int :=
  gsum (ψ.flatMap (fun x => φ.filterMap (fun y =>
    if x.2.2 ^^^ y.2.2 = L then
      some (sgn (cross n x.2.2 y.2.2) * (x.1 * y.1 - x.2.1 * y.2.1),
            sgn (cross n x.2.2 y.2.2) * (x.1 * y.2.1 + x.2.1 * y.1))
    else none)))

/-- `⟨g^L⟩`. -/
def readC (n : Nat) (ψ : MSt) (L : Nat) : Int × Int :=
  (sgn (cross n L L) * (coefC ψ L).1, sgn (cross n L L) * (coefC ψ L).2)

/-- `⟨i·s·g^L⟩` (for `L = {a,b}` this is the Hermitian bilinear `i s g_a g_b`). -/
def pairVal (n : Nat) (s : Int) (ψ : MSt) (L : Nat) : Int × Int :=
  (-(s * (readC n ψ L).2), s * (readC n ψ L).1)

/-- `2^{n/2} · tr(ρ_ψ ρ_φ)`. -/
def ovl (n : Nat) (ψ φ : MSt) : Int × Int :=
  gsum (ψ.map (fun x =>
    (sgn (cross n x.2.2 x.2.2) * (x.1 * (coefC φ x.2.2).1 - x.2.1 * (coefC φ x.2.2).2),
     sgn (cross n x.2.2 x.2.2) * (x.1 * (coefC φ x.2.2).2 + x.2.1 * (coefC φ x.2.2).1))))

/-- `ρ` is Hermitian: `(g^m)† = sgn(cross m m) g^m`, so `c_m` is real or imaginary accordingly. -/
def herm (n : Nat) (ψ : MSt) : Bool :=
  ψ.all (fun t => if cross n t.2.2 t.2.2 then t.1 == 0 else t.2.1 == 0)

/-- The factor `1 + i·s·g_a g_b`. -/
def pairF (a b : Nat) (s : Int) : MSt := [(1, 0, 0), (0, s, 2 ^ a + 2 ^ b)]

/-! ### Four Majoranas. **Parity convention**: `P = −g₀g₁g₂g₃ = (i g₀g₁)(i g₂g₃)`; all three
pairing states are taken in the sector `P = +1`:
`A = (01)(23)`: `i g₀g₁ = i g₂g₃ = +1`; `B = (02)(13)`: `i g₀g₂ = +1, i g₁g₃ = −1`;
`C = (03)(12)`: `i g₀g₃ = i g₁g₂ = +1`. (`(i g₀g₂)(i g₁g₃) = −P`, which is why `B` needs a sign.) -/

def A4 : MSt := [(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15)]
def B4 : MSt := [(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15)]
def C4 : MSt := [(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15)]
/-- `B` with both signs `+`: lands in the other sector `P = −1`. -/
def B4plus : MSt := [(1, 0, 0), (0, 1, 5), (0, 1, 10), (1, 0, 15)]

/-- Each state is the product of its two pairing factors (`ρ = ¼(1 + i s g_a g_b)(1 + i s' g_c g_d)`). -/
theorem states4_are_products :
    (∀ L : Fin 16, gprod 4 (pairF 0 1 1) (pairF 2 3 1) L.val = coefC A4 L.val) ∧
    (∀ L : Fin 16, gprod 4 (pairF 0 2 1) (pairF 1 3 (-1)) L.val = coefC B4 L.val) ∧
    (∀ L : Fin 16, gprod 4 (pairF 0 3 1) (pairF 1 2 1) L.val = coefC C4 L.val) ∧
    (∀ L : Fin 16, gprod 4 (pairF 0 2 1) (pairF 1 3 1) L.val = coefC B4plus L.val) := by
  decide +kernel

/-- Each is a pure state: Hermitian, trace 1, and `ρ² = ρ` (i.e. `gprod ρ ρ = 2^{n/2}·c`). -/
theorem states4_pure :
    herm 4 A4 = true ∧ herm 4 B4 = true ∧ herm 4 C4 = true ∧
    coefC A4 0 = (1, 0) ∧ coefC B4 0 = (1, 0) ∧ coefC C4 0 = (1, 0) ∧
    (∀ L : Fin 16, gprod 4 A4 A4 L.val = (4 * (coefC A4 L.val).1, 4 * (coefC A4 L.val).2)) ∧
    (∀ L : Fin 16, gprod 4 B4 B4 L.val = (4 * (coefC B4 L.val).1, 4 * (coefC B4 L.val).2)) ∧
    (∀ L : Fin 16, gprod 4 C4 C4 L.val = (4 * (coefC C4 L.val).1, 4 * (coefC C4 L.val).2)) := by
  decide +kernel

/-- The defining pairings read `+1` with the stated signs. -/
theorem pairings_read_one :
    pairVal 4 1 A4 3 = (1, 0) ∧ pairVal 4 1 A4 12 = (1, 0) ∧
    pairVal 4 1 B4 5 = (1, 0) ∧ pairVal 4 (-1) B4 10 = (1, 0) ∧
    pairVal 4 1 C4 9 = (1, 0) ∧ pairVal 4 1 C4 6 = (1, 0) := by
  decide +kernel

/-- **Parity sectors**: `⟨P⟩ = −⟨g^{15}⟩` is `+1` for `A, B, C` and `−1` for all-plus `B`. -/
theorem parity_sectors :
    readC 4 A4 15 = (-1, 0) ∧ readC 4 B4 15 = (-1, 0) ∧ readC 4 C4 15 = (-1, 0) ∧
    readC 4 B4plus 15 = (1, 0) := by
  decide +kernel

/-- **One-Majorana readings vanish** (`⟨g_i⟩ = 0`, all `i`, all three states). -/
theorem one_majorana_zero : ∀ i : Fin 4,
    readC 4 A4 (2 ^ i.val) = (0, 0) ∧ readC 4 B4 (2 ^ i.val) = (0, 0) ∧
    readC 4 C4 (2 ^ i.val) = (0, 0) := by
  decide +kernel

/-- **45° pairwise**: `4 tr(ρρ') = 2`, i.e. `|⟨ψ|φ⟩|² = ½ = cos² 45°` (purity: `4 tr ρ² = 4`). -/
theorem angles_45 :
    ovl 4 A4 B4 = (2, 0) ∧ ovl 4 A4 C4 = (2, 0) ∧ ovl 4 B4 C4 = (2, 0) ∧
    ovl 4 A4 A4 = (4, 0) ∧ ovl 4 B4 B4 = (4, 0) ∧ ovl 4 C4 C4 = (4, 0) := by
  decide +kernel

/-- **The sector mismatch**: with all signs `+`, `B` is orthogonal (90°) to `A` and `C`. -/
theorem allplus_90 : ovl 4 A4 B4plus = (0, 0) ∧ ovl 4 C4 B4plus = (0, 0) := by
  decide +kernel

/-! ## 7. Six Majoranas: the cone for an explicit even Hamiltonian

Modes 4, 5 are an extra pair (`i g₄g₅ = +1`) so that the port `g₀g₄` is a genuine two-Majorana
port that does not commute with `h`. Adjacency: `G = {0,3,4,5}` is a clique, `{1,2}` a clique. -/

def G (s : Nat) : Prop := s = 0 ∨ s = 3 ∨ s = 4 ∨ s = 5
def R (s : Nat) : Prop := s = 1 ∨ s = 2
def adj (s t : Nat) : Prop := (G s ∧ G t) ∨ (R s ∧ R t)

instance (s t : Nat) : Decidable (adj s t) := by unfold adj G R; exact inferInstance

/-- Labelled terms `(c, m)` = `c · g^m`. -/
def tm (n : Nat) (p : Int × Nat) : Op n × (Nat → Prop) :=
  (single n p.1 p.2, fun i => p.2.testBit i = true)

/-- Quadratic `h = g₀g₃ + g₃g₄ + g₄g₅ + g₁g₂` (physical `H = i h`, a free-fermion Hamiltonian). -/
def Lsep : List (Int × Nat) := [(1, 9), (1, 24), (1, 48), (1, 6)]
/-- Interacting: `h + g₀g₃g₄g₅` (a quartic even term). -/
def Lint : List (Int × Nat) := Lsep ++ [(1, 57)]
/-- `h + g₁g₃`: couples the two cliques (not local for `adj`). -/
def Lcpl : List (Int × Nat) := Lsep ++ [(1, 10)]

def Hsep : List (Op 6 × (Nat → Prop)) := Lsep.map (tm 6)
def Hint : List (Op 6 × (Nat → Prop)) := Lint.map (tm 6)
def Hcpl : List (Op 6 × (Nat → Prop)) := Lcpl.map (tm 6)

theorem bit_lt {m i : Nat} (hm : m < 64) (h : m.testBit i = true) : i < 6 := by
  apply Nat.lt_of_not_le
  intro h6
  have big : 64 ≤ 2 ^ i :=
    Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) h6)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm big)] at h
  exact absurd h (by decide)

theorem local_of_labels (L : List (Int × Nat))
    (hL : ∀ p ∈ L, p.2 < 64 ∧ ∀ s t : Fin 6, p.2.testBit s.val = true →
      p.2.testBit t.val = true → s.val = t.val ∨ adj s.val t.val) :
    ∀ t, t ∈ L.map (tm 6) → (maj 6).SuppIn t.1 t.2 ∧ IsLocal adj t.2 := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  refine ⟨single_supp p.1 p.2, ?_⟩
  obtain ⟨hm, hl⟩ := hL p hp
  intro s u hs hu
  exact hl ⟨s, bit_lt hm hs⟩ ⟨u, bit_lt hm hu⟩ hs hu

theorem Lint_labels : ∀ p ∈ Lint, p.2 < 64 ∧ ∀ s t : Fin 6, p.2.testBit s.val = true →
    p.2.testBit t.val = true → s.val = t.val ∨ adj s.val t.val := by
  decide +kernel

theorem Hint_local : ∀ t, t ∈ Hint → (maj 6).SuppIn t.1 t.2 ∧ IsLocal adj t.2 :=
  local_of_labels Lint Lint_labels

theorem Hsep_local : ∀ t, t ∈ Hsep → (maj 6).SuppIn t.1 t.2 ∧ IsLocal adj t.2 :=
  local_of_labels Lsep (fun p hp => Lint_labels p (List.mem_append_left _ hp))

/-- Every term of `Hint` is even (so none is silently zeroed by `single`). -/
theorem Lint_even : ∀ p ∈ Lint, par 6 p.2 = false := by decide +kernel

/-- The port `g₀g₄` (physical port `i g₀g₄`). -/
def port : Op 6 := single 6 1 17
def P04 (s : Nat) : Prop := s = 0 ∨ s = 4

theorem port_supp : OpSupp port P04 := by
  intro m h i hi
  have e := single_supp (n := 6) 1 17 m h i hi
  have hi6 : i < 6 := bit_lt (by decide) e
  revert e
  match i, hi6 with
  | 0, _ => intro _; exact Or.inl rfl
  | 1, _ => intro e; exact absurd e (by decide)
  | 2, _ => intro e; exact absurd e (by decide)
  | 3, _ => intro e; exact absurd e (by decide)
  | 4, _ => intro _; exact Or.inr rfl
  | 5, _ => intro e; exact absurd e (by decide)

/-- The port's cone never leaves `G = {0,3,4,5}`. -/
theorem ball_G : ∀ k s, ball adj k P04 s → G s := by
  intro k
  induction k with
  | zero => intro s h; have h' : s = 0 ∨ s = 4 := h; unfold G; omega
  | succ k ih =>
    intro s h
    rcases h with h | ⟨t, ht, hts⟩
    · exact ih s h
    · have := ih t ht
      unfold adj G R at hts
      unfold G at this ⊢
      omega

/-- **The cone, instantiated** for the interacting even Hamiltonian `Hint`. -/
theorem Hint_cone (k : Nat) : OpSupp (adPow (maj 6) Hint k port) (ball adj k P04) :=
  adPow_supp (maj 6) adj Hint Hint_local port P04 port_supp k

/-- …and its consequence: at every step the evolved port commutes exactly with `g₁g₂`. -/
theorem Hint_far (k : Nat) :
    opBr (adPow (maj 6) Hint k port) (single 6 1 6) = opZero 6 :=
  outside_cone_commutes (maj 6) adj Hint Hint_local port (single 6 1 6) P04
    (fun i => (6 : Nat).testBit i = true) port_supp (single_supp 1 6) k
    (fun s hs => by
      have hG := ball_G k s hs.1
      have hR : s = 1 ∨ s = 2 := by
        have hs6 : s < 6 := bit_lt (by decide) hs.2
        revert hs
        match s, hs6 with
        | 0, _ => intro h; exact absurd h.2 (by decide)
        | 1, _ => intro _; exact Or.inl rfl
        | 2, _ => intro _; exact Or.inr rfl
        | 3, _ => intro h; exact absurd h.2 (by decide)
        | 4, _ => intro h; exact absurd h.2 (by decide)
        | 5, _ => intro h; exact absurd h.2 (by decide)
      unfold G at hG
      omega)

/-! ### Coefficients of nested commutators without the box sum (for kernel computation) -/

def adF (n : Nat) (L : List (Int × Nat)) (a : Nat → Int) (m : Nat) : Int :=
  L.foldr (fun p acc =>
    (if p.2 < 2 ^ n ∧ par n p.2 = false then
      p.1 * a (p.2 ^^^ m) * kap n p.2 (p.2 ^^^ m)
    else 0) + acc) 0

def adPowF (n : Nat) (L : List (Int × Nat)) : Nat → (Nat → Int) → Nat → Int
  | 0, a => a
  | k + 1, a => adF n L (adPowF n L k a)

theorem ad_coeff (L : List (Int × Nat)) (a : Op 6) (m : Nat) :
    (ad (maj 6) (L.map (tm 6)) a).coeff m = adF 6 L a.coeff m := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (opBr (single 6 p.1 p.2) a).coeff m + (ad (maj 6) (L.map (tm 6)) a).coeff m = _
    rw [opBr_single_coeff, ih]
    rfl

theorem adPow_coeff (L : List (Int × Nat)) (k : Nat) (a : Op 6) :
    (adPow (maj 6) (L.map (tm 6)) k a).coeff = adPowF 6 L k a.coeff := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext m
    show (ad (maj 6) (L.map (tm 6)) (adPow (maj 6) (L.map (tm 6)) k a)).coeff m
      = adF 6 L (adPowF 6 L k a.coeff) m
    rw [ad_coeff, ih]

/-- The cone is reached: one step of `Hint` puts weight on `g₃g₄` (mode 3) and `g₀g₅` (mode 5). -/
theorem Hint_reaches :
    (adPow (maj 6) Hint 1 port).coeff 24 ≠ 0 ∧ (adPow (maj 6) Hint 1 port).coeff 33 ≠ 0 := by
  unfold Hint
  rw [adPow_coeff]
  decide +kernel

/-! ## 8. The spectator, support form, on the 45° states

States = the 4-mode states times `(1 + i g₄g₅)/2`. -/

def A6 : MSt := [(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15), (0, 1, 48), (-1, 0, 51),
  (-1, 0, 60), (0, -1, 63)]
def B6 : MSt := [(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15), (0, 1, 48), (-1, 0, 53),
  (1, 0, 58), (0, -1, 63)]
def C6 : MSt := [(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15), (0, 1, 48), (-1, 0, 54),
  (-1, 0, 57), (0, -1, 63)]

theorem states6_are_products :
    (∀ L : Fin 64, gprod 6 A4 (pairF 4 5 1) L.val = coefC A6 L.val) ∧
    (∀ L : Fin 64, gprod 6 B4 (pairF 4 5 1) L.val = coefC B6 L.val) ∧
    (∀ L : Fin 64, gprod 6 C4 (pairF 4 5 1) L.val = coefC C6 L.val) := by
  decide +kernel

/-- The angles survive the extra pair: `8 tr(ρρ') = 4`, still `cos² 45°`. -/
theorem angles6_45 :
    ovl 6 A6 B6 = (4, 0) ∧ ovl 6 A6 C6 = (4, 0) ∧ ovl 6 B6 C6 = (4, 0) ∧ ovl 6 A6 A6 = (8, 0) := by
  decide +kernel

/-- `readW w ψ b`: with `w = Re` / `w = Im`, the two integer parts of `⟨b⟩_ψ`. -/
def readW (w : Int × Int × Nat → Int) (ψ : MSt) (b : Op 6) : Int :=
  (ψ.map (fun t => w t * sgn (cross 6 t.2.2 t.2.2) * b.coeff t.2.2)).sum

def wRe (t : Int × Int × Nat) : Int := t.1
def wIm (t : Int × Int × Nat) : Int := t.2.1

/-- The string uses no Majorana outside `G`. -/
def onG (m : Nat) : Bool := !m.testBit 1 && !m.testBit 2

theorem coeff_zero_offG {b : Op 6} (hb : OpSupp b G) {m : Nat} (hoff : onG m = false) :
    b.coeff m = 0 := by
  by_cases hc : b.coeff m = 0
  · exact hc
  · exfalso
    have h1 : m.testBit 1 = false := by
      cases e : m.testBit 1 with
      | false => rfl
      | true => have := hb m hc 1 e; unfold G at this; omega
    have h2 : m.testBit 2 = false := by
      cases e : m.testBit 2 with
      | false => rfl
      | true => have := hb m hc 2 e; unfold G at this; omega
    unfold onG at hoff
    rw [h1, h2] at hoff
    exact absurd hoff (by decide)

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

theorem read_filter (w : Int × Int × Nat → Int) {b : Op 6} (hb : OpSupp b G) (ψ : MSt) :
    readW w ψ b = readW w (ψ.filter (fun t => onG t.2.2)) b := by
  unfold readW
  exact sum_filter ψ _ _ (fun t _ hp => by
    show w t * sgn (cross 6 t.2.2 t.2.2) * b.coeff t.2.2 = 0
    rw [coeff_zero_offG hb hp, Int.mul_zero])

/-- **Equal marginals on `G`**: `A` and `B` keep only `1` and `i g₄g₅` there; `C` keeps its
`(03)` pairing. -/
theorem filter_A : A6.filter (fun t => onG t.2.2) = [(1, 0, 0), (0, 1, 48)] := by decide +kernel
theorem filter_B : B6.filter (fun t => onG t.2.2) = [(1, 0, 0), (0, 1, 48)] := by decide +kernel
theorem filter_C : C6.filter (fun t => onG t.2.2) =
    [(1, 0, 0), (0, 1, 9), (0, 1, 48), (-1, 0, 57)] := by decide +kernel

theorem agree_AB (w : Int × Int × Nat → Int) (K : Nat) :
    ∀ b, (maj 6).SuppIn b (ball adj K P04) → readW w A6 b = readW w B6 b := by
  intro b hb
  have hG : OpSupp b G := (maj 6).mono hb (ball_G K)
  rw [read_filter w hG A6, read_filter w hG B6, filter_A, filter_B]

/-- Not met trivially: off `G` the states differ (`⟨g₀g₁⟩`: `−i` for `A`, `0` for `B`). -/
theorem states_differ_offG :
    readW wIm A6 (single 6 1 3) = -1 ∧ readW wIm B6 (single 6 1 3) = 0 := by decide +kernel

/-- **Spectator, support form, 45° model**: the two-Majorana port `g₀g₄` cannot tell `(01)(23)`
from `(02)(13)` at any step, in either part of the reading. No symmetry is used. -/
theorem Hsep_blind_AB (k : Nat) :
    readW wRe A6 (adPow (maj 6) Hsep k port) = readW wRe B6 (adPow (maj 6) Hsep k port) ∧
    readW wIm A6 (adPow (maj 6) Hsep k port) = readW wIm B6 (adPow (maj 6) Hsep k port) :=
  ⟨cone_spectator (maj 6) adj Hsep Hsep_local (readW wRe) A6 B6 port P04 port_supp k
      (agree_AB wRe k) k (Nat.le_refl k),
   cone_spectator (maj 6) adj Hsep Hsep_local (readW wIm) A6 B6 port P04 port_supp k
      (agree_AB wIm k) k (Nat.le_refl k)⟩

theorem Hsep_transcripts_AB (K : Nat) :
    transcript (maj 6) Hsep (readW wRe) A6 port K = transcript (maj 6) Hsep (readW wRe) B6 port K ∧
    transcript (maj 6) Hsep (readW wIm) A6 port K = transcript (maj 6) Hsep (readW wIm) B6 port K :=
  ⟨transcript_eq (maj 6) adj Hsep Hsep_local (readW wRe) A6 B6 port P04 port_supp K
      (agree_AB wRe K) K (Nat.le_refl K),
   transcript_eq (maj 6) adj Hsep Hsep_local (readW wIm) A6 B6 port P04 port_supp K
      (agree_AB wIm K) K (Nat.le_refl K)⟩

/-- The interacting `Hint` is blind between `A` and `B` too (same cone, same agreement). -/
theorem Hint_blind_AB (k : Nat) :
    readW wRe A6 (adPow (maj 6) Hint k port) = readW wRe B6 (adPow (maj 6) Hint k port) ∧
    readW wIm A6 (adPow (maj 6) Hint k port) = readW wIm B6 (adPow (maj 6) Hint k port) :=
  ⟨cone_spectator (maj 6) adj Hint Hint_local (readW wRe) A6 B6 port P04 port_supp k
      (agree_AB wRe k) k (Nat.le_refl k),
   cone_spectator (maj 6) adj Hint Hint_local (readW wIm) A6 B6 port P04 port_supp k
      (agree_AB wIm k) k (Nat.le_refl k)⟩

/-! ## 9. Converses, by kernel computation (depth ≤ 2) -/

/-- The port does not commute with `h` (blindness is not because `[h, port] = 0`). -/
theorem Hsep_moves_port : (adPow (maj 6) Hsep 1 port).coeff 24 ≠ 0 := by
  unfold Hsep
  rw [adPow_coeff]
  decide +kernel

/-- **Contrast**: `(03)(12)` is seen at step 1: `⟨[h, g₀g₄]⟩ = −2i` against `0`. -/
theorem Hsep_sees_C :
    readW wIm A6 (adPow (maj 6) Hsep 1 port) = 0 ∧
    readW wIm C6 (adPow (maj 6) Hsep 1 port) = -2 ∧
    readW wRe C6 (adPow (maj 6) Hsep 1 port) = 0 := by
  unfold readW Hsep
  rw [adPow_coeff]
  decide +kernel

/-- **Converse**: add one bilinear `g₁g₃` across the cliques and the same two-Majorana port reads
the pairing difference `(01)(23)` vs `(02)(13)` at step 2: `−4i` against `0`. -/
theorem Hcpl_sees_AB :
    readW wIm A6 (adPow (maj 6) Hcpl 2 port) = -4 ∧
    readW wIm B6 (adPow (maj 6) Hcpl 2 port) = 0 ∧
    readW wRe A6 (adPow (maj 6) Hcpl 2 port) = 0 ∧
    readW wRe B6 (adPow (maj 6) Hcpl 2 port) = 0 := by
  unfold readW Hcpl
  rw [adPow_coeff]
  decide +kernel

end ObeliskPairing.Majorana.Majorana

