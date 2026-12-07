
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. Cell configurations as endpoint singlet states (one qubit per endpoint, a singlet per cell). -/

/-!
# Bridge: cell configurations → endpoint singlet states

A cell configuration on `n` cells is a pairing `π : Fin n → Fin n`: cell `k` (lower setpoint
`d k`) holds upper setpoint `u (π k)`. Its endpoint state puts one qubit on each lower endpoint
`L_k` and each upper endpoint `U_p`, and a singlet on every pair `(L_k, U_{π k})`:
`Psi π (lo, up) = Π_k sg(lo k, up (π k))`, `sg(0,1) = 1`, `sg(1,0) = −1`, `sg(a,a) = 0`.

General (all `n`, all pairings, all depths and ρ):
* `bridge_lower`: exchanging lower endpoints `L_i, L_j` maps `Psi π` to `Psi (π ∘ (i j))`, the
  cell swap. `cell_swap_is_upper_swap`: for injective `π` this is also the exchange of the upper
  endpoints `U_{π i}, U_{π j}` (that exchange depends on π; the lower one does not).
* `bridge_legal_swap`: a legal cell swap keeps the configuration admissible, and its endpoint
  state is the lower-endpoint exchange of the old one.
* `bridge_linear`: the *unconditional* cell swap intertwines with the lower exchange on every
  finite combination of pairings.
* `swap2_supp`, `Hend_local`, `endpoint_cone`: the endpoint exchange `2·SWAP_{L_i L_j}` is an
  operator in the integer Pauli algebra supported on `{L_i, L_j}`; pulling qubit `L_k` back to depth
  `d k`, legal pairs give terms local for `touches`, and `cell_cone` holds on endpoints.

Instance-only (kernel computation):
* `swap2_matrix_2q`: on 2 qubits, `1 + XX − WW + ZZ` is `2·SWAP` as a matrix.
* depths 2,3,5 (ρ = 2): legality, the cone, a nonzero commutator, exact support of the swap.
* **Limit** (`legal_image_nonzero`): depths 3,4,5,6, uppers 5,6,7,8, ρ = 2. Six admissible pairings
  whose endpoint states sum to 0, yet the legal swap of cells 0,1 sends the sum to a nonzero
  endpoint state (−1 at one amplitude). The unconditional swap sends it to 0. So the legal
  (ρ-gated) swap Hamiltonian is not an operator on endpoint states; only the ungated one is.

Lean core only, no `sorry`. §1–4 copied from `PauliInstance.lean`.
-/
namespace ObeliskPairing.SingletBridge.Bridge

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


/-! ## 5. Pulling supports back along a map of sites (from `../pairings/Pairings.lean`) -/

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

theorem swap_touches (r : Ratio) (c d : Cell) (hc : c.x ≤ c.y) (hd : d.x ≤ d.y)
    (h1 : Bounded r ⟨c.x, d.y⟩) (h2 : Bounded r ⟨d.x, c.y⟩) : touches r c.x d.x :=
  ⟨Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hc) h2.2,
   Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hd) h1.2⟩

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

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩

/-! ## 7. Endpoint states of a pairing, and the exchange of two lower endpoints -/

def sg (a b : Bool) : Int := if a = b then 0 else if b then 1 else -1

def prodL : List Int → Int
  | [] => 1
  | a :: l => a * prodL l

theorem perm_prodL {l1 l2 : List Int} (h : l1.Perm l2) : prodL l1 = prodL l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prodL, ih]
  | swap x y l => simp only [prodL]; exact Int.mul_left_comm y x (prodL l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The transposition `(i j)` of `Fin n`. -/
def tswap {n : Nat} (i j k : Fin n) : Fin n := if k = i then j else if k = j then i else k

theorem tswap_invol {n : Nat} (i j k : Fin n) : tswap i j (tswap i j k) = k := by
  unfold tswap
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : j = i <;> simp_all

theorem finRange_tswap_perm {n : Nat} (i j : Fin n) :
    ((List.finRange n).map (tswap i j)).Perm (List.finRange n) := by
  have hnd : ((List.finRange n).map (tswap i j)).Nodup :=
    List.Pairwise.map _ (fun a b hab e => hab (by
      have := congrArg (tswap i j) e
      rwa [tswap_invol, tswap_invol] at this)) (List.nodup_finRange n)
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr ?_
  intro a
  constructor
  · intro _
    exact List.mem_finRange a
  · intro _
    exact List.mem_map.mpr ⟨tswap i j a, List.mem_finRange _, tswap_invol i j a⟩

theorem prod_reindex {n : Nat} (i j : Fin n) (g : Fin n → Int) :
    prodL ((List.finRange n).map g) =
      prodL ((List.finRange n).map (fun k => g (tswap i j k))) := by
  have h : (List.finRange n).map (fun k => g (tswap i j k)) =
      ((List.finRange n).map (tswap i j)).map g := by
    rw [List.map_map]
    rfl
  rw [h]
  exact (perm_prodL ((finRange_tswap_perm i j).map g)).symm

/-- Endpoint amplitude of pairing `π` on the basis configuration `(lo, up)`. -/
def Psi (n : Nat) (π : Fin n → Fin n) (lo up : Fin n → Bool) : Int :=
  prodL ((List.finRange n).map (fun k => sg (lo k) (up (π k))))

/-- **Bridge (general).** Exchanging lower endpoints `L_i, L_j` = the cell swap `π ↦ π ∘ (i j)`. -/
theorem bridge_lower {n : Nat} (π : Fin n → Fin n) (i j : Fin n) (lo up : Fin n → Bool) :
    Psi n π (fun k => lo (tswap i j k)) up = Psi n (fun k => π (tswap i j k)) lo up := by
  unfold Psi
  rw [prod_reindex i j]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [tswap_invol]

/-- Exchanging upper endpoints by `σ` re-pairs by `σ ∘ π` (definitional). -/
theorem bridge_upper {n : Nat} (π σ : Fin n → Fin n) (lo up : Fin n → Bool) :
    Psi n π lo (fun p => up (σ p)) = Psi n (fun k => σ (π k)) lo up := rfl

/-- For an injective pairing the cell swap of `i, j` is the exchange of the upper endpoints
`π i, π j`; which upper endpoints are exchanged depends on `π`. -/
theorem cell_swap_is_upper_swap {n : Nat} (π : Fin n → Fin n)
    (hinj : ∀ a b, π a = π b → a = b) (i j : Fin n) :
    (fun k => π (tswap i j k)) = (fun k => tswap (π i) (π j) (π k)) := by
  funext k
  unfold tswap
  by_cases hi : k = i
  · subst hi
    simp
  · by_cases hj : k = j
    · subst hj
      have h1 : π k ≠ π i := fun e => hi (hinj _ _ e)
      simp [hi, h1]
    · have h1 : π k ≠ π i := fun e => hi (hinj _ _ e)
      have h2 : π k ≠ π j := fun e => hj (hinj _ _ e)
      simp [hi, hj, h1, h2]

/-! ## 8. Legal cell swaps -/

/-- Every cell is admissible: `d k ≤ u (π k) ≤ ρ d k`. -/
def Adm (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n) : Prop :=
  ∀ k, Bounded r ⟨d k, u (π k)⟩

/-- Cells `i, j` may exchange upper setpoints: both results admissible. -/
def Legal (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) : Prop :=
  Bounded r ⟨d i, u (π j)⟩ ∧ Bounded r ⟨d j, u (π i)⟩

instance (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) :
    Decidable (Legal r d u π i j) := inferInstanceAs (Decidable (_ ∧ _))

theorem legal_touches (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n)
    (i j : Fin n) (hadm : Adm r d u π) (h : Legal r d u π i j) : touches r (d i) (d j) :=
  swap_touches r ⟨d i, u (π i)⟩ ⟨d j, u (π j)⟩ (hadm i).1 (hadm j).1 h.1 h.2

theorem legal_swap_adm (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n)
    (i j : Fin n) (hadm : Adm r d u π) (h : Legal r d u π i j) :
    Adm r d u (fun k => π (tswap i j k)) := by
  intro k
  show Bounded r ⟨d k, u (π (tswap i j k))⟩
  by_cases hi : k = i
  · subst hi
    have e : tswap k j k = j := by unfold tswap; simp
    rw [e]
    exact h.1
  · by_cases hj : k = j
    · subst hj
      have e : tswap i k k = i := by unfold tswap; simp [hi]
      rw [e]
      exact h.2
    · have e : tswap i j k = k := by unfold tswap; simp [hi, hj]
      rw [e]
      exact hadm k

/-- **Bridge (a), general.** A legal swap of cells `i, j` gives an admissible configuration whose
endpoint state is the old endpoint state with lower endpoints `L_i, L_j` exchanged. -/
theorem bridge_legal_swap (r : Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n)
    (i j : Fin n) (hadm : Adm r d u π) (h : Legal r d u π i j) (lo up : Fin n → Bool) :
    Adm r d u (fun k => π (tswap i j k)) ∧
      Psi n (fun k => π (tswap i j k)) lo up = Psi n π (fun k => lo (tswap i j k)) up :=
  ⟨legal_swap_adm r d u π i j hadm h, (bridge_lower π i j lo up).symm⟩

/-- Endpoint amplitude of a finite integer combination of pairings. -/
def amp {n : Nat} (w : List (Int × (Fin n → Fin n))) (lo up : Fin n → Bool) : Int :=
  (w.map (fun t => t.1 * Psi n t.2 lo up)).sum

/-- The unconditional swap of cells `i, j` on a combination. -/
def swapAll {n : Nat} (i j : Fin n) (w : List (Int × (Fin n → Fin n))) :
    List (Int × (Fin n → Fin n)) :=
  w.map (fun t => (t.1, fun k => t.2 (tswap i j k)))

/-- **Linear bridge, general.** The ungated cell swap intertwines with the lower exchange. -/
theorem bridge_linear {n : Nat} (i j : Fin n) (w : List (Int × (Fin n → Fin n)))
    (lo up : Fin n → Bool) :
    amp (swapAll i j w) lo up = amp w (fun k => lo (tswap i j k)) up := by
  unfold amp swapAll
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  show t.1 * Psi n (fun k => t.2 (tswap i j k)) lo up =
    t.1 * Psi n t.2 (fun k => lo (tswap i j k)) up
  rw [bridge_lower]

/-! ## 9. The endpoint exchange as an operator, its support, and the cone on endpoints -/

instance (x z i : Nat) : Decidable (Acts x z i) := inferInstanceAs (Decidable (_ ∨ _))

/-- `2·SWAP_{ij} = 1 + X_iX_j − W_iW_j + Z_iZ_j` (`W = XZ`) on `N` qubits. -/
def swap2 (N i j : Nat) : Op N :=
  opAdd (single N 1 0 0) (opAdd (single N 1 (2 ^ i ||| 2 ^ j) 0)
    (opAdd (single N (-1) (2 ^ i ||| 2 ^ j) (2 ^ i ||| 2 ^ j)) (single N 1 0 (2 ^ i ||| 2 ^ j))))

theorem testBit_pair (i j s : Nat) (h : (2 ^ i ||| 2 ^ j).testBit s = true) : s = i ∨ s = j := by
  simp [Nat.testBit_or, Nat.testBit_two_pow] at h
  omega

/-- **Support (general).** The endpoint exchange acts only on the two exchanged qubits. -/
theorem swap2_supp (N i j : Nat) : OpSupp (swap2 N i j) (fun q => q = i ∨ q = j) := by
  have hm : ∀ x z : Nat, (x = 0 ∨ x = 2 ^ i ||| 2 ^ j) → (z = 0 ∨ z = 2 ^ i ||| 2 ^ j) →
      ∀ q, Acts x z q → q = i ∨ q = j := by
    intro x z hx hz q hq
    rcases hq with hq | hq
    · rcases hx with rfl | rfl
      · rw [Nat.zero_testBit] at hq
        exact absurd hq (by decide)
      · exact testBit_pair i j q hq
    · rcases hz with rfl | rfl
      · rw [Nat.zero_testBit] at hq
        exact absurd hq (by decide)
      · exact testBit_pair i j q hq
  have sx : ∀ (c : Int) (x z : Nat), (x = 0 ∨ x = 2 ^ i ||| 2 ^ j) →
      (z = 0 ∨ z = 2 ^ i ||| 2 ^ j) → OpSupp (single N c x z) (fun q => q = i ∨ q = j) :=
    fun c x z hx hz x' z' h q hq => hm x z hx hz q (single_supp (n := N) c x z x' z' h q hq)
  exact opAdd_supp (sx 1 0 0 (Or.inl rfl) (Or.inl rfl))
    (opAdd_supp (sx 1 _ 0 (Or.inr rfl) (Or.inl rfl))
      (opAdd_supp (sx (-1) _ _ (Or.inr rfl) (Or.inr rfl)) (sx 1 0 _ (Or.inl rfl) (Or.inr rfl))))

/-- Matrix entry `⟨r| X^x Z^z |c⟩ = [r = c ⊕ x] · (−1)^{z·c}`. -/
def ent (n x z r c : Nat) : Int := if r = c ^^^ x then sgn (dot n z c) else 0

/-- Exchange of the two bits of a 2-qubit basis index. -/
def swapBits (c : Nat) : Nat := (c / 2) % 2 + 2 * (c % 2)

/-- **Instance (2 qubits):** `1 + XX − WW + ZZ` is the matrix `2·SWAP`. -/
theorem swap2_matrix_2q : ∀ r c : Fin 4,
    ent 2 0 0 r.val c.val + ent 2 3 0 r.val c.val - ent 2 3 3 r.val c.val + ent 2 0 3 r.val c.val
      = if r.val = swapBits c.val then 2 else 0 := by
  decide +kernel

/-- Endpoint Hamiltonian: one exchange per listed pair of lower-endpoint qubits. `f` sends a
qubit to a site of the cell model (lower endpoint `L_k` ↦ its depth). -/
def Hend (N : Nat) (f : Nat → Nat) (pairs : List (Nat × Nat)) : List (Op N × (Nat → Prop)) :=
  pairs.map (fun p => (swap2 N p.1 p.2, fun s => s = f p.1 ∨ s = f p.2))

theorem Hend_local (r : Ratio) (N : Nat) (f : Nat → Nat) (pairs : List (Nat × Nat))
    (h : ∀ p, p ∈ pairs → touches r (f p.1) (f p.2)) :
    ∀ t, t ∈ Hend N f pairs → (comap (pauli N) f).SuppIn t.1 t.2 ∧ IsLocal (touches r) t.2 := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  refine ⟨fun x z hc q hq => ?_, swap_term_local r _ _ (h p hp)⟩
  rcases swap2_supp N p.1 p.2 x z hc q hq with e | e
  · exact Or.inl (congrArg f e)
  · exact Or.inr (congrArg f e)

/-- A pair of cells that admits some legal exchange sits at touching depths. -/
theorem touches_of_window (r : Ratio) (x e ya yb : Nat) (h1 : x ≤ ya) (h2 : e ≤ yb)
    (h3 : Bounded r ⟨x, yb⟩) (h4 : Bounded r ⟨e, ya⟩) : touches r x e :=
  swap_touches r ⟨x, ya⟩ ⟨e, yb⟩ h1 h2 h3 h4

/-- **Bridge (b), general: the cone transfers.** With lower endpoints pulled back to depths and
exchanges only between touching cells, `k` commutators of a port at depth `x0` stay within a
factor `ρ^k` of `x0`, now as operators on endpoint qubits. -/
theorem endpoint_cone (r : Ratio) (N : Nat) (f : Nat → Nat) (pairs : List (Nat × Nat))
    (h : ∀ p, p ∈ pairs → touches r (f p.1) (f p.2))
    (a : Op N) (x0 : Nat) (ha : OpSupp a (fun q => f q = x0)) (k : Nat) :
    (comap (pauli N) f).SuppIn (adPow (comap (pauli N) f) (Hend N f pairs) k a) (Cone r k x0) :=
  cell_cone r (comap (pauli N) f) (Hend N f pairs) (Hend_local r N f pairs h) a x0 ha k

/-! ## 10. Instance: cells at depths 2, 3, 5 (ρ = 2), as in `Pairings.lean` -/

/-- Qubits 0,1,2 = lower endpoints (depths 2,3,5); qubits 3,4,5 = upper endpoints (3,4,6). -/
def fI (q : Nat) : Nat := [2, 3, 5, 3, 4, 6].getD q 0
def pairsI : List (Nat × Nat) := [(0, 1), (1, 2)]

theorem pairsI_touch : ∀ p, p ∈ pairsI → touches rho2 (fI p.1) (fI p.2) := by
  intro p hp
  simp only [pairsI, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show touches rho2 2 3
    exact touches_of_window rho2 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
  · show touches rho2 3 5
    exact touches_of_window rho2 3 5 5 6 (by decide) (by decide) (by decide) (by decide)

def ZL0 : Op 6 := single 6 1 0 (2 ^ 0)

theorem ZL0_supp : OpSupp ZL0 (fun q => fI q = 2) := by
  intro x z h q hq
  have := single_supp (n := 6) 1 0 (2 ^ 0) x z h q hq
  rcases this with h1 | h1
  · rw [Nat.zero_testBit] at h1
    exact absurd h1 (by decide)
  · rw [Nat.testBit_two_pow] at h1
    have e : 0 = q := of_decide_eq_true h1
    subst e
    rfl

theorem endpoint_cone_I (k : Nat) :
    (comap (pauli 6) fI).SuppIn (adPow (comap (pauli 6) fI) (Hend 6 fI pairsI) k ZL0)
      (Cone rho2 k 2) :=
  endpoint_cone rho2 6 fI pairsI pairsI_touch ZL0 2 ZL0_supp k

/-- Exact support: the exchange of `L_0, L_1` has a nonzero string acting on both. -/
theorem swap2_exact_I : (swap2 6 0 1).coeff 3 0 = 1 ∧ Acts 3 0 0 ∧ Acts 3 0 1 := by decide

/-- Not vacuous: `[Z_{L0}, 2·SWAP_{L0 L1}]` has coefficient −2 on `X_{L0} X_{L1} Z_{L0}`. -/
theorem br_ZL0_swap_I : (opBr ZL0 (swap2 6 0 1)).coeff 3 1 = -2 := by
  unfold ZL0
  rw [opBr_single_coeff]
  decide

def dI (k : Fin 3) : Nat := [2, 3, 5].getD k.val 0
def uI (k : Fin 3) : Nat := [3, 4, 6].getD k.val 0

theorem adm_I : Adm rho2 dI uI id := by
  intro k
  revert k
  decide
theorem legal_01_I : Legal rho2 dI uI id 0 1 := by decide
theorem illegal_02_I : ¬ Legal rho2 dI uI id 0 2 := by decide

/-! ## 11. Limit: the ρ-gated swap does not act on endpoint states (instance, 4 cells) -/

def d4 (k : Fin 4) : Nat := [3, 4, 5, 6].getD k.val 0
def u4 (k : Fin 4) : Nat := [5, 6, 7, 8].getD k.val 0
def ofL (l : List (Fin 4)) (k : Fin 4) : Fin 4 := l.getD k.val 0

/-- Six pairings with signs (alternating over the pairings that fix cell 0). -/
def KV : List (Int × (Fin 4 → Fin 4)) :=
  [(-1, ofL [0, 1, 2, 3]), (1, ofL [0, 1, 3, 2]), (1, ofL [0, 2, 1, 3]),
   (-1, ofL [0, 2, 3, 1]), (-1, ofL [0, 3, 1, 2]), (1, ofL [0, 3, 2, 1])]

def admB (π : Fin 4 → Fin 4) : Bool :=
  (List.finRange 4).all (fun k => decide (Bounded rho2 ⟨d4 k, u4 (π k)⟩))

def bits (b : Fin 16) (k : Fin 4) : Bool := b.val.testBit k.val

theorem KV_admissible : KV.all (fun t => admB t.2) = true := by decide +kernel

/-- The six admissible configurations have zero total endpoint state. -/
theorem KV_endpoint_zero : ∀ lo up : Fin 16, amp KV (bits lo) (bits up) = 0 := by
  decide +kernel

/-- The legal (ρ-gated) swap of cells 0, 1 applied to the same combination. -/
def legalSwap01 (w : List (Int × (Fin 4 → Fin 4))) : List (Int × (Fin 4 → Fin 4)) :=
  w.map (fun t => (if admB (fun k => t.2 (tswap 0 1 k)) then t.1 else 0,
    fun k => t.2 (tswap 0 1 k)))

/-- **The gated swap does not descend:** zero endpoint state in, nonzero endpoint state out. -/
theorem legal_image_nonzero : amp (legalSwap01 KV) (bits 7) (bits 4) = -1 := by decide +kernel

/-- The ungated swap does descend (as `bridge_linear` says): it gives 0 at the same amplitude. -/
theorem ungated_image_zero : amp (swapAll 0 1 KV) (bits 7) (bits 4) = 0 := by decide +kernel

end ObeliskPairing.SingletBridge.Bridge

