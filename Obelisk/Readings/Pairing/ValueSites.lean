
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. Value windows `[x, ρ x]` at each site: which values each site admits. -/

/-!
# Value sites: the exact site cone for legal swaps

Sites are pairs `(depth, value)`. A swap between depths `d, e` acts only on the sites
`{d, e} × W_de`, where `W_de` is the set of values admissible at both depths. Two sites are
adjacent when one term's support contains both. With that adjacency, the cone is
`adPow_supp`, copied from `Readings/Locality.lean`.

* (a) `windows_disjoint_iff`: for `d < e < f`, `W_de ∩ W_ef = ∅ ↔ p·d < q·f`.
* (b) `no_depth5`, `op235`: at depths 2, 3, 5 with ρ = 2, no k-ball of the depth-2 sites
  contains a depth-5 site. Proved by an invariant for every `k`, not by enumeration.
* (c) `site_invariant`, `site_cone_depth`: every site `(e, w)` in the k-ball of `{d0} × W(d0)`
  satisfies `q^⌈k/2⌉ · e ≤ p^⌈k/2⌉ · d0` and `q^(⌊k/2⌋+1) · w ≤ p^(⌊k/2⌋+1) · d0`.
  This holds for any Hamiltonian made of swap terms. At depths 4, 5, 6, 9 with ρ = 2 the bound
  excludes depth 9 from the 2-ball (`not9_at2`) and depth 9 is in the 3-ball (`reach9`), so the
  first arrival step is exact there. The bound itself is not attained (it allows depth 16 at k = 3).
* (d) `unitAlg`: operators are maps on vectors `(Nat → Nat) → Int`, the bracket is the true
  commutator `fg − gf`, and `SuppIn f X` means f is generated (sum, negation, composition) by
  matrix units `|a⟩⟨b|` at cells `c` with `(c, a), (c, b) ∈ X`. All five axioms are proved.
  Swap terms are sums of products of matrix units.

Lean core only, no `sorry`.
-/
namespace ObeliskPairing.ValueSites.ValueSites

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


/-! ## 1. Ratio, admissibility, term supports, adjacency -/

structure Ratio where
  p : Nat
  q : Nat
  q_pos : 0 < q
  q_le_p : q ≤ p

def Adm (r : Ratio) (d y : Nat) : Prop := d ≤ y ∧ r.q * y ≤ r.p * d
instance (r : Ratio) (d y : Nat) : Decidable (Adm r d y) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Site := Nat × Nat

/-- Support of the swap between depths `d, e`: `{d, e} × W_de`. -/
def Supp (r : Ratio) (d e : Nat) (s : Site) : Prop :=
  (s.1 = d ∨ s.1 = e) ∧ Adm r d s.2 ∧ Adm r e s.2
instance (r : Ratio) (d e : Nat) (s : Site) : Decidable (Supp r d e s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Adjacency for a Hamiltonian with swap terms on the depth pairs in `P`. -/
def adjP (r : Ratio) (P : List (Nat × Nat)) (t s : Site) : Prop :=
  ∃ p, p ∈ P ∧ Supp r p.1 p.2 t ∧ Supp r p.1 p.2 s

/-- Adjacency for all depth pairs at once. -/
def adjAll (r : Ratio) (t s : Site) : Prop := ∃ d e, Supp r d e t ∧ Supp r d e s

theorem adjP_sub (r : Ratio) (P : List (Nat × Nat)) {t s : Site} (h : adjP r P t s) :
    adjAll r t s := by
  obtain ⟨p, -, h1, h2⟩ := h
  exact ⟨p.1, p.2, h1, h2⟩

theorem supp_local (r : Ratio) (d e : Nat) : IsLocal (adjAll r) (Supp r d e) :=
  fun _ _ hs ht => Or.inr ⟨d, e, hs, ht⟩

theorem suppP_local (r : Ratio) (P : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ P) :
    IsLocal (adjP r P) (Supp r p.1 p.2) :=
  fun _ _ hs ht => Or.inr ⟨p, hp, hs, ht⟩

/-- The port: depth `d0`, any value admissible there (`{d0} × W(d0)`). -/
def start (r : Ratio) (d0 : Nat) (s : Site) : Prop := s.1 = d0 ∧ Adm r d0 s.2

theorem ball_sub {S : Type} (adj : S → S → Prop) (X I : S → Prop) (h0 : ∀ s, X s → I s)
    (hs : ∀ t s, I t → adj t s → I s) : ∀ k s, ball adj k X s → I s := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro s h
    rcases h with h | ⟨t, ht, hts⟩
    · exact ih s h
    · exact hs t s (ih t ht) hts

/-! ## 2. (a) Consecutive windows -/

/-- **(a)** For `d < e < f`, the windows `W_de` and `W_ef` are disjoint iff `p·d < q·f`. -/
theorem windows_disjoint_iff (r : Ratio) {d e f : Nat} (hde : d < e) (hef : e < f) :
    (∀ y, ¬ ((Adm r d y ∧ Adm r e y) ∧ (Adm r e y ∧ Adm r f y))) ↔ r.p * d < r.q * f := by
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro hle
    have hpe : r.p * d ≤ r.p * e := Nat.mul_le_mul (Nat.le_refl _) (Nat.le_of_lt hde)
    have ad : Adm r d f := ⟨Nat.le_of_lt (Nat.lt_trans hde hef), hle⟩
    have ae : Adm r e f := ⟨Nat.le_of_lt hef, Nat.le_trans hle hpe⟩
    have af : Adm r f f := ⟨Nat.le_refl f, Nat.mul_le_mul r.q_le_p (Nat.le_refl f)⟩
    exact h f ⟨⟨ad, ae⟩, ⟨ae, af⟩⟩
  · intro h y hy
    have h1 : r.q * f ≤ r.q * y := Nat.mul_le_mul (Nat.le_refl _) hy.2.2.1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans h1 hy.1.1.2))

/-! ## 3. (b) Depths 2, 3, 5 at ρ = 2: depth 5 is never reached -/

def rho2 : Ratio := ⟨2, 1, by decide, by decide⟩

theorem adm2 {d y : Nat} (h : Adm rho2 d y) : d ≤ y ∧ y ≤ 2 * d := by
  have h2 : 1 * y ≤ 2 * d := h.2
  exact ⟨h.1, by omega⟩

def P235 : List (Nat × Nat) := [(2, 3), (3, 5)]

/-- The invariant: depth 2 or 3, value at most 4. -/
def Inv235 (s : Site) : Prop := (s.1 = 2 ∨ s.1 = 3) ∧ s.2 ≤ 4

theorem inv235_base : ∀ s, start rho2 2 s → Inv235 s := by
  intro s h
  have a : s.2 ≤ 2 * 2 := (adm2 h.2).2
  exact ⟨Or.inl h.1, by omega⟩

theorem inv235_step : ∀ t s, Inv235 t → adjP rho2 P235 t s → Inv235 s := by
  rintro t s ht ⟨p, hp, h1, h2⟩
  simp only [P235, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have a : s.2 ≤ 2 * 2 := (adm2 h2.2.1).2
    exact ⟨h2.1, by omega⟩
  · have a : 5 ≤ t.2 := (adm2 h1.2.2).1
    have b := ht.2
    omega

/-- **(b)** No site at depth 5 lies in any ball of the depth-2 sites. -/
theorem no_depth5 : ∀ k s, ball (adjP rho2 P235) k (start rho2 2) s → s.1 ≠ 5 := by
  intro k s h
  have := (ball_sub _ _ _ inv235_base inv235_step k s h).1
  omega

/-! ## 4. (c) The site cone: depth within ρ^⌈k/2⌉ -/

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

theorem wk (r : Ratio) {a b x d0 : Nat} (h : r.q ^ a * x ≤ r.p ^ a * d0) (hab : a ≤ b) :
    r.q ^ b * x ≤ r.p ^ b * d0 := by
  induction hab with
  | refl => exact h
  | step _ ih => exact grow1 ih (Nat.mul_le_mul r.q_le_p (Nat.le_refl d0))

/-- A value in a term's support is admissible at the depth of every site in that support. -/
theorem supp_adm {r : Ratio} {d e : Nat} {s t : Site} (hs : Supp r d e s) (ht : Supp r d e t) :
    Adm r s.1 t.2 := by
  rcases hs.1 with h | h <;> rw [h]
  · exact ht.2.1
  · exact ht.2.2

/-- Depth exponent `⌈k/2⌉` and value exponent `⌊k/2⌋ + 1`. -/
def cm (k : Nat) : Nat := (k + 1) / 2
def cn (k : Nat) : Nat := k / 2 + 1

def SInv (r : Ratio) (d0 k : Nat) (s : Site) : Prop :=
  Adm r s.1 s.2 ∧ r.q ^ cm k * s.1 ≤ r.p ^ cm k * d0 ∧ r.q ^ cn k * s.2 ≤ r.p ^ cn k * d0

/-- **(c), invariant form.** Holds for any adjacency contained in `adjAll`, i.e. any Hamiltonian
of swap terms. -/
theorem site_invariant (r : Ratio) (d0 : Nat) (adj : Site → Site → Prop)
    (hadj : ∀ t s, adj t s → adjAll r t s) :
    ∀ k s, ball adj k (start r d0) s → SInv r d0 k s := by
  intro k
  induction k with
  | zero =>
    intro s h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [h1]; exact h2, ?_, ?_⟩
    · show r.q ^ 0 * s.1 ≤ r.p ^ 0 * d0
      rw [h1]
      simp
    · show r.q ^ 1 * s.2 ≤ r.p ^ 1 * d0
      rw [Nat.pow_one, Nat.pow_one]
      exact h2.2
  | succ k ih =>
    intro s h
    have em : cm k ≤ cm (k + 1) := by unfold cm; omega
    have en : cn k ≤ cn (k + 1) := by unfold cn; omega
    rcases h with h | ⟨t, ht, hts⟩
    · obtain ⟨a, b, c⟩ := ih s h
      exact ⟨a, wk r b em, wk r c en⟩
    · obtain ⟨_, tb, tc⟩ := ih t ht
      obtain ⟨d, e, h1, h2⟩ := hadj t s hts
      have A1 : Adm r s.1 t.2 := supp_adm h2 h1
      have A2 : Adm r t.1 s.2 := supp_adm h1 h2
      have A3 : Adm r s.1 s.2 := supp_adm h2 h2
      have e1 : cm (k + 1) = cn k := by unfold cm cn; omega
      have e2 : cn (k + 1) = cm k + 1 := by unfold cm cn; omega
      refine ⟨A3, ?_, ?_⟩
      · rw [e1]
        exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) A1.1) tc
      · rw [e2]
        exact grow2 A2.2 tb

/-- **(c)** Depth within a factor `ρ^⌈k/2⌉` of `d0` after `k` steps. -/
theorem site_cone_depth (r : Ratio) (d0 : Nat) (adj : Site → Site → Prop)
    (hadj : ∀ t s, adj t s → adjAll r t s) (k : Nat) (s : Site)
    (h : ball adj k (start r d0) s) :
    r.q ^ ((k + 1) / 2) * s.1 ≤ r.p ^ ((k + 1) / 2) * d0 :=
  (site_invariant r d0 adj hadj k s h).2.1

/-- **(c), operator form**, for any local algebra on value sites. -/
theorem op_site_cone {O : Type} (r : Ratio) (A : LocalAlgebra Site O) (H : List (O × (Site → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ ∃ d e, t.2 = Supp r d e)
    (a : O) (d0 : Nat) (ha : A.SuppIn a (start r d0)) (k : Nat) :
    A.SuppIn (adPow A H k a) (fun s => r.q ^ ((k + 1) / 2) * s.1 ≤ r.p ^ ((k + 1) / 2) * d0) :=
  A.mono
    (adPow_supp A (adjAll r) H
      (fun t ht => ⟨(hH t ht).1, by
        obtain ⟨d, e, he⟩ := (hH t ht).2
        rw [he]
        exact supp_local r d e⟩) a _ ha k)
    (fun s hs => site_cone_depth r d0 (adjAll r) (fun _ _ h => h) k s hs)

/-! Attainment at the graph level: depths 4, 5, 6, 9 with ρ = 2. -/

def P4569 : List (Nat × Nat) := [(4, 5), (4, 6), (5, 6), (5, 9), (6, 9)]

/-- Depth 9 is not in the 2-ball, because `⌈2/2⌉ = 1` and `9 > 2·4`. -/
theorem not9_at2 (y : Nat) : ¬ ball (adjP rho2 P4569) 2 (start rho2 4) (9, y) := by
  intro h
  have h2 : 1 ^ 1 * 9 ≤ 2 ^ 1 * 4 :=
    site_cone_depth rho2 4 _ (fun _ _ h => adjP_sub rho2 P4569 h) 2 (9, y) h
  exact absurd h2 (by decide)

theorem a1 : adjP rho2 P4569 (4, 6) (6, 8) := by unfold adjP; exact ⟨(4, 6), by decide, by decide, by decide⟩
theorem a2 : adjP rho2 P4569 (6, 8) (6, 10) := by unfold adjP; exact ⟨(5, 6), by decide, by decide, by decide⟩
theorem a3 : adjP rho2 P4569 (6, 10) (9, 10) := by unfold adjP; exact ⟨(6, 9), by decide, by decide, by decide⟩

/-- Depth 9 is reached in 3 steps: `(4,6) → (6,8) → (6,10) → (9,10)`. -/
theorem reach9 : ball (adjP rho2 P4569) 3 (start rho2 4) (9, 10) := by
  have h0 : ball (adjP rho2 P4569) 0 (start rho2 4) (4, 6) := ⟨rfl, by decide⟩
  have h1 : ball (adjP rho2 P4569) 1 (start rho2 4) (6, 8) := Or.inr ⟨(4, 6), h0, a1⟩
  have h2 : ball (adjP rho2 P4569) 2 (start rho2 4) (6, 10) := Or.inr ⟨(6, 8), h1, a2⟩
  exact Or.inr ⟨(6, 10), h2, a3⟩

/-! ## 5. (d) Matrix units: an honest local algebra on value sites -/

abbrev Cfg := Nat → Nat
abbrev Vec := Cfg → Int
abbrev VOp := Vec → Vec

def upd (σ : Cfg) (c b : Nat) : Cfg := fun i => if i = c then b else σ i
def vzero : Vec := fun _ => 0
def vadd (v w : Vec) : Vec := fun σ => v σ + w σ
def vneg (v : Vec) : Vec := fun σ => - v σ

def oZero : VOp := fun _ => vzero
def oAdd (f g : VOp) : VOp := fun v => vadd (f v) (g v)
def oNeg (f : VOp) : VOp := fun v => vneg (f v)
def oComp (f g : VOp) : VOp := fun v => f (g v)
/-- The true commutator `fg − gf`. -/
def oBr (f g : VOp) : VOp := oAdd (oComp f g) (oNeg (oComp g f))

/-- Matrix unit `|a⟩⟨b|` at cell (depth) `c`: `(E v)(σ) = [σ c = a] · v(σ[c ↦ b])`. -/
def munit (c a b : Nat) : VOp := fun v σ => if σ c = a then v (upd σ c b) else 0

/-- Operators generated by matrix units on sites in `X`. -/
inductive Gen (X : Site → Prop) : VOp → Prop
  | zero : Gen X oZero
  | unit (c a b : Nat) : X (c, a) → X (c, b) → Gen X (munit c a b)
  | add {f g : VOp} : Gen X f → Gen X g → Gen X (oAdd f g)
  | neg {f : VOp} : Gen X f → Gen X (oNeg f)
  | comp {f g : VOp} : Gen X f → Gen X g → Gen X (oComp f g)

def Additive (f : VOp) : Prop :=
  f vzero = vzero ∧ (∀ v w, f (vadd v w) = vadd (f v) (f w)) ∧ (∀ v, f (vneg v) = vneg (f v))

theorem munit_additive (c a b : Nat) : Additive (munit c a b) := by
  refine ⟨?_, ?_, ?_⟩
  · funext σ
    by_cases h : σ c = a <;> simp [munit, vzero, h]
  · intro v w
    funext σ
    by_cases h : σ c = a <;> simp [munit, vadd, h]
  · intro v
    funext σ
    by_cases h : σ c = a <;> simp [munit, vneg, h]

theorem gen_additive {X : Site → Prop} {f : VOp} (h : Gen X f) : Additive f := by
  induction h with
  | zero =>
    refine ⟨rfl, fun _ _ => ?_, fun _ => ?_⟩
    · funext σ; simp [oZero, vzero, vadd]
    · funext σ; simp [oZero, vzero, vneg]
  | unit c a b _ _ => exact munit_additive c a b
  | @add f g _ _ hf hg =>
    refine ⟨?_, fun v w => ?_, fun v => ?_⟩
    · show vadd (f vzero) (g vzero) = vzero
      rw [hf.1, hg.1]; funext σ; simp [vadd, vzero]
    · show vadd (f (vadd v w)) (g (vadd v w)) = vadd (vadd (f v) (g v)) (vadd (f w) (g w))
      rw [hf.2.1, hg.2.1]; funext σ; simp only [vadd]; omega
    · show vadd (f (vneg v)) (g (vneg v)) = vneg (vadd (f v) (g v))
      rw [hf.2.2, hg.2.2]; funext σ; simp only [vadd, vneg]; omega
  | @neg f _ hf =>
    refine ⟨?_, fun v w => ?_, fun v => ?_⟩
    · show vneg (f vzero) = vzero
      rw [hf.1]; funext σ; simp [vneg, vzero]
    · show vneg (f (vadd v w)) = vadd (vneg (f v)) (vneg (f w))
      rw [hf.2.1]; funext σ; simp only [vadd, vneg]; omega
    · show vneg (f (vneg v)) = vneg (vneg (f v))
      rw [hf.2.2]
  | @comp f g _ _ hf hg =>
    refine ⟨?_, fun v w => ?_, fun v => ?_⟩
    · show f (g vzero) = vzero
      rw [hg.1, hf.1]
    · show f (g (vadd v w)) = vadd (f (g v)) (f (g w))
      rw [hg.2.1, hf.2.1]
    · show f (g (vneg v)) = vneg (f (g v))
      rw [hg.2.2, hf.2.2]

def Comm (f g : VOp) : Prop := ∀ v, f (g v) = g (f v)

theorem upd_other {σ : Cfg} {c c' b : Nat} (h : c' ≠ c) : upd σ c b c' = σ c' := by
  simp [upd, h]

theorem upd_comm {σ : Cfg} {c c' b b' : Nat} (h : c ≠ c') :
    upd (upd σ c b) c' b' = upd (upd σ c' b') c b := by
  funext i
  simp only [upd]
  by_cases h1 : i = c' <;> by_cases h2 : i = c <;> simp_all

/-- Two matrix units on disjoint sites commute. -/
theorem munit_comm {X Y : Site → Prop} (hXY : ∀ s, ¬ (X s ∧ Y s)) {c a b c' a' b' : Nat}
    (ha : X (c, a)) (hb : X (c, b)) (ha' : Y (c', a')) (hb' : Y (c', b')) :
    Comm (munit c a b) (munit c' a' b') := by
  intro v
  funext σ
  by_cases hc : c = c'
  · subst hc
    have n1 : b ≠ a' := fun e => hXY (c, b) ⟨hb, by rw [e]; exact ha'⟩
    have n2 : b' ≠ a := fun e => hXY (c, a) ⟨ha, by rw [← e]; exact hb'⟩
    simp [munit, upd, n1, n2]
  · have hc' : c' ≠ c := fun e => hc e.symm
    simp only [munit]
    rw [upd_other hc', upd_other hc, upd_comm hc]
    by_cases h1 : σ c = a <;> by_cases h2 : σ c' = a' <;> simp [h1, h2]

theorem munit_comm_gen {X Y : Site → Prop} (hXY : ∀ s, ¬ (X s ∧ Y s)) {c a b : Nat}
    (ha : X (c, a)) (hb : X (c, b)) {g : VOp} (hg : Gen Y g) : Comm (munit c a b) g := by
  induction hg with
  | zero => intro v; exact (munit_additive c a b).1
  | unit c' a' b' ha' hb' => exact munit_comm hXY ha hb ha' hb'
  | @add g1 g2 _ _ ih1 ih2 =>
    intro v
    show munit c a b (vadd (g1 v) (g2 v)) = vadd (g1 (munit c a b v)) (g2 (munit c a b v))
    rw [(munit_additive c a b).2.1, ih1, ih2]
  | @neg g1 _ ih =>
    intro v
    show munit c a b (vneg (g1 v)) = vneg (g1 (munit c a b v))
    rw [(munit_additive c a b).2.2, ih]
  | @comp g1 g2 _ _ ih1 ih2 =>
    intro v
    show munit c a b (g1 (g2 v)) = g1 (g2 (munit c a b v))
    rw [ih1, ih2]

/-- Operators generated on disjoint site sets commute. -/
theorem gen_comm {X Y : Site → Prop} (hXY : ∀ s, ¬ (X s ∧ Y s)) {f g : VOp}
    (hf : Gen X f) (hg : Gen Y g) : Comm f g := by
  have gA := gen_additive hg
  induction hf with
  | zero => intro v; exact gA.1.symm
  | unit c a b ha hb => exact munit_comm_gen hXY ha hb hg
  | @add f1 f2 _ _ ih1 ih2 =>
    intro v
    show vadd (f1 (g v)) (f2 (g v)) = g (vadd (f1 v) (f2 v))
    rw [gA.2.1, ih1, ih2]
  | @neg f1 _ ih =>
    intro v
    show vneg (f1 (g v)) = g (vneg (f1 v))
    rw [gA.2.2, ih]
  | @comp f1 f2 _ _ ih1 ih2 =>
    intro v
    show f1 (f2 (g v)) = g (f1 (f2 v))
    rw [ih2, ih1]

theorem gen_mono {X Y : Site → Prop} (h : ∀ s, X s → Y s) {f : VOp} (hf : Gen X f) : Gen Y f := by
  induction hf with
  | zero => exact Gen.zero
  | unit c a b ha hb => exact Gen.unit c a b (h _ ha) (h _ hb)
  | add _ _ ih1 ih2 => exact Gen.add ih1 ih2
  | neg _ ih => exact Gen.neg ih
  | comp _ _ ih1 ih2 => exact Gen.comp ih1 ih2

theorem oBr_disjoint {X Y : Site → Prop} {f g : VOp} (hf : Gen X f) (hg : Gen Y g)
    (h : ∀ s, ¬ (X s ∧ Y s)) : oBr f g = oZero := by
  funext v
  show vadd (f (g v)) (vneg (g (f v))) = vzero
  rw [gen_comm h hf hg v]
  funext σ
  simp only [vadd, vneg, vzero]
  omega

/-- **(d)** The matrix-unit local algebra on value sites. -/
def unitAlg : LocalAlgebra Site VOp where
  zero := oZero
  add := oAdd
  br := oBr
  SuppIn f X := Gen X f
  mono ha h := gen_mono h ha
  zero_supp _ := Gen.zero
  add_supp ha hb := Gen.add ha hb
  br_supp ha hb :=
    Gen.add (Gen.comp (gen_mono (fun _ h => Or.inl h) ha) (gen_mono (fun _ h => Or.inr h) hb))
      (Gen.neg (Gen.comp (gen_mono (fun _ h => Or.inr h) hb) (gen_mono (fun _ h => Or.inl h) ha)))
  br_disjoint ha hb h := oBr_disjoint ha hb h

/-! Swap terms `Σ_{a,b∈W} |b⟩⟨a|_d ⊗ |a⟩⟨b|_e` -/

def swapRow (d e a : Nat) (W : List Nat) (acc : VOp) : VOp :=
  W.foldr (fun b acc' => oAdd (oComp (munit d b a) (munit e a b)) acc') acc

def swapOp (d e : Nat) (W : List Nat) : VOp := W.foldr (fun a acc => swapRow d e a W acc) oZero

theorem swapRow_gen {X : Site → Prop} {d e a : Nat} (W : List Nat)
    (hW : ∀ b, b ∈ W → X (d, b) ∧ X (e, b)) (ha : X (d, a) ∧ X (e, a)) {acc : VOp}
    (hacc : Gen X acc) : Gen X (swapRow d e a W acc) := by
  induction W with
  | nil => exact hacc
  | cons b W ih =>
    have hb := hW b (by simp)
    exact Gen.add (Gen.comp (Gen.unit d b a hb.1 ha.1) (Gen.unit e a b ha.2 hb.2))
      (ih (fun c hc => hW c (by simp [hc])))

theorem swapOp_gen {X : Site → Prop} {d e : Nat} (W : List Nat)
    (hW : ∀ b, b ∈ W → X (d, b) ∧ X (e, b)) : Gen X (swapOp d e W) := by
  have key : ∀ L : List Nat, (∀ a, a ∈ L → X (d, a) ∧ X (e, a)) →
      Gen X (L.foldr (fun a acc => swapRow d e a W acc) oZero) := by
    intro L hL
    induction L with
    | nil => exact Gen.zero
    | cons a L ih =>
      exact swapRow_gen W hW (hL a (by simp)) (ih (fun c hc => hL c (by simp [hc])))
  exact key W hW

/-! The (2,3,5) instance as operators -/

def S23 : VOp := swapOp 2 3 [3, 4]
def S35 : VOp := swapOp 3 5 [5, 6]

theorem W23_ok : ∀ b, b ∈ [3, 4] → Supp rho2 2 3 (2, b) ∧ Supp rho2 2 3 (3, b) := by decide
theorem W35_ok : ∀ b, b ∈ [5, 6] → Supp rho2 3 5 (3, b) ∧ Supp rho2 3 5 (5, b) := by decide

def Hop : List (VOp × (Site → Prop)) := [(S23, Supp rho2 2 3), (S35, Supp rho2 3 5)]

theorem Hop_local : ∀ t, t ∈ Hop → unitAlg.SuppIn t.1 t.2 ∧ IsLocal (adjP rho2 P235) t.2 := by
  intro t ht
  simp only [Hop, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨swapOp_gen _ W23_ok, suppP_local rho2 P235 (2, 3) (by decide)⟩
  · exact ⟨swapOp_gen _ W35_ok, suppP_local rho2 P235 (3, 5) (by decide)⟩

/-- The two swap terms commute (their supports are disjoint), the referee's point. -/
theorem S23_S35_commute : oBr S23 S35 = oZero :=
  oBr_disjoint (swapOp_gen _ W23_ok) (swapOp_gen _ W35_ok) (fun s hs => by
    have a : s.2 ≤ 2 * 2 := (adm2 hs.1.2.1).2
    have b : 5 ≤ s.2 := (adm2 hs.2.2.2).1
    omega)

/-- Port: `|3⟩⟨3|` at depth 2. -/
def port : VOp := munit 2 3 3

theorem port_supp : unitAlg.SuppIn port (start rho2 2) :=
  Gen.unit 2 3 3 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩

/-- **(b), operators.** `k` commutators of the port with `S23 + S35` stay on depths 2 and 3,
with values at most 4. -/
theorem op235 (k : Nat) : unitAlg.SuppIn (adPow unitAlg Hop k port) Inv235 :=
  unitAlg.mono (adPow_supp unitAlg (adjP rho2 P235) Hop Hop_local port (start rho2 2) port_supp k)
    (ball_sub _ _ _ inv235_base inv235_step k)

/-- Hence they commute exactly with every operator generated at depth 5. -/
theorem op235_commutes_depth5 (k : Nat) {g : VOp} (hg : Gen (fun s => s.1 = 5) g) :
    oBr (adPow unitAlg Hop k port) g = oZero :=
  oBr_disjoint (op235 k) hg (fun s hs => by
    rcases hs.1.1 with h | h <;> (have := hs.2; omega))

/-- Not vacuous: `[H, port]` is nonzero (−1 on a test vector at a test configuration). -/
def σt : Cfg := fun i => if i = 2 then 3 else if i = 3 then 4 else 0
def vt : Vec := fun τ => if τ 2 = 4 ∧ τ 3 = 3 then 1 else 0

theorem ad_port_value : ad unitAlg Hop port vt σt = -1 := by decide +kernel

theorem ad_port_nonzero : ad unitAlg Hop port ≠ oZero := by
  intro h
  have e : ad unitAlg Hop port vt σt = oZero vt σt := congrArg (fun f : VOp => f vt σt) h
  rw [ad_port_value] at e
  exact absurd e (by decide)

end ObeliskPairing.ValueSites.ValueSites

