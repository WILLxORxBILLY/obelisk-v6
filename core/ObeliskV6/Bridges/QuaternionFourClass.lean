import ObeliskV6.Bridges.QuaternionClass
import ObeliskV6.Cited.PointedMorita

/-!
# Join: a 3+1D twist that no abelian probe sees, on `Q₈ × ℤ/2`

Lean core only. Joins `Bridges.QuaternionClass` (the class `x ∪ x ∪ y` on `Q₈`, the spin lift of
the cone's two reflections) to `Cited.PointedMorita` (Décoppet: when `2Vect^π_G` is Morita
equivalent to `2Vect_G`).

**The setting.** A `2+1`-dimensional boundary with a finite symmetry `G` has its anomaly in
`H⁴(G; U(1))`. Its fusion 2-category of symmetry defects is `2Vect^ω_G`, and the `3+1`-dimensional
SymTFT is the Drinfeld centre of `2Vect^ω_G`. `Q₈` alone has no such twist
(`H⁴(Q₈; U(1)) ≅ H⁵(Q₈; ℤ) = 0`, the cohomology of `Q₈` being `4`-periodic with `H^odd = 0`).
**The stated choice** of this join: one more `ℤ/2` factor, `G = Q₈ × ℤ/2`. `G` is `Fin 16`, with
`8a + q` standing for `(q, a)` and `q` in the encoding of `QuaternionClass`. `a` is the
projection to `ℤ/2`.

**The class.** `ω = om / 2` with `om = x ∪ x ∪ y ∪ a`, a `4`-cocycle mod `2` (`om_cocycle`, from
`QuaternionClass.c3_cocycle` and `a` a homomorphism).

**It is not zero** (`not_coboundary`). `C4 = cross cyc` is the shuffle product of the `3`-cycle
`QuaternionClass.cyc` with the circle `[t]` of the `ℤ/2` factor: a closed integral `4`-cycle of
`44` terms (`C4_closed`), on which `ω` pairs to `−3/2` (`C4_pairing`). It is the fundamental class
of `(S³/Q₈) × S¹` with holonomy `t` around `S¹`, so the Dijkgraaf–Witten weight there is `−1`.

**Every abelian probe misses it** (`abelian_blind`). Every pairwise-commuting triple lies in
`⟨i⟩ × ℤ/2`, `⟨j⟩ × ℤ/2` or `⟨k⟩ × ℤ/2` (`commuting_triples`), so every abelian subset lies in one of
them (`QuaternionClass.in_one_of_three`). On the first two `om` vanishes as a cochain; on the
third `om = δ(s ∪ x ∪ a)` mod `2`, `s` the sign bit (`restrict_i/j/k`). So `ω` restricted to any
abelian subgroup is a coboundary in `ℚ/ℤ`.

**Matched controls.** The class `x ∪ a ∪ a ∪ a` (`xa3`) is detected by an abelian probe: the
`32`-term cycle `Pi = [i] × L3` (`L3` the `ℤ/2` circle cubed, made closed with degenerate terms) lies
in `⟨i⟩ × ℤ/2` and pairs with `xa3 / 2` to `1/2` (`control_detected`). `ω` pairs to `0` with it.
The same for `y ∪ a ∪ a ∪ a` and `Pj = [j] × L3`. The `3 × 3` pairing matrix of
`ω, xa3/2, ya3/2` with `C4, Pi, Pj` is `½ · I` (`pairing_matrix`): the three classes are
independent. By the Künneth formula `H⁴(G; U(1)) ≅ H⁵(G; ℤ) ≅ Tor(H⁴(Q₈), H²(ℤ/2)) ⊕
Tor(H²(Q₈), H⁴(ℤ/2)) ≅ (ℤ/2)³` (in prose, not used in a proof), so they generate it, and the
classes that vanish on every abelian subgroup are exactly `0` and `ω`.

**The fusion 2-categories** (`invisible_twist`). Under Décoppet's criterion, quoted in
`Cited.PointedMorita`, `2Vect^ω_G` is not Morita equivalent to `2Vect_G`, while for every abelian
subgroup `A`, `2Vect^{ω|A}_A` is Morita equivalent to `2Vect_A`. The two have different symmetry
defects and different anomalies, yet every abelian sub-sandwich of the two is the same.
Their Drinfeld centres, the two `3+1`D SymTFTs, are expected to differ (Décoppet, Rem. 5.3.5,
a conjecture); that is not stated here.

Known: the subgroup of `Hⁿ(G; U(1))` killed by every abelian subgroup is Moravec's `Xⁿ(G)`
(arXiv:2512.17068), computed in GAP/HAP by `Bogomology`; in degree `2` it is the Bogomolov
multiplier, first nonzero at order `64`. This module gives an explicit witness in degree `4` at
order `16`. Exact computation with the null controls: `research/abelian-blind-twist/q8xz2.py`.
-/
namespace ObeliskV6.Bridges.QuaternionFourClass

open ObeliskV6.Cited.PointedMorita
open ObeliskV6.Bridges.QuaternionClass (pair3)

/-! ## Pairing a 4-cochain with a 4-chain -/

section Generic4

variable {n : Nat}

/-- The pairing of a 4-cochain with an integral 4-chain. -/
def pair4 (f : Fin n → Fin n → Fin n → Fin n → Rat)
    (c : List (Int × Fin n × Fin n × Fin n × Fin n)) : Rat :=
  (c.map fun t => (t.1 : Rat) * f t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum

/-- The bar boundary of a 4-chain, trivial action. -/
def bd4 (mul : Fin n → Fin n → Fin n) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) :
    List (Int × Fin n × Fin n × Fin n) :=
  c.flatMap fun t =>
    [(t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2), (-t.1, mul t.2.1 t.2.2.1, t.2.2.2.1, t.2.2.2.2),
     (t.1, t.2.1, mul t.2.2.1 t.2.2.2.1, t.2.2.2.2),
     (-t.1, t.2.1, t.2.2.1, mul t.2.2.2.1 t.2.2.2.2), (t.1, t.2.1, t.2.2.1, t.2.2.2.1)]

theorem pair_delta4 (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Fin n → Rat)
    (c : List (Int × Fin n × Fin n × Fin n × Fin n)) :
    pair4 (cob3 mul η) c = pair3 η (bd4 mul c) := by
  induction c with
  | nil => simp [pair4, pair3, bd4]
  | cons t c ih =>
    simp only [pair4, pair3, bd4, List.flatMap_cons, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, List.map_nil, List.sum_nil] at ih ⊢
    rw [← ih]
    simp only [cob3]
    push_cast
    grind

theorem pair3_perm (η : Fin n → Fin n → Fin n → Rat) {d e : List (Int × Fin n × Fin n × Fin n)}
    (h : d.Perm e) : pair3 η d = pair3 η e := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [pair3, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap a b l => simp only [pair3, List.map_cons, List.sum_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Negate the coefficient of a 3-chain term. -/
def negc3 (t : Int × Fin n × Fin n × Fin n) : Int × Fin n × Fin n × Fin n := (-t.1, t.2)

theorem pair3_cancel (η : Fin n → Fin n → Fin n → Rat) (L : List (Int × Fin n × Fin n × Fin n)) :
    pair3 η (L ++ L.map negc3) = 0 := by
  have h : ∀ L : List (Int × Fin n × Fin n × Fin n), pair3 η (L.map negc3) = - pair3 η L := by
    intro L
    induction L with
    | nil => simp [pair3]
    | cons t L ih =>
      simp only [pair3, List.map_cons, List.sum_cons, negc3] at ih ⊢
      rw [ih]; push_cast; grind
  have e : pair3 η (L ++ L.map negc3) = pair3 η L + pair3 η (L.map negc3) := by
    simp [pair3, List.map_append, List.sum_append]
  rw [e, h L]; grind

/-- The positive half of a 3-chain. -/
def posPart3 (d : List (Int × Fin n × Fin n × Fin n)) : List (Int × Fin n × Fin n × Fin n) :=
  d.filter (fun t => decide (0 < t.1))

/-- A 4-chain is closed: its boundary cancels in pairs. -/
def Closed4 (mul : Fin n → Fin n → Fin n) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) :
    Prop :=
  (bd4 mul c).Perm (posPart3 (bd4 mul c) ++ (posPart3 (bd4 mul c)).map negc3)

/-- Every term of a 4-chain lies in `A`. -/
def SupportedIn (A : Fin n → Bool) (c : List (Int × Fin n × Fin n × Fin n × Fin n)) : Prop :=
  ∀ t ∈ c, A t.2.1 = true ∧ A t.2.2.1 = true ∧ A t.2.2.2.1 = true ∧ A t.2.2.2.2 = true

theorem pair4_int_on (A : Fin n → Bool) (f g : Fin n → Fin n → Fin n → Fin n → Rat)
    (c : List (Int × Fin n × Fin n × Fin n × Fin n)) (hc : SupportedIn A c)
    (h : ∀ a b d e : Fin n, A a = true → A b = true → A d = true → A e = true →
      ∃ m : Int, f a b d e - g a b d e = m) :
    ∃ M : Int, pair4 f c - pair4 g c = M := by
  induction c with
  | nil => exact ⟨0, by simp [pair4]; grind⟩
  | cons t c ih =>
    have ht := hc t (List.mem_cons_self ..)
    obtain ⟨M, hM⟩ := ih (fun s hs => hc s (List.mem_cons_of_mem _ hs))
    obtain ⟨m, hm⟩ := h t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    refine ⟨t.1 * m + M, ?_⟩
    simp only [pair4, List.map_cons, List.sum_cons] at hM ⊢
    push_cast
    rw [← hm, ← hM]
    grind

/-- On a closed chain supported in `A`, a class trivial on `A` pairs to an integer. -/
theorem pair_integral (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
    (f : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n))
    (hcl : Closed4 mul c) (hs : SupportedIn A c) (ht : TrivialOn mul A f) :
    ∃ M : Int, pair4 f c = M := by
  obtain ⟨η, hη⟩ := ht
  obtain ⟨M, hM⟩ := pair4_int_on A f (cob3 mul η) c hs hη
  rw [pair_delta4, pair3_perm η hcl, pair3_cancel] at hM
  exact ⟨M, by grind⟩

/-- A closed chain in `A` on which `f` pairs to a non-integer: `f` is not trivial on `A`. -/
theorem not_trivial_of (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool)
    (f : Fin n → Fin n → Fin n → Fin n → Rat) (c : List (Int × Fin n × Fin n × Fin n × Fin n))
    (hcl : Closed4 mul c) (hs : SupportedIn A c) (hodd : ∀ M : Int, pair4 f c ≠ M) :
    ¬ TrivialOn mul A f := fun ht => by
  obtain ⟨M, hM⟩ := pair_integral mul A f c hcl hs ht
  exact hodd M hM

/-- The `ℚ/ℤ`-valued cochain `c / 2` of a `ℤ/2`-valued one. -/
def half4 (c : Fin n → Fin n → Fin n → Fin n → Nat) (g h k l : Fin n) : Rat :=
  (c g h k l : Rat) / 2

/-- A `ℤ/2`-valued 3-cochain `e` trivializes `c` mod `2` on the quadruples of `M`. -/
def halfTriv (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Fin n → Fin n → Nat)
    (M : Fin n → Bool) (e : Fin n → Fin n → Fin n → Nat) : Bool :=
  let L := (List.finRange n).filter M
  L.all fun g => L.all fun h => L.all fun k => L.all fun l =>
    (c g h k l + e h k l + e (mul g h) k l + e g (mul h k) l + e g h (mul k l) + e g h k) % 2
      == 0

theorem lift_half (c e1 e2 e3 e4 e5 : Nat) (h : (c + e1 + e2 + e3 + e4 + e5) % 2 = 0) :
    ∃ m : Int, (c : Rat) / 2 - ((e1 : Rat) / 2 - (e2 : Rat) / 2 + (e3 : Rat) / 2 - (e4 : Rat) / 2
      + (e5 : Rat) / 2) = m := by
  obtain ⟨q, hq⟩ : ∃ q : Int, (c : Int) - e1 + e2 - e3 + e4 - e5 = 2 * q :=
    ⟨((c + e1 + e2 + e3 + e4 + e5) / 2 : Nat) - e1 - e3 - e5, by omega⟩
  refine ⟨q, ?_⟩
  have hq' := congrArg (fun z : Int => (z : Rat)) hq
  push_cast at hq'
  grind

/-- If `M` is trivialized mod `2`, `c / 2` is trivial in `ℚ/ℤ` on every subset `A ⊆ M`. -/
theorem trivial_of_halfTriv (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Fin n → Fin n → Nat)
    (M A : Fin n → Bool) (e : Fin n → Fin n → Fin n → Nat)
    (hA : ∀ a, A a = true → M a = true) (ht : halfTriv mul c M e = true) :
    TrivialOn mul A (half4 c) := by
  refine ⟨fun a b d => (e a b d : Rat) / 2, fun g h k l hg hh hk hl => ?_⟩
  simp only [halfTriv, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
    beq_iff_eq] at ht
  have h' := ht g (hA g hg) h (hA h hh) k (hA k hk) l (hA l hl)
  simpa [half4, cob3] using lift_half _ _ _ _ _ _ h'

end Generic4

/-! ## `G = Q₈ × ℤ/2` -/

/-- `Q₈ × ℤ/2` as `Fin 16`: `8a + q` is `(q, a)`. -/
abbrev G := Fin 16

/-- The `Q₈` coordinate. -/
def pq (g : G) : QuaternionClass.Q := ⟨g.val % 8, Nat.mod_lt _ (by decide)⟩

/-- The `ℤ/2` coordinate `a`. -/
def aa (g : G) : Nat := g.val / 8

/-- The product of `Q₈ × ℤ/2`. -/
def gmul (g h : G) : G :=
  ⟨8 * ((g.val / 8 + h.val / 8) % 2) + (QuaternionClass.mul (pq g) (pq h)).val, by
    have h1 := (QuaternionClass.mul (pq g) (pq h)).isLt
    have h2 : (g.val / 8 + h.val / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega⟩

theorem gmul_assoc : ∀ a b c : G, gmul (gmul a b) c = gmul a (gmul b c) := by decide +kernel

theorem pq_hom : ∀ g h : G, pq (gmul g h) = QuaternionClass.mul (pq g) (pq h) := by decide

theorem aa_hom : ∀ g h : G, aa (gmul g h) = (aa g + aa h) % 2 := by decide

theorem aa_le : ∀ g : G, aa g ≤ 1 := by decide

/-- `x ∪ x ∪ y ∪ a`, valued in `ℤ/2`. -/
def om (g h k l : G) : Nat := QuaternionClass.c3 (pq g) (pq h) (pq k) * aa l

/-- The cocycle condition for `om`, mod `2`. -/
theorem om_cocycle (g h k l m : G) :
    (om h k l m + om (gmul g h) k l m + om g (gmul h k) l m + om g h (gmul k l) m +
      om g h k (gmul l m) + om g h k l) % 2 = 0 := by
  have hc := QuaternionClass.c3_cocycle (pq g) (pq h) (pq k) (pq l)
  simp only [om, pq_hom, aa_hom]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (aa_le l) with hl | hl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (aa_le m) with hm | hm <;>
  · simp only [hl, hm] at hc ⊢
    omega

/-! ## Not a coboundary: the cycle `cyc × [t]` -/

/-- `Q₈` inside `G`. -/
def ι (q : QuaternionClass.Q) : G := ⟨q.val, by omega⟩

/-- The generator `t` of the `ℤ/2` factor. -/
def tt : G := 8

/-- The shuffle product of a 3-chain of `Q₈` with the circle `[t]`. -/
def cross (c : List (Int × QuaternionClass.Q × QuaternionClass.Q × QuaternionClass.Q)) :
    List (Int × G × G × G × G) :=
  c.flatMap fun s =>
    let g := ι s.2.1; let h := ι s.2.2.1; let k := ι s.2.2.2
    [(-s.1, tt, g, h, k), (s.1, g, tt, h, k), (-s.1, g, h, tt, k), (s.1, g, h, k, tt)]

/-- `C4 = cyc × [t]`: the fundamental class of `(S³/Q₈) × S¹`. -/
def C4 : List (Int × G × G × G × G) := cross QuaternionClass.cyc

theorem C4_length : C4.length = 44 := by decide

theorem C4_closed : Closed4 gmul C4 := by
  unfold Closed4; decide +kernel

theorem C4_pairing : pair4 (half4 om) C4 = -3 / 2 := by decide +kernel

/-- Everything. -/
def univ : G → Bool := fun _ => true

/-- **`[ω] ≠ 0` in `H⁴(Q₈ × ℤ/2; ℚ/ℤ)`.** -/
theorem not_coboundary : ¬ TrivialOn gmul univ (half4 om) :=
  not_trivial_of gmul univ (half4 om) C4 C4_closed (fun _ _ => by simp [univ])
    fun M hM => by
      rw [C4_pairing] at hM
      have h2 : ((-3 : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast; grind
      have := Rat.intCast_inj.mp h2
      omega

/-! ## Every abelian subgroup misses it -/

/-- `⟨i⟩ × ℤ/2`, `⟨j⟩ × ℤ/2`, `⟨k⟩ × ℤ/2`. -/
def Mi (g : G) : Bool := QuaternionClass.ci (pq g)
def Mj (g : G) : Bool := QuaternionClass.cj (pq g)
def Mk (g : G) : Bool := QuaternionClass.ck (pq g)

theorem commuting_triples : ∀ g h k : G, gmul g h = gmul h g → gmul h k = gmul k h →
    gmul g k = gmul k g → (Mi g && Mi h && Mi k) = true ∨ (Mj g && Mj h && Mj k) = true ∨
      (Mk g && Mk h && Mk k) = true := by
  decide +kernel

/-- On `⟨k⟩ × ℤ/2`: `s ∪ x ∪ a`, `s` the sign bit. -/
def ek (g h k : G) : Nat := (pq g).val / 4 * QuaternionClass.x (pq h) * aa k

theorem restrict_i : halfTriv gmul om Mi (fun _ _ _ => 0) = true := by decide +kernel
theorem restrict_j : halfTriv gmul om Mj (fun _ _ _ => 0) = true := by decide +kernel
theorem restrict_k : halfTriv gmul om Mk ek = true := by decide +kernel

/-- **On every abelian subset of `Q₈ × ℤ/2`, `ω` is a coboundary in `ℚ/ℤ`.** -/
theorem abelian_blind (A : G → Bool) (hA : ∀ a b, A a = true → A b = true → gmul a b = gmul b a) :
    TrivialOn gmul A (half4 om) := by
  rcases QuaternionClass.in_one_of_three gmul Mi Mj Mk A commuting_triples hA with h | h | h
  · exact trivial_of_halfTriv gmul om Mi A _ h restrict_i
  · exact trivial_of_halfTriv gmul om Mj A _ h restrict_j
  · exact trivial_of_halfTriv gmul om Mk A ek h restrict_k

/-! ## Matched controls: classes an abelian probe detects -/

/-- `x ∪ a ∪ a ∪ a` and `y ∪ a ∪ a ∪ a`. -/
def xa3 (g h k l : G) : Nat := QuaternionClass.x (pq g) * aa h * aa k * aa l
def ya3 (g h k l : G) : Nat := QuaternionClass.y (pq g) * aa h * aa k * aa l

/-- The circle of the `ℤ/2` factor cubed, `[t|t|t]`, made closed with degenerate terms. -/
def L3 : List (Int × G × G × G) :=
  [(1, 8, 8, 8), (-1, 0, 8, 8), (-1, 8, 0, 8), (-1, 8, 8, 0), (1, 0, 0, 8), (-1, 0, 8, 0),
   (1, 8, 0, 0), (-1, 0, 0, 0)]

/-- The shuffle product of the circle `[g]` with a 3-chain of the `ℤ/2` factor. -/
def crossL (g : G) (c : List (Int × G × G × G)) : List (Int × G × G × G × G) :=
  c.flatMap fun s =>
    [(s.1, g, s.2.1, s.2.2.1, s.2.2.2), (-s.1, s.2.1, g, s.2.2.1, s.2.2.2),
     (s.1, s.2.1, s.2.2.1, g, s.2.2.2), (-s.1, s.2.1, s.2.2.1, s.2.2.2, g)]

/-- The abelian probes `[i] × L3 ⊂ ⟨i⟩ × ℤ/2` and `[j] × L3 ⊂ ⟨j⟩ × ℤ/2`. -/
def Pi : List (Int × G × G × G × G) := crossL 1 L3
def Pj : List (Int × G × G × G × G) := crossL 2 L3

theorem Pi_closed : Closed4 gmul Pi := by unfold Closed4; decide +kernel
theorem Pj_closed : Closed4 gmul Pj := by unfold Closed4; decide +kernel

theorem Pi_supported : SupportedIn Mi Pi := by unfold SupportedIn; decide
theorem Pj_supported : SupportedIn Mj Pj := by unfold SupportedIn; decide

/-- The pairing matrix of `ω, xa3/2, ya3/2` with `C4, Pi, Pj` is `½ · I`. -/
theorem pairing_matrix :
    (pair4 (half4 om) C4, pair4 (half4 om) Pi, pair4 (half4 om) Pj) = (-3 / 2, 0, 0) ∧
    (pair4 (half4 xa3) C4, pair4 (half4 xa3) Pi, pair4 (half4 xa3) Pj) = (0, 1 / 2, 0) ∧
    (pair4 (half4 ya3) C4, pair4 (half4 ya3) Pi, pair4 (half4 ya3) Pj) = (0, 0, 1 / 2) := by
  decide +kernel

/-- **Control: the abelian probe `Pi` detects `xa3 / 2` on `⟨i⟩ × ℤ/2`.** -/
theorem control_detected : ¬ TrivialOn gmul Mi (half4 xa3) :=
  not_trivial_of gmul Mi (half4 xa3) Pi Pi_closed Pi_supported fun M hM => by
    have h := pairing_matrix.2.1
    simp only [Prod.mk.injEq] at h
    rw [h.2.1] at hM
    have h2 : ((1 : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast; grind
    have := Rat.intCast_inj.mp h2
    omega

/-! ## The fusion 2-categories -/

/-- **Under Décoppet's criterion: `2Vect^ω_{Q₈×ℤ/2}` is not Morita equivalent to
`2Vect_{Q₈×ℤ/2}`, while on every abelian subgroup `A`, `2Vect^{ω|A}_A` is Morita equivalent to
`2Vect_A`.** `morita A π` reads: `2Vect^{π|A}_A` is Morita equivalent to `2Vect_A`. -/
theorem invisible_twist (morita : (G → Bool) → (G → G → G → G → Rat) → Prop)
    (hD : ∀ A, PointedMoritaCriterion gmul A (morita A)) :
    ¬ morita univ (half4 om) ∧
      ∀ A : G → Bool, (∀ a b, A a = true → A b = true → gmul a b = gmul b a) →
        morita A (half4 om) :=
  ⟨fun h => not_coboundary ((hD univ _).mp h),
   fun A hA => (hD A _).mpr (abelian_blind A hA)⟩

end ObeliskV6.Bridges.QuaternionFourClass
