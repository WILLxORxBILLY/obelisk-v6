import ObeliskV6.Bridges.LadderFive

/-!
# Join: the degree-6 class of three anticommuting generators, as an explicit cocycle

Lean core only. Continues `Bridges.LadderThree`. On `(ℤ/2)³`, the group of words in three
generators, a class over `ℚ/ℤ` that vanishes on every proper subgroup first occurs in degree 6
(`research/essential-classes/`). Here it is, written out, with both halves of that statement
kernel-checked.

**The cocycle.** Write a word as three bits `x = (x₁, x₂, x₃)` (`K`, `bit`). The mod-2 cochain
`y(a, b, c, d, e, f) = Σ_σ a_{σ1} · b_{σ2} c_{σ2} · d_{σ3} e_{σ3} f_{σ3}` mod 2, summed over the six
permutations `σ` of `{1, 2, 3}` (`yB`), is the cup product `Σ_σ x_{σ1} x_{σ2}² x_{σ3}³`, the
determinant of the rows `x, x², x³`. Its lift `ỹ ∈ {0, 1}` (`yI`) gives the cochain `ỹ/2` over
`ℚ/ℤ`. Where it comes from: `Sq¹` is a derivation with `Sq¹x = x²`, so
`Sq¹ det[x; x²; x³] = det[x; x²; x⁴]`, the product of the seven nonzero linear forms; that is the
class the Bockstein of `ỹ/2` carries.
* **A cocycle** (`cocycle`): `δỹ ≡ 0 mod 2` on all of `(ℤ/2)³`, so `δ(ỹ/2)` is integral. Each
  term is a cup product of six 1-cocycles (`term_cocycle`), and `δ` is additive over `xor`
  (`dB_xor`), so any such sum is a cocycle (`ySum_cocycle`).
* **Not a coboundary over `ℚ/ℤ`** (`not_coboundary`). The detector of `LadderThree`, one degree up:
  if `ỹ/2 = δβ + m`, then over a list `z` of 7-tuples whose faces each occur an even number of
  times `Σ_z δỹ ≡ 0 mod 4`. The list here (`zCycle`, 351 tuples, given by their base-8 keys) has
  `Σ_z δỹ ≡ 2 mod 4`. It is the shuffle product of the generators' chains `[γ₁]`, `[γ₂|γ₂]`,
  `[γ₃|γ₃|γ₃|γ₃]` (105 tuples), closed up by degenerate tuples into an honest mod-2 cycle. The
  even-face count is checked as one xor of powers of two (`oddMask`, `count_even_of_oddMask`).
* **Zero on every proper subgroup** (`vanishes_on_proper`). A proper subgroup lies in the kernel
  of a nonzero form `l`, and is the image of `j(p, q) = p·u + q·w` (`jmap`) for `u, w ∈ ker l`.
  On each of the seven kernels, with a chosen basis (`basis`), `ỹ` pulled back is
  `δ(β/4)` up to integers: for six of them `ỹ` is already zero there (two generators equal, or
  one zero, so the terms cancel in pairs or vanish), and on the even words `ker(x₁ + x₂ + x₃)` the
  primitive is `β = c₁ + 2κ` (`beta4`), with `c₁ = ω ⌣ Sq¹ω` the degree-5 class of
  `Bridges.LadderFive` and `κ` a mod-2 4-cochain correction (70 tuples, `kMask`). So on the even
  Klein subgroup the degree-6 class is the Bockstein of `LadderFive`'s `c₁`. Any other `u, w` in the
  same kernel factor through the chosen basis by a homomorphism `φ` of `ℤ/2 × ℤ/2` (`phi`), and
  the primitive pulls back along it (`pull`).

So the class `ỹ/2 ∈ H⁶((ℤ/2)³; ℚ/ℤ)` is nonzero and seen by no proper subgroup: it is seen only by
all three generators together.
-/

namespace ObeliskV6.Bridges.LadderSix

open ObeliskV6.Cocycles.Z2xZ2

/-! ## Words in three generators -/

/-- A word: three bits. -/
abbrev K := Bool × Bool × Bool

def kadd (x y : K) : K := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

def kzero : K := (false, false, false)

/-- Coordinate `i` of a word. -/
def bit (i : Fin 3) (x : K) : Bool :=
  if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2

theorem bit_add (i : Fin 3) (x y : K) : bit i (kadd x y) = xor (bit i x) (bit i y) := by
  simp only [bit, kadd]; split <;> (try split) <;> rfl

theorem kadd_assoc (x y w : K) : kadd (kadd x y) w = kadd x (kadd y w) := by
  simp [kadd]

/-! ## The cocycle -/

/-- The cup monomial `x_i ⌣ x_j ⌣ x_j ⌣ x_k ⌣ x_k ⌣ x_k`, mod 2. -/
def term (i j k : Fin 3) (a b c d e f : K) : Bool :=
  bit i a && bit j b && bit j c && bit k d && bit k e && bit k f

/-- A sum of such monomials, mod 2. -/
def ySum : List (Fin 3 × Fin 3 × Fin 3) → K → K → K → K → K → K → Bool
  | [], _, _, _, _, _, _ => false
  | (i, j, k) :: r, a, b, c, d, e, f => xor (term i j k a b c d e f) (ySum r a b c d e f)

/-- The six permutations of `{1, 2, 3}`. -/
def perms : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- **The degree-6 cocycle mod 2**: `det[x; x²; x³]`. -/
def yB : K → K → K → K → K → K → Bool := ySum perms

/-- Its lift `ỹ ∈ {0, 1}`. -/
def yI (a b c d e f : K) : Int := v (yB a b c d e f)

/-- `δ` mod 2, on 6-cochains. -/
def dB (F : K → K → K → K → K → K → Bool) (a b c d e f g : K) : Bool :=
  xor (F b c d e f g) (xor (F (kadd a b) c d e f g) (xor (F a (kadd b c) d e f g)
    (xor (F a b (kadd c d) e f g) (xor (F a b c (kadd d e) f g) (xor (F a b c d (kadd e f) g)
      (xor (F a b c d e (kadd f g)) (F a b c d e f)))))))

theorem dB_xor (F H : K → K → K → K → K → K → Bool) (a b c d e f g : K) :
    dB (fun a b c d e f => xor (F a b c d e f) (H a b c d e f)) a b c d e f g =
      xor (dB F a b c d e f g) (dB H a b c d e f g) := by
  simp only [dB]
  generalize F b c d e f g = x1; generalize F (kadd a b) c d e f g = x2
  generalize F a (kadd b c) d e f g = x3; generalize F a b (kadd c d) e f g = x4
  generalize F a b c (kadd d e) f g = x5; generalize F a b c d (kadd e f) g = x6
  generalize F a b c d e (kadd f g) = x7; generalize F a b c d e f = x8
  generalize H b c d e f g = y1; generalize H (kadd a b) c d e f g = y2
  generalize H a (kadd b c) d e f g = y3; generalize H a b (kadd c d) e f g = y4
  generalize H a b c (kadd d e) f g = y5; generalize H a b c d (kadd e f) g = y6
  generalize H a b c d e (kadd f g) = y7; generalize H a b c d e f = y8
  revert x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8; decide +kernel

/-- **A cup product of six 1-cocycles is a cocycle.** -/
theorem term_cocycle (i j k : Fin 3) (a b c d e f g : K) :
    dB (term i j k) a b c d e f g = false := by
  simp only [dB, term, bit_add]
  generalize bit i a = p1; generalize bit i b = p2; generalize bit j b = p3
  generalize bit j c = p4; generalize bit j d = p5; generalize bit k d = p6
  generalize bit k e = p7; generalize bit k f = p8; generalize bit k g = p9
  revert p1 p2 p3 p4 p5 p6 p7 p8 p9; decide

theorem ySum_cocycle (L : List (Fin 3 × Fin 3 × Fin 3)) (a b c d e f g : K) :
    dB (ySum L) a b c d e f g = false := by
  induction L with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨i, j, k⟩ := p
    have e : ySum ((i, j, k) :: r) =
        fun a b c d e f => xor (term i j k a b c d e f) (ySum r a b c d e f) := rfl
    rw [e, dB_xor, term_cocycle, ih]; rfl

/-- `δ` over the integers, on 6-cochains. -/
def d7 (F : K → K → K → K → K → K → Int) (a b c d e f g : K) : Int :=
  F b c d e f g - F (kadd a b) c d e f g + F a (kadd b c) d e f g - F a b (kadd c d) e f g
    + F a b c (kadd d e) f g - F a b c d (kadd e f) g + F a b c d e (kadd f g) - F a b c d e f

theorem v_alt (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    (v b1 - v b2 + v b3 - v b4 + v b5 - v b6 + v b7 - v b8) % 2 =
      v (xor b1 (xor b2 (xor b3 (xor b4 (xor b5 (xor b6 (xor b7 b8))))))) := by
  revert b1 b2 b3 b4 b5 b6 b7 b8; decide

/-- **`ỹ/2` is a cocycle over `ℚ/ℤ`**: `δỹ` is even. -/
theorem cocycle (a b c d e f g : K) : d7 yI a b c d e f g % 2 = 0 := by
  simp only [d7, yI]
  rw [v_alt]
  have h := ySum_cocycle perms a b c d e f g
  simp only [dB] at h
  simp only [yB, h]; rfl

/-! ## The detector, on `(ℤ/2)³` -/

abbrev T7 := K × K × K × K × K × K × K

/-- `δ` of a 5-cochain over `ℚ`. -/
def cob6K (β : K → K → K → K → K → Rat) (a b c d e f : K) : Rat :=
  β b c d e f - β (kadd a b) c d e f + β a (kadd b c) d e f - β a b (kadd c d) e f
    + β a b c (kadd d e) f - β a b c d (kadd e f) + β a b c d e

/-- `δ` over `ℚ`, on 6-cochains. -/
def d7Q (F : K → K → K → K → K → K → Rat) (a b c d e f g : K) : Rat :=
  F b c d e f g - F (kadd a b) c d e f g + F a (kadd b c) d e f g - F a b (kadd c d) e f g
    + F a b c (kadd d e) f g - F a b c d (kadd e f) g + F a b c d e (kadd f g) - F a b c d e f

/-- **`δδ = 0`.** -/
theorem dd_zero (β : K → K → K → K → K → Rat) (a b c d e f g : K) :
    d7Q (cob6K β) a b c d e f g = 0 := by
  simp only [d7Q, cob6K, kadd_assoc]
  grind

/-- The seven faces of a 7-tuple. -/
def faces7 (x : T7) : List (K × K × K × K × K × K) :=
  let (a, b, c, d, e, f, g) := x
  [(b, c, d, e, f, g), (kadd a b, c, d, e, f, g), (a, kadd b c, d, e, f, g),
    (a, b, kadd c d, e, f, g), (a, b, c, kadd d e, f, g), (a, b, c, d, kadd e f, g),
    (a, b, c, d, e, kadd f g), (a, b, c, d, e, f)]

/-! ### Keys: a 6-tuple of words as one number in base 8 -/

def kcode (x : K) : Nat :=
  (if x.1 then 1 else 0) + (if x.2.1 then 2 else 0) + (if x.2.2 then 4 else 0)

def kdec (n : Nat) : K := (n.testBit 0, n.testBit 1, n.testBit 2)

theorem kcode_lt (x : K) : kcode x < 8 := by
  obtain ⟨p, q, r⟩ := x; cases p <;> cases q <;> cases r <;> decide

theorem kdec_kcode (x : K) : kdec (kcode x) = x := by
  obtain ⟨p, q, r⟩ := x; cases p <;> cases q <;> cases r <;> rfl

def key6 (t : K × K × K × K × K × K) : Nat :=
  let (a, b, c, d, e, f) := t
  kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f))))

def dec6 (n : Nat) : K × K × K × K × K × K :=
  (kdec (n % 8), kdec (n / 8 % 8), kdec (n / 64 % 8), kdec (n / 512 % 8), kdec (n / 4096 % 8),
    kdec (n / 32768 % 8))

theorem dec6_key6 (t : K × K × K × K × K × K) : dec6 (key6 t) = t := by
  obtain ⟨a, b, c, d, e, f⟩ := t
  have ha := kcode_lt a; have hb := kcode_lt b; have hc := kcode_lt c
  have hd := kcode_lt d; have he := kcode_lt e; have hf := kcode_lt f
  simp only [dec6, key6]
  have h1 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      % 8 = kcode a := by omega
  have h2 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      / 8 % 8 = kcode b := by omega
  have h3 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      / 64 % 8 = kcode c := by omega
  have h4 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      / 512 % 8 = kcode d := by omega
  have h5 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      / 4096 % 8 = kcode e := by omega
  have h6 : (kcode a + 8 * (kcode b + 8 * (kcode c + 8 * (kcode d + 8 * (kcode e + 8 * kcode f)))))
      / 32768 % 8 = kcode f := by omega
  rw [h1, h2, h3, h4, h5, h6]
  simp only [kdec_kcode]

/-- A 7-tuple from its base-8 key. -/
def dec7 (n : Nat) : T7 :=
  (kdec (n % 8), kdec (n / 8 % 8), kdec (n / 64 % 8), kdec (n / 512 % 8), kdec (n / 4096 % 8),
    kdec (n / 32768 % 8), kdec (n / 262144 % 8))

/-! ### Even faces, as one xor -/

/-- The xor of `2^k` over the keys: bit `k` is set when `k` occurs an odd number of times. -/
def oddMask (L : List Nat) : Nat := L.foldl (fun acc n => acc ^^^ 2 ^ n) 0

theorem foldl_testBit (L : List Nat) (acc k : Nat) :
    (L.foldl (fun acc n => acc ^^^ 2 ^ n) acc).testBit k =
      xor (acc.testBit k) (L.count k % 2 == 1) := by
  induction L generalizing acc with
  | nil => simp
  | cons n rest ih =>
    rw [List.foldl_cons, ih, Nat.testBit_xor, Nat.testBit_two_pow, List.count_cons]
    by_cases h : n = k
    · subst h
      rcases Nat.mod_two_eq_zero_or_one (rest.count n) with h2 | h2 <;>
        simp [h2, Nat.add_mod]
    · simp [h]

theorem count_even_of_oddMask (L : List Nat) (h : oddMask L = 0) (k : Nat) :
    L.count k % 2 = 0 := by
  have := foldl_testBit L 0 k
  simp only [oddMask] at h
  rw [h] at this
  simp only [Nat.zero_testBit, Bool.false_xor] at this
  rcases Nat.mod_two_eq_zero_or_one (L.count k) with h2 | h2
  · exact h2
  · rw [h2] at this; simp at this

theorem sum_erase (g : Nat → Int) (L : List Nat) (t : Nat) (h : t ∈ L) :
    (L.map g).sum = g t + ((L.erase t).map g).sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = t
    · subst hx; simp
    · have ht : t ∈ xs := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hx
        · exact e
      rw [List.erase_cons_tail (by simpa using hx)]
      simp only [List.map_cons, List.sum_cons]
      rw [ih ht]; omega

/-- A list in which every element occurs an even number of times has even sum. -/
theorem sum_even (F : List Nat) (g : Nat → Int) (h : ∀ t ∈ F, F.count t % 2 = 0) :
    (F.map g).sum % 2 = 0 := by
  suffices H : ∀ k, ∀ F : List Nat, F.length ≤ k → (∀ t ∈ F, F.count t % 2 = 0) →
      (F.map g).sum % 2 = 0 from H _ F (Nat.le_refl _) h
  intro k
  induction k with
  | zero => intro F hl _; cases F with
    | nil => simp
    | cons _ _ => simp at hl
  | succ k ih =>
    intro F hl h
    match F, h, hl with
    | [], _, _ => simp
    | t :: rest, h, hl =>
      have ht := h t (by simp)
      have hmem : t ∈ rest := by
        rw [List.count_cons_self] at ht
        refine List.count_pos_iff.1 ?_
        omega
      have hsum : ((t :: rest).map g).sum = g t + g t + ((rest.erase t).map g).sum := by
        rw [List.map_cons, List.sum_cons, sum_erase g rest t hmem]; omega
      have hrest : ∀ s ∈ rest.erase t, (rest.erase t).count s % 2 = 0 := by
        intro s hs
        by_cases hst : s = t
        · subst hst
          have := h s (by simp)
          rw [List.count_erase_self, List.count_cons_self] at *
          omega
        · have := h s (List.mem_cons_of_mem _ (List.mem_of_mem_erase hs))
          rw [List.count_erase_of_ne hst]
          rw [List.count_cons] at this
          have hb : (t == s) = false := by simpa using (fun e => hst e.symm)
          rw [hb] at this
          simpa using this
      have hlen : (rest.erase t).length ≤ k := by
        rw [List.length_erase_of_mem hmem]; simp at hl; omega
      have := ih (rest.erase t) hlen hrest
      rw [hsum]; omega

/-- The value of a 6-cochain at a 6-tuple. -/
def ev (M : K → K → K → K → K → K → Int) (t : K × K × K × K × K × K) : Int :=
  M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

/-- `δ` at a 7-tuple. -/
def dAt (M : K → K → K → K → K → K → Int) (x : T7) : Int :=
  d7 M x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

theorem d7_faces (M : K → K → K → K → K → K → Int) (x : T7) :
    (dAt M x - ((faces7 x).map (ev M)).sum) % 2 = 0 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := x
  simp only [dAt, d7, faces7, ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Over a list with even faces, `Σ δm` is even.** -/
theorem sum_faces_even (M : K → K → K → K → K → K → Int) (z : List T7)
    (hz : oddMask ((z.flatMap faces7).map key6) = 0) : ((z.map (dAt M)).sum) % 2 = 0 := by
  have hF := sum_even ((z.flatMap faces7).map key6) (fun n => ev M (dec6 n))
    (fun t _ => count_even_of_oddMask _ hz t)
  rw [List.map_map] at hF
  have hfun : ((fun n => ev M (dec6 n)) ∘ key6) = ev M := by
    funext t; simp only [Function.comp, dec6_key6]
  rw [hfun] at hF
  have key : ∀ z : List T7, ((z.map (dAt M)).sum - ((z.flatMap faces7).map (ev M)).sum) % 2 = 0 := by
    intro z
    induction z with
    | nil => simp
    | cons x rest ih =>
      have := d7_faces M x
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      omega
  have := key z
  omega

/-- **The detector.** If `f/2 = δβ + m` then `Σ_z δf ≡ 0 mod 4` over an even-faced `z`. -/
theorem detector (F : K → K → K → K → K → K → Int) (z : List T7)
    (hz : oddMask ((z.flatMap faces7).map key6) = 0) (hs : (z.map (dAt F)).sum % 4 = 2) :
    ¬ ∃ β : K → K → K → K → K → Rat, ∀ a b c d e f, ∃ m : Int,
      (F a b c d e f : Rat) / 2 - cob6K β a b c d e f = m := by
  rintro ⟨β, hβ⟩
  let M : K → K → K → K → K → K → Int := fun a b c d e f => Classical.choose (hβ a b c d e f)
  have hM : ∀ a b c d e f, (F a b c d e f : Rat) / 2 = cob6K β a b c d e f + M a b c d e f :=
    fun a b c d e f => by have := Classical.choose_spec (hβ a b c d e f); simp only [M]; grind
  have hx : ∀ x : T7, (dAt F x : Rat) = 2 * (dAt M x : Rat) := by
    intro x
    obtain ⟨a, b, c, d, e, f, g⟩ := x
    have h0 := dd_zero β a b c d e f g
    simp only [dAt, d7, d7Q] at h0 ⊢
    push_cast
    have := hM; grind
  have hsum : (((z.map (dAt F)).sum : Int) : Rat) = 2 * (((z.map (dAt M)).sum : Int) : Rat) := by
    clear hs hz
    induction z with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons]; push_cast at ih ⊢; rw [hx, ih]; grind
  have hI : (z.map (dAt F)).sum = 2 * (z.map (dAt M)).sum := by exact_mod_cast hsum
  have he := sum_faces_even M z hz
  omega

/-! ## The certificate: a mod-2 7-cycle on which `δỹ/2` is odd -/

/-- The base-8 keys of the cycle: the shuffle product of `[γ₁]`, `[γ₂|γ₂]`, `[γ₃|γ₃|γ₃|γ₃]`,
closed up by degenerate tuples. -/
def zKeys : List Nat :=
  [4114, 5122, 5248, 5284, 5396, 5410, 6292, 6306, 6418, 6436, 8202, 8209, 8706, 8832, 8868, 8980,
    8994, 9217, 9280, 9316, 9484, 9505, 10324, 10338, 10380, 10401, 10506, 10513, 17044, 17058,
    17170, 17188, 17492, 17506, 17548, 17569, 17674, 17681, 18514, 18532, 18570, 18577, 18700,
    18721, 32786, 40962, 41984, 65546, 65553, 69634, 70656, 73729, 74240, 263170, 263296, 263332,
    263444, 263458, 264340, 264354, 264466, 264484, 270338, 271360, 327808, 327844, 327956, 327970,
    328704, 335908, 337924, 338176, 338212, 344084, 344098, 345092, 345344, 345380, 346114, 346240,
    346276, 346388, 346402, 393364, 393378, 393490, 393508, 401428, 401442, 402436, 402688, 402724,
    403458, 403584, 403620, 403732, 403746, 409618, 409636, 410626, 410752, 410788, 410900, 410914,
    411652, 411796, 411810, 411904, 411922, 524802, 524928, 524964, 525076, 525090, 525313, 525376,
    525412, 525580, 525601, 526420, 526434, 526476, 526497, 526602, 526609, 528386, 529408, 532481,
    532992, 557184, 557220, 557332, 557346, 558080, 565284, 567300, 567552, 567588, 573460, 573474,
    574468, 574720, 574756, 575490, 575616, 575652, 575764, 575778, 589888, 589924, 590092, 590113,
    590336, 593956, 595972, 596224, 596260, 606220, 606241, 606724, 606976, 607012, 608257, 608320,
    608356, 608524, 608545, 655444, 655458, 655500, 655521, 655626, 655633, 659476, 659490, 660484,
    660736, 660772, 661506, 661632, 661668, 661780, 661794, 663564, 663585, 664068, 664320, 664356,
    665601, 665664, 665700, 665868, 665889, 671754, 671761, 672258, 672384, 672420, 672532, 672546,
    672769, 672832, 672868, 673036, 673057, 673876, 673890, 673932, 673953, 674058, 674065,
    1049236, 1049250, 1049362, 1049380, 1049684, 1049698, 1049740, 1049761, 1049866, 1049873,
    1050706, 1050724, 1050762, 1050769, 1050892, 1050913, 1081492, 1081506, 1081618, 1081636,
    1089556, 1089570, 1090564, 1090816, 1090852, 1091586, 1091712, 1091748, 1091860, 1091874,
    1097746, 1097764, 1098754, 1098880, 1098916, 1099028, 1099042, 1099780, 1099924, 1099938,
    1100032, 1100050, 1114196, 1114210, 1114252, 1114273, 1114378, 1114385, 1118228, 1118242,
    1119236, 1119488, 1119524, 1120258, 1120384, 1120420, 1120532, 1120546, 1122316, 1122337,
    1122820, 1123072, 1123108, 1124353, 1124416, 1124452, 1124620, 1124641, 1130506, 1130513,
    1131010, 1131136, 1131172, 1131284, 1131298, 1131521, 1131584, 1131620, 1131788, 1131809,
    1132628, 1132642, 1132684, 1132705, 1132810, 1132817, 1179730, 1179748, 1179786, 1179793,
    1179916, 1179937, 1183762, 1183780, 1184770, 1184896, 1184932, 1185044, 1185058, 1185796,
    1185940, 1185954, 1186048, 1186066, 1187850, 1187857, 1188354, 1188480, 1188516, 1188628,
    1188642, 1188865, 1188928, 1188964, 1189132, 1189153, 1189972, 1189986, 1190028, 1190049,
    1190154, 1190161, 1196044, 1196065, 1196548, 1196692, 1196706, 1196800, 1196818, 1197140,
    1197154, 1197196, 1197217, 1197322, 1197329, 1198081, 1198144, 1198162, 1198218, 1198225]

def zCycle : List T7 := zKeys.map dec7

theorem zCycle_even : oddMask ((zCycle.flatMap faces7).map key6) = 0 := by decide +kernel

theorem zCycle_odd : (zCycle.map (dAt yI)).sum % 4 = 2 := by decide +kernel

/-- **`ỹ/2` is not a coboundary over `ℚ/ℤ`.** -/
theorem not_coboundary : ¬ ∃ β : K → K → K → K → K → Rat, ∀ a b c d e f, ∃ m : Int,
    (yI a b c d e f : Rat) / 2 - cob6K β a b c d e f = m :=
  detector yI zCycle zCycle_even zCycle_odd

/-! ## Every proper subgroup -/

/-- `j(p, q) = p·u + q·w`. -/
def jmap (u w : K) (a : G) : K :=
  (xor (a.1 && u.1) (a.2 && w.1), xor (a.1 && u.2.1) (a.2 && w.2.1),
    xor (a.1 && u.2.2) (a.2 && w.2.2))

theorem jmap_add (u w : K) (a b : G) : jmap u w (add a b) = kadd (jmap u w a) (jmap u w b) := by
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  revert u1 u2 u3 w1 w2 w3 a1 a2 b1 b2; decide

/-- `ỹ` pulled back along `j`. -/
def yJ (u w : K) (a b c d e f : G) : Int :=
  yI (jmap u w a) (jmap u w b) (jmap u w c) (jmap u w d) (jmap u w e) (jmap u w f)

/-- `δ` of an integer 5-cochain on `ℤ/2 × ℤ/2`. -/
def cob6I (β : G → G → G → G → G → Int) (a b c d e f : G) : Int :=
  β b c d e f - β (add a b) c d e f + β a (add b c) d e f - β a b (add c d) e f
    + β a b c (add d e) f - β a b c d (add e f) + β a b c d e

/-- `δ` of a rational 5-cochain on `ℤ/2 × ℤ/2`. -/
def cob6Q (β : G → G → G → G → G → Rat) (a b c d e f : G) : Rat :=
  β b c d e f - β (add a b) c d e f + β a (add b c) d e f - β a b (add c d) e f
    + β a b c (add d e) f - β a b c d (add e f) + β a b c d e

/-- The pairing `l · u` mod 2. -/
def kdot (l u : K) : Bool := xor (l.1 && u.1) (xor (l.2.1 && u.2.1) (l.2.2 && u.2.2))

/-- The chosen basis of `ker l`. -/
def basis (l : K) : K × K :=
  match kcode l with
  | 1 => ((false, true, false), (false, false, true))
  | 2 => ((true, false, false), (false, false, true))
  | 3 => ((true, true, false), (false, false, true))
  | 4 => ((true, false, false), (false, true, false))
  | 5 => ((false, true, false), (true, false, true))
  | 6 => ((true, false, false), (false, true, true))
  | _ => ((true, true, false), (true, false, true))

/-- The support of the correction `κ` on `ker(x₁ + x₂ + x₃)`, as bits of a number indexed by
`key5`. -/
def kMask : Nat :=
  120782936123586623995749032553205046696692790528834021803863975689800457526348476687817161596127054277805583128178084237730662233079958493170648251467584153276592635271858363749940401933824207396822295017571979392039338697396630253879408604034954310750293071442842850287500562621155055391949265071286045900800

def gcode (a : G) : Nat := (if a.1 then 2 else 0) + (if a.2 then 1 else 0)

def key5 (a b c d e : G) : Nat := gcode a + 4 * (gcode b + 4 * (gcode c + 4 * (gcode d + 4 * gcode e)))

/-- The primitive, times 4: `c₁ + 2κ` on the even words, `0` elsewhere. -/
def beta4 (l : K) (a b c d e : G) : Int :=
  if kcode l = 7 then
    LadderFive.c1 a b c d e + 2 * (if kMask.testBit (key5 a b c d e) then 1 else 0)
  else 0

def allK : List K :=
  [(false, false, false), (true, false, false), (false, true, false), (true, true, false),
    (false, false, true), (true, false, true), (false, true, true), (true, true, true)]

theorem mem_allK (x : K) : x ∈ allK := by
  obtain ⟨p, q, r⟩ := x; cases p <;> cases q <;> cases r <;> decide

theorem mem_allG (x : G) : x ∈ allG := by
  obtain ⟨p, q⟩ := x; cases p <;> cases q <;> decide

/-- **On each kernel, with its basis, `2ỹ − δβ ≡ 0 mod 4`.** -/
theorem basis_check : allK.all (fun l => l == kzero ||
    allG.all fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
      allG.all fun f =>
        (2 * yJ (basis l).1 (basis l).2 a b c d e f - cob6I (beta4 l) a b c d e f) % 4 == 0) =
    true := by
  decide +kernel

/-- The coordinates of `u ∈ ker l` in the chosen basis. -/
def coord (l u : K) : G := (allG.find? fun g => jmap (basis l).1 (basis l).2 g == u).getD zero

theorem coord_spec_all : allK.all (fun l => allK.all fun u =>
    l == kzero || kdot l u || jmap (basis l).1 (basis l).2 (coord l u) == u) = true := by
  decide +kernel

theorem coord_spec (l u : K) (hl : l ≠ kzero) (hu : kdot l u = false) :
    jmap (basis l).1 (basis l).2 (coord l u) = u := by
  have h := coord_spec_all
  simp only [List.all_eq_true] at h
  have := h l (mem_allK l) u (mem_allK u)
  simp only [Bool.or_eq_true, beq_iff_eq, hu] at this
  rcases this with (h1 | h1) | h1
  · exact absurd h1 hl
  · exact absurd h1 (by simp)
  · exact h1

/-- The homomorphism `φ` of `ℤ/2 × ℤ/2` with `j_{u,w} = j_basis ∘ φ`. -/
def phi (x y : G) (a : G) : G :=
  (xor (a.1 && x.1) (a.2 && y.1), xor (a.1 && x.2) (a.2 && y.2))

theorem phi_add (x y a b : G) : phi x y (add a b) = add (phi x y a) (phi x y b) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  revert x1 x2 y1 y2 a1 a2 b1 b2; decide

theorem jmap_phi (u0 w0 : K) (x y : G) (a : G) :
    jmap u0 w0 (phi x y a) = jmap (jmap u0 w0 x) (jmap u0 w0 y) a := by
  obtain ⟨u1, u2, u3⟩ := u0; obtain ⟨w1, w2, w3⟩ := w0
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨a1, a2⟩ := a
  revert u1 u2 u3 w1 w2 w3 x1 x2 y1 y2 a1 a2; decide

/-- **The primitive pulls back along a homomorphism.** -/
theorem pull (β : G → G → G → G → G → Int) (x y a b c d e f : G) :
    cob6I (fun a b c d e => β (phi x y a) (phi x y b) (phi x y c) (phi x y d) (phi x y e))
      a b c d e f =
    cob6I β (phi x y a) (phi x y b) (phi x y c) (phi x y d) (phi x y e) (phi x y f) := by
  simp only [cob6I, phi_add]

/-- An integer check `2Y − δB ≡ 0 mod 4` gives `Y/2 = δ(B/4)` up to an integer. -/
theorem rat_of_int (Y : Int) (B : G → G → G → G → G → Int) (a b c d e f : G)
    (h : (2 * Y - cob6I B a b c d e f) % 4 = 0) :
    ∃ m : Int, (Y : Rat) / 2 - cob6Q (fun a b c d e => (B a b c d e : Rat) / 4) a b c d e f = m := by
  refine ⟨(2 * Y - cob6I B a b c d e f) / 4, ?_⟩
  have hdiv : ((2 * Y - cob6I B a b c d e f) / 4 : Int) * 4 = 2 * Y - cob6I B a b c d e f :=
    Int.ediv_mul_cancel_of_emod_eq_zero h
  generalize (2 * Y - cob6I B a b c d e f) / 4 = m at hdiv ⊢
  simp only [cob6Q]
  simp only [cob6I] at hdiv
  generalize B b c d e f = b1 at *; generalize B (add a b) c d e f = b2 at *
  generalize B a (add b c) d e f = b3 at *; generalize B a b (add c d) e f = b4 at *
  generalize B a b c (add d e) f = b5 at *; generalize B a b c d (add e f) = b6 at *
  generalize B a b c d e = b7 at *
  have hq : (m : Rat) * 4 = 2 * (Y : Rat) - (b1 - b2 + b3 - b4 + b5 - b6 + b7 : Int) := by
    exact_mod_cast hdiv
  push_cast at hq
  grind

/-- **`ỹ/2` vanishes on every proper subgroup.** For `u, w` in the kernel of a nonzero form `l`,
`ỹ/2` pulled back along `j(p, q) = p·u + q·w` is a coboundary over `ℚ/ℤ`. -/
theorem vanishes_on_proper (l u w : K) (hl : l ≠ kzero) (hu : kdot l u = false)
    (hw : kdot l w = false) :
    ∃ β : G → G → G → G → G → Rat, ∀ a b c d e f : G, ∃ m : Int,
      (yJ u w a b c d e f : Rat) / 2 - cob6Q β a b c d e f = m := by
  let x := coord l u
  let y := coord l w
  let β4 : G → G → G → G → G → Int := fun a b c d e =>
    beta4 l (phi x y a) (phi x y b) (phi x y c) (phi x y d) (phi x y e)
  refine ⟨fun a b c d e => (β4 a b c d e : Rat) / 4, fun a b c d e f => ?_⟩
  have hc := basis_check
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  have hl' := hc l (mem_allK l)
  rcases hl' with h0 | hl'
  · exact absurd h0 hl
  have h4 := hl' _ (mem_allG (phi x y a)) _ (mem_allG (phi x y b)) _ (mem_allG (phi x y c))
    _ (mem_allG (phi x y d)) _ (mem_allG (phi x y e)) _ (mem_allG (phi x y f))
  have hy : yJ u w a b c d e f = yJ (basis l).1 (basis l).2 (phi x y a) (phi x y b) (phi x y c)
      (phi x y d) (phi x y e) (phi x y f) := by
    simp only [yJ, jmap_phi, x, y, coord_spec l u hl hu, coord_spec l w hl hw]
  have hp := pull (beta4 l) x y a b c d e f
  have hint : (2 * yJ u w a b c d e f - cob6I β4 a b c d e f) % 4 = 0 := by
    rw [hy]; simp only [β4]; rw [hp]; exact h4
  exact rat_of_int _ β4 a b c d e f hint

end ObeliskV6.Bridges.LadderSix
