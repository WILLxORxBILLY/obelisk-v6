import ObeliskV6.Bridges.LadderN

/-!
# Join: at three generators the degree-5 class is seen by its Klein subgroups

Lean core only. Continues `Bridges.LadderN` at `n = 3`: the sign `ω` of three anticommuting
generators on `(ℤ/2)³` and its degree-5 class `c₁/2 = (ω ⌣ Sq¹ω)/2`.

**The seven Klein subgroups.** `(ℤ/2)³` has seven subgroups `⟨u, w⟩ ≅ ℤ/2 × ℤ/2`. Write words as
three bits, bit `i` the generator `γᵢ` (`vec3`). Restrict along `j(p, q) = p·u + q·w` (`jmap`;
`jmap_add`: a homomorphism). The restriction of `c₁` is `res u w` (`res_eq`: it is `LadderN.c1N 3`
pulled back).
* **The four anticommuting subgroups see it.** For `⟨1, 2⟩`, `⟨1, 4⟩`, `⟨2, 4⟩`, `⟨3, 5⟩`,
  `γ^u` and `γ^w` anticommute, and the restricted `c₁/2` is not a coboundary over `ℚ/ℤ`
  (`sees_12`, `sees_14`, `sees_24`, `sees_35`).
* **The three commuting subgroups do not.** The subgroups through the central word `γ₁γ₂γ₃`
  (`7`), namely `⟨1, 6⟩`, `⟨2, 5⟩`, `⟨3, 4⟩`, have commuting generators, and the restricted
  `c₁/2` is a coboundary: `β = (ω ∪ κ)/2` with `δκ = Sq¹ω` mod 2 (`blind_16`, `blind_25`,
  `blind_34`; `κ = 0` for two of them).
So on a Klein subgroup the class is nonzero exactly when its two generators anticommute
(`LadderN.comm_form`: `|u||w| + u·w` odd; `anticommute_iff_sees`).

**The detector** (`detector`), stated once for any 5-cochain on `ℤ/2 × ℤ/2`. If `f/2 = δβ + m`
with `m` integral, applying `δ` kills `δβ` identically (`dd_zero`), so `δf/2 = δm`. Over a list `z`
of 6-tuples whose faces each occur an even number of times (`evenFaces`), `Σ_z δm` is even
(`sum_faces_even`). So `Σ_z δf ≡ 0 mod 4`, and a list with `Σ_z δf ≡ 2 mod 4` certifies that
`f/2` is not a coboundary. Each certificate here has 38 six-tuples and sum `14`. The certificates
were found by exact `𝔽₂` linear algebra (`research/essential-classes/`).

**What this is part of.** The exact computation in `research/essential-classes/` finds that a
class on `(ℤ/2)ⁿ` vanishing on every proper subgroup first occurs in degree `2ⁿ − 2` over
`ℚ/ℤ`, once: at `n = 2` in degree 2 (`ω` itself) and, in degree 5, only `LadderFive`'s `c₁/2`;
at `n = 3` in degree 6; at `n = 4` in degree 14. So at `n = 3` no degree-5 class is seen by the
three generators alone. This module proves the part of that about `c₁`: it is seen by exactly the
four anticommuting Klein subgroups.
-/

namespace ObeliskV6.Bridges.LadderThree

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderN (V vadd omI omB c1N sq1N d3 par dotB)

/-! ## The detector, on `ℤ/2 × ℤ/2` -/

abbrev T6 := G × G × G × G × G × G
abbrev T5 := G × G × G × G × G

/-- `δ` of a 5-cochain. -/
def d6 {R : Type} [Sub R] [Add R] (f : G → G → G → G → G → R) (x : T6) : R :=
  let (a, b, c, d, e, g) := x
  f b c d e g - f (add a b) c d e g + f a (add b c) d e g - f a b (add c d) e g
    + f a b c (add d e) g - f a b c d (add e g) + f a b c d e

/-- The seven faces of a 6-tuple. -/
def faces (x : T6) : List T5 :=
  let (a, b, c, d, e, g) := x
  [(b, c, d, e, g), (add a b, c, d, e, g), (a, add b c, d, e, g), (a, b, add c d, e, g),
    (a, b, c, add d e, g), (a, b, c, d, add e g), (a, b, c, d, e)]

/-- Every face occurs an even number of times. -/
def evenFaces (z : List T6) : Bool :=
  let F := z.flatMap faces
  F.all fun t => F.count t % 2 == 0

theorem add_assoc' (x y w : G) : add (add x y) w = add x (add y w) := by
  simp [add]

/-- **`δδ = 0`.** -/
theorem dd_zero (β : G → G → G → G → Rat) (x : T6) : d6 (LadderFive.cob5Q β) x = 0 := by
  obtain ⟨a, b, c, d, e, g⟩ := x
  simp only [d6, LadderFive.cob5Q, add_assoc']
  grind

/-- A list in which every element occurs an even number of times has even sum. -/
theorem sum_erase (g : T5 → Int) (L : List T5) (t : T5) (h : t ∈ L) :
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

theorem sum_even (F : List T5) (g : T5 → Int) (h : ∀ t ∈ F, F.count t % 2 = 0) :
    (F.map g).sum % 2 = 0 := by
  suffices H : ∀ k, ∀ F : List T5, F.length ≤ k → (∀ t ∈ F, F.count t % 2 = 0) →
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

theorem d6_faces (M : G → G → G → G → G → Int) (x : T6) :
    (d6 M x - ((faces x).map fun t => M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum) % 2 = 0 := by
  obtain ⟨a, b, c, d, e, g⟩ := x
  simp only [d6, faces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Over an even-faced list, `Σ δm` is even.** -/
theorem sum_faces_even (M : G → G → G → G → G → Int) (z : List T6) (hz : evenFaces z = true) :
    ((z.map (d6 M)).sum) % 2 = 0 := by
  have hF := sum_even (z.flatMap faces) (fun t => M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (by
    intro t ht
    simp only [evenFaces, List.all_eq_true, beq_iff_eq] at hz
    exact hz t ht)
  have key : ∀ z : List T6, ((z.map (d6 M)).sum -
      ((z.flatMap faces).map fun t => M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum) % 2 = 0 := by
    intro z
    induction z with
    | nil => simp
    | cons x rest ih =>
      have := d6_faces M x
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      omega
  have := key z
  omega

/-- **The detector.** -/
theorem detector (f : G → G → G → G → G → Int) (z : List T6) (hz : evenFaces z = true)
    (hs : (z.map (d6 f)).sum % 4 = 2) :
    ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
      (f a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m := by
  rintro ⟨β, hβ⟩
  let M : G → G → G → G → G → Int := fun a b c d e => Classical.choose (hβ a b c d e)
  have hM : ∀ a b c d e, (f a b c d e : Rat) / 2 = LadderFive.cob5Q β a b c d e + M a b c d e :=
    fun a b c d e => by have := Classical.choose_spec (hβ a b c d e); simp only [M]; grind
  have hx : ∀ x : T6, (d6 (R := Int) f x : Rat) = 2 * (d6 (R := Int) M x : Rat) := by
    intro x
    have h0 := dd_zero β x
    obtain ⟨a, b, c, d, e, g⟩ := x
    simp only [d6] at h0 ⊢
    push_cast
    have := hM; grind
  have hsum : (((z.map (d6 (R := Int) f)).sum : Int) : Rat) =
      2 * (((z.map (d6 (R := Int) M)).sum : Int) : Rat) := by
    clear hs hz
    induction z with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons]; push_cast at ih ⊢; rw [hx, ih]; grind
  have hI : (z.map (d6 (R := Int) f)).sum = 2 * (z.map (d6 (R := Int) M)).sum := by exact_mod_cast hsum
  have he := sum_faces_even M z hz
  omega

/-! ## The restriction to a Klein subgroup -/

/-- A word as three bits. -/
def vec3 (k : Nat) : V 3 := fun i => k.testBit i.val

/-- `j(p, q) = p·u + q·w`. -/
def jmap (u w : V 3) (a : G) : V 3 := fun i => xor (a.1 && u i) (a.2 && w i)

theorem jmap_add (u w : V 3) (a b : G) : jmap u w (add a b) = vadd (jmap u w a) (jmap u w b) := by
  funext i; simp only [jmap, add, vadd]
  cases a.1 <;> cases a.2 <;> cases b.1 <;> cases b.2 <;> cases u i <;> cases w i <;> rfl

/-- `ω` pulled back. -/
def omJ (u w : V 3) (a b : G) : Int := omI 3 (jmap u w a) (jmap u w b)

/-- `Sq¹ω` pulled back, computed on the subgroup. -/
def sq1J (u w : V 3) (a b c : G) : Int :=
  ((omJ u w b c - omJ u w (add a b) c + omJ u w a (add b c) - omJ u w a b) / 2) % 2

/-- `c₁` restricted to `⟨u, w⟩`. -/
def res (u w : V 3) (a b c d e : G) : Int := omJ u w a b * sq1J u w c d e

/-- **It is `c1N 3` pulled back.** -/
theorem res_eq (u w : V 3) (a b c d e : G) :
    res u w a b c d e = c1N 3 (jmap u w a) (jmap u w b) (jmap u w c) (jmap u w d) (jmap u w e) := by
  simp only [res, omJ, sq1J, c1N, sq1N, d3, jmap_add]

/-- The commutator of `γ^u` and `γ^w`: `|u||w| + u·w` mod 2. -/
def anti (u w : V 3) : Bool := xor (par 3 u && par 3 w) (dotB 3 u w)

/-! ## The certificates -/

/-- The detecting cycle for `⟨1, 2⟩`. -/
def z12 : List T6 :=
  [((false, true), (true, false), (true, true), (false, true), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (false, true), (true, true), (true, false)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (true, false), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (true, false), (false, true)),
    ((true, true), (false, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, true), (false, true), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (false, true), (true, false), (true, true), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (false, true), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (false, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (true, false), (false, true)),
    ((true, true), (true, false), (true, false), (false, true), (true, true), (true, false)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (false, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (true, false))]

/-- The detecting cycle for `⟨1, 4⟩`. -/
def z14 : List T6 :=
  [((false, true), (true, false), (true, true), (false, true), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (false, true), (true, true), (true, false)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (true, false), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (true, false), (false, true)),
    ((true, true), (false, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, true), (false, true), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (false, true), (true, false), (true, true), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (false, true), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (false, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (true, false), (false, true)),
    ((true, true), (true, false), (true, false), (false, true), (true, true), (true, false)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (false, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (true, false))]

/-- The cochain `κ` for `⟨1, 6⟩` (its support). -/
def k16 : List (G × G) := []

/-- The detecting cycle for `⟨2, 4⟩`. -/
def z24 : List T6 :=
  [((false, true), (true, false), (true, true), (false, true), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (false, true), (true, true), (true, false)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (true, false), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (true, false), (false, true)),
    ((true, true), (false, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, true), (false, true), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (false, true), (true, false), (true, true), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (false, true), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (false, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (true, false), (false, true)),
    ((true, true), (true, false), (true, false), (false, true), (true, true), (true, false)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (false, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (true, false))]

/-- The cochain `κ` for `⟨2, 5⟩` (its support). -/
def k25 : List (G × G) := [((true, false), (true, true)), ((true, true), (true, false)), ((true, true), (true, true))]

/-- The cochain `κ` for `⟨3, 4⟩` (its support). -/
def k34 : List (G × G) := []

/-- The detecting cycle for `⟨3, 5⟩`. -/
def z35 : List T6 :=
  [((false, true), (true, false), (true, true), (false, true), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (false, true), (true, true), (true, false)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, false), (true, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (false, true)),
    ((true, false), (true, true), (false, true), (true, false), (true, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (false, true), (true, true), (true, false), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, false), (true, true), (true, false), (false, true), (true, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (false, true), (true, false)),
    ((true, false), (true, true), (true, false), (true, true), (true, false), (false, true)),
    ((true, true), (false, true), (true, false), (false, true), (true, true), (false, true)),
    ((true, true), (false, true), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (false, true), (true, false), (true, true), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (false, true), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (false, true), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (false, true), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (false, true), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (false, true), (true, false)),
    ((true, true), (true, false), (false, true), (true, true), (true, false), (false, true)),
    ((true, true), (true, false), (true, false), (false, true), (true, true), (true, false)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (false, true)),
    ((true, true), (true, false), (true, false), (true, false), (true, true), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (false, true), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (false, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, false), (true, false), (true, false)),
    ((true, true), (true, false), (true, true), (true, false), (true, true), (true, true)),
    ((true, true), (true, false), (true, true), (true, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (false, true), (true, true), (true, false)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (false, true)),
    ((true, true), (true, true), (true, true), (true, false), (true, true), (true, false))]

/-- The primitive `(ω ∪ κ)/2`. -/
def prim (u w : V 3) (κ : List (G × G)) (a b c d : G) : Rat :=
  (omJ u w a b * (if κ.contains (c, d) then 1 else 0) : Int) / 2

/-- The restricted `c₁/2` minus `δ` of the primitive, as a rational. -/
def gap (u w : V 3) (κ : List (G × G)) (a b c d e : G) : Rat :=
  (res u w a b c d e : Rat) / 2 - LadderFive.cob5Q (prim u w κ) a b c d e

theorem blind_of (u w : V 3) (κ : List (G × G))
    (h : allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
      (gap u w κ a b c d e).den == 1) = true) :
    ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
      (res u w a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m := by
  refine ⟨prim u w κ, fun a b c d e => ⟨(gap u w κ a b c d e).num, ?_⟩⟩
  have hall : ∀ x : G, x ∈ allG := by intro x; obtain ⟨p, q⟩ := x; cases p <;> cases q <;> decide
  simp only [List.all_eq_true, beq_iff_eq] at h
  have hd := h a (hall a) b (hall b) c (hall c) d (hall d) e (hall e)
  have e : gap u w κ a b c d e = ((gap u w κ a b c d e).num : Rat) :=
    Rat.ext (by rw [Rat.num_intCast]) (by rw [Rat.den_intCast, hd])
  rw [← e]; rfl

/-! ## The seven subgroups -/

/-- **`⟨γ₁, γ₂⟩` sees `c₁`.** -/
theorem sees_12 : ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 1) (vec3 2) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  detector _ z12 (by decide +kernel) (by decide +kernel)

/-- **`⟨γ₁, γ₃⟩` sees `c₁`.** -/
theorem sees_14 : ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 1) (vec3 4) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  detector _ z14 (by decide +kernel) (by decide +kernel)

/-- **`⟨γ₂, γ₃⟩` sees `c₁`.** -/
theorem sees_24 : ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 2) (vec3 4) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  detector _ z24 (by decide +kernel) (by decide +kernel)

/-- **`⟨γ₁γ₂, γ₁γ₃⟩` sees `c₁`.** -/
theorem sees_35 : ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 3) (vec3 5) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  detector _ z35 (by decide +kernel) (by decide +kernel)

/-- **`⟨γ₁, γ₂γ₃⟩` does not.** -/
theorem blind_16 : ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 1) (vec3 6) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  blind_of _ _ k16 (by decide +kernel)

/-- **`⟨γ₂, γ₁γ₃⟩` does not.** -/
theorem blind_25 : ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 2) (vec3 5) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  blind_of _ _ k25 (by decide +kernel)

/-- **`⟨γ₁γ₂, γ₃⟩` does not.** -/
theorem blind_34 : ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
    (res (vec3 3) (vec3 4) a b c d e : Rat) / 2 - LadderFive.cob5Q β a b c d e = m :=
  blind_of _ _ k34 (by decide +kernel)

/-- **Seen exactly when the generators anticommute**: the four that see it anticommute, the three
that do not commute. -/
theorem anticommute_iff_sees :
    anti (vec3 1) (vec3 2) = true ∧ anti (vec3 1) (vec3 4) = true ∧ anti (vec3 2) (vec3 4) = true ∧
    anti (vec3 3) (vec3 5) = true ∧ anti (vec3 1) (vec3 6) = false ∧
    anti (vec3 2) (vec3 5) = false ∧ anti (vec3 3) (vec3 4) = false := by
  decide

/-- The seven subgroups are all the Klein subgroups: each nonzero word other than `γ₁γ₂γ₃` lies
in exactly three of them, and `γ₁γ₂γ₃` in the three blind ones. -/
theorem seven_subgroups :
    ([(1, 2), (1, 4), (2, 4), (3, 5), (1, 6), (2, 5), (3, 4)] : List (Nat × Nat)).map
      (fun p => ([0, p.1, p.2, p.1 ^^^ p.2] : List Nat)) =
    [[0, 1, 2, 3], [0, 1, 4, 5], [0, 2, 4, 6], [0, 3, 5, 6], [0, 1, 6, 7], [0, 2, 5, 7],
      [0, 3, 4, 7]] := by decide

end ObeliskV6.Bridges.LadderThree
