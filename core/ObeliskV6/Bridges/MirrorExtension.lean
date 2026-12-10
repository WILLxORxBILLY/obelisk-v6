import ObeliskV6.Bridges.LadderSurface

/-!
# Join: the mirror extends the degree-5 class

Lean core only. Continues `Bridges.LadderFive` (the class `c₁/2 = (ω ⌣ Sq¹ω)/2` on
`K = ℤ/2 × ℤ/2`, not a coboundary over `ℚ/ℤ`: `c1_not_coboundary_Q`) and `Bridges.LadderSurface`
(every automorphism of `K` preserves the class: `swap_preserves`).

**The question.** `c₁/2 ∈ H⁵(K; ℚ/ℤ)` gives the pointed fusion 3-category `3Vec^{c₁/2}_K`.
Extending it by the mirror is extending the class along `K ↪ K ⋊ ℤ/2`, with `ℤ/2` acting by the
swap `X ↔ Z`. Invariance (`swap_preserves`) is the first condition; the rest are the obstructions
of the Lyndon–Hochschild–Serre spectral sequence, the differentials out of `E^{0,5}` into
`E^{2,4}, E^{3,3}, E^{4,2}, E^{5,1}`.

**Answer: every obstruction vanishes, because the class is a restriction.** This module gives an
explicit 5-cocycle on `D₈ = K ⋊ ℤ/2` whose restriction to `K` is `c₁`, as cochains, not only in
cohomology. Then each differential out of `[c₁]` is zero, without computing the groups.

* `D`: `K × ℤ/2` with `(k, t)(k', t') = (k + swapᵗ k', t + t')`. `mul_assoc'`, `mul_one'`,
  `one_mul'`, `inv_mul`, `mul_inv`: a group, of order 8. `iota k = (k, 0)` is a homomorphism
  (`iota_mul`), and conjugation by the mirror `m = (0, 1)` acts on `K` as the swap
  (`mirror_conj`). So `D` is the dihedral group of order 8, with `K` the Klein subgroup that
  contains `X`, `Z` and the centre `XZ`.
* `w`: the 2-cochain `w((k, t), (k', t')) = k₁k'₂` for `t = 0` and `k'₁(k'₂ + k₁)` for `t = 1`.
  `w_cocycle`: a 2-cocycle mod 2. `w_restricts`: on `K` it is `ω(a, b) = a₁b₂` exactly. (In
  `H*(D₈; 𝔽₂) = 𝔽₂[x, y, w]/(xy)` it is the class `w` that restricts to `x₁x₂`.)
* `sq1w = (δw)/2 mod 2`: `Sq¹w`, a 3-cocycle mod 2 (`sq1w_cocycle`), restricting to
  `LadderFive.sq1omega` exactly (`sq1w_restricts`).
* `ct = w ⌣ Sq¹w`. `leibniz`: `δ(f ⌣ g) = δf ⌣ g + f ⌣ δg` for a 2-cochain `f` and a 3-cochain
  `g` (no associativity used: it is the distributive law). `ct_cocycle`: `ct` is a 5-cocycle mod
  2. `ct_restricts`: `ct(ι a, …, ι e) = c₁(a, …, e)` for all `a, …, e ∈ K`.
* `ct_not_coboundary_Q`: `ct/2` is not a coboundary over `ℚ/ℤ` on `D₈`; a primitive on `D₈`
  restricts to one of `c₁/2` on `K`, which `c1_not_coboundary_Q` excludes.
* `ct_on_boundaries`: `ct` vanishes identically on `⟨X⟩` and on `⟨Z⟩` (the cochain, not only the
  class), as `c₁` does on all three; so the subgroups the mirror exchanges keep their
  trivialisation, the zero one, in the extension.

**What this gives under the citation.** `c̃/2 = ct/2 ∈ H⁵(D₈; ℚ/ℤ)` defines the pointed
fusion 3-category `3Vec^{c̃/2}_{D₈}`. Graded by `D₈/K = ℤ/2`, its trivially graded part is
`3Vec^{c₁/2}_K`; the mirror `m` is an invertible object of the odd part that conjugates `X` to
`Z` and fixes `XZ`. The extension is not unique: classes of `D₈` that restrict to zero on `K`
(for example `y⁵`, `y` the character that is `1` on `m`) can be added. Not built here: a
non-pointed extension in which the mirror is a non-invertible object (see `Bridges.LadderSurface`
for why the 0-form reading has no duality object, and `OPEN.md`).
-/
namespace ObeliskV6.Bridges.MirrorExtension

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderFive

/-! ## The group `D₈ = K ⋊ ℤ/2` -/

/-- An element `(k, t)`: `k ∈ K`, `t = true` for the odd (mirror) coset. -/
abbrev D := G × Bool

/-- The swap `X ↔ Z` on `K`. -/
def sw (k : G) : G := (k.2, k.1)

def mul (x y : D) : D := (add x.1 (if x.2 then sw y.1 else y.1), xor x.2 y.2)

def one : D := (zero, false)

def inv (x : D) : D := (if x.2 then sw x.1 else x.1, x.2)

def iota (k : G) : D := (k, false)

/-- The mirror. -/
def mirror : D := (zero, true)

def allD : List D := allG.map (fun k => (k, false)) ++ allG.map (fun k => (k, true))

theorem allD_complete (x : D) : allD.contains x = true := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> decide

theorem mul_assoc' (x y z : D) : mul (mul x y) z = mul x (mul y z) := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  obtain ⟨⟨c, d⟩, u⟩ := y
  obtain ⟨⟨e, f⟩, s⟩ := z
  cases a <;> cases b <;> cases t <;> cases c <;> cases d <;> cases u <;> cases e <;> cases f <;>
    cases s <;> rfl

theorem mul_one' (x : D) : mul x one = x := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> rfl

theorem one_mul' (x : D) : mul one x = x := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> rfl

theorem inv_mul (x : D) : mul (inv x) x = one := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> rfl

theorem mul_inv (x : D) : mul x (inv x) = one := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> rfl

theorem iota_mul (a b : G) : iota (add a b) = mul (iota a) (iota b) := rfl

/-- Conjugation by the mirror is the swap on `K`. -/
theorem mirror_conj (k : G) : mul (mul mirror (iota k)) (inv mirror) = iota (sw k) := by
  obtain ⟨a, b⟩ := k
  cases a <;> cases b <;> rfl

/-- `D` is not abelian: the mirror does not commute with `X`. -/
theorem not_abelian : mul mirror (iota (true, false)) ≠ mul (iota (true, false)) mirror := by
  decide

/-! ## The cochains and the coboundary on `D` -/

def bv (b : Bool) : Int := if b then 1 else 0

def d3 (f : D → D → Int) (a b c : D) : Int := f b c - f (mul a b) c + f a (mul b c) - f a b

def d4 (f : D → D → D → Int) (a b c d : D) : Int :=
  f b c d - f (mul a b) c d + f a (mul b c) d - f a b (mul c d) + f a b c

def d6 (f : D → D → D → D → D → Int) (a b c d e g : D) : Int :=
  f b c d e g - f (mul a b) c d e g + f a (mul b c) d e g - f a b (mul c d) e g
    + f a b c (mul d e) g - f a b c d (mul e g) + f a b c d e

/-- The 2-cochain `w`. -/
def w (x y : D) : Int :=
  if x.2 then bv y.1.1 * bv (xor y.1.2 x.1.1) else bv x.1.1 * bv y.1.2

theorem w_cocycle : allD.all (fun a => allD.all fun b => allD.all fun c =>
    d3 w a b c % 2 == 0) = true := by
  decide

theorem w_restricts (a b : G) : w (iota a) (iota b) = om a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- `Sq¹w = (δw)/2 mod 2`. -/
def sq1w (a b c : D) : Int := (d3 w a b c / 2) % 2

theorem sq1w_cocycle : allD.all (fun a => allD.all fun b => allD.all fun c => allD.all fun d =>
    d4 sq1w a b c d % 2 == 0) = true := by
  decide +kernel

theorem sq1w_restricts (a b c : G) : sq1w (iota a) (iota b) (iota c) = sq1omega a b c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

/-- The lift `c̃ = w ⌣ Sq¹w`. -/
def ct (a b c d e : D) : Int := w a b * sq1w c d e

/-- The Leibniz rule for a 2-cochain cupped with a 3-cochain. -/
theorem leibniz (f : D → D → Int) (g : D → D → D → Int) (a b c d e h : D) :
    d6 (fun a b c d e => f a b * g c d e) a b c d e h =
      d3 f a b c * g d e h + f a b * d4 g c d e h := by
  simp only [d6, d3, d4, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  omega

theorem w_cocycle' (a b c : D) : d3 w a b c % 2 = 0 := by
  have h := w_cocycle
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a (by simpa using allD_complete a) b (by simpa using allD_complete b) c
    (by simpa using allD_complete c)

theorem sq1w_cocycle' (a b c d : D) : d4 sq1w a b c d % 2 = 0 := by
  have h := sq1w_cocycle
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a (by simpa using allD_complete a) b (by simpa using allD_complete b) c
    (by simpa using allD_complete c) d (by simpa using allD_complete d)

/-- **`c̃` is a 5-cocycle mod 2 on `D₈`.** -/
theorem ct_cocycle (a b c d e h : D) : d6 ct a b c d e h % 2 = 0 := by
  have hl := leibniz w sq1w a b c d e h
  have h1 := w_cocycle' a b c
  have h2 := sq1w_cocycle' c d e h
  show d6 (fun a b c d e => w a b * sq1w c d e) a b c d e h % 2 = 0
  rw [hl]
  obtain ⟨p, hp⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h2
  rw [hp, hq, Int.mul_assoc, Int.mul_left_comm (w a b) 2 q, ← Int.mul_add]
  exact Int.mul_emod_right 2 _

/-- **`c̃` restricts to `c₁` on `K`, as cochains.** -/
theorem ct_restricts (a b c d e : G) :
    ct (iota a) (iota b) (iota c) (iota d) (iota e) = c1 a b c d e := by
  simp only [ct, c1, w_restricts, sq1w_restricts]

/-- The ℚ/ℤ coboundary on `D`. -/
def cob5Q (β : D → D → D → D → Rat) (a b c d e : D) : Rat :=
  β b c d e - β (mul a b) c d e + β a (mul b c) d e - β a b (mul c d) e + β a b c (mul d e)
    - β a b c d

/-- **`c̃/2` is not a coboundary over `ℚ/ℤ` on `D₈`.** -/
theorem ct_not_coboundary_Q :
    ¬ ∃ β : D → D → D → D → Rat, ∀ a b c d e, ∃ m : Int,
      (ct a b c d e : Rat) / 2 - cob5Q β a b c d e = m := by
  rintro ⟨β, hβ⟩
  apply c1_not_coboundary_Q
  refine ⟨fun a b c d => β (iota a) (iota b) (iota c) (iota d), fun a b c d e => ?_⟩
  obtain ⟨m, hm⟩ := hβ (iota a) (iota b) (iota c) (iota d) (iota e)
  refine ⟨m, ?_⟩
  rw [ct_restricts] at hm
  simpa [cob5Q, LadderFive.cob5Q, iota_mul] using hm

/-- `ct` vanishes identically on the subgroups `⟨X⟩` and `⟨Z⟩` of `K`. -/
theorem ct_on_boundaries :
    (sub (true, false)).all (fun a => (sub (true, false)).all fun b =>
      (sub (true, false)).all fun c => (sub (true, false)).all fun d =>
        (sub (true, false)).all fun e =>
          ct (iota a) (iota b) (iota c) (iota d) (iota e) == 0) = true ∧
    (sub (false, true)).all (fun a => (sub (false, true)).all fun b =>
      (sub (false, true)).all fun c => (sub (false, true)).all fun d =>
        (sub (false, true)).all fun e =>
          ct (iota a) (iota b) (iota c) (iota d) (iota e) == 0) = true := by
  decide

end ObeliskV6.Bridges.MirrorExtension
