import ObeliskV6.Bridges.Ladder

/-!
# Join: degree 5 from the derivation's own classes

Lean core only. Built on `Bridges.SignedWords` (`ω(a, b) = a₁b₂`, the sign of the signed words,
degree 2; `σ(c, d) = c₂d₂`; `π = ω ⌣ σ`, degree 4) and `Cocycles.Ladder` (`π₅` on `ℤ/2`).

**The question.** Is there a degree-5 class on `ℤ/2 × ℤ/2`, built from `ω` and `σ` by cup
products and the Bockstein `Sq¹`, that restricts to `π₅` on a `ℤ/2` subgroup?

**Answer: no, and what is true.** In mod-2 cohomology `ω = x₁x₂` and `σ = x₂²` have degree 2, so
degree 5 needs one Bockstein: the candidates are `c₁ = ω ⌣ Sq¹ω` and `c₂ = σ ⌣ Sq¹ω` (`Sq²Sq¹ω`
differs from `c₁` by a Bockstein image, hence gives the same class over `ℚ/ℤ`). Proved:
* `sq1omega_cocycle`, `c1_cocycle`, `c2_cocycle`: `Sq¹ω = (δω)/2 mod 2` is a 3-cocycle, and
  `c₁, c₂` are 5-cocycles mod 2 (all 4096 sextuples).
* `c1_restrictions_vanish`, `c2_restrictions_vanish`: both vanish identically on each of the three
  `ℤ/2` subgroups. So neither restricts to `π₅`; the class `π₅` needs a degree-1 class (a
  character `x₁`, `x₂` or `x₁ + x₂`), which `ω` and `σ` do not supply.
* `c2_trivial`: `c₂/2 = δ((σ ⌣ ω)/4)` modulo integers: it is zero over `ℚ/ℤ`.
* `c1_not_coboundary_Q`: `c₁/2` is **not** a coboundary over `ℚ/ℤ`. Detector: a 44-term mod-2
  6-cycle `z`; if `c₁/2 = δβ + m` then `Σ_{x ∈ z} δc₁(x)/2 = 9` would equal `Σ_z δm`, whose
  face coefficients are all even.
So the derivation's own data give exactly one nonzero degree-5 class, `c₁/2 = (ω ⌣ Sq¹ω)/2`, and
it vanishes on every `ℤ/2` subgroup: every cyclic subgroup is a "gapped boundary" for it, one
degree up (the analogue of a Lagrangian subgroup). `π₅` is not among these classes.

**The Cartan triple on the signed words.** `cartan_support`: on the words `W(a) = X^{a₁}Z^{a₂}`,
`|tr(W(a)[W(b), W(c)])| = 4` exactly when the three pairs all anticommute (the commutator sign
`ω(a,b) + ω(b,a)` is odd for each pair), and `0` otherwise. `cartan_not_cocycle`: it is a multiple
of 4, and halved again to values `±1/2` it fails the 3-cocycle condition modulo integers, so it
defines no class in `H³(ℤ/2 × ℤ/2, ℚ/ℤ)`: it is neither `ω`, `σ` nor their product, but the triple
product of the commutator sign of `ω`.
-/
namespace ObeliskV6.Bridges.LadderFive

open ObeliskV6.Cocycles.Z2xZ2

def om (a b : G) : Int := SignedWords.omega a b
def sg (a b : G) : Int := SignedWords.sigma a b

def d3I (f : G → G → Int) (a b c : G) : Int := f b c - f (add a b) c + f a (add b c) - f a b

/-- `Sq¹ω`: the coboundary of the integer lift of `ω`, halved, mod 2. -/
def sq1omega (a b c : G) : Int := (d3I om a b c / 2) % 2

def d4I (f : G → G → G → Int) (a b c d : G) : Int :=
  f b c d - f (add a b) c d + f a (add b c) d - f a b (add c d) + f a b c

theorem sq1omega_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d =>
      d4I sq1omega a b c d % 2 == 0) = true := by
  decide +kernel

def c1 (a b c d e : G) : Int := om a b * sq1omega c d e
def c2 (a b c d e : G) : Int := sg a b * sq1omega c d e

def d6 (f : G → G → G → G → G → Int) (a b c d e g : G) : Int :=
  f b c d e g - f (add a b) c d e g + f a (add b c) d e g - f a b (add c d) e g
    + f a b c (add d e) g - f a b c d (add e g) + f a b c d e

theorem c1_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
      allG.all fun g => d6 c1 a b c d e g % 2 == 0) = true := by
  decide +kernel

theorem c2_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
      allG.all fun g => d6 c2 a b c d e g % 2 == 0) = true := by
  decide +kernel

/-- The subgroup `{0, u}`. -/
def sub (u : G) : List G := [zero, u]

def vanishesOn (f : G → G → G → G → G → Int) (u : G) : Bool :=
  (sub u).all fun a => (sub u).all fun b => (sub u).all fun c => (sub u).all fun d =>
    (sub u).all fun e => f a b c d e == 0

theorem c1_restrictions_vanish :
    vanishesOn c1 (true, false) = true ∧ vanishesOn c1 (false, true) = true ∧
    vanishesOn c1 (true, true) = true := by
  decide +kernel

theorem c2_restrictions_vanish :
    vanishesOn c2 (true, false) = true ∧ vanishesOn c2 (false, true) = true ∧
    vanishesOn c2 (true, true) = true := by
  decide +kernel

def cob5Q (β : G → G → G → G → Rat) (a b c d e : G) : Rat :=
  β b c d e - β (add a b) c d e + β a (add b c) d e - β a b (add c d) e + β a b c (add d e)
    - β a b c d

/-- The numerator of the candidate primitive `(σ ⌣ ω)/4` of `c₂/2`. -/
def b2num (a b c d : G) : Int := sg a b * om c d

def cob5I (f : G → G → G → G → Int) (a b c d e : G) : Int :=
  f b c d e - f (add a b) c d e + f a (add b c) d e - f a b (add c d) e + f a b c (add d e)
    - f a b c d

/-- `c₂/2 − δ((σ ⌣ ω)/4)` is an integer everywhere: `2 c₂ − δ(σ ⌣ ω) ≡ 0 mod 4`. -/
theorem c2_trivial :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
      (2 * c2 a b c d e - cob5I b2num a b c d e) % 4 == 0) = true := by
  decide +kernel

/-- **`c₁/2` is not a coboundary over `ℚ/ℤ`.** -/
theorem c1_not_coboundary_Q :
    ¬ ∃ β : G → G → G → G → Rat, ∀ a b c d e, ∃ m : Int,
      (c1 a b c d e : Rat) / 2 - cob5Q β a b c d e = m := by
  rintro ⟨β, hβ⟩
  obtain ⟨m0, h0⟩ := hβ (true, false) (true, true) (false, true) (true, true) (false, true)
  have k0 : c1 (true, false) (true, true) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k0] at h0
  obtain ⟨m1, h1⟩ := hβ (false, false) (true, true) (false, true) (true, true) (false, true)
  have k1 : c1 (false, false) (true, true) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k1] at h1
  obtain ⟨m2, h2⟩ := hβ (true, false) (false, true) (false, true) (true, true) (false, true)
  have k2 : c1 (true, false) (false, true) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k2] at h2
  obtain ⟨m3, h3⟩ := hβ (true, false) (true, false) (true, true) (false, true) (true, true)
  have k3 : c1 (true, false) (true, false) (true, true) (false, true) (true, true) = 0 := by decide
  rw [k3] at h3
  obtain ⟨m4, h4⟩ := hβ (true, false) (true, true) (false, true) (true, true) (true, false)
  have k4 : c1 (true, false) (true, true) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k4] at h4
  obtain ⟨m5, h5⟩ := hβ (false, false) (true, true) (false, true) (true, true) (true, false)
  have k5 : c1 (false, false) (true, true) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k5] at h5
  obtain ⟨m6, h6⟩ := hβ (true, false) (false, true) (false, true) (true, true) (true, false)
  have k6 : c1 (true, false) (false, true) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k6] at h6
  obtain ⟨m7, h7⟩ := hβ (true, false) (true, true) (true, false) (true, true) (false, true)
  have k7 : c1 (true, false) (true, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k7] at h7
  obtain ⟨m8, h8⟩ := hβ (false, false) (true, true) (true, false) (true, true) (false, true)
  have k8 : c1 (false, false) (true, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k8] at h8
  obtain ⟨m9, h9⟩ := hβ (true, false) (false, true) (true, false) (true, true) (false, true)
  have k9 : c1 (true, false) (false, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k9] at h9
  obtain ⟨m10, h10⟩ := hβ (true, false) (true, false) (true, true) (true, false) (true, true)
  have k10 : c1 (true, false) (true, false) (true, true) (true, false) (true, true) = 0 := by decide
  rw [k10] at h10
  obtain ⟨m11, h11⟩ := hβ (true, false) (true, true) (true, false) (true, true) (true, false)
  have k11 : c1 (true, false) (true, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k11] at h11
  obtain ⟨m12, h12⟩ := hβ (false, false) (true, true) (true, false) (true, true) (true, false)
  have k12 : c1 (false, false) (true, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k12] at h12
  obtain ⟨m13, h13⟩ := hβ (true, false) (false, true) (true, false) (true, true) (true, false)
  have k13 : c1 (true, false) (false, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k13] at h13
  obtain ⟨m14, h14⟩ := hβ (true, true) (false, true) (true, false) (true, true) (false, true)
  have k14 : c1 (true, true) (false, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k14] at h14
  obtain ⟨m15, h15⟩ := hβ (false, true) (false, true) (true, false) (true, true) (false, true)
  have k15 : c1 (false, true) (false, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k15] at h15
  obtain ⟨m16, h16⟩ := hβ (true, false) (true, true) (true, true) (true, true) (false, true)
  have k16 : c1 (true, false) (true, true) (true, true) (true, true) (false, true) = 0 := by decide
  rw [k16] at h16
  obtain ⟨m17, h17⟩ := hβ (true, false) (true, true) (false, true) (false, true) (false, true)
  have k17 : c1 (true, false) (true, true) (false, true) (false, true) (false, true) = 0 := by decide
  rw [k17] at h17
  obtain ⟨m18, h18⟩ := hβ (true, false) (true, true) (false, true) (true, false) (true, true)
  have k18 : c1 (true, false) (true, true) (false, true) (true, false) (true, true) = 0 := by decide
  rw [k18] at h18
  obtain ⟨m19, h19⟩ := hβ (true, true) (false, true) (true, false) (true, true) (true, false)
  have k19 : c1 (true, true) (false, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k19] at h19
  obtain ⟨m20, h20⟩ := hβ (false, true) (false, true) (true, false) (true, true) (true, false)
  have k20 : c1 (false, true) (false, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k20] at h20
  obtain ⟨m21, h21⟩ := hβ (true, false) (true, true) (true, true) (true, true) (true, false)
  have k21 : c1 (true, false) (true, true) (true, true) (true, true) (true, false) = 0 := by decide
  rw [k21] at h21
  obtain ⟨m22, h22⟩ := hβ (true, false) (true, true) (false, true) (true, false) (false, true)
  have k22 : c1 (true, false) (true, true) (false, true) (true, false) (false, true) = 0 := by decide
  rw [k22] at h22
  obtain ⟨m23, h23⟩ := hβ (true, true) (false, true) (true, true) (false, true) (true, false)
  have k23 : c1 (true, true) (false, true) (true, true) (false, true) (true, false) = 0 := by decide
  rw [k23] at h23
  obtain ⟨m24, h24⟩ := hβ (false, true) (false, true) (true, true) (false, true) (true, false)
  have k24 : c1 (false, true) (false, true) (true, true) (false, true) (true, false) = 0 := by decide
  rw [k24] at h24
  obtain ⟨m25, h25⟩ := hβ (true, false) (true, true) (true, false) (false, true) (true, false)
  have k25 : c1 (true, false) (true, true) (true, false) (false, true) (true, false) = 0 := by decide
  rw [k25] at h25
  obtain ⟨m26, h26⟩ := hβ (true, false) (true, true) (false, true) (true, true) (true, true)
  have k26 : c1 (true, false) (true, true) (false, true) (true, true) (true, true) = 0 := by decide
  rw [k26] at h26
  obtain ⟨m27, h27⟩ := hβ (true, true) (false, true) (true, true) (true, false) (false, true)
  have k27 : c1 (true, true) (false, true) (true, true) (true, false) (false, true) = 1 := by decide
  rw [k27] at h27
  obtain ⟨m28, h28⟩ := hβ (false, true) (false, true) (true, true) (true, false) (false, true)
  have k28 : c1 (false, true) (false, true) (true, true) (true, false) (false, true) = 0 := by decide
  rw [k28] at h28
  obtain ⟨m29, h29⟩ := hβ (true, true) (true, false) (false, true) (true, true) (false, true)
  have k29 : c1 (true, true) (true, false) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k29] at h29
  obtain ⟨m30, h30⟩ := hβ (false, true) (true, false) (false, true) (true, true) (false, true)
  have k30 : c1 (false, true) (true, false) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k30] at h30
  obtain ⟨m31, h31⟩ := hβ (true, false) (true, true) (true, false) (false, true) (true, true)
  have k31 : c1 (true, false) (true, true) (true, false) (false, true) (true, true) = 1 := by decide
  rw [k31] at h31
  obtain ⟨m32, h32⟩ := hβ (true, true) (true, false) (false, true) (true, true) (true, false)
  have k32 : c1 (true, true) (true, false) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k32] at h32
  obtain ⟨m33, h33⟩ := hβ (false, true) (true, false) (false, true) (true, true) (true, false)
  have k33 : c1 (false, true) (true, false) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k33] at h33
  obtain ⟨m34, h34⟩ := hβ (true, false) (true, true) (true, false) (true, false) (true, false)
  have k34 : c1 (true, false) (true, true) (true, false) (true, false) (true, false) = 0 := by decide
  rw [k34] at h34
  obtain ⟨m35, h35⟩ := hβ (true, true) (true, false) (true, true) (false, true) (true, false)
  have k35 : c1 (true, true) (true, false) (true, true) (false, true) (true, false) = 0 := by decide
  rw [k35] at h35
  obtain ⟨m36, h36⟩ := hβ (true, false) (false, true) (true, true) (false, true) (true, false)
  have k36 : c1 (true, false) (false, true) (true, true) (false, true) (true, false) = 0 := by decide
  rw [k36] at h36
  obtain ⟨m37, h37⟩ := hβ (true, false) (true, true) (true, false) (true, true) (true, true)
  have k37 : c1 (true, false) (true, true) (true, false) (true, true) (true, true) = 0 := by decide
  rw [k37] at h37
  obtain ⟨m38, h38⟩ := hβ (true, true) (true, false) (true, true) (true, false) (false, true)
  have k38 : c1 (true, true) (true, false) (true, true) (true, false) (false, true) = 0 := by decide
  rw [k38] at h38
  obtain ⟨m39, h39⟩ := hβ (true, false) (false, true) (true, true) (true, false) (false, true)
  have k39 : c1 (true, false) (false, true) (true, true) (true, false) (false, true) = 1 := by decide
  rw [k39] at h39
  obtain ⟨m40, h40⟩ := hβ (true, true) (true, true) (true, false) (true, true) (false, true)
  have k40 : c1 (true, true) (true, true) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k40] at h40
  obtain ⟨m41, h41⟩ := hβ (true, true) (false, true) (false, false) (true, true) (false, true)
  have k41 : c1 (true, true) (false, true) (false, false) (true, true) (false, true) = 0 := by decide
  rw [k41] at h41
  obtain ⟨m42, h42⟩ := hβ (true, true) (false, true) (true, false) (false, true) (false, true)
  have k42 : c1 (true, true) (false, true) (true, false) (false, true) (false, true) = 1 := by decide
  rw [k42] at h42
  obtain ⟨m43, h43⟩ := hβ (true, true) (false, true) (true, false) (true, false) (true, true)
  have k43 : c1 (true, true) (false, true) (true, false) (true, false) (true, true) = 1 := by decide
  rw [k43] at h43
  obtain ⟨m44, h44⟩ := hβ (true, true) (true, true) (true, false) (true, true) (true, false)
  have k44 : c1 (true, true) (true, true) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k44] at h44
  obtain ⟨m45, h45⟩ := hβ (true, true) (false, true) (false, false) (true, true) (true, false)
  have k45 : c1 (true, true) (false, true) (false, false) (true, true) (true, false) = 0 := by decide
  rw [k45] at h45
  obtain ⟨m46, h46⟩ := hβ (true, true) (false, true) (true, false) (false, true) (true, false)
  have k46 : c1 (true, true) (false, true) (true, false) (false, true) (true, false) = 0 := by decide
  rw [k46] at h46
  obtain ⟨m47, h47⟩ := hβ (true, true) (true, true) (true, true) (false, true) (true, false)
  have k47 : c1 (true, true) (true, true) (true, true) (false, true) (true, false) = 0 := by decide
  rw [k47] at h47
  obtain ⟨m48, h48⟩ := hβ (true, true) (false, true) (false, true) (false, true) (true, false)
  have k48 : c1 (true, true) (false, true) (false, true) (false, true) (true, false) = 0 := by decide
  rw [k48] at h48
  obtain ⟨m49, h49⟩ := hβ (true, true) (false, true) (true, false) (true, true) (true, true)
  have k49 : c1 (true, true) (false, true) (true, false) (true, true) (true, true) = 0 := by decide
  rw [k49] at h49
  obtain ⟨m50, h50⟩ := hβ (true, true) (true, true) (true, true) (true, false) (false, true)
  have k50 : c1 (true, true) (true, true) (true, true) (true, false) (false, true) = 1 := by decide
  rw [k50] at h50
  obtain ⟨m51, h51⟩ := hβ (true, true) (false, true) (false, true) (true, false) (false, true)
  have k51 : c1 (true, true) (false, true) (false, true) (true, false) (false, true) = 0 := by decide
  rw [k51] at h51
  obtain ⟨m52, h52⟩ := hβ (true, true) (false, true) (true, true) (true, true) (true, false)
  have k52 : c1 (true, true) (false, true) (true, true) (true, true) (true, false) = 0 := by decide
  rw [k52] at h52
  obtain ⟨m53, h53⟩ := hβ (true, true) (false, true) (true, true) (false, true) (false, false)
  have k53 : c1 (true, true) (false, true) (true, true) (false, true) (false, false) = 0 := by decide
  rw [k53] at h53
  obtain ⟨m54, h54⟩ := hβ (true, true) (true, false) (false, true) (true, true) (true, true)
  have k54 : c1 (true, true) (true, false) (false, true) (true, true) (true, true) = 0 := by decide
  rw [k54] at h54
  obtain ⟨m55, h55⟩ := hβ (true, true) (false, true) (true, true) (false, true) (true, true)
  have k55 : c1 (true, true) (false, true) (true, true) (false, true) (true, true) = 1 := by decide
  rw [k55] at h55
  obtain ⟨m56, h56⟩ := hβ (true, true) (false, true) (true, true) (false, false) (false, true)
  have k56 : c1 (true, true) (false, true) (true, true) (false, false) (false, true) = 0 := by decide
  rw [k56] at h56
  obtain ⟨m57, h57⟩ := hβ (true, true) (false, true) (true, true) (true, false) (true, false)
  have k57 : c1 (true, true) (false, true) (true, true) (true, false) (true, false) = 0 := by decide
  rw [k57] at h57
  obtain ⟨m58, h58⟩ := hβ (true, true) (false, true) (true, true) (false, false) (true, false)
  have k58 : c1 (true, true) (false, true) (true, true) (false, false) (true, false) = 0 := by decide
  rw [k58] at h58
  obtain ⟨m59, h59⟩ := hβ (true, true) (false, true) (true, true) (true, false) (false, false)
  have k59 : c1 (true, true) (false, true) (true, true) (true, false) (false, false) = 0 := by decide
  rw [k59] at h59
  obtain ⟨m60, h60⟩ := hβ (true, true) (true, false) (true, true) (true, true) (false, true)
  have k60 : c1 (true, true) (true, false) (true, true) (true, true) (false, true) = 0 := by decide
  rw [k60] at h60
  obtain ⟨m61, h61⟩ := hβ (true, true) (false, true) (true, true) (true, true) (true, true)
  have k61 : c1 (true, true) (false, true) (true, true) (true, true) (true, true) = 0 := by decide
  rw [k61] at h61
  obtain ⟨m62, h62⟩ := hβ (true, true) (true, false) (false, true) (false, true) (false, true)
  have k62 : c1 (true, true) (true, false) (false, true) (false, true) (false, true) = 0 := by decide
  rw [k62] at h62
  obtain ⟨m63, h63⟩ := hβ (true, true) (true, false) (false, true) (true, false) (true, true)
  have k63 : c1 (true, true) (true, false) (false, true) (true, false) (true, true) = 0 := by decide
  rw [k63] at h63
  obtain ⟨m64, h64⟩ := hβ (true, true) (true, false) (false, true) (true, false) (false, true)
  have k64 : c1 (true, true) (true, false) (false, true) (true, false) (false, true) = 0 := by decide
  rw [k64] at h64
  obtain ⟨m65, h65⟩ := hβ (true, true) (false, false) (false, true) (true, true) (false, true)
  have k65 : c1 (true, true) (false, false) (false, true) (true, true) (false, true) = 0 := by decide
  rw [k65] at h65
  obtain ⟨m66, h66⟩ := hβ (true, true) (true, false) (true, false) (false, true) (true, true)
  have k66 : c1 (true, true) (true, false) (true, false) (false, true) (true, true) = 0 := by decide
  rw [k66] at h66
  obtain ⟨m67, h67⟩ := hβ (true, true) (false, false) (false, true) (true, true) (true, false)
  have k67 : c1 (true, true) (false, false) (false, true) (true, true) (true, false) = 0 := by decide
  rw [k67] at h67
  obtain ⟨m68, h68⟩ := hβ (true, true) (false, false) (true, false) (true, true) (false, true)
  have k68 : c1 (true, true) (false, false) (true, false) (true, true) (false, true) = 0 := by decide
  rw [k68] at h68
  obtain ⟨m69, h69⟩ := hβ (true, true) (true, false) (false, false) (true, true) (false, true)
  have k69 : c1 (true, true) (true, false) (false, false) (true, true) (false, true) = 0 := by decide
  rw [k69] at h69
  obtain ⟨m70, h70⟩ := hβ (true, true) (true, false) (true, false) (true, false) (true, true)
  have k70 : c1 (true, true) (true, false) (true, false) (true, false) (true, true) = 0 := by decide
  rw [k70] at h70
  obtain ⟨m71, h71⟩ := hβ (true, true) (false, false) (true, false) (true, true) (true, false)
  have k71 : c1 (true, true) (false, false) (true, false) (true, true) (true, false) = 0 := by decide
  rw [k71] at h71
  obtain ⟨m72, h72⟩ := hβ (true, true) (true, false) (false, false) (true, true) (true, false)
  have k72 : c1 (true, true) (true, false) (false, false) (true, true) (true, false) = 0 := by decide
  rw [k72] at h72
  obtain ⟨m73, h73⟩ := hβ (true, true) (true, false) (true, true) (false, true) (false, false)
  have k73 : c1 (true, true) (true, false) (true, true) (false, true) (false, false) = 0 := by decide
  rw [k73] at h73
  obtain ⟨m74, h74⟩ := hβ (true, true) (true, false) (true, true) (false, true) (true, true)
  have k74 : c1 (true, true) (true, false) (true, true) (false, true) (true, true) = 0 := by decide
  rw [k74] at h74
  obtain ⟨m75, h75⟩ := hβ (true, true) (true, false) (true, true) (false, false) (false, true)
  have k75 : c1 (true, true) (true, false) (true, true) (false, false) (false, true) = 0 := by decide
  rw [k75] at h75
  obtain ⟨m76, h76⟩ := hβ (true, true) (true, false) (true, true) (true, false) (true, false)
  have k76 : c1 (true, true) (true, false) (true, true) (true, false) (true, false) = 0 := by decide
  rw [k76] at h76
  obtain ⟨m77, h77⟩ := hβ (true, true) (true, false) (true, true) (false, false) (true, false)
  have k77 : c1 (true, true) (true, false) (true, true) (false, false) (true, false) = 0 := by decide
  rw [k77] at h77
  obtain ⟨m78, h78⟩ := hβ (true, true) (true, false) (true, true) (true, false) (false, false)
  have k78 : c1 (true, true) (true, false) (true, true) (true, false) (false, false) = 0 := by decide
  rw [k78] at h78
  obtain ⟨m79, h79⟩ := hβ (true, true) (true, false) (true, true) (true, true) (true, true)
  have k79 : c1 (true, true) (true, false) (true, true) (true, true) (true, true) = 0 := by decide
  rw [k79] at h79
  obtain ⟨m80, h80⟩ := hβ (true, true) (true, true) (true, true) (false, true) (true, true)
  have k80 : c1 (true, true) (true, true) (true, true) (false, true) (true, true) = 1 := by decide
  rw [k80] at h80
  obtain ⟨m81, h81⟩ := hβ (true, true) (true, true) (true, true) (true, false) (true, true)
  have k81 : c1 (true, true) (true, true) (true, true) (true, false) (true, true) = 1 := by decide
  rw [k81] at h81
  simp only [cob5Q, add, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false] at *
  have e : ((2 * m0 + -2 * m1 + 2 * m2 + 2 * m3 + 2 * m4 + -2 * m5 + 2 * m6 + 2 * m7 + -2 * m8 + 2 * m9 + 2 * m10 + 2 * m11 + -2 * m12 + 2 * m13 + 2 * m14 + -2 * m15 + -2 * m16 + 2 * m17 + 2 * m18 + 2 * m19 + -2 * m20 + -2 * m21 + -2 * m22 + 2 * m23 + -2 * m24 + -2 * m25 + -2 * m26 + 2 * m27 + -2 * m28 + 2 * m29 + -2 * m30 + 2 * m31 + 2 * m32 + -2 * m33 + 2 * m34 + 2 * m35 + 2 * m36 + -2 * m37 + 2 * m38 + 2 * m39 + 2 * m40 + -2 * m41 + 2 * m42 + 2 * m43 + 2 * m44 + -2 * m45 + 2 * m46 + 2 * m47 + -2 * m48 + -2 * m49 + 2 * m50 + -2 * m51 + 2 * m52 + -2 * m53 + -2 * m54 + 2 * m55 + 2 * m56 + 2 * m57 + 2 * m58 + -2 * m59 + -2 * m60 + 2 * m61 + 2 * m62 + 2 * m63 + -2 * m64 + 2 * m65 + 2 * m66 + 2 * m67 + 2 * m68 + -2 * m69 + 2 * m70 + 2 * m71 + -2 * m72 + -2 * m73 + 2 * m74 + 2 * m75 + 2 * m76 + 2 * m77 + -2 * m78 + 2 * m79 + 2 * m80 + 2 * m81 : Int) : Rat) = 9 := by
    push_cast
    grind
  have e' : (2 * m0 + -2 * m1 + 2 * m2 + 2 * m3 + 2 * m4 + -2 * m5 + 2 * m6 + 2 * m7 + -2 * m8 + 2 * m9 + 2 * m10 + 2 * m11 + -2 * m12 + 2 * m13 + 2 * m14 + -2 * m15 + -2 * m16 + 2 * m17 + 2 * m18 + 2 * m19 + -2 * m20 + -2 * m21 + -2 * m22 + 2 * m23 + -2 * m24 + -2 * m25 + -2 * m26 + 2 * m27 + -2 * m28 + 2 * m29 + -2 * m30 + 2 * m31 + 2 * m32 + -2 * m33 + 2 * m34 + 2 * m35 + 2 * m36 + -2 * m37 + 2 * m38 + 2 * m39 + 2 * m40 + -2 * m41 + 2 * m42 + 2 * m43 + 2 * m44 + -2 * m45 + 2 * m46 + 2 * m47 + -2 * m48 + -2 * m49 + 2 * m50 + -2 * m51 + 2 * m52 + -2 * m53 + -2 * m54 + 2 * m55 + 2 * m56 + 2 * m57 + 2 * m58 + -2 * m59 + -2 * m60 + 2 * m61 + 2 * m62 + 2 * m63 + -2 * m64 + 2 * m65 + 2 * m66 + 2 * m67 + 2 * m68 + -2 * m69 + 2 * m70 + 2 * m71 + -2 * m72 + -2 * m73 + 2 * m74 + 2 * m75 + 2 * m76 + 2 * m77 + -2 * m78 + 2 * m79 + 2 * m80 + 2 * m81 : Int) = 9 := by exact_mod_cast e
  omega

/-! ## The Cartan triple on the signed words -/

/-- The word `X^{a₁} Z^{a₂}` as an integer matrix. -/
def word (a : G) : Ladder.M2 :=
  Ladder.mul (if a.1 then ⟨0, 1, 1, 0⟩ else Ladder.one2) (if a.2 then ⟨1, 0, 0, -1⟩ else Ladder.one2)

def cart (a b c : G) : Int := Ladder.tr (Ladder.mul (word a) (Ladder.br (word b) (word c)))

/-- The commutator sign of `ω`: `1` when `W(a)`, `W(b)` anticommute. -/
def comm (a b : G) : Int := (om a b + om b a) % 2

theorem cartan_support :
    allG.all (fun a => allG.all fun b => allG.all fun c =>
      (cart a b c).natAbs == 4 * (comm a b * comm b c * comm c a).natAbs) = true := by
  decide +kernel

/-- A multiple of 4 everywhere; halved again (values `±1/2`) it fails the 3-cocycle condition
modulo integers. -/
theorem cartan_not_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => cart a b c % 4 == 0) = true ∧
    allG.any (fun a => allG.any fun b => allG.any fun c => allG.any fun d =>
      d4I cart a b c d % 8 != 0) = true := by
  decide +kernel

end ObeliskV6.Bridges.LadderFive
