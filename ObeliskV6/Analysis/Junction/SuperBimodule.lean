import Mathlib

/-!
# The q-type seam: no square root of parity, the pivotal square root, four marks, and the group of
order 32 on eight dimensions

A simple q-type object `D` of a supercategory has endomorphism superalgebra
`Cl₁ = ℂ·1 ⊕ ℂ·γ`, `γ² = 1`, `γ` odd (Aasen–Lake–Walker, *Fermion condensation and super pivotal
categories*, J. Math. Phys. 60 (2019) 121901, §2; used in prose). Its parity automorphism is
`α(a + bγ) = a − bγ`. The physical transfer `U` of `Junction.Compensator` has `U² = P`; this
module asks where on q-type seams such a square root of parity can live.

## 1. One seam: no covariant square root, but a pivotal one

An element `a + bγ` is the pair `(a, b)`. A grading-preserving unital map is `(a, b) ↦ (a, cb)`
(`gr c`), or `(ā, c b̄)` if conjugate-linear (`grConj c`).
* `gr_mul_iff`: `gr c` is multiplicative exactly when `c² = 1`; `grConj_mul_iff` the same.
* `no_square_root_of_parity`: no multiplicative `gr c` has `gr c ∘ gr c = α`; and
  `grConj_sq_ne_parity`: no `grConj c` squares to `α`, multiplicative or not. So the even
  automorphisms of `Cl₁` form `ℤ/2` and none is a square root of parity: a fourth-order transfer
  squaring to parity cannot normalise the algebra of one fixed q-type seam.
* `gr_superAnti_iff`: `gr c` is a super anti-automorphism (`d(xy) = (−1)^{|x||y|} d(y) d(x)`)
  exactly when `c² = −1`, and then `superAnti_sq`: `gr c ∘ gr c = α`. The order-reversing pivotal
  operation is a fourth root of the identity squaring to parity.
* `grConj_superAnti_sq`: a conjugate-linear super anti-automorphism (`c = ±i` again) squares to the
  identity. So physical antiunitarity on one seam cannot be the pivotal duality.
* `odd_iso_sq`: the odd bimodule map `j(x) = α(x)γ` from the untwisted to the parity-twisted
  bimodule has `j ∘ j = −1`, a scalar, not parity.

Not formalised (graded Morita theory, cited in prose): the even Picard group of `Cl₁` is `ℤ/2`,
the twisted bimodules `B₁`, `B_α`, so no invertible bimodule is a square root of `B_α` either.

## 2. Four marks are necessary

* `stabilizer_central`: let `Q₈` act on marks, with the centre `p = −1` fixing every mark, and let
  each stabiliser act on the odd generator of its mark by a sign character `s` with `s p = −1`.
  Every noncentral element of `Q₈` squares to `p`, so `s p = s(g)² = 1` for it; hence the
  stabiliser is the centre.
* `four_marks`: every orbit has at least four elements.

## 3. Four marks suffice for the group of order 32

`G` is `ℤ/4 ⊕ ℤ/4` (the commuting gates `ê`, `m̂`) extended by the orientation transport `t` with
`t(x, y)t⁻¹ = (−y, −x)` and `t² = p = (2, 2)`; an element is `(x, y, s)` for `(x, y) tˢ`.
* `G_assoc`, `quaternion_relations`: `u = ê + m̂`, `u² = t² = p`, `t u t⁻¹ = u⁻¹`.
* The marks are the cosets of `L = ⟨ê, p⟩` (order 8), with representatives `(0, j, s)`, and the
  character `χ(ê) = 1`, `χ(p) = −1` (`χ(x, y, 0) = (−1)^{y/2}` on `L`). `inL`: the transport
  `h(g, x) = s_{gx}⁻¹ g s_x` lies in `L`. `sign_cocycle`: `ε(gh, x) = ε(g, hx) ε(h, x)`.
* On `ℂ⁸ = ⊕ₓ ℂ^{1|1}` with basis `|x, r⟩`, `R_g |x, r⟩ = ε(g, x)^r |gx, r⟩` (conjugate-linear when
  `g` contains `t`; all entries are real). `R_mul`: `R_{gh} = R_g R_h`. `R_p`: `R_p` is the
  parity `(−1)^r`. `R_faithful`: `R_g = 1` only for `g = 1`. `R_gamma`: `R_g γ_x = ε(g, x) γ_{gx} R_g`,
  so the representation normalises the q-type algebras of the four marks.
So the comparison group of order 32 acts faithfully on eight dimensions while keeping a q-type
algebra on every mark; Lean proves at least four marks (`four_marks`) and constructs the faithful
eight-dimensional action, while "eight is the least" (from four marks times two states per mark) is
a prose dimension count.

Next: the non-invertible super-bimodule seam itself (balanced composition, harmonic
recoupling, left and right adjunctions); the no-go for the transfer as an even equivalence
2-cell; the two closure conventions.
-/

namespace Obelisk.Junction.Seam

open Complex

/-! ### 1. The algebra `Cl₁` -/

/-- `a + bγ` as `(a, b)`. -/
abbrev Cl1 := ℂ × ℂ

/-- The product in `Cl₁`: `(a + bγ)(c + dγ) = (ac + bd) + (ad + bc)γ`. -/
def mul (x y : Cl1) : Cl1 := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The parity automorphism. -/
def α (x : Cl1) : Cl1 := (x.1, -x.2)

/-- The grading-preserving unital linear map with `γ ↦ cγ`. -/
def gr (c : ℂ) (x : Cl1) : Cl1 := (x.1, c * x.2)

/-- The grading-preserving unital conjugate-linear map with `γ ↦ cγ`. -/
def grConj (c : ℂ) (x : Cl1) : Cl1 := (starRingEnd ℂ x.1, c * starRingEnd ℂ x.2)

/-- `f` is multiplicative. -/
def IsMul (f : Cl1 → Cl1) : Prop := ∀ x y, f (mul x y) = mul (f x) (f y)

/-- The even and odd parts. -/
def ev (x : Cl1) : Cl1 := (x.1, 0)
def od (x : Cl1) : Cl1 := (0, x.2)

/-- `f` is a super anti-automorphism: `f(xy) = (−1)^{|x||y|} f(y) f(x)` on homogeneous parts. -/
def IsSuperAnti (f : Cl1 → Cl1) : Prop :=
  ∀ x y, f (mul x y) = mul (f (ev y)) (f (ev x)) + mul (f (od y)) (f (ev x)) +
    mul (f (ev y)) (f (od x)) - mul (f (od y)) (f (od x))

theorem gr_mul_iff (c : ℂ) : IsMul (gr c) ↔ c ^ 2 = 1 := by
  constructor
  · intro h
    have := congrArg Prod.fst (h (0, 1) (0, 1))
    simp [gr, mul] at this
    linear_combination -this
  · intro hc x y
    simp only [gr, mul, Prod.mk.injEq]
    constructor
    · linear_combination (-(x.2 * y.2)) * hc
    · ring

theorem grConj_mul_iff (c : ℂ) : IsMul (grConj c) ↔ c ^ 2 = 1 := by
  constructor
  · intro h
    have := congrArg Prod.fst (h (0, 1) (0, 1))
    simp [grConj, mul] at this
    linear_combination -this
  · intro hc x y
    simp only [grConj, mul, map_add, map_mul, Prod.mk.injEq]
    constructor
    · linear_combination (-(starRingEnd ℂ x.2 * starRingEnd ℂ y.2)) * hc
    · ring

/-- **No even automorphism of `Cl₁` is a square root of parity.** -/
theorem no_square_root_of_parity (c : ℂ) (h : IsMul (gr c)) : gr c ∘ gr c ≠ α := by
  rw [gr_mul_iff] at h
  intro e
  have := congrArg Prod.snd (congrFun e (0, 1))
  simp [gr, α] at this
  have h2 : c * c = c ^ 2 := by ring
  rw [h2, h] at this
  norm_num at this

/-- **No conjugate-linear grading-preserving map squares to parity.** -/
theorem grConj_sq_ne_parity (c : ℂ) : grConj c ∘ grConj c ≠ α := by
  intro e
  have := congrArg Prod.snd (congrFun e (0, 1))
  simp [grConj, α] at this
  have h1 := congrArg Complex.re this
  rw [Complex.mul_conj] at h1
  simp at h1
  linarith [Complex.normSq_nonneg c]

/-- **The pivotal square root.** `γ ↦ cγ` is a super anti-automorphism exactly when `c² = −1`. -/
theorem gr_superAnti_iff (c : ℂ) : IsSuperAnti (gr c) ↔ c ^ 2 = -1 := by
  constructor
  · intro h
    have := congrArg Prod.fst (h (0, 1) (0, 1))
    simp [gr, mul, ev, od] at this
    linear_combination this
  · intro hc x y
    simp only [gr, mul, ev, od]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub]
      linear_combination (x.2 * y.2) * hc
    · simp only [Prod.snd_add, Prod.snd_sub]
      ring

/-- The pivotal operation squares to parity. -/
theorem superAnti_sq (c : ℂ) (h : IsSuperAnti (gr c)) : gr c ∘ gr c = α := by
  rw [gr_superAnti_iff] at h
  funext x
  simp only [Function.comp_apply, gr, α, Prod.mk.injEq, true_and]
  linear_combination x.2 * h

/-- A conjugate-linear super anti-automorphism squares to the identity. -/
theorem grConj_superAnti_sq (c : ℂ) (h : c ^ 2 = -1) : grConj c ∘ grConj c = id := by
  have hn : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj]
    have : Complex.normSq c = 1 := by
      have h2 := congrArg Complex.normSq h
      rw [map_pow, Complex.normSq_neg, Complex.normSq_one] at h2
      nlinarith [Complex.normSq_nonneg c]
    rw [this]; simp
  funext x
  simp only [Function.comp_apply, grConj, id, map_mul, Complex.conj_conj]
  rw [← mul_assoc, mul_comm c, hn, one_mul]

/-- The odd bimodule map `j(x) = α(x)γ`. -/
def j (x : Cl1) : Cl1 := mul (α x) (0, 1)

/-- **The odd identification squares to `−1`, a scalar, not parity.** -/
theorem odd_iso_sq (x : Cl1) : j (j x) = -x := by
  simp only [j, mul, α]; ext <;> simp

/-! ### 2. Four marks -/

/-- Every element of `Q₈` is `1`, the centre `−1`, or squares to the centre. -/
theorem q8_squares :
    ∀ g : QuaternionGroup 2, g = 1 ∨ g = QuaternionGroup.a 2 ∨ g ^ 2 = QuaternionGroup.a 2 := by
  decide

/-- **The stabiliser of a q-type mark is the centre.** If a subgroup `H ≤ Q₈` has a sign
character `s` with `s(−1) = −1`, then `H ⊆ {1, −1}`. -/
theorem stabilizer_central (H : Subgroup (QuaternionGroup 2)) (s : H →* ℤˣ)
    (hp : QuaternionGroup.a 2 ∈ H) (hs : s ⟨_, hp⟩ = -1) :
    ∀ g ∈ H, g = 1 ∨ g = QuaternionGroup.a 2 := by
  intro g hg
  rcases q8_squares g with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have : s ⟨g, hg⟩ ^ 2 = s ⟨_, hp⟩ := by
      rw [← map_pow]; congr 1; ext; simp [h]
    rw [hs, Int.units_sq] at this
    exact absurd this (by decide)

/-- **Every orbit of q-type marks has at least four elements.** -/
theorem four_marks {X : Type*} [MulAction (QuaternionGroup 2) X] (x : X)
    (s : MulAction.stabilizer (QuaternionGroup 2) x →* ℤˣ)
    (hp : QuaternionGroup.a 2 ∈ MulAction.stabilizer (QuaternionGroup 2) x)
    (hs : s ⟨_, hp⟩ = -1) [Fintype (MulAction.orbit (QuaternionGroup 2) x)]
    [Fintype (MulAction.stabilizer (QuaternionGroup 2) x)] :
    4 ≤ Fintype.card (MulAction.orbit (QuaternionGroup 2) x) := by
  have key := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (QuaternionGroup 2) x
  rw [QuaternionGroup.card] at key
  have hle : Fintype.card (MulAction.stabilizer (QuaternionGroup 2) x) ≤ 2 := by
    have hsub := stabilizer_central _ s hp hs
    calc Fintype.card (MulAction.stabilizer (QuaternionGroup 2) x)
        ≤ Fintype.card ({1, QuaternionGroup.a 2} : Finset (QuaternionGroup 2)) := by
          apply Fintype.card_le_of_injective (fun g => ⟨g.1, by
            rcases hsub g.1 g.2 with h | h <;> simp [h]⟩)
          intro a b hab; ext; simpa using congrArg Subtype.val hab
      _ ≤ 2 := by decide
  have hpos : 0 < Fintype.card (MulAction.stabilizer (QuaternionGroup 2) x) :=
    Fintype.card_pos
  nlinarith

/-! ### 3. The group of order 32 on four marks -/

/-- `(x, y, s)` stands for `(x, y) tˢ`. -/
abbrev G := ZMod 4 × ZMod 4 × ZMod 2

/-- `t (x, y) t⁻¹ = (−y, −x)`. -/
def τ (a : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 := (-a.2, -a.1)

/-- The product, with `t² = p = (2, 2)`. -/
def gmul (g h : G) : G :=
  let b := if g.2.2 = 1 then τ (h.1, h.2.1) else (h.1, h.2.1)
  let c : ZMod 4 × ZMod 4 := if g.2.2 = 1 ∧ h.2.2 = 1 then (2, 2) else (0, 0)
  (g.1 + b.1 + c.1, g.2.1 + b.2 + c.2, g.2.2 + h.2.2)

def gone : G := (0, 0, 0)
def ge : G := (1, 0, 0)
def gm : G := (0, 1, 0)
def gu : G := (1, 1, 0)
def gt : G := (0, 0, 1)
def gp : G := (2, 2, 0)

theorem G_assoc : ∀ a b c : G, gmul (gmul a b) c = gmul a (gmul b c) := by decide +kernel

theorem G_one : ∀ a : G, gmul gone a = a ∧ gmul a gone = a := by decide +kernel

/-- The inverse: `(a)⁻¹ = −a`, `(a t)⁻¹ = (−τ a + p) t`. -/
def ginv (g : G) : G := if g.2.2 = 0 then (-g.1, -g.2.1, 0) else (g.2.1 + 2, g.1 + 2, 1)

theorem G_inv : ∀ a : G, gmul a (ginv a) = gone ∧ gmul (ginv a) a = gone := by decide +kernel

/-- **The quaternion relations**: `u² = t² = p`, `t u = (p u) t` (that is, `t u t⁻¹ = u⁻¹`),
`ê m̂ = u`, and `t ê t⁻¹ = −m̂`. -/
theorem quaternion_relations :
    gmul gu gu = gp ∧ gmul gt gt = gp ∧ gmul gt gu = gmul (gmul gp gu) gt ∧ gmul ge gm = gu ∧
      gmul (gmul gt ge) (ginv gt) = (0, 3, 0) := by
  decide +kernel

/-- The marks: `(j, 0)` is the coset of `(0, j, 0)`, `(j, 1)` the coset of `(j, 0, 1)`. -/
abbrev Mark := ZMod 2 × ZMod 2

/-- Reduction mod 2. -/
def r2 (a : ZMod 4) : ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2) a

/-- The coset representative of a mark. -/
def rep (x : Mark) : G := if x.2 = 0 then (0, x.1.val, 0) else (x.1.val, 0, 1)

/-- The mark of the coset `g L`. -/
def markOf (g : G) : Mark := if g.2.2 = 0 then (r2 g.2.1, 0) else (r2 g.1, 1)

/-- The action on marks. -/
def act (g : G) (x : Mark) : Mark := markOf (gmul g (rep x))

/-- Membership in `L = ⟨ê, p⟩`. -/
def inL (l : G) : Prop := l.2.2 = 0 ∧ (l.2.1 = 0 ∨ l.2.1 = 2)

instance : DecidablePred inL := fun l => by unfold inL; infer_instance

/-- The character `χ(ê) = 1`, `χ(p) = −1` on `L`. -/
def χ (l : G) : ℤ := if l.2.1 = 0 then 1 else -1

/-- The transport `h(g, x) = s_{gx}⁻¹ g s_x`. -/
def hh (g : G) (x : Mark) : G := gmul (ginv (rep (act g x))) (gmul g (rep x))

/-- The sign `ε(g, x) = χ(h(g, x))`. -/
def ε (g : G) (x : Mark) : ℤ := χ (hh g x)

theorem rep_markOf : ∀ x : Mark, markOf (rep x) = x := by decide +kernel

theorem act_mul : ∀ (g h : G) (x : Mark), act (gmul g h) x = act g (act h x) := by decide +kernel

/-- The transport lands in `L`. -/
theorem inL_hh : ∀ (g : G) (x : Mark), inL (hh g x) := by decide +kernel

/-- **The sign cocycle** `ε(gh, x) = ε(g, hx) ε(h, x)`. -/
theorem sign_cocycle : ∀ (g h : G) (x : Mark), ε (gmul g h) x = ε g (act h x) * ε h x := by
  decide +kernel

/-- A basis vector `|x, r⟩` with a sign. -/
abbrev SV := ℤ × (Mark × ZMod 2)

/-- `R_g |x, r⟩ = ε(g, x)^r |gx, r⟩`. -/
def R (g : G) (v : Mark × ZMod 2) : SV :=
  (if v.2 = 0 then 1 else ε g v.1, (act g v.1, v.2))

/-- `R_g` applied to a signed vector. -/
def Rs (g : G) (w : SV) : SV := ((R g w.2).1 * w.1, (R g w.2).2)

/-- **`R` is a representation.** -/
theorem R_mul : ∀ (g h : G) (v : Mark × ZMod 2), R (gmul g h) v = Rs g (R h v) := by decide +kernel

/-- **The centre acts as parity.** -/
theorem R_p : ∀ v : Mark × ZMod 2, R gp v = (if v.2 = 0 then 1 else -1, v) := by decide +kernel

/-- **The representation is faithful.** -/
theorem R_faithful : ∀ g : G, (∀ v : Mark × ZMod 2, R g v = (1, v)) → g = gone := by decide +kernel

/-- The odd generator `γ_x` of the mark `x`: `γ_x |y, r⟩ = δ_{xy} |y, r + 1⟩`. -/
def γ (x : Mark) (w : SV) : Option SV :=
  if w.2.1 = x then some (w.1, (w.2.1, w.2.2 + 1)) else none

/-- **The representation normalises the q-type algebras**: `R_g γ_x = ε(g, x) γ_{gx} R_g`. -/
theorem R_gamma : ∀ (g : G) (x : Mark) (v : Mark × ZMod 2),
    (γ x (1, v)).map (Rs g) = (γ (act g x) (R g v)).map (fun w => (ε g x * w.1, w.2)) := by
  decide +kernel

end Obelisk.Junction.Seam
