import ObeliskV6.Bridges.MirrorExtension
import ObeliskV6.Bridges.TwoCategoryDatum
import ObeliskV6.Cited.FusionExtensions

/-!
# Join: the mirror in a fusion 2-category over the Klein datum

Lean core only. Joins `Bridges.TwoCategoryDatum` (the pointed datum `2Vect^π_K`, `K = ℤ/2 × ℤ/2`,
`π = ω ⌣ σ`, with `A = Vect`) and `Bridges.MirrorExtension` (the group `D₈ = K ⋊ ℤ/2`, the
mirror acting by the swap `X ↔ Z`, and the 2-cocycle `w`) to `Cited.FusionExtensions`
(Johnson-Freyd–Yu; Décoppet–Yu).

**The question.** A fusion 2-category whose invertible objects form the Klein datum, with a
non-invertible object `D` implementing the mirror.

**Two boundaries, and what is true.**

1. *No non-invertible object over `A = Vect`.* An extension of `2Vect^π_K` keeps the
   endomorphisms of the unit, `Vect`; by Johnson-Freyd–Yu Theorem A every simple object of such a
   fusion 2-category is invertible (quoted in `Cited.FusionExtensions`; used here in prose). So
   `D` cannot be added to the Klein datum as it stands; the mirror can enter only as an invertible object, or after a
   subgroup is gauged (3. below), which changes the invertible objects.
2. *The mirror does not preserve `π`.* `mirror_moves_pi`: `(swap*π − π)/2` is not a coboundary
   over `ℚ/ℤ`. Detector: the loop sum `J` of `Cocycles.Z2xZ2` at `(X, Z)` is `0` for `swap*π`
   and `1` for `π`; it kills coboundaries and is an integer on integer cochains. In mod-2 terms
   `π = x₁x₂³/2` and `swap*π = x₁³x₂/2`. So the mirror is not a symmetry of `2Vect^π_K` itself,
   for any `D`, invertible or not.
   What is mirror-symmetric: `πₛ = π + swap*π` (`piS_swap`), still not a coboundary
   (`piS_not_coboundary_Q`), `= x₁x₂(x₁² + x₂²)/2`, and it **extends to `D₈`**:
   `pt = w ⌣ x ⌣ x`, `x` the character of `D₈` that is `x₁ + x₂` on `K`, is a 4-cocycle mod 2 on
   `D₈` (`pt_cocycle`, by the Leibniz rule and `x` a homomorphism mod 2) whose restriction to `K`
   is `πₛ` up to the coboundary of an explicit 3-cochain `Bs` (`pt_restricts`;
   over `ℚ/ℤ`: `piS_extends`). So `2Vect^{πₛ}_K` extends to the pointed `2Vect^{π̃}_{D₈}`,
   `π̃ = pt/2`, in which the mirror is an invertible object.
3. *The non-invertible mirror: gauge `⟨X⟩` in `D₈`.* With `H = ⟨X⟩ ⊂ D₈`, the conditions of
   Décoppet–Yu's Prop. 5.3.4, computed from the group data `d8X` by the cited module, hold
   (`d8X_conditions`), and `π̃` is a cocycle (`d8X_cocycle`). In detail: `H` is not normal, its normal
   closure is `K` (`closure_is_K`), so the grading group is `D₈/K = ℤ/2`; every odd element
   conjugates `X` to `Z` (`conj_odd`); `H\G₋/H` is one double coset (`one_double_coset`);
   `H ∩ gHg⁻¹ = {e}` and `H · gHg⁻¹ = K` with four distinct products (`exact_factorization`);
   and `π̃` vanishes on `H` as a cochain (`pt_on_X`), so `ψ = 0`. These results are conditional
   on Décoppet–Yu. Under Prop. 5.3.4, `C(D₈, ⟨X⟩, π̃, 0)` has a Tambara–Yamagami defect `D`
   (`mirror_ty_defect`). Under Prop. 5.3.7, applied to every odd `g` with `gHg⁻¹` computed,
   `D □ D = V_[e] ⊞ V_[Z]` (`mirror_ty_fusion`); every odd `g` gives the same list (`conj_H`). the mirror fused with itself gives the
   component of the unit and the component of `Z = mXm⁻¹`, the boundary it exchanges with `X`.
   Its even part `C(K, ⟨X⟩, πₛ, 0)` has two components (`even_components`): `⟨X⟩` has two cosets in
   `K`, `x₂ = 0` and `x₂ = 1`.

**On the three Lagrangians.** `πₛ` vanishes as a cochain on `⟨X⟩` and `⟨Z⟩` and is
cohomologous to zero on `⟨XZ⟩` (`H⁴(ℤ/2; ℚ/ℤ) = 0`), so each cyclic subgroup is anomaly-free;
the mirror exchanges `⟨X⟩` and `⟨Z⟩` and fixes `⟨XZ⟩` (`LadderSurface.swap_on_boundaries`).
Counted up to conjugacy in `D₈` the three lines are two classes, `{⟨X⟩, ⟨Z⟩}` and `{⟨XZ⟩}`;
up to conjugacy in `K` they are three (`lines_count`). Not built here: the Drinfeld centre.
`C(D₈, ⟨X⟩, π̃, 0)` is a gauging of `2Vect^{π̃}_{D₈}`, so its centre is the `D₈` Dijkgraaf–Witten
theory, not the `K` one; which of its gapped boundaries are the three Lagrangians is the next
join (`OPEN.md`).
-/
namespace ObeliskV6.Bridges.MirrorTwoCategory

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.MirrorExtension
open ObeliskV6.Cited.FusionExtensions

/-! ## Boundary 1: over `A = Vect` every simple object is invertible -/

/-! ## Boundary 2: the mirror moves `π` -/

/-- `swap*π − π`, in units of `1/2`. -/
def piMove (a b c d : G) : Int := pi (sw a) (sw b) (sw c) (sw d) - pi a b c d

/-- `πₛ = π + swap*π`, in units of `1/2`. -/
def piS (a b c d : G) : Int := pi a b c d + pi (sw a) (sw b) (sw c) (sw d)

theorem piS_swap (a b c d : G) : piS (sw a) (sw b) (sw c) (sw d) = piS a b c d := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp only [piS, sw]
  omega

private def X : G := (true, false)
private def Z : G := (false, true)

/-- The detector, applied to `f/2` for an integer cochain `f`: if `f/2` is a coboundary modulo
integers, `J f X Z` is even. -/
theorem detector (f : G → G → G → G → Int)
    (hβ : ∃ β : G → G → G → Rat, ∀ a b c d, ∃ m : Int, (f a b c d : Rat) / 2 - cobQ β a b c d = m) :
    J f X Z % 2 = 0 := by
  obtain ⟨β, hβ⟩ := hβ
  have hz := JQ_kills_coboundary β X Z
  simp only [JQ, slantQ] at hz
  obtain ⟨m1, h1⟩ := hβ X Z zero Z
  obtain ⟨m2, h2⟩ := hβ Z X zero Z
  obtain ⟨m3, h3⟩ := hβ Z zero X Z
  obtain ⟨m4, h4⟩ := hβ Z zero Z X
  obtain ⟨m5, h5⟩ := hβ X Z Z Z
  obtain ⟨m6, h6⟩ := hβ Z X Z Z
  obtain ⟨m7, h7⟩ := hβ Z Z X Z
  obtain ⟨m8, h8⟩ := hβ Z Z Z X
  have e : ((J f X Z : Int) : Rat) = ((2 * (m1 - m2 + m3 - m4 + m5 - m6 + m7 - m8) : Int) : Rat) := by
    simp only [J, slant]
    push_cast
    grind
  have e' : J f X Z = 2 * (m1 - m2 + m3 - m4 + m5 - m6 + m7 - m8) := by exact_mod_cast e
  omega

theorem J_piMove : J piMove X Z = -1 := by decide
theorem J_piS : J piS X Z = 1 := by decide

/-- **The mirror does not preserve `π`:** `(swap*π − π)/2` is not a coboundary over `ℚ/ℤ`. -/
theorem mirror_moves_pi :
    ¬ ∃ β : G → G → G → Rat, ∀ a b c d, ∃ m : Int,
      (piMove a b c d : Rat) / 2 - cobQ β a b c d = m := by
  intro h
  have := detector piMove h
  rw [J_piMove] at this
  omega

/-- `πₛ/2` is not a coboundary over `ℚ/ℤ`. -/
theorem piS_not_coboundary_Q :
    ¬ ∃ β : G → G → G → Rat, ∀ a b c d, ∃ m : Int,
      (piS a b c d : Rat) / 2 - cobQ β a b c d = m := by
  intro h
  have := detector piS h
  rw [J_piS] at this
  omega

/-! ## `πₛ` extends to `D₈` -/

/-- The character of `D₈` that is `x₁ + x₂` on `K` (and `0` on the mirror). -/
def x (y : D) : Int := bv (xor y.1.1 y.1.2)

theorem x_hom : allD.all (fun c => allD.all fun d => (x d - x (mul c d) + x c) % 2 == 0) = true := by
  decide

def d5 (f : D → D → D → D → Int) (a b c d e : D) : Int :=
  f b c d e - f (mul a b) c d e + f a (mul b c) d e - f a b (mul c d) e + f a b c (mul d e)
    - f a b c d

/-- `x ⌣ x`. -/
def xx (c d : D) : Int := x c * x d

theorem xx_cocycle : allD.all (fun a => allD.all fun b => allD.all fun c =>
    d3 xx a b c % 2 == 0) = true := by
  decide

/-- The lift `π̃ = w ⌣ x ⌣ x`, in units of `1/2`. -/
def pt (a b c d : D) : Int := w a b * xx c d

theorem leibniz22 (f u : D → D → Int) (a b c d e : D) :
    d5 (fun a b c d => f a b * u c d) a b c d e = d3 f a b c * u d e + f a b * d3 u c d e := by
  simp only [d5, d3, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  omega

theorem xx_cocycle' (a b c : D) : d3 xx a b c % 2 = 0 := by
  have h := xx_cocycle
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a (by simpa using allD_complete a) b (by simpa using allD_complete b) c
    (by simpa using allD_complete c)

/-- **`π̃` is a 4-cocycle mod 2 on `D₈`.** -/
theorem pt_cocycle (a b c d e : D) : d5 pt a b c d e % 2 = 0 := by
  show d5 (fun a b c d => w a b * xx c d) a b c d e % 2 = 0
  rw [leibniz22]
  obtain ⟨p, hp⟩ := Int.dvd_of_emod_eq_zero (w_cocycle' a b c)
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (xx_cocycle' c d e)
  rw [hp, hq, Int.mul_assoc, Int.mul_left_comm (w a b) 2 q, ← Int.mul_add]
  exact Int.mul_emod_right 2 _

/-- The 3-cochain `Bs` on `K` (support) with `π̃|_K − πₛ = δBs mod 2`. -/
def BsSupport : List (G × G × G) :=
  [((true, false), (false, true), (true, true)),
   ((true, false), (true, true), (true, true)),
   ((true, true), (false, true), (true, true)),
   ((true, true), (true, false), (true, false)),
   ((true, true), (true, false), (true, true)),
   ((true, true), (true, true), (true, false))]

def Bs (a b c : G) : Int := if BsSupport.contains (a, b, c) then 1 else 0

/-- **`π̃` restricts to `πₛ` on `K`, up to `δBs`, mod 2.** -/
theorem pt_restricts :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d =>
      (pt (iota a) (iota b) (iota c) (iota d) - piS a b c d - cob Bs a b c d) % 2 == 0) = true := by
  decide

theorem pt_restricts' (a b c d : G) :
    (pt (iota a) (iota b) (iota c) (iota d) - piS a b c d - cob Bs a b c d) % 2 = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  revert a1 a2 b1 b2 c1 c2 d1 d2
  decide

/-- **`πₛ/2` is the restriction of `π̃/2` over `ℚ/ℤ`:** `π̃/2|_K − πₛ/2 = δ(Bs/2)` modulo
integers. -/
theorem piS_extends (a b c d : G) : ∃ m : Int,
    (pt (iota a) (iota b) (iota c) (iota d) : Rat) / 2 - (piS a b c d : Rat) / 2
      - cobQ (fun a b c => (Bs a b c : Rat) / 2) a b c d = m := by
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (pt_restricts' a b c d)
  refine ⟨m, ?_⟩
  have e : ((pt (iota a) (iota b) (iota c) (iota d) - piS a b c d - cob Bs a b c d : Int) : Rat)
      = ((2 * m : Int) : Rat) := by rw [hm]
  simp only [cobQ, cob] at e ⊢
  push_cast at e ⊢
  grind

/-- `π̃` vanishes as a cochain on `⟨X⟩` and on `⟨Z⟩`: `ψ = 0` trivialises it there. -/
theorem pt_on_X :
    [one, iota X].all (fun a => [one, iota X].all fun b => [one, iota X].all fun c =>
      [one, iota X].all fun d => pt a b c d == 0) = true ∧
    [one, iota Z].all (fun a => [one, iota Z].all fun b => [one, iota Z].all fun c =>
      [one, iota Z].all fun d => pt a b c d == 0) = true := by
  decide

/-- **`π̃` vanishes as a cochain on `⟨XZ⟩`**: the character `x` is `0` on `XZ`, so `ψ = 0`
trivialises it there, and no 4-class is left on the line the swap fixes. -/
theorem pt_on_XZ :
    [one, iota (true, true)].all (fun a => [one, iota (true, true)].all fun b =>
      [one, iota (true, true)].all fun c => [one, iota (true, true)].all fun d =>
        pt a b c d == 0) = true := by
  decide

/-- **`⟨XZ⟩` is normal in `D₈`**: every element conjugates `XZ` to itself, while every odd
element conjugates `X` to `Z` (`conj_odd`). So up to conjugacy in `D₈` the three lines of `K` are
two classes, `{⟨X⟩, ⟨Z⟩}` and `{⟨XZ⟩}`. -/
theorem XZ_central : allD.all (fun g =>
    mul (mul g (iota (true, true))) (inv g) == iota (true, true)) = true := by
  decide

/-! ## The non-invertible mirror: gauging `⟨X⟩` in `D₈` -/

def conj (g y : D) : D := mul (mul g y) (inv g)

/-- `H = ⟨X⟩`. -/
def Hset : List D := [one, iota X]

def odd : List D := allD.filter (fun g => g.2)

/-- Every odd element conjugates `X` to `Z`. -/
theorem conj_odd : odd.all (fun g => conj g (iota X) == iota Z) = true := by decide

/-- `gHg⁻¹ = ⟨Z⟩` for every odd `g`. -/
theorem conj_H : odd.all (fun g => Hset.map (conj g) == [one, iota Z]) = true := by decide

/-- `H\G₋/H` is a single double coset. -/
theorem one_double_coset :
    odd.all (fun g => odd.all fun g' => Hset.any fun h1 => Hset.any fun h2 =>
      mul (mul h1 g) h2 == g') = true := by
  decide

/-- `H ∩ ⟨Z⟩ = {e}`, and `H · ⟨Z⟩` is `K` with four distinct products. -/
theorem exact_factorization :
    (Hset.filter (fun h => [one, iota Z].contains h)) = [one] ∧
    ((Hset.flatMap fun h => [one, iota Z].map fun f => mul h f).eraseDups.length = 4) ∧
    (Hset.flatMap fun h => [one, iota Z].map fun f => mul h f).all (fun y => !y.2) = true := by
  decide

/-- `H` is not normal; its normal closure is `K`: `K` is closed under conjugation by all of
`D₈`, and the conjugates of `X` with their products give all of `K`. -/
theorem closure_is_K :
    allD.any (fun g => !Hset.contains (conj g (iota X))) = true ∧
    allD.all (fun g => allG.all fun k => (conj g (iota k)).2 == false) = true ∧
    (allD.map (fun g => conj g (iota X))).contains (iota Z) = true ∧
    mul (iota X) (iota Z) = iota (true, true) := by
  decide

/-- The group data of Décoppet–Yu Prop. 5.3.4 for `(D₈, ⟨X⟩)`. -/
def tyData : Bool :=
  odd.all (fun g => conj g (iota X) == iota Z) &&
    odd.all (fun g => odd.all fun g' => Hset.any fun h1 => Hset.any fun h2 =>
      mul (mul h1 g) h2 == g') &&
    ((Hset.filter (fun h => [one, iota Z].contains h)) == [one]) &&
    ((Hset.flatMap fun h => [one, iota Z].map fun f => mul h f).eraseDups.length == 4)

theorem tyData_holds : tyData = true := by decide

/-- The group data `(D₈, ⟨X⟩, π̃, 0)` in the form of `Cited.FusionExtensions`. -/
def d8X : TYGroupData D := ⟨allD, mul, inv, one, (fun g => g.2), Hset.contains, pt⟩

theorem d8X_conditions : d8X.conditions = true := by decide +kernel

theorem d8X_cocycle : d8X.IsCocycle := fun a b c d e => pt_cocycle a b c d e

/-- **Under Décoppet–Yu Prop. 5.3.4, `C(D₈, ⟨X⟩, π̃, 0)` has a Tambara–Yamagami defect.** -/
theorem mirror_ty_defect (hasDefect : TYGroupData D → Prop)
    (hDY : TYDefectCriterion d8X hasDefect) : hasDefect d8X :=
  hDY d8X_cocycle d8X_conditions

/-- **Under Décoppet–Yu Prop. 5.3.7, `D □ D = V_[e] ⊞ V_[Z]`.** -/
theorem mirror_ty_fusion (fusionIs : List D → Prop)
    (hDY : TYDefectFusion d8X fusionIs) : fusionIs [one, iota Z] := by
  have e : d8X.conjH mirror = [one, iota Z] := by decide
  have h := hDY mirror (by decide) rfl
  rwa [e] at h

/-- The even part has two components: `k, k'` lie in one double coset of `⟨X⟩` in `K` exactly
when `k₂ = k'₂`. -/
theorem even_components :
    allG.all (fun k => allG.all fun k' =>
      (Hset.any fun h1 => Hset.any fun h2 => mul (mul h1 (iota k)) h2 == iota k') ==
        (k.2 == k'.2)) = true ∧
    (allG.map (fun k => k.2)).eraseDups.length = 2 := by
  decide

/-! ## The three lines of `K`, counted in `D₈` and in `K`

Gapped boundaries of a group-theoretical theory are labelled by subgroups up to conjugacy in the
group that is gauged. In `D₈` the mirror conjugates `X` to `Z` and every element fixes `XZ`, so
the three lines `⟨X⟩, ⟨Z⟩, ⟨XZ⟩` of `K` are two classes, `{⟨X⟩, ⟨Z⟩}` and `{⟨XZ⟩}`
(`lines_count`); in `K`, which is abelian, they are three. The count of three belongs to the `K`
theory, the count of two to the `D₈` one. -/

/-- The cyclic subgroup `{e, a}` of an involution `a`, as a predicate. -/
def cyc (a y : D) : Prop := y = one ∨ y = a

/-- Two subgroups are conjugate in `D₈`. -/
def ConjD (A B : D → Prop) : Prop := ∃ g : D, ∀ y, A y ↔ B (conj g y)

/-- Two subgroups are conjugate by an element of `K`. -/
def ConjK (A B : D → Prop) : Prop := ∃ k : G, ∀ y, A y ↔ B (conj (iota k) y)

theorem conj_one (g : D) : conj g one = one := by
  obtain ⟨⟨a, b⟩, t⟩ := g
  cases a <;> cases b <;> cases t <;> rfl

theorem conj_inj (g y y' : D) (h : conj g y = conj g y') : y = y' := by
  have back : ∀ z, conj (inv g) (conj g z) = z := by
    intro z
    obtain ⟨⟨a, b⟩, t⟩ := g
    obtain ⟨⟨c, d⟩, u⟩ := z
    cases a <;> cases b <;> cases t <;> cases c <;> cases d <;> cases u <;> rfl
  rw [← back y, ← back y', h]

/-- **`XZ` is central in `D₈`**, for every element (the list form is `XZ_central`). -/
theorem conj_XZ (g : D) : conj g (iota (true, true)) = iota (true, true) := by
  obtain ⟨⟨a, b⟩, t⟩ := g
  cases a <;> cases b <;> cases t <;> rfl

/-- For involutions `a`, `b`: `g` conjugates `⟨a⟩` onto `⟨b⟩` exactly when it conjugates `a` to
`b`. -/
theorem cyc_conj_iff (g a b : D) (ha : a ≠ one) :
    (∀ y, cyc a y ↔ cyc b (conj g y)) ↔ conj g a = b := by
  constructor
  · intro h
    rcases (h a).1 (Or.inr rfl) with e | e
    · exact absurd (conj_inj g a one (by rw [e, conj_one])) ha
    · exact e
  · intro e y
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (conj_one g)
      · exact Or.inr e
    · rintro (h | h)
      · exact Or.inl (conj_inj g y one (by rw [h, conj_one]))
      · exact Or.inr (conj_inj g y a (by rw [h, e]))

/-- `⟨X⟩` and `⟨Z⟩` are conjugate in `D₈`, by the mirror. -/
theorem X_conj_Z : ConjD (cyc (iota (true, false))) (cyc (iota (false, true))) :=
  ⟨mirror, (cyc_conj_iff _ _ _ (by decide)).2 rfl⟩

/-- `⟨XZ⟩` is conjugate in `D₈` only to itself. -/
theorem XZ_self_conj (A : D) :
    ConjD (cyc (iota (true, true))) (cyc A) ↔ A = iota (true, true) := by
  constructor
  · rintro ⟨g, hg⟩
    rw [cyc_conj_iff g _ _ (by decide), conj_XZ] at hg
    exact hg.symm
  · rintro rfl
    exact ⟨one, (cyc_conj_iff _ _ _ (by decide)).2 (conj_XZ one)⟩

theorem XZ_not_conj_X : ¬ ConjD (cyc (iota (true, true))) (cyc (iota (true, false))) := by
  rw [XZ_self_conj]
  decide

/-- In `K` no two distinct lines are conjugate: an even element conjugates `K` trivially. -/
theorem conjK_iff (a b : G) (ha : a ≠ zero) :
    ConjK (cyc (iota a)) (cyc (iota b)) ↔ a = b := by
  have ha' : iota a ≠ one := fun h => ha (congrArg Prod.fst h)
  have triv : ∀ k : G, conj (iota k) (iota a) = iota a := by
    intro k
    obtain ⟨c, d⟩ := k
    obtain ⟨p, q⟩ := a
    cases c <;> cases d <;> cases p <;> cases q <;> rfl
  constructor
  · rintro ⟨k, hk⟩
    rw [cyc_conj_iff _ _ _ ha', triv] at hk
    exact congrArg Prod.fst hk
  · rintro rfl
    exact ⟨zero, (cyc_conj_iff _ _ _ ha').2 (triv zero)⟩

/-- The three lines `X`, `Z`, `XZ` of `K`. -/
def lines : List G := [(true, false), (false, true), (true, true)]

/-- **The count.** Up to conjugacy in `D₈` the three lines of `K` are exactly two classes:
each is conjugate to `⟨X⟩` or to `⟨XZ⟩`, and those two are not conjugate. Up to conjugacy in `K`
they are three distinct classes. -/
theorem lines_count :
    (∀ a ∈ lines, ConjD (cyc (iota (true, false))) (cyc (iota a)) ∨
      ConjD (cyc (iota (true, true))) (cyc (iota a))) ∧
    ¬ ConjD (cyc (iota (true, true))) (cyc (iota (true, false))) ∧
    (∀ a ∈ lines, ∀ b ∈ lines, ConjK (cyc (iota a)) (cyc (iota b)) ↔ a = b) := by
  refine ⟨?_, XZ_not_conj_X, ?_⟩
  · intro a ha
    simp only [lines, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl ⟨one, (cyc_conj_iff _ _ _ (by decide)).2 rfl⟩
    · exact Or.inl X_conj_Z
    · exact Or.inr ((XZ_self_conj _).2 rfl)
  · intro a ha b _
    have nz : ∀ c ∈ lines, c ≠ zero := by decide
    exact conjK_iff a b (nz a ha)

/-- All of `D₈`: five involutions, in three conjugacy classes. Each is conjugate to `X`, equal to
`XZ`, or conjugate to the mirror, and the mirror's class `{m, m·XZ}` lies outside `K`. -/
theorem involution_classes :
    (allD.filter (fun y => y != one && mul y y == one)).length = 5 ∧
    (allD.filter (fun y => y != one && mul y y == one)).all (fun y =>
      allD.any (fun g => conj g y == iota (true, false)) || y == iota (true, true) ||
      allD.any (fun g => conj g y == mirror)) = true ∧
    allD.all (fun g => conj g mirror != iota (true, false) &&
      conj g mirror != iota (true, true)) = true := by
  decide

end ObeliskV6.Bridges.MirrorTwoCategory
