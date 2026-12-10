import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/FortyFive.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds the Euclidean metric (v5 primitive 2, provisional there), heat and wave pieces: Euclidean identities at slope 1, the hemisphere split, the two axles. The name is v5's; no angle is imposed by the invariants (`Obelisk.ScaleGauge`). -/

/-!
# Euclidean identities at slope 1

Three identities at slope 1 within the Euclidean reading, with their arithmetic checked here. They
hold under primitive 2's Euclidean metric, which is provisional pending decision 19 (README,
since #44). They are not independent: the split at A and the axle comparison share one
quantity. Nothing here chooses how the fields touch, which clock runs, or whether a direction
is carried around the axis.

**Sources.** The solid-angle split and the contact amplitudes are seat 5 §3.2. The two axles
and the 17.03° alias are seat 13 T1. The fold kernel of a mirror-symmetric law is seat 3,
reconciled in the team synthesis §9b; the sheet residual is §9c, and the two exits are in the
seat synthesis (`reviews/2026-12-05/`). That swapping the pair coordinates preserves the
Euclidean form only at slope 1 (`slope_metric_mirror_iff`) is condition 3 of the four slope-1
conditions Will signed in v1 (W-103, 13 November; v1 `FoldCondition.lean`, `mirror_iff`, for
every depth weight), checked again in v3's `FortyFive.lean` (`mirror_iff`,
`swapM_isometry_iff`). That the mirror partner lies along the normal to the boundary only at slope 1 is
v3's `swapM_eq_reflectM_iff`. v3's file of the same name is a different module.

**What Lean checks.** The shares, turns, generators and potentials are defined below as the
expected expressions; the geometry that produces them (the cap area, the holonomy, the
generator as a difference of weighted Laplacians, the Liouville potential) is in the sources.
The theorems are the arithmetic.

The witness `s * s = 2`, with `0 < s`, is √2. The theorems are identities in any ordered field
that has such an element. Lean core has no such field, so they are not instantiated here, and
they are not statements about `Rat`.

**Solid angle.** In the declared body the plane `h = 1` through A cuts the link of A down to a
hemisphere. A boundary of polar cosine `c` gives the interior the share `1 - c` and the
exterior band the share `c`, in units of `2π`. At slope 1, `c * s = 1`, so in units of `π`
the interior is `2 - s` and the exterior is `s`, and the exterior-to-interior ratio
is `s + 1`. A smooth point of Γ is a different model: the two sides are equal
hemispheres of the full neighborhood, ratio 1. Cosine `1/2` is the polar angle 60°. There the
hemisphere shares are equal, and the isotropic and conductive contacts reflect with
amplitude 0. Their amplitudes are `1 - 2c` for the isotropic contact and `2c - 1` for the
conductive contact (decisions item 4); at slope 1 they are `1 - s` and `s - 1`. Seat 5's
scale-free circle has a contact with amplitude 0 at every half-angle, so the zero at 60°
belongs to this pair only. The contact is not adopted. A heat law on the declared volume
cannot carry it.

**Axles.** These exist only if a field on Γ carries a direction around the axis, which is
decision 7. At slope 1 the cell's square already has the two lines: the diagonal through the
mirror partner is the normal n to the boundary, and the diagonal through the two setpoints is the
generator e_s. On a boundary of slope `m > 0` with hypotenuse `t * t = 1 + m * m`, the turns about
n and e_s, as fractions of a circuit, are `1 - m/t` and `1 - 1/t`. They agree if and only if
`m = 1`. By definition `generatorTurn t = interiorShare (1/t)`, so "the axles agree" and
"Γ's deficit equals the interior solid angle at A" are one statement (seat 13). The
normal-axle turn is the holonomy of Γ's Euclidean induced metric; the generator-axle turn is
the spin-redirection phase of the embedding, read through the projected connection. One axle
is not the theorem. For a headed direction (p = 1) the unsigned trace `cos(2π · turn)` agrees
for any two turns that sum to 1, and the normal-axle turns at sines `1/s` and `1 - 1/s` do.
The second sine is the alias near 17°, and any slope with that sine has unequal axles. An
unoriented direction (p = 2) has aliases near 12°, 17° and 52° (seat 13); those are not
checked here. On the determinant face Γ is null. On the null-arm face the deficit depends on a
normalization and exists only for the "+" sign of r²dθ² (decisions item 19).

**Fold.** For a mirror-symmetric inverse metric `[[α, β], [β, α]]`, `x y` times the hidden
term is `α (x ∂y − y ∂x) + β (x ∂x − y ∂y)`. In coordinates `u = x + y`, `v = x − y` it
becomes `2 (B v ∂u − A u ∂v)`, with eigenvalues `A = (α − β)/2` and `B = (α + β)/2`. In
divided powers of `(u², v²)`, with `A ≠ 0`, its kernel is the series in
`Q = A u² + B v² = α(x² + y²) − 2β xy`. Euclid is `β = 0`, so `A = B`, and the kernel is one
coefficient per total degree: the functions of squared distance from A, which `SmoothFold`
already proves in the `(x², y²)` basis. In the slope-`m` pair coordinates `(D, r/m)` the
Euclidean form is `x² + m² y²`, symmetric under swapping the coordinates if and only if
`m² = 1` (`slope_metric_mirror_iff`, whose `k` is `m²`). In `clearedGenerator` the parameter
is `k = m⁻²`: `x y` times the hidden generator is `(1 − k) x y (∂xx − ∂yy) + k (x ∂y − y ∂x)`.
Its second-order piece vanishes for every frequency if and only if `k = 1`, and the generator
is then the angular derivative.

Off unit slope the cleared generator still keeps the radial quadratic `C + A(x² + y²)`; in the
slope-`m` pair coordinates that is `C + A(D² + r²/m²)`, not a function of distance from A. It also
keeps one symmetric polynomial in each even degree, for example `x⁴ + 8x²y² + y⁴` at `m = 2`
(computed through degree 8; not in Lean). The radial quartic `(x² + y²)²` is not kept. Off unit
slope `x² + y²` already fails the diagonal seal, but the seal alone does not force constants:
at `m² = 3/2`, `(x² − y²)²` is kept by the bulk and meets the seal. Removing the rest takes the
diagonal seal and the no-flow outer cylinder together. The statement that every smooth
mirror-symmetric field with both is constant off unit slope is the slope-family argument of
5 December. It is uniqueness for that boundary-value problem, not a coefficient identity, and
it is a hand proof; synthesis §3 states it with the seal alone, and the example above shows
the outer cylinder is needed. `outer_wall_two_radii` and `radial_three_radii` are one-variable
facts about the radial class. An open cylinder has no diagonal seal, so the radial class
survives there at every slope.

The sheet residual `(x² − y²)/(4 x² y²)` is the difference of the inverse-square
potentials of the weights `x` and `y`. The matched cylinder has those weights, so
it shares the residual. The seal is not in the identity. Shifting the difference
by a constant, which is what a Doob transform does to it, cannot make it zero.
Weight `r²` and angular order `1/2` are the two exits named by that calculation, for
the amplitude (Rogers–Pitman) fold. Under the volume-weighted fold of the arena, weight
`r²` keeps the hidden generator, as `2(F_y/y − F_x/x)`, and at order `1/2` the patterns
centred on A leak. Neither is chosen: one changes the body, and the other needs an
unoriented direction.
-/

namespace Obelisk.FortyFive

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

set_option linter.unusedSectionVars false

section Ordered
variable {α : Type} [Field α] [IsCharP α 0]
  [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem two_ne_zero : (2 : α) ≠ 0 := by
  rw [Semiring.ofNat_eq_natCast]
  exact Field.natCast_ne_zero (by decide : (2 : Nat) ≠ 0)

theorem witness_ne_zero (s : α) (hs : s * s = 2) : s ≠ 0 := by
  intro h
  have : (2 : α) = 0 := by grind
  exact two_ne_zero this

theorem two_div_witness (s : α) (hs : s * s = 2) : 2 / s = s := by
  have h0 := witness_ne_zero s hs
  have hmul : (2 / s) * s = s * s := by
    rw [Field.div_mul_cancel h0, hs]
  have : (2 / s - s) * s = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h
  · grind
  · exact absurd h h0

theorem witness_ne_one (s : α) (hs : s * s = 2) : s ≠ 1 := by
  intro h
  have : (2 : α) = 1 := by grind
  have : (1 : α) = 0 := by grind
  exact Field.zero_ne_one (α := α) this.symm

theorem witness_gt_one (s : α) (hs : s * s = 2) (hp : 0 < s) : 1 < s := by
  by_cases h : 1 < s
  · exact h
  · have hsle : s ≤ 1 := LinearOrder.le_of_not_lt h
    have hnn : 0 ≤ s := Preorder.le_of_lt hp
    have hmul : s * s ≤ 1 * s := OrderedRing.mul_le_mul_of_nonneg_right hsle hnn
    have h1 : (1 : α) < 2 := by
      have z : (0 : α) < 1 := OrderedRing.zero_lt_one
      have step := OrderedAdd.add_lt_left z (1 : α)
      rw [AddCommMonoid.zero_add] at step
      have two : (2 : α) = 1 + 1 := by rw [Semiring.ofNat_succ]
      grind
    have : (2 : α) ≤ 1 := by grind
    exact absurd (Preorder.lt_of_lt_of_le h1 this) (Preorder.lt_irrefl (1 : α))

/-- Shares of the hemisphere below the plane `h = 1` through A, in units of `2π`. -/
def interiorShare (c : α) : α := 1 - c
def exteriorShare (c : α) : α := c

theorem hemisphere_split (c : α) : interiorShare c + exteriorShare c = 1 := by
  simp [interiorShare, exteriorShare]; grind

/-- Isotropic contact (seat 5 §3.2). The denominator is the hemisphere, so the
reflection is `1 - 2c`; the conductive contact reflects `2c - 1`. This is a reading of
the shares, not a choice of law. -/
theorem contact_reflection (c : α) :
    (interiorShare c - exteriorShare c) / (interiorShare c + exteriorShare c) = 1 - 2 * c := by
  simp [interiorShare, exteriorShare]
  grind

theorem fortyfive_units (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
    2 * interiorShare c = 2 - s ∧ 2 * exteriorShare c = s := by
  have hdiv := two_div_witness s hs
  have h0 := witness_ne_zero s hs
  have hone : (1 / s) * s = 1 := Field.div_mul_cancel h0
  have hc' : c = 1 / s := by
    have : (c - 1 / s) * s = 0 := by
      rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, hone]
      grind
    rcases Field.of_mul_eq_zero this with h | h
    · grind
    · exact absurd h h0
  simp only [interiorShare, exteriorShare, hc']
  grind

theorem fortyfive_ratio (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
    exteriorShare c / interiorShare c = s + 1 := by
  have units := fortyfive_units s c hs hc
  have hi : 2 * interiorShare c = 2 - s := units.1
  have he : 2 * exteriorShare c = s := units.2
  have hprod : (s + 1) * (2 - s) = s := by grind
  have hinter : interiorShare c ≠ 0 := by
    intro hz
    have hzero : (2 : α) - s = 0 := by rw [← hi]; grind
    have hs2 : s = 2 := by grind
    have e := hs
    rw [hs2] at e
    have hsq : (2 : α) * 2 = 2 := e
    have hdiff : (2 : α) * 2 - 2 = 0 := by
      rw [hsq, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]
    have hfac : (2 : α) * 2 - 2 = 2 * (2 - 1) := by
      rw [Ring.sub_eq_add_neg, Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg,
        Semiring.mul_one]
    have hone : (2 : α) - 1 = 1 := by
      rw [show (2 : α) = 1 + 1 by rw [Semiring.ofNat_succ], Ring.sub_eq_add_neg,
        Semiring.add_assoc, AddCommGroup.add_neg_cancel, Semiring.add_zero]
    rw [hfac, hone, Semiring.mul_one] at hdiff
    exact two_ne_zero hdiff
  have hscaled : 2 * ((s + 1) * interiorShare c) = 2 * exteriorShare c := by
    calc
      2 * ((s + 1) * interiorShare c) = (s + 1) * (2 * interiorShare c) := by grind
      _ = (s + 1) * (2 - s) := by rw [hi]
      _ = s := hprod
      _ = 2 * exteriorShare c := by rw [he]
  have hdiff : ((s + 1) * interiorShare c - exteriorShare c) * 2 = 0 := by
    grind
  have heq : exteriorShare c = (s + 1) * interiorShare c := by
    rcases Field.of_mul_eq_zero hdiff with hd | h2
    · grind
    · exact absurd h2 two_ne_zero
  rw [Field.div_eq_mul_inv, heq, Semiring.mul_assoc, Field.mul_inv_cancel hinter, Semiring.mul_one]

/-- At slope 1 the isotropic and conductive contacts reflect `1 - s` and `s - 1`
(decisions item 4: ±0.414214). -/
theorem fortyfive_reflection (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
    (interiorShare c - exteriorShare c) / (interiorShare c + exteriorShare c) = 1 - s ∧
    (exteriorShare c - interiorShare c) / (interiorShare c + exteriorShare c) = s - 1 := by
  have href := contact_reflection c
  have units := fortyfive_units s c hs hc
  have hsum := hemisphere_split c
  grind

/-- Cosine `1/2` is the polar angle 60°. The isotropic and conductive amplitudes
`±(1 - 2c)` vanish there. A smooth boundary also
reflects with amplitude 0, because its two solid angles are equal, and those
angles are hemispheres of the full neighborhood rather than equal shares of
this hemisphere. -/
theorem sixty_degree_reflection :
    (interiorShare (1 / 2 : α) - exteriorShare (1 / 2)) /
      (interiorShare (1 / 2) + exteriorShare (1 / 2)) = 0 := by
  rw [contact_reflection]; grind

theorem smooth_wall (Ω : α) (hΩ : Ω ≠ 0) :
    Ω / Ω = 1 ∧ (Ω - Ω) / (Ω + Ω) = 0 := by
  constructor
  · grind
  · have hsum : Ω + Ω ≠ 0 := by
      intro h
      have : (2 : α) * Ω = 0 := by grind
      rcases Field.of_mul_eq_zero this with h2 | hΩ'
      · exact two_ne_zero h2
      · exact hΩ hΩ'
    grind

/-- At slope 1 the transmitted flux fraction `1 - R²` is `2s - 2` (decisions item 4:
0.828427). -/
theorem fortyfive_transmission (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
    4 * interiorShare c * exteriorShare c = 2 * s - 2 := by
  have units := fortyfive_units s c hs hc
  have h0 := witness_ne_zero s hs
  have : (2 * interiorShare c) * (2 * exteriorShare c) = (2 - s) * s := by grind
  grind

/-- Fractions of a full turn about the normal and about the generator (seat 13 T1),
defined only if a field on Γ carries a direction (decision 7). `t` is the hypotenuse,
`sin = m/t` and `cos = 1/t`. `generatorTurn t` is `interiorShare (1/t)` by definition. -/
def normalTurn (m t : α) : α := 1 - m / t
def generatorTurn (t : α) : α := 1 - 1 / t

theorem direction_cosines (m t : α) (ht : t ≠ 0) (hyp : t * t = 1 + m * m) :
    (m / t) ^ 2 + (1 / t) ^ 2 = 1 := by
  have hm : m / t * t = m := Field.div_mul_cancel ht
  have h1 : (1 / t) * t = 1 := Field.div_mul_cancel ht
  have : ((m / t) ^ 2 + (1 / t) ^ 2) * (t * t) = t * t := by grind
  have htt : t * t ≠ 0 := by
    intro h
    rcases Field.of_mul_eq_zero h with h | h <;> exact ht h
  have : ((m / t) ^ 2 + (1 / t) ^ 2 - 1) * (t * t) = 0 := by grind
  rcases Field.of_mul_eq_zero this with h | h
  · grind
  · exact absurd h htt

theorem axles_agree_iff (m t : α) (ht : t ≠ 0) :
    normalTurn m t = generatorTurn t ↔ m = 1 := by
  simp only [normalTurn, generatorTurn]
  constructor
  · intro h
    have hm : m / t * t = m := Field.div_mul_cancel ht
    have h1 : (1 / t) * t = 1 := Field.div_mul_cancel ht
    have : (m / t - 1 / t) * t = 0 := by grind
    rcases Field.of_mul_eq_zero this with hd | hz
    · grind
    · exact absurd hz ht
  · intro h
    grind

theorem fortyfive_axles (s : α) (hs : s * s = 2) :
    normalTurn 1 s = generatorTurn s ∧ normalTurn 1 s = 1 - 1 / s := by
  have h0 := witness_ne_zero s hs
  refine ⟨(axles_agree_iff 1 s h0).2 rfl, ?_⟩
  simp [normalTurn]

/-- The normal axle alone, for a headed direction (p = 1). Turns at sines `1/s`
and `1 - 1/s` sum to 1, so they have the same cosine, and they are not equal. -/
theorem normal_axle_alias (s : α) (hs : s * s = 2) :
    (1 - 1 / s) + (1 / s) = 1 ∧ 1 - 1 / s ≠ 1 / s := by
  have h0 := witness_ne_zero s hs
  refine ⟨by grind, ?_⟩
  intro h
  have hsum : (1 : α) = 1 / s + 1 / s := by grind
  have hs1 : s = 1 + 1 := by
    have step := congrArg (· * s) hsum
    rw [Semiring.one_mul, Semiring.right_distrib, Field.div_mul_cancel h0] at step
    exact step
  have hs2 : s = 2 := by rw [hs1, ← Semiring.ofNat_succ]
  have e := hs
  rw [hs2] at e
  have hdiff : (2 : α) * 2 - 2 = 0 := by
    rw [e, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]
  have hfac : (2 : α) * 2 - 2 = 2 * (2 - 1) := by
    rw [Ring.sub_eq_add_neg, Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg, Semiring.mul_one]
  have hone : (2 : α) - 1 = 1 := by
    rw [show (2 : α) = 1 + 1 by rw [Semiring.ofNat_succ], Ring.sub_eq_add_neg,
      Semiring.add_assoc, AddCommGroup.add_neg_cancel, Semiring.add_zero]
  rw [hfac, hone, Semiring.mul_one] at hdiff
  exact two_ne_zero hdiff

theorem alias_sine_bounds (s : α) (hs : s * s = 2) (hp : 0 < s) :
    0 < 1 - 1 / s ∧ 1 - 1 / s < 1 := by
  have hgt := witness_gt_one s hs hp
  have h0 := witness_ne_zero s hs
  have hdiv : 0 < 1 / s := by
    have hinv : 0 < s⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hp
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    exact hinv
  have hlt : 1 / s < 1 :=
    (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (R := α) hp).mp (by
      rw [Field.div_mul_cancel h0, Semiring.one_mul]; exact hgt)
  have hsum : (1 - 1 / s) + 1 / s = 1 := by
    rw [Ring.sub_eq_add_neg, Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
  constructor
  · have hstep : (0 : α) + 1 / s < (1 - 1 / s) + 1 / s := by
      rw [AddCommMonoid.zero_add, hsum]; exact hlt
    exact (OrderedAdd.add_lt_left_iff (1 / s)).mpr hstep
  · have hupper : (1 : α) < 1 + 1 / s := by
      have step := OrderedAdd.add_lt_left hdiv (1 : α)
      rw [AddCommMonoid.zero_add, AddCommMonoid.add_comm (1 / s) 1] at step
      exact step
    have hstep : (1 - 1 / s) + 1 / s < 1 + 1 / s := by rw [hsum]; exact hupper
    exact (OrderedAdd.add_lt_left_iff (1 / s)).mpr hstep

theorem pos_square_unique (a b : α) (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) : a = b := by
  have : (a - b) * (a + b) = 0 := by grind
  rcases Field.of_mul_eq_zero this with hdiff | hsum
  · grind
  · have hpos : 0 < a + b := by
      have hstep : (0 : α) + a < b + a := OrderedAdd.add_lt_left hb a
      rw [AddCommMonoid.zero_add, AddCommMonoid.add_comm b a] at hstep
      exact Preorder.lt_trans ha hstep
    exact absurd hsum (Preorder.ne_of_lt hpos).symm

theorem alias_axles_differ (m t s : α) (ht : 0 < t) (hs : s * s = 2) (hp : 0 < s)
    (hyp : t * t = 1 + m * m) (hsi : m / t = 1 - 1 / s) :
    normalTurn m t ≠ generatorTurn t := by
  intro hag
  have ht0 : t ≠ 0 := (Preorder.ne_of_lt ht).symm
  have hm : m = 1 := (axles_agree_iff m t ht0).1 hag
  have ht2 : t * t = 2 := by grind
  have heq : t = s := pos_square_unique t s ht hp (by grind)
  have : (1 : α) / s = 1 - 1 / s := by grind
  have hne := (normal_axle_alias s hs).2
  exact hne (by grind)

/-- A radial quadratic `C + A ρ²` agrees at two squared radii only when `A = 0`.
The bulk keeps this radial mode at every slope; off unit slope it is not the only
mode the bulk keeps. -/
theorem outer_wall_two_radii (A C r1 r2 : α) (hr : r1 ≠ r2)
    (h : C + A * r1 = C + A * r2) : A = 0 := by
  have : A * (r1 - r2) = 0 := by grind
  rcases Field.of_mul_eq_zero this with hA | hdiff
  · exact hA
  · exact absurd (by grind : r1 = r2) hr

theorem radial_three_radii (a b c t1 t2 t3 v : α)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e1 : a + b * t1 + c * t1 ^ 2 = v)
    (e2 : a + b * t2 + c * t2 ^ 2 = v)
    (e3 : a + b * t3 + c * t3 ^ 2 = v) : b = 0 ∧ c = 0 := by
  have d12 : (b + c * (t1 + t2)) * (t1 - t2) = 0 := by grind
  have d13 : (b + c * (t1 + t3)) * (t1 - t3) = 0 := by grind
  have nz12 : t1 - t2 ≠ 0 := by intro h; exact h12 (by grind)
  have nz13 : t1 - t3 ≠ 0 := by intro h; exact h13 (by grind)
  have nz23 : t2 - t3 ≠ 0 := by intro h; exact h23 (by grind)
  have hb12 : b + c * (t1 + t2) = 0 := by
    rcases Field.of_mul_eq_zero d12 with h | h
    · exact h
    · exact absurd h nz12
  have hb13 : b + c * (t1 + t3) = 0 := by
    rcases Field.of_mul_eq_zero d13 with h | h
    · exact h
    · exact absurd h nz13
  have hc : c * (t2 - t3) = 0 := by grind
  have hc0 : c = 0 := by
    rcases Field.of_mul_eq_zero hc with h | h
    · exact h
    · exact absurd h nz23
  grind

/-- Difference of the inverse-square potentials of the two sheet weights. With the
interior sheet as reference (interior weight `y`, mirrored exterior weight `x`), the
potentials are `−1/(4y²)` and `−1/(4x²)`, and this is exterior minus interior.
Synthesis §9c takes the exterior sheet as reference, which flips the sign. -/
def sheetResidual (x y : α) : α := (x ^ 2 - y ^ 2) / (4 * x ^ 2 * y ^ 2)

theorem sqrt_chain (φ : α) (hφ : φ ≠ 0) :
    (-1) / (2 * φ * φ) * (1 / (2 * φ)) = (-1) / (4 * φ * φ * φ) := by
  grind

theorem sqrt_potential (y φ : α) (h : φ * φ = y) (hφ : φ ≠ 0) :
    ((-1) / (4 * φ * φ * φ)) / φ = (-1) / (4 * y * y) := by
  have hy : y ≠ 0 := by
    intro hy
    have : φ * φ = 0 := by grind
    rcases Field.of_mul_eq_zero this with hφ' | hφ'
    · exact hφ hφ'
    · exact hφ hφ'
  grind

theorem sheet_potentials (x y : α) (hx : x ≠ 0) (hy : y ≠ 0) :
    (-1) / (4 * x * x) - (-1) / (4 * y * y) = sheetResidual x y := by
  simp [sheetResidual]
  grind

theorem residual_not_constant (c : α) :
    ¬ (∀ x y : α, x ≠ 0 → y ≠ 0 → sheetResidual x y = c) := by
  intro h
  have h1 : (1 : α) ≠ 0 := Field.zero_ne_one.symm
  have z := h (1 : α) (1 : α) h1 h1
  have n := h (1 : α) (2 : α) h1 two_ne_zero
  have hz : sheetResidual (1 : α) (1 : α) = 0 := by
    unfold sheetResidual
    grind
  have hn0 : sheetResidual (1 : α) (2 : α) = 0 := by
    have hc : c = 0 := by rw [← z, hz]
    rw [n, hc]
  unfold sheetResidual at hn0
  have h16 : (16 : α) ≠ 0 := by
    rw [Semiring.ofNat_eq_natCast]
    exact Field.natCast_ne_zero (by decide : (16 : Nat) ≠ 0)
  have h3 : (3 : α) ≠ 0 := by
    rw [Semiring.ofNat_eq_natCast]
    exact Field.natCast_ne_zero (by decide : (3 : Nat) ≠ 0)
  have hneg : (-3 : α) / 16 * 16 = (-3 : α) := Field.div_mul_cancel h16
  have : (-3 : α) = 0 := by
    have := congrArg (· * (16 : α)) hn0
    rw [Semiring.zero_mul] at this
    -- hn0 is the whole fraction, not yet -3/16. Compute the numerator first.
    grind
  exact h3 (by grind)

end Ordered

section Jets
variable {α : Type} [Field α] [IsCharP α 0]

/-- `Q = α(x² + y²) − 2β xy`, the invariant of a mirror-symmetric metric. -/
def pairInvariant (a b x y : α) : α := a * (x ^ 2 + y ^ 2) - 2 * b * x * y

theorem pair_invariant_eigen (a b x y : α) :
    ((a - b) / 2) * (x + y) ^ 2 + ((a + b) / 2) * (x - y) ^ 2 = pairInvariant a b x y := by
  simp [pairInvariant]
  grind

/-- `x y` times the hidden term of the inverse metric `[[α, β], [β, α]]`:
`α (x Fy − y Fx) + β (x Fx − y Fy)`. -/
def hiddenJet (a b x y Fx Fy : α) : α :=
  a * (x * Fy - y * Fx) + b * (x * Fx - y * Fy)

theorem invariant_stationary (a b x y : α) :
    hiddenJet a b x y (2 * a * x - 2 * b * y) (2 * a * y - 2 * b * x) = 0 := by
  simp [hiddenJet]
  grind

/-- Chain rule into `u = x + y`, `v = x − y`. The right-hand side is
`2 (B v ∂u − A u ∂v)` with `A = (α − β)/2` and `B = (α + β)/2`. -/
theorem chain_rule (a b u v Fu Fv : α) :
    hiddenJet a b ((u + v) / 2) ((u - v) / 2) (Fu + Fv) (Fu - Fv) =
      (a + b) * v * Fu + (b - a) * u * Fv := by
  simp [hiddenJet]
  grind

theorem eigenvalue_scale (a b : α) :
    a + b = 2 * ((a + b) / 2) ∧ b - a = 2 * ((b - a) / 2) := by
  grind

/-- In the slope-`m` pair coordinates `(D, r/m)` the Euclidean form is `x² + m² y²`.
With `k = m²`, `x² + k y²` is unchanged by swapping the coordinates exactly when
`k = 1`: mirror symmetry of `diag(1, k)`. This is condition 3 of the four slope-1
conditions in v1 (W-103; `FoldCondition.lean`, `mirror_iff`, for every depth weight)
and in v3's `FortyFive.lean` (`mirror_iff`, `swapM_isometry_iff`). -/
theorem slope_metric_mirror_iff (k : α) :
    (∀ x y : α, x ^ 2 + k * y ^ 2 = y ^ 2 + k * x ^ 2) ↔ k = 1 := by
  constructor
  · intro h
    have := h 1 0
    grind
  · intro hk x y
    grind

/-- `x y` times the hidden generator on the boundary of slope `m`, in pair coordinates
`(D, r/m)`, with `k = m⁻²` (not the `k` of `slope_metric_mirror_iff`). -/
def clearedGenerator (k x y Fx Fy Fxx Fyy : α) : α :=
  (1 - k) * x * y * (Fxx - Fyy) + k * (x * Fy - y * Fx)

theorem generator_at_unit_slope (x y Fx Fy Fxx Fyy : α) :
    clearedGenerator 1 x y Fx Fy Fxx Fyy = x * Fy - y * Fx := by
  simp [clearedGenerator]
  grind

theorem wave_piece_iff (k : α) :
    (∀ ξ η : α, (1 - k) * (ξ ^ 2 - η ^ 2) = 0) ↔ k = 1 := by
  constructor
  · intro h
    have := h 1 0
    grind
  · intro hk ξ η
    grind

theorem radial_quadratic_bulk (k A B x y : α) :
    clearedGenerator k x y (2 * A * x + B * y) (2 * A * y + B * x) (2 * A) (2 * A) =
      k * B * (x ^ 2 - y ^ 2) := by
  simp [clearedGenerator]
  grind

theorem radial_quadratic_survives (k A x y : α) :
    clearedGenerator k x y (2 * A * x) (2 * A * y) (2 * A) (2 * A) = 0 := by
  have h := radial_quadratic_bulk k A 0 x y
  simp [Semiring.zero_mul, Semiring.add_zero, Semiring.mul_zero] at h
  exact h

theorem cross_term_iff (k B : α) (hk : k ≠ 0) :
    (∀ x y : α, k * B * (x ^ 2 - y ^ 2) = 0) ↔ B = 0 := by
  constructor
  · intro h
    have := h 1 0
    grind
  · intro hB x y
    grind

theorem radial_quartic_bulk (k x y : α) :
    clearedGenerator k x y (4 * x * (x ^ 2 + y ^ 2)) (4 * y * (x ^ 2 + y ^ 2))
      (12 * x ^ 2 + 4 * y ^ 2) (4 * x ^ 2 + 12 * y ^ 2) =
      (1 - k) * x * y * 8 * (x ^ 2 - y ^ 2) := by
  simp [clearedGenerator]
  grind

theorem natCast_two_ne_zero : (2 : α) ≠ 0 := by
  rw [Semiring.ofNat_eq_natCast]
  exact Field.natCast_ne_zero (by decide : (2 : Nat) ≠ 0)

theorem radial_quartic_not_bulk (k : α) (hk : k ≠ 1) :
    clearedGenerator k 2 1 (4 * 2 * (2 ^ 2 + 1 ^ 2)) (4 * 1 * (2 ^ 2 + 1 ^ 2))
      (12 * 2 ^ 2 + 4 * 1 ^ 2) (4 * 2 ^ 2 + 12 * 1 ^ 2) ≠ 0 := by
  rw [radial_quartic_bulk]
  intro h
  have : (1 - k) * 48 = 0 := by grind
  rcases Field.of_mul_eq_zero this with hk1 | h48
  · exact hk (by grind)
  · have : (48 : α) = 0 := h48
    have h2 := natCast_two_ne_zero (α := α)
    grind

end Jets

section Coefficients
variable {α : Type} [Field α] [IsCharP α 0]
attribute [local instance] Semiring.natCast

theorem pow_ne_zero {a : α} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 :=
  fun h => ha (Field.of_pow_eq_zero a n h)

theorem weighted_series_of_kernel {A B : α} {e : Nat → Nat → α}
    (h : ∀ i j, A * e i (j + 1) = B * e (i + 1) j) (i j : Nat) :
    e i j * A ^ j = e (i + j) 0 * B ^ j := by
  induction j generalizing i with
  | zero =>
    rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one, Semiring.mul_one, Nat.add_zero]
  | succ j ih =>
    have step : A * e i (j + 1) = B * e (i + 1) j := h i j
    have ih1 : e (i + 1) j * A ^ j = e (i + 1 + j) 0 * B ^ j := ih (i + 1)
    have hidx : i + 1 + j = i + (j + 1) := by omega
    rw [Semiring.pow_succ, Semiring.pow_succ, hidx] at *
    grind

theorem weighted_kernel_of_series {A B : α} (hA : A ≠ 0) {e : Nat → Nat → α}
    (h : ∀ i j, e i j * A ^ j = e (i + j) 0 * B ^ j) (i j : Nat) :
    A * e i (j + 1) = B * e (i + 1) j := by
  have h1 := h i (j + 1)
  have h2 := h (i + 1) j
  have hidx : i + 1 + j = i + (j + 1) := by omega
  rw [Semiring.pow_succ] at h1
  rw [hidx] at h2
  have hz : (A * e i (j + 1) - B * e (i + 1) j) * A ^ j = 0 := by grind
  rcases Field.of_mul_eq_zero hz with hz | hz
  · grind
  · exact absurd hz (pow_ne_zero hA j)

/-- Divided powers of `(u², v²)`. The transverse derivative vanishes exactly on
series in `A u² + B v²`, provided `A ≠ 0` so the pure-`u²` axis coordinates
the series. -/
theorem weighted_fold_kernel_iff {A B : α} (hA : A ≠ 0) (e : Nat → Nat → α) :
    (∀ i j, A * e i (j + 1) = B * e (i + 1) j) ↔
      (∀ i j, e i j * A ^ j = e (i + j) 0 * B ^ j) := by
  constructor
  · intro h i j
    exact weighted_series_of_kernel h i j
  · intro h i j
    exact weighted_kernel_of_series hA h i j

end Coefficients

end Obelisk.FortyFive
