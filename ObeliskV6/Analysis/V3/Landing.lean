/-
Landing: what the two setpoint maps keep and what they cannot see, for finite weights on points.

The kernel statements are about all finitely supported weightings on points. A weighting on
cells is a special case, so each statement applies to cell weightings as it stands.

Sources (read for the mathematics only; nothing is imported from them). The old repository
`/Users/will/Developer/obelisk`, main at commit 3a067ad6:

* `theory/proofs/lean/Obelisk/LandingKernel.lean` ("what the landing keeps and what it destroys"),
  stated there on an older lattice of places with two readings per place.
* `theory/proofs/lean/Obelisk/ShadowKernel.lean` (two theorems: a running total of out minus in,
  and that its grand total is zero).

The geometry is the current canon's: `canon/geometry.md` sections 4.1 to 4.6 and `canon/fields.md`
section 3, through the canon library's own definitions `Pt`, `IsCell`, `radialSetpoint`,
`verticalSetpoint`, `departure`, `pairA`, `pairB`, `pair_injective`, `OnConicalSurface`.

How the objects are represented.

* A weighting is a finitely supported real-valued function on points, `Pt ℝ Θ →₀ ℝ`: finitely many
  points carry a real weight (of any sign), every other point carries zero. A *cell weighting* is
  one whose support consists of cells (`IsCellWeighting`). The angle type `Θ` is arbitrary.
* Landing is a push-forward at one moment, not a motion: the landed weight at a surface point is
  the sum of the weights of the points whose setpoint it is. The radial landing `landR` uses `P ↦ P_r`, the vertical landing `landV` uses
  `P ↦ P_v`. Both are the push-forward of finitely supported functions (`Finsupp.lmapDomain`), so
  they are linear maps. `landBoth` gives the two landed weightings side by side, separately: which
  radial setpoint and which vertical setpoint came from the same cell is not recorded.
  `landPair` records the pairing: it lands each cell's weight on the pair `(P_r, P_v)`.
* A *profile* is the push-forward of a weighting to one or two coordinates: the mass at each
  angle, at each height, at each radius, at each (angle, height), at each (angle, radius).
* A *moment* `moment f w` is the weighted sum `Σ w(P) f(P)`.

What is proved.

1. Each landing is linear; on a cell weighting both landed weightings sit on the conical surface;
   a weighting already on the surface (departure zero) is left as it is by both.
2. What each landing keeps: both keep the total mass and the mass at each angle; the radial
   landing keeps the mass at each height; the vertical landing keeps the mass at each radius.
3. The kernels: the radial landing cannot see a difference between two weightings exactly when
   they have the same mass at each (angle, height); the vertical landing exactly when they have
   the same mass at each (angle, radius); the two together exactly when both hold.
4. Pointwise: the radial landing identifies two points exactly when they share angle and height,
   so it forgets the radius and with it the departure; the vertical landing identifies them
   exactly when they share angle and radius, so it forgets the height and with it the departure.
   The two setpoints of a point share its angle, so no landing separates angle from the pair.
5. With pairing known nothing is lost: `landPair` is injective (from `pair_injective`), and each
   single landing is read off from it.
6. Without pairing something is lost. For two points at one angle the "rectangle" weighting
   `δ(r₁,h₁) + δ(r₂,h₂) − δ(r₁,h₂) − δ(r₂,h₁)` is invisible to both landings, and is not zero when
   the radii differ and the heights differ. Explicitly: two different cell weightings, each two
   cells of weight one, with identical radial and identical vertical landings.
7. What the unpaired landings do keep of the departure: the first moment. The weighted total
   departure equals the radial landing's height moment minus the vertical landing's height moment.
   The second moment of the departure is not kept: the explicit pair in 6 has equal landings and
   different second departure moments.
8. ShadowKernel, restated. For a cell weighting and every real height `t`, the mass of the cells
   whose two setpoint heights straddle `t` (`b ≤ t < a`) equals the vertical landing's mass at
   heights `≤ t` minus the radial landing's mass at heights `≤ t`. Above every setpoint height the
   difference is zero. The two original discrete statements are also given, over the reals, as
   plain combinatorics (`running_total`, `running_total_all`).

Not covered, and why.

* LandingKernel's sections on `ConeSwitch` places, the sharp cast `coneK`, the share `p`, even
  smearing (`AnyMedium.smearK`), area weights `coneA`, circulations at a rate `c`, and the unit
  squares, links and loop count of the place lattice: they are built on the old lattice of places
  and on candidate laws of change (rates, switches, media), which the current canon does not have
  (rule 2 of this library's README). The current-terms counterpart of the unit squares is the
  rectangle weighting of item 6.
* The dimension counts of the old kernels (`finrank`): here weightings live on all points, an
  infinite-dimensional space, so the counts have no finite analogue without fixing a finite set of
  cells; not attempted.
* The old reading of the straddling count as a "flat landing" or "shadow" of each cell is not
  adopted; item 8 states only the count.
* Continuous weightings (measures, densities) are not covered: only finitely many cells carry
  weight. The canon's limits and topology are not used.
-/

import Mathlib
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Fields
import ObeliskV6.Analysis.V3.Bridge

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/Landing.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3M.Landing

open ObeliskV3 Finsupp

noncomputable section

variable {Θ : Type}

/-- A weighting: finitely many points of the coordinates, each with a real weight. -/
abbrev W (Θ : Type) := Pt ℝ Θ →₀ ℝ

/-- A cell weighting: every point that carries weight is a cell. -/
def IsCellWeighting (w : W Θ) : Prop := ∀ p ∈ w.support, IsCell p

/-! ## 1. The landings -/

/-- The radial landing: the push-forward along `P ↦ P_r`. The landed weight at a surface point is
the sum of the weights of the points whose radial setpoint it is. -/
def landR : W Θ →ₗ[ℝ] W Θ := Finsupp.lmapDomain ℝ ℝ radialSetpoint

/-- The vertical landing: the push-forward along `P ↦ P_v`. The landed weight at a surface point
is the sum of the weights of the points whose vertical setpoint it is. -/
def landV : W Θ →ₗ[ℝ] W Θ := Finsupp.lmapDomain ℝ ℝ verticalSetpoint

/-- Both landings side by side, without recording which setpoints came from the same cell. -/
def landBoth : W Θ →ₗ[ℝ] W Θ × W Θ := landR.prod landV

/-- The paired landing: the push-forward along `P ↦ (P_r, P_v)`. -/
def landPair : W Θ →ₗ[ℝ] (Pt ℝ Θ × Pt ℝ Θ →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ fun p => (radialSetpoint p, verticalSetpoint p)

theorem landR_apply (w : W Θ) : landR w = mapDomain radialSetpoint w := rfl
theorem landV_apply (w : W Θ) : landV w = mapDomain verticalSetpoint w := rfl

/-- On a single point the radial landing is the unit weight moved to the radial setpoint. -/
theorem landR_single (p : Pt ℝ Θ) (a : ℝ) : landR (single p a) = single (radialSetpoint p) a :=
  mapDomain_single

/-- On a single point the vertical landing is the unit weight moved to the vertical setpoint. -/
theorem landV_single (p : Pt ℝ Θ) (a : ℝ) : landV (single p a) = single (verticalSetpoint p) a :=
  mapDomain_single

/-- **Landed weight sits on the surface.** For a cell weighting, every point that carries weight
after the radial landing, and every point that carries weight after the vertical landing, is a
point of the conical surface. -/
theorem land_on_surface (w : W Θ) (hw : IsCellWeighting w) :
    (∀ x ∈ (landR w).support, OnConicalSurface x) ∧
    (∀ x ∈ (landV w).support, OnConicalSurface x) := by
  classical
  constructor
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
    exact radialSetpoint_valid p (hw p hp).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
    exact verticalSetpoint_on_surface p (hw p hp).2.2

/-- **The surface is left as it is.** If every point carrying weight has departure zero (it is on
the surface), both landings return the weighting unchanged. -/
theorem land_fixes_surface (w : W Θ) (hw : ∀ p ∈ w.support, departure p = 0) :
    landR w = w ∧ landV w = w := by
  have hR : ∀ p ∈ w.support, radialSetpoint p = id p := by
    intro p hp
    have h0 := (departure_eq_zero_iff p).1 (hw p hp)
    obtain ⟨r, θ, h⟩ := p
    simp only at h0
    rw [h0]; rfl
  have hV : ∀ p ∈ w.support, verticalSetpoint p = id p := by
    intro p hp
    have h0 := (departure_eq_zero_iff p).1 (hw p hp)
    obtain ⟨r, θ, h⟩ := p
    simp only at h0
    rw [h0]; simp [verticalSetpoint]
  refine ⟨?_, ?_⟩
  · rw [landR_apply, mapDomain_congr hR, mapDomain_id]
  · rw [landV_apply, mapDomain_congr hV, mapDomain_id]

/-! ## 2. Profiles and what each landing keeps -/

/-- The mass at each angle. -/
def angleProfile (w : W Θ) : Θ →₀ ℝ := mapDomain Pt.θ w
/-- The mass at each height. -/
def heightProfile (w : W Θ) : ℝ →₀ ℝ := mapDomain Pt.h w
/-- The mass at each radius. -/
def radiusProfile (w : W Θ) : ℝ →₀ ℝ := mapDomain Pt.r w
/-- The total mass. -/
def mass (w : W Θ) : ℝ := w.sum fun _ a => a

/-- The mass at each (angle, height). -/
def angleHeight : W Θ →ₗ[ℝ] (Θ × ℝ →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ fun p => (p.θ, p.h)
/-- The mass at each (angle, radius). -/
def angleRadius : W Θ →ₗ[ℝ] (Θ × ℝ →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ fun p => (p.θ, p.r)

/-- **Both landings keep the mass at each angle.** -/
theorem angleProfile_land (w : W Θ) :
    angleProfile (landR w) = angleProfile w ∧ angleProfile (landV w) = angleProfile w := by
  refine ⟨?_, ?_⟩
  · rw [angleProfile, landR_apply, ← mapDomain_comp]; rfl
  · rw [angleProfile, landV_apply, ← mapDomain_comp]; rfl

/-- **Both landings keep the total mass.** -/
theorem mass_land (w : W Θ) : mass (landR w) = mass w ∧ mass (landV w) = mass w := by
  refine ⟨?_, ?_⟩ <;>
    exact sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- **The radial landing keeps the mass at each height.** -/
theorem heightProfile_landR (w : W Θ) : heightProfile (landR w) = heightProfile w := by
  rw [heightProfile, landR_apply, ← mapDomain_comp]; rfl

/-- **The vertical landing keeps the mass at each radius**, and puts at height `1 - r` the mass
the weighting had at radius `r`. -/
theorem profiles_landV (w : W Θ) :
    radiusProfile (landV w) = radiusProfile w ∧
    heightProfile (landV w) = mapDomain (fun r => 1 - r) (radiusProfile w) := by
  refine ⟨?_, ?_⟩
  · rw [radiusProfile, landV_apply, ← mapDomain_comp]; rfl
  · rw [heightProfile, radiusProfile, landV_apply, ← mapDomain_comp, ← mapDomain_comp]; rfl

/-! ## 3. Pointwise: what each setpoint map forgets -/

/-- **The two setpoints of a point share its angle.** -/
theorem setpoints_share_angle (p : Pt ℝ Θ) :
    (radialSetpoint p).θ = p.θ ∧ (verticalSetpoint p).θ = p.θ := ⟨rfl, rfl⟩

/-- **The radial setpoint forgets the radius:** two points have the same radial setpoint exactly
when they have the same angle and the same height. -/
theorem radialSetpoint_eq_iff (p q : Pt ℝ Θ) :
    radialSetpoint p = radialSetpoint q ↔ p.θ = q.θ ∧ p.h = q.h := by
  cases p; cases q
  simp only [radialSetpoint, Pt.mk.injEq]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h2], h1, h2⟩

/-- **The vertical setpoint forgets the height:** two points have the same vertical setpoint
exactly when they have the same radius and the same angle. -/
theorem verticalSetpoint_eq_iff (p q : Pt ℝ Θ) :
    verticalSetpoint p = verticalSetpoint q ↔ p.r = q.r ∧ p.θ = q.θ := by
  cases p; cases q
  simp only [verticalSetpoint, Pt.mk.injEq]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rw [h1]⟩

/-- **The radial landing alone forgets the departure**: the cells `(3/4, θ, 1/2)` and `(1, θ, 1/2)`
have departures `1/4` and `1/2` and the same radial landing. -/
theorem landR_forgets_departure (θ : Θ) :
    IsCell (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ∧ IsCell (⟨1, θ, 1/2⟩ : Pt ℝ Θ) ∧
    departure (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ≠ departure (⟨1, θ, 1/2⟩ : Pt ℝ Θ) ∧
    landR (single (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) 1) = landR (single ⟨1, θ, 1/2⟩ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
  · rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
  · simp only [departure]; norm_num
  · rw [landR_single, landR_single,
      (radialSetpoint_eq_iff (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ⟨1, θ, 1/2⟩).2 ⟨rfl, rfl⟩]

/-- **The vertical landing alone forgets the height, and so the departure**: the cells
`(3/4, θ, 1/2)` and `(3/4, θ, 3/4)` have departures `1/4` and `1/2` and the same vertical
landing. -/
theorem landV_forgets_height (θ : Θ) :
    IsCell (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ∧ IsCell (⟨3/4, θ, 3/4⟩ : Pt ℝ Θ) ∧
    departure (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ≠ departure (⟨3/4, θ, 3/4⟩ : Pt ℝ Θ) ∧
    landV (single (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) 1) = landV (single ⟨3/4, θ, 3/4⟩ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
  · rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
  · simp only [departure]; norm_num
  · rw [landV_single, landV_single,
      (verticalSetpoint_eq_iff (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ⟨3/4, θ, 3/4⟩).2 ⟨rfl, rfl⟩]

/-! ## 4. The kernels -/

/-- The radial setpoint factors through (angle, height) by an injective map. -/
private theorem radial_factor :
    (radialSetpoint : Pt ℝ Θ → Pt ℝ Θ) =
      (fun x : Θ × ℝ => (⟨1 - x.2, x.1, x.2⟩ : Pt ℝ Θ)) ∘ fun p => (p.θ, p.h) := rfl

private theorem radial_embed_injective :
    Function.Injective (fun x : Θ × ℝ => (⟨1 - x.2, x.1, x.2⟩ : Pt ℝ Θ)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Pt.mk.injEq] at h
  rw [h.2.1, h.2.2]

/-- The vertical setpoint factors through (angle, radius) by an injective map. -/
private theorem vertical_factor :
    (verticalSetpoint : Pt ℝ Θ → Pt ℝ Θ) =
      (fun x : Θ × ℝ => (⟨x.2, x.1, 1 - x.2⟩ : Pt ℝ Θ)) ∘ fun p => (p.θ, p.r) := rfl

private theorem vertical_embed_injective :
    Function.Injective (fun x : Θ × ℝ => (⟨x.2, x.1, 1 - x.2⟩ : Pt ℝ Θ)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Pt.mk.injEq] at h
  rw [h.1, h.2.1]

/-- **What the radial landing cannot see.** Two weightings have the same radial landing exactly
when they have the same mass at each (angle, height). -/
theorem landR_eq_iff (w w' : W Θ) : landR w = landR w' ↔ angleHeight w = angleHeight w' := by
  rw [landR_apply, landR_apply, radial_factor, mapDomain_comp, mapDomain_comp]
  exact (mapDomain_injective radial_embed_injective).eq_iff

/-- **What the vertical landing cannot see.** Two weightings have the same vertical landing
exactly when they have the same mass at each (angle, radius). -/
theorem landV_eq_iff (w w' : W Θ) : landV w = landV w' ↔ angleRadius w = angleRadius w' := by
  rw [landV_apply, landV_apply, vertical_factor, mapDomain_comp, mapDomain_comp]
  exact (mapDomain_injective vertical_embed_injective).eq_iff

/-- The kernel of the radial landing, over all weightings on points, is the kernel of the
(angle, height) profile. -/
theorem ker_landR : LinearMap.ker (landR (Θ := Θ)) = LinearMap.ker (angleHeight (Θ := Θ)) := by
  ext w
  simp only [LinearMap.mem_ker]
  have := landR_eq_iff w 0
  simpa only [map_zero] using this

/-- The kernel of the vertical landing, over all weightings on points, is the kernel of the
(angle, radius) profile. -/
theorem ker_landV : LinearMap.ker (landV (Θ := Θ)) = LinearMap.ker (angleRadius (Θ := Θ)) := by
  ext w
  simp only [LinearMap.mem_ker]
  have := landV_eq_iff w 0
  simpa only [map_zero] using this

/-- **The kernel of the two landings together, without pairing**, over all weightings on points:
the weightings with zero mass at every (angle, height) and zero mass at every (angle, radius). -/
theorem ker_landBoth :
    LinearMap.ker (landBoth (Θ := Θ)) =
      LinearMap.ker (angleHeight (Θ := Θ)) ⊓ LinearMap.ker (angleRadius (Θ := Θ)) := by
  rw [landBoth, LinearMap.ker_prod, ker_landR, ker_landV]

/-! ## 5. With the pairing known nothing is lost -/

/-- A point is recovered from its two setpoints (through `pair_injective`). -/
theorem setpoint_pair_injective :
    Function.Injective (fun p : Pt ℝ Θ => (radialSetpoint p, verticalSetpoint p)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hθ, hh⟩ := (radialSetpoint_eq_iff p q).1 h.1
  obtain ⟨hr, -⟩ := (verticalSetpoint_eq_iff p q).1 h.2
  exact pair_injective p q hh (by simp only [pairB, hr]) hθ

/-- **With the pairing known, the landing loses nothing**: the paired landing is injective, so its
kernel is zero. -/
theorem ker_landPair : LinearMap.ker (landPair (Θ := Θ)) = ⊥ :=
  LinearMap.ker_eq_bot.2 (mapDomain_injective setpoint_pair_injective)

/-- The paired landing carries both single landings: each is read off from it by one projection. -/
theorem landPair_projections (w : W Θ) :
    mapDomain Prod.fst (landPair w) = landR w ∧ mapDomain Prod.snd (landPair w) = landV w := by
  refine ⟨?_, ?_⟩ <;> rw [landPair, lmapDomain_apply, ← mapDomain_comp] <;> rfl

/-- In the paired landing every pair that carries weight has its two points at one angle. -/
theorem landPair_same_angle (w : W Θ) : ∀ x ∈ (landPair w).support, x.1.θ = x.2.θ := by
  classical
  intro x hx
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
  rfl

/-! ## 6. Without the pairing something is lost: the rectangle weighting -/

/-- For two points `p`, `q`: `+1` at `p` and at `q`, `-1` at the two exchanged corners
`(p.r, p.θ, q.h)` and `(q.r, p.θ, p.h)`. -/
def rect (p q : Pt ℝ Θ) : W Θ :=
  single p 1 + single q 1 - single ⟨p.r, p.θ, q.h⟩ 1 - single ⟨q.r, p.θ, p.h⟩ 1

/-- **The rectangle is invisible to both landings** when the two points share their angle. -/
theorem rect_mem_ker (p q : Pt ℝ Θ) (hθ : p.θ = q.θ) :
    landR (rect p q) = 0 ∧ landV (rect p q) = 0 := by
  obtain ⟨pr, pθ, ph⟩ := p
  obtain ⟨qr, qθ, qh⟩ := q
  simp only at hθ
  subst hθ
  simp only [rect, map_sub, map_add, landR_single, landV_single, radialSetpoint,
    verticalSetpoint]
  constructor <;> abel

/-- **The rectangle is not zero** when the radii differ and the heights differ. -/
theorem rect_ne_zero (p q : Pt ℝ Θ) (hr : p.r ≠ q.r) (hh : p.h ≠ q.h) : rect p q ≠ 0 := by
  classical
  intro h0
  have := congrArg (fun f : W Θ => f p) h0
  have h1 : q ≠ p := fun e => hr (by rw [e])
  have h2 : (⟨p.r, p.θ, q.h⟩ : Pt ℝ Θ) ≠ p := fun e => hh (by rw [← e])
  have h3 : (⟨q.r, p.θ, p.h⟩ : Pt ℝ Θ) ≠ p := fun e => hr (by rw [← e])
  simp only [rect, coe_sub, coe_add, Pi.sub_apply, Pi.add_apply, single_eq_same,
    single_eq_of_ne h1.symm, single_eq_of_ne h2.symm, single_eq_of_ne h3.symm, coe_zero, Pi.zero_apply] at this
  norm_num at this

/-- The first explicit cell weighting: unit weight at `(3/4, θ, 1/2)` and at `(1, θ, 3/4)`. -/
def wA (θ : Θ) : W Θ := single ⟨3/4, θ, 1/2⟩ 1 + single ⟨1, θ, 3/4⟩ 1
/-- The second: unit weight at the exchanged corners `(3/4, θ, 3/4)` and `(1, θ, 1/2)`. -/
def wB (θ : Θ) : W Θ := single ⟨3/4, θ, 3/4⟩ 1 + single ⟨1, θ, 1/2⟩ 1

private theorem cell_3412 (θ : Θ) : IsCell (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
private theorem cell_1_34 (θ : Θ) : IsCell (⟨1, θ, 3/4⟩ : Pt ℝ Θ) := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
private theorem cell_3434 (θ : Θ) : IsCell (⟨3/4, θ, 3/4⟩ : Pt ℝ Θ) := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num
private theorem cell_1_12 (θ : Θ) : IsCell (⟨1, θ, 1/2⟩ : Pt ℝ Θ) := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; norm_num

private theorem support_two (p q : Pt ℝ Θ) (P : Pt ℝ Θ → Prop) (hp : P p) (hq : P q) :
    ∀ x ∈ (single p (1 : ℝ) + single q 1).support, P x := by
  classical
  intro x hx
  have := support_add hx
  rcases Finset.mem_union.1 this with h | h
  · rw [support_single _ one_ne_zero, Finset.mem_singleton] at h; rw [h]; exact hp
  · rw [support_single _ one_ne_zero, Finset.mem_singleton] at h; rw [h]; exact hq

/-- **Without the pairing the two landings do not recover the weighting.** `wA θ` and `wB θ` are
cell weightings, they are different, and they have the same radial landing and the same vertical
landing. Their difference is the rectangle on `(3/4, θ, 1/2)` and `(1, θ, 3/4)`. -/
theorem unpaired_not_injective (θ : Θ) :
    IsCellWeighting (wA θ) ∧ IsCellWeighting (wB θ) ∧ wA θ ≠ wB θ ∧
    landR (wA θ) = landR (wB θ) ∧ landV (wA θ) = landV (wB θ) ∧
    wA θ - wB θ = rect ⟨3/4, θ, 1/2⟩ ⟨1, θ, 3/4⟩ := by
  have hdiff : wA θ - wB θ = rect ⟨3/4, θ, 1/2⟩ ⟨1, θ, 3/4⟩ := by
    simp only [wA, wB, rect]; abel
  have hk := rect_mem_ker (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ⟨1, θ, 3/4⟩ rfl
  refine ⟨support_two _ _ _ (cell_3412 θ) (cell_1_34 θ),
    support_two _ _ _ (cell_3434 θ) (cell_1_12 θ), ?_, ?_, ?_, hdiff⟩
  · intro h
    apply rect_ne_zero (⟨3/4, θ, 1/2⟩ : Pt ℝ Θ) ⟨1, θ, 3/4⟩ (by norm_num) (by norm_num)
    rw [← hdiff, h, sub_self]
  · rw [← sub_eq_zero, ← map_sub, hdiff]; exact hk.1
  · rw [← sub_eq_zero, ← map_sub, hdiff]; exact hk.2

/-! ## 7. What the unpaired landings keep of the departure -/

/-- The moment of a function `f` under a weighting: `Σ w(P) f(P)`. -/
def moment (f : Pt ℝ Θ → ℝ) (w : W Θ) : ℝ := w.sum fun p a => a * f p

private theorem moment_mapDomain (g : Pt ℝ Θ → Pt ℝ Θ) (f : Pt ℝ Θ → ℝ) (w : W Θ) :
    moment f (mapDomain g w) = moment (f ∘ g) w :=
  sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- **The two landings together keep the total departure**: the weighted sum of departures
equals the height moment of the radial landing minus the height moment of the vertical landing.
This holds for every weighting, and needs no pairing. -/
theorem departure_moment (w : W Θ) :
    moment departure w = moment Pt.h (landR w) - moment Pt.h (landV w) := by
  rw [landR_apply, landV_apply, moment_mapDomain, moment_mapDomain, moment, moment, moment,
    ← sum_sub]
  refine sum_congr fun p _ => ?_
  simp only [Function.comp, radialSetpoint, verticalSetpoint, departure]
  ring

private theorem moment_two (f : Pt ℝ Θ → ℝ) (p q : Pt ℝ Θ) :
    moment f (single p 1 + single q 1) = f p + f q := by
  rw [moment, sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    sum_single_index (zero_mul _), sum_single_index (zero_mul _)]
  ring

/-- **The spread of the departure is not kept**: `wA θ` and `wB θ` have the same two landings
and the same total departure `1`, but second departure moments `5/8` and `1/2`. -/
theorem departure_spread_lost (θ : Θ) :
    landR (wA θ) = landR (wB θ) ∧ landV (wA θ) = landV (wB θ) ∧
    moment departure (wA θ) = 1 ∧ moment departure (wB θ) = 1 ∧
    moment (fun p => departure p ^ 2) (wA θ) = 5/8 ∧
    moment (fun p => departure p ^ 2) (wB θ) = 1/2 := by
  obtain ⟨-, -, -, hR, hV, -⟩ := unpaired_not_injective θ
  refine ⟨hR, hV, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wA, wB, moment_two, departure] <;> norm_num

/-! ## 8. ShadowKernel, restated: straddling mass is a difference of the two landings -/

/-- The mass of the points whose two setpoint heights straddle the height `t`:
`b ≤ t < a` with `a = h` and `b = 1 - r`. -/
def straddle (t : ℝ) (w : W Θ) : ℝ := w.sum fun p a => if pairB p ≤ t ∧ t < pairA p then a else 0

/-- The mass at heights at most `t`. -/
def cumHeight (t : ℝ) (w : W Θ) : ℝ := w.sum fun p a => if p.h ≤ t then a else 0

private theorem cumHeight_mapDomain (t : ℝ) (g : Pt ℝ Θ → Pt ℝ Θ) (w : W Θ) :
    cumHeight t (mapDomain g w) = w.sum fun p a => if (g p).h ≤ t then a else 0 :=
  sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

/-- **ShadowKernel's running total, in the current terms.** For a cell weighting and every real
height `t`, the mass of the cells whose two setpoint heights straddle `t` equals the vertical
landing's mass at heights `≤ t` minus the radial landing's mass at heights `≤ t`. So that count is
read from the two landings without the pairing. -/
theorem straddle_eq (t : ℝ) (w : W Θ) (hw : IsCellWeighting w) :
    straddle t w = cumHeight t (landV w) - cumHeight t (landR w) := by
  rw [landR_apply, landV_apply, cumHeight_mapDomain, cumHeight_mapDomain, straddle, ← sum_sub]
  refine sum_congr fun p hp => ?_
  have hd := (departure_bounds p (hw p hp)).1
  rw [departure_eq_a_sub_b] at hd
  change (if pairB p ≤ t ∧ t < pairA p then w p else 0) =
    (if pairB p ≤ t then w p else 0) - (if pairA p ≤ t then w p else 0)
  by_cases h1 : pairB p ≤ t
  · by_cases h2 : pairA p ≤ t
    · rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 h2)), ite_eq_left h1, ite_eq_left h2,
        sub_self]
    · rw [ite_eq_left ⟨h1, lt_of_not_ge h2⟩, ite_eq_left h1, ite_eq_right h2, sub_zero]
  · have h2 : ¬ pairA p ≤ t := fun h => h1 (by linarith)
    rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right h2, sub_zero]

/-- **ShadowKernel's total, in the current terms.** For a cell weighting and any `t ≥ 1` the
difference of the two landings' cumulative masses up to `t` is zero. Only `t ≥ 1` is proved, not
every `t` at or above the weighting's own largest setpoint height. -/
theorem straddle_top (t : ℝ) (ht : 1 ≤ t) (w : W Θ) (hw : IsCellWeighting w) :
    cumHeight t (landV w) - cumHeight t (landR w) = 0 := by
  rw [← straddle_eq t w hw, straddle]
  refine sum_eq_zero_of_forall fun p hp => ?_
  have := pair_below_one p ((isCell_iff_inCellDomain p).1 (hw p hp))
  exact ite_eq_right fun h => by simp only [pairA] at this h; linarith [h.2, this.1]
where
  sum_eq_zero_of_forall {g : Pt ℝ Θ → ℝ → ℝ} (H : ∀ p ∈ w.support, g p (w p) = 0) :
      w.sum g = 0 := Finset.sum_eq_zero H

open Finset in
/-- ShadowKernel's first theorem, over the reals, as plain combinatorics: for `e a b` zero unless
`a < b`, the sum of `e a b` over `a ≤ k < b` equals the running total over `c ≤ k` of
`Σ_b e c b - Σ_a e a c`. -/
theorem running_total (N : ℕ) (e : ℕ → ℕ → ℝ) (he : ∀ a b, b ≤ a → e a b = 0) (k : ℕ)
    (hk : k < N) :
    (∑ a ∈ range N, ∑ b ∈ range N, if a ≤ k ∧ k < b then e a b else 0) =
      ∑ c ∈ range (k + 1), ((∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c)) := by
  have h1 : ∀ f : ℕ → ℝ, ∑ c ∈ range (k + 1), f c = ∑ c ∈ range N, if c ≤ k then f c else 0 := by
    intro f
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1]
  have h2 : ∀ c, (if c ≤ k then (∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c) else 0)
      = (∑ b ∈ range N, if c ≤ k then e c b else 0) - ∑ a ∈ range N, if c ≤ k then e a c else 0 := by
    intro c
    split_ifs <;> simp
  simp_rw [h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun c a => if c ≤ k then e a c else 0)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : b ≤ a
  · rw [he a b hab]; simp
  · split_ifs <;> (try (exfalso; omega)) <;> simp

open Finset in
/-- ShadowKernel's second theorem, over the reals: summed over all indices, out minus in is
zero. -/
theorem running_total_all (N : ℕ) (e : ℕ → ℕ → ℝ) :
    ∑ c ∈ range N, ((∑ b ∈ range N, e c b) - (∑ a ∈ range N, e a c)) = 0 := by
  rw [sum_sub_distrib, sum_comm (f := fun c a => e a c), sub_self]

end

end ObeliskV3M.Landing

#print axioms ObeliskV3M.Landing.landR_eq_iff
#print axioms ObeliskV3M.Landing.landV_eq_iff
#print axioms ObeliskV3M.Landing.ker_landBoth
#print axioms ObeliskV3M.Landing.ker_landPair
#print axioms ObeliskV3M.Landing.unpaired_not_injective
#print axioms ObeliskV3M.Landing.departure_moment
#print axioms ObeliskV3M.Landing.departure_spread_lost
#print axioms ObeliskV3M.Landing.straddle_eq
#print axioms ObeliskV3M.Landing.running_total
