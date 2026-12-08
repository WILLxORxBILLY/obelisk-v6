import Obelisk.Contraction
import Obelisk.Symmetry
import Obelisk.Readings.VolumeLaws

/-!
# Reading: the joint partition and orientation reading (`ε_θ`, Keying A)

Lean core only. **What this adds:** the angle-reversal involution `σ : θ ↦ −θ` on `Pt Rat Rat`, an
explicit orientation character `ε_θ ∈ {−1, +1}` of `σ`, and the scale-quotient joint reading
`R(t, y, ε_θ) = (t : 2 : (2 + t), ε_θ)`.

`Obelisk/Symmetry.lean` proves that every map `θ ↦ g θ` preserves `InCone`, `InInterior`,
`OnLateralInterface`, `IsExteriorSite`, `IsCell`, and commutes with `swap`. Consequently the
membership predicates do not read the orientation of `θ`. Keying a discrete handedness sign to
`ε_θ` (**Keying A**) keeps it independent of the partner-odd slot (`swap`), so it survives on the
lateral interface fixed set `swap p = p` where every swap-odd `Rat`-valued functional vanishes
(**Keying B**).
-/
namespace Obelisk.Readings.JointReading

open Obelisk Obelisk.Volume

/-- The angle-reversal involution `σ(r, θ, h) = (r, −θ, h)` on `Pt Rat Rat`. -/
def reflectAngle (p : Pt Rat Rat) : Pt Rat Rat := relabel (fun θ => -θ) p

theorem reflectAngle_involutive (p : Pt Rat Rat) : reflectAngle (reflectAngle p) = p := by
  cases p
  simp only [reflectAngle, relabel, Rat.neg_neg]

theorem reflectAngle_commutes_swap (p : Pt Rat Rat) :
    reflectAngle (swap p) = swap (reflectAngle p) := rfl

theorem reflectAngle_commutes_contract (c : Rat) (p : Pt Rat Rat) :
    reflectAngle (contract c p) = contract c (reflectAngle p) := rfl

theorem reflectAngle_preserves_cone (p : Pt Rat Rat) :
    InCone (reflectAngle p) ↔ InCone p := Iff.rfl

theorem reflectAngle_preserves_interior (p : Pt Rat Rat) :
    InInterior (reflectAngle p) ↔ InInterior p := Iff.rfl

theorem reflectAngle_preserves_interface (p : Pt Rat Rat) :
    OnLateralInterface (reflectAngle p) ↔ OnLateralInterface p := Iff.rfl

theorem reflectAngle_preserves_cell (p : Pt Rat Rat) :
    IsCell (reflectAngle p) ↔ IsCell p := Iff.rfl

/-- An angle shift `θ ↦ θ + α` (modeling rotations including the half-turn). -/
def shiftAngle (α : Rat) (p : Pt Rat Rat) : Pt Rat Rat := relabel (fun θ => θ + α) p

/-- An orientation bit `ε_θ ∈ {−1, +1}`: kept by `swap` and rotations, negated by `σ`. -/
def IsOrientBit (ε : Int) : Prop := ε = 1 ∨ ε = -1

def actSigmaOrient (ε : Int) : Int := -ε
def actSwapOrient (ε : Int) : Int := ε
def actShiftOrient (ε : Int) : Int := ε

theorem orient_bit_sq {ε : Int} (hε : IsOrientBit ε) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> rfl

theorem actSigmaOrient_preserves {ε : Int} (hε : IsOrientBit ε) :
    IsOrientBit (actSigmaOrient ε) := by
  rcases hε with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem actSigmaOrient_ne {ε : Int} (hε : IsOrientBit ε) :
    actSigmaOrient ε ≠ ε := by
  rcases hε with rfl | rfl <;> decide

/-- The scale-normalized joint reading `(Π(t), ε_θ)`, storing the unit-depth interior mass,
exterior mass, total mass, and orientation bit. -/
def jointReading (t : Rat) (ε : Int) : Rat × Rat × Rat × Int :=
  (interiorMass t 1, exteriorMass t 1, interiorMass t 1 + exteriorMass t 1, ε)

/-- At any non-zero depth scale `y ≠ 0`, rescaling the volume components by `y³` recovers
`jointReading t ε`. -/
theorem jointReading_scale_free (t y : Rat) (hy : y ≠ 0) (ε : Int) :
    (interiorMass t y / y ^ 3,
     exteriorMass t y / y ^ 3,
     (interiorMass t y + exteriorMass t y) / y ^ 3,
     ε) = jointReading t ε := by
  obtain ⟨h1, h2⟩ := partition_scale_free t y hy
  have h3 : (interiorMass t y + exteriorMass t y) / y ^ 3 =
      interiorMass t 1 + exteriorMass t 1 := by
    rw [← h1, ← h2]
    simp only [Rat.div_def]
    grind
  simp only [jointReading, h1, h2, h3]

/-- `jointReading` separates distinct cutoffs `t ≠ t'`. -/
theorem jointReading_separates_cutoff {t t' : Rat} (ε ε' : Int) (ht : t ≠ t') :
    jointReading t ε ≠ jointReading t' ε' := by
  intro h
  have h2 : exteriorMass t 1 = exteriorMass t' 1 := congrArg (fun q => q.2.1) h
  simp only [exteriorMass, Rat.div_def] at h2
  apply ht
  grind

/-- `jointReading` separates opposite orientations `ε ≠ ε'` even at identical partition `1 : 2 : 3`. -/
theorem jointReading_separates_orientation (t : Rat) {ε ε' : Int} (hε : ε ≠ ε') :
    jointReading t ε ≠ jointReading t ε' := by
  intro h
  exact hε (congrArg (fun q => q.2.2.2) h)

/-- Every swap-odd `Rat`-valued functional vanishes on the swap fixed set `r + h = 1`
(which contains the lateral interface `Γ`). -/
theorem swap_odd_vanishes_on_fixed (f : Pt Rat Rat → Rat)
    (hodd : ∀ q, f (swap q) = -f q) (p : Pt Rat Rat) (hfix : swap p = p) : f p = 0 := by
  have h := hodd p
  rw [hfix] at h
  grind

/-- **Keying A vs Keying B separation.** On any lateral-interface point `p` (`OnLateralInterface p`),
every partner-odd (`swap`-odd) rational functional vanishes (`f p = 0`), whereas the Keying A joint
reading at `t = 1` carries the `1 : 2 : 3` partition and separates `ε = +1` from `ε = −1`. -/
theorem keying_A_survives_interface_where_partner_odd_vanishes
    (f : Pt Rat Rat → Rat) (hodd : ∀ q, f (swap q) = -f q)
    (p : Pt Rat Rat) (hb : OnLateralInterface p) :
    f p = 0 ∧ jointReading 1 1 ≠ jointReading 1 (-1) := by
  have hfix : swap p = p := by
    cases p with
    | mk r θ h =>
      have hr : r = 1 - h := hb.2.2
      simp only [swap]
      grind
  exact ⟨swap_odd_vanishes_on_fixed f hodd p hfix,
         jointReading_separates_orientation 1 (by decide)⟩

end Obelisk.Readings.JointReading
