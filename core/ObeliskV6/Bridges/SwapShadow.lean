import Obelisk.Readings.Dynamics.Lumpable

/-!
# Join: the swap of the two response magnitudes is invertible above and a relation below

Lean core only. Joins the swap of the two magnitudes of the quadratic-form construction
(`ObeliskV6.Forms.BinaryForm`: the state's magnitude `r` and the compared magnitude `t`) to the
lumping reading `Obelisk.Readings.Dynamics.Lumpable`.

**Stated choice.** The enlarged space keeps the angle label even where the radius is zero:
points `(θ, r, t)` with `θ : Θ` and `r, t : L` for any two types, `L` with a distinguished
`0`. The cylinder is its image under `norm`, which forgets the angle at `r = 0` (it sends
`(θ, 0, t)` to `(θ₀, 0, t)`). The swap is `σ(θ, r, t) = (θ, t, r)`.

**Proved, for every `Θ`, `L`:**
* `sigma_invol`: `σ² = 1` on the enlarged space.
* `R` is the image of `σ` on the cylinder: `R p q` when some `s` has `norm s = p` and
  `norm (σ s) = q`. `R_symm`: `R` is its own converse (since `σ` is an involution).
* `R_two_iff`: on cylinder points, `R² p q` holds exactly when `q = p`, or `p` lies on the face
  `t = 0` off the axis (`r ≠ 0`) and `q` is `p` with another angle. So `R²` is the equivalence
  that identifies the angles on that face.
* `R_three`: `R³ = R`.
* `R_two_not_id`: with two angles and a nonzero level, `R²` is not the identity;
  `R_not_function`: `R` sends one axis point to a whole circle of points.

**The finite model and lumping.** With `Θ = L = {0, 1}`: the swap is a permutation of the eight
states, so a stochastic table (`swapTable`, `swap_stochastic`); `pooling` is the projection to the
six cylinder points. `swap_not_lumpable`: the table is not lumpable for this pooling, so by
`Dynamics.lumpable_iff_closes` (`swap_reading_not_closed`) no table on the cylinder carries the
swap: the cylinder's reading after the swap is not a function of the reading before it. `R` is
the relation that is left. This is the same kind of object as `Bridges.DefectShadow`: an
invertible step above (`σ`, there the unitary `V`'s symmetry `η`) whose image below is not a map.
-/
namespace ObeliskV6.Bridges.SwapShadow

section General
variable {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L)

/-- Forget the angle on the axis `r = 0`. -/
def norm (p : Θ × L × L) : Θ × L × L := if p.2.1 = z then (θ₀, z, p.2.2) else p

/-- `σ(θ, r, t) = (θ, t, r)`. -/
def sigma (p : Θ × L × L) : Θ × L × L := (p.1, p.2.2, p.2.1)

theorem sigma_invol (p : Θ × L × L) : sigma (sigma p) = p := rfl

/-- The image of `σ` on the cylinder. -/
def R (p q : Θ × L × L) : Prop := ∃ s, norm θ₀ z s = p ∧ norm θ₀ z (sigma s) = q

def R2 (p q : Θ × L × L) : Prop := ∃ m, R θ₀ z p m ∧ R θ₀ z m q
def R3 (p q : Θ × L × L) : Prop := ∃ m, R θ₀ z p m ∧ R2 θ₀ z m q

theorem R_symm (p q : Θ × L × L) : R θ₀ z p q → R θ₀ z q p := by
  rintro ⟨s, h1, h2⟩; exact ⟨sigma s, h2, by rw [sigma_invol]; exact h1⟩

theorem norm_idem (p : Θ × L × L) : norm θ₀ z (norm θ₀ z p) = norm θ₀ z p := by
  unfold norm; by_cases h : p.2.1 = z <;> simp [h]

/-- Points of the cylinder: fixed by `norm`. -/
def Cyl (p : Θ × L × L) : Prop := norm θ₀ z p = p

theorem R_left_cyl (p q : Θ × L × L) (h : R θ₀ z p q) : Cyl θ₀ z p := by
  obtain ⟨s, rfl, -⟩ := h; exact norm_idem θ₀ z s

theorem R_refl_two (p : Θ × L × L) (hp : Cyl θ₀ z p) : R2 θ₀ z p p := by
  exact ⟨norm θ₀ z (sigma p), ⟨p, hp, rfl⟩, R_symm θ₀ z _ _ ⟨p, hp, rfl⟩⟩

/-- The angle-forgetting face: `t = 0`, `r ≠ 0`, `q` is `p` with another angle. -/
def Face (p q : Θ × L × L) : Prop := p.2.2 = z ∧ p.2.1 ≠ z ∧ q.2 = p.2

/-- Two steps of `R` return to the start, up to the angle on the face `t = 0`. -/
theorem R_two_cases (p m q : Θ × L × L) (h1 : R θ₀ z p m) (h2 : R θ₀ z m q) :
    q = p ∨ Face z p q := by
  obtain ⟨⟨θ, r, t⟩, rfl, rfl⟩ := h1
  obtain ⟨⟨θ', r', t'⟩, e, rfl⟩ := h2
  simp only [norm, sigma] at e ⊢
  by_cases hr : r = z <;> by_cases ht : t = z <;> by_cases hr' : r' = z <;>
    simp_all [Face] <;> grind

theorem R_two_iff (p q : Θ × L × L) :
    R2 θ₀ z p q ↔ Cyl θ₀ z p ∧ (q = p ∨ Face z p q) := by
  constructor
  · rintro ⟨m, h1, h2⟩; exact ⟨R_left_cyl θ₀ z p m h1, R_two_cases θ₀ z p m q h1 h2⟩
  · rintro ⟨hp, rfl | ⟨ht, hr, hq⟩⟩
    · exact R_refl_two θ₀ z q hp
    · obtain ⟨θ, r, t⟩ := p
      obtain ⟨θ', r', t'⟩ := q
      simp only at ht hr hq
      have hq' : r' = r ∧ t' = t := by simpa using hq
      obtain ⟨rfl, rfl⟩ := hq'
      subst t'
      refine ⟨(θ₀, z, r'), ⟨(θ, r', z), hp, ?_⟩, ⟨(θ', z, r'), ?_, ?_⟩⟩
      · simp [norm, sigma]
      · simp [norm]
      · simp [norm, sigma, hr]

theorem R_three (p q : Θ × L × L) : R3 θ₀ z p q ↔ R θ₀ z p q := by
  constructor
  · rintro ⟨m, h1, m', h2, h3⟩
    rcases R_two_cases θ₀ z m m' q h2 h3 with rfl | ⟨ht, hr, hq⟩
    · exact h1
    · -- `m` is on the face `t = 0` off the axis; `p` is then on the axis, where `R` forgets
      -- the angle.
      obtain ⟨⟨θs, rs, ts⟩, hs1, hs2⟩ := h1
      obtain ⟨θm, rm, tm⟩ := m
      obtain ⟨θq, rq, tq⟩ := q
      simp only at ht hr hq
      have hq' : rq = rm ∧ tq = tm := by simpa using hq
      obtain ⟨rfl, rfl⟩ := hq'
      subst tq
      have hts : ts ≠ z := by
        intro e; simp [norm, sigma, e] at hs2; exact hr hs2.2.1.symm
      simp only [norm, sigma, hts, if_false, Prod.mk.injEq] at hs2
      obtain ⟨rfl, rfl, rfl⟩ := hs2
      refine ⟨(θq, rs, ts), ?_, ?_⟩
      · rw [← hs1]; simp [norm]
      · simp [norm, sigma, hr]
  · intro h
    exact ⟨q, h, p, R_symm θ₀ z p q h, h⟩

/-- **`R²` is not the identity.** -/
theorem R_two_not_id (θ₁ : Θ) (hθ : θ₁ ≠ θ₀) (l : L) (hl : l ≠ z) :
    R2 θ₀ z (θ₀, l, z) (θ₁, l, z) ∧ (θ₁, l, z) ≠ (θ₀, l, z) := by
  refine ⟨(R_two_iff θ₀ z _ _).mpr ⟨by simp [Cyl, norm, hl], Or.inr ⟨rfl, hl, rfl⟩⟩, ?_⟩
  intro e; exact hθ (by simpa using e)

/-- **`R` is not a function.** The axis point `(θ₀, 0, l)` is related to `(θ, l, 0)` for every
angle `θ`. -/
theorem R_not_function (θ : Θ) (l : L) (hl : l ≠ z) : R θ₀ z (θ₀, z, l) (θ, l, z) :=
  ⟨(θ, z, l), by simp [norm], by simp [norm, sigma, hl]⟩

end General

/-! ## The finite model and lumping -/

open Obelisk.Readings.Dynamics

/-- State `θ + 2r + 4t` for `θ, r, t ∈ {0, 1}`. -/
def idx (θ r t : Nat) : Nat := θ + 2 * r + 4 * t

/-- The swap as a permutation table on the eight states: `σ` sends `j = θ + 2r + 4t` to
`θ + 2t + 4r`. -/
def swapIdx (j : Nat) : Nat := j % 2 + 2 * (j / 4 % 2) + 4 * (j / 2 % 2)

def swapTable : ChanceTable := fun i j => if i = swapIdx j then 1 else 0

/-- The six cylinder points: the axis `(0, t)` is block `t`; `(θ, 1, t)` is block `2 + θ + 2t`. -/
def pooling (j : Nat) : Nat :=
  if j / 2 % 2 = 0 then j / 4 % 2 else 2 + j % 2 + 2 * (j / 4 % 2)

theorem swapIdx_invol : (List.range 8).all (fun j => swapIdx (swapIdx j) == j) = true := by decide

theorem pooling_lt : ∀ j, j < 8 → pooling j < 6 := by
  intro j hj; unfold pooling; split <;> omega

/-- The swap is a permutation, so a stochastic table. -/
theorem swap_stochastic : Stochastic 8 swapTable := by
  refine ⟨fun i j _ _ => ?_, fun j hj => ?_⟩
  · unfold swapTable; split <;> grind
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [swapTable, swapIdx, Obelisk.sumTo] <;> grind

/-- **The swap is not lumpable onto the cylinder.** The axis states `(0, 0, 1)` and `(1, 0, 1)`
pool together, but the swap sends them to the different blocks of `(0, 1, 0)` and `(1, 1, 0)`. -/
theorem swap_not_lumpable : ¬ Lumpable 8 pooling swapTable := by
  intro h
  have e := h 2 4 5 (by decide) (by decide) (by decide)
  simp [blockMass, swapTable, swapIdx, pooling, Obelisk.sumTo] at e

/-- **No table on the cylinder carries the swap.** -/
theorem swap_reading_not_closed : ¬ Closes 8 6 pooling swapTable := by
  rw [← lumpable_iff_closes 8 6 pooling swapTable pooling_lt]
  exact swap_not_lumpable

end ObeliskV6.Bridges.SwapShadow
