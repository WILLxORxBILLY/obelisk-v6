/-!
# The three inputs of the saturation step: the face coordinate, the common face, opposite tangents

Lean core only. `Forms.SaturationFace` proves that saturation `𝓘 = 1` forces the common path with
zero hub holding, from three inputs. This module proves each in its own coordinates.

**1. The coordinate identity** (`Coord`, any field of characteristic `0`). A `3 × 3` gate fixing
the constants acts on functions modulo constants by `quot` (`quot_trace`: `tr L_U = tr U − 1`;
`quot_mul`: `L_{UV} = L_U L_V`). The transposition of the two leaves has quotient `X = [[0, 1],
[1, 0]]` (`quot_swap`, `q = 1`), the unit normal of the face; its pairing with a gate's quotient is the
normal coordinate `n = (L₁₂ + L₂₁)/2`, and `normal_is_leak`: `n = −1/2 + ℓ/2` with
`ℓ = tr(PU) = U₁₂ + U₂₁ + U₃₃` (`offface_mass`) the off-face mass. `on_face`: zero off-face mass gives
`n = −1/2`.

**2. The common face** (`Face`, ordered field). BM-008's quantitative common-face theorem,
`common_face`: for the coefficient vectors `x, y` of two stochastic gates in the regular triangle
with unit normals `n₁, n₂, n₃` (`√3 = ρ`), `SᵀS ⪰ gI` for `S = [x, y]`, `r = √(4g − 1)` and
`g > (1 − r)²/2` (i.e. `g > 2 − √3`): some face `i` has `nᵢ·x + nᵢ·y ≤ −(1 + r)/2`, i.e. combined
off-face weight at most `(1 − r)/3`. The proof: `SSᵀ − gI` shares trace and determinant with
`SᵀS − gI` (`diag_nn`, `psd_form`), so `(nᵢ·x)² + (nᵢ·y)² ≥ g`; nonnegative weights put each
`zᵢ = nᵢ·m` on one of two branches; if all were on the upper branch, `|m|² ≤ 4η²` would contradict the
Rayleigh bound `|m|² ≥ g/2` in the direction `(1, 1)`.

**3. Opposite tangents** (`Tangent`, ordered field). `opposite_tangents`: on the common face, with
normals in `[−1/2, −1/2 + κ/2]`, Gram diagonals `≥ g`, tangents `|t| ≤ √3/2` and the Rayleigh quotient
in `(1, −1)` at least `g`, the bound `(κ/2)² + (√3/2 − √(g − 1/4))² < 2g` forces `t_A t_B < 0`.
`floor_bound`: at the Gram floor `g = 2/5` (`κ = 1 − √(3/5)`) the bound is below `1/64 + 1/4 < 4/5`.

**The join still to build.** These three are stated in their own coordinates: the quotient basis of
the classes of `e₁, e₂` (for 1), and the Euclidean coefficient vector of a gate in the regular
triangle (for 2 and 3). The normal coordinate agrees in both (it is the pairing with the face's
transposition, basis-free). The tangent and skew coordinates, and the identity `Gram_q = SᵀS − zzᵀ`
that turns `G ⪰ gI` into `SᵀS ⪰ gI`, use the standard inner product on sum-zero vectors, which is not
yet written out; with that dictionary, `Forms.SaturationFace` and `Forms.TriangleCapacity` hold with
no hypotheses beyond the class.
-/
namespace ObeliskV6.Forms.CommonFace

namespace Coord
section Field
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- A `3 × 3` matrix as entry function, indices `0, 1, 2` (the hub is `2`). -/
abbrev M3 (K : Type) := Nat → Nat → K

def mul3 (A B : M3 K) : M3 K := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
def tr3 (A : M3 K) : K := A 0 0 + A 1 1 + A 2 2

/-- Fixes the constants: every row sums to `1`. -/
def FixesOne (A : M3 K) : Prop := ∀ i, A i 0 + A i 1 + A i 2 = 1

/-- The action on functions modulo constants, in the basis of the classes of `e₁, e₂`:
`L = [[A₁₁ − A₃₁, A₁₂ − A₃₂], [A₂₁ − A₃₁, A₂₂ − A₃₂]]`, written `(a, b, c, d)`. -/
def quot (A : M3 K) : K × K × K × K :=
  (A 0 0 - A 2 0, A 0 1 - A 2 1, A 1 0 - A 2 0, A 1 1 - A 2 1)

def mul2 (L M : K × K × K × K) : K × K × K × K :=
  (L.1 * M.1 + L.2.1 * M.2.2.1, L.1 * M.2.1 + L.2.1 * M.2.2.2,
    L.2.2.1 * M.1 + L.2.2.2 * M.2.2.1, L.2.2.1 * M.2.1 + L.2.2.2 * M.2.2.2)

/-- **The quotient trace.** `tr L_U = tr U − 1` when the hub row sums to `1`. -/
theorem quot_trace (A : M3 K) (h : A 2 0 + A 2 1 + A 2 2 = 1) :
    (quot A).1 + (quot A).2.2.2 = tr3 A - 1 := by
  simp only [quot, tr3]; grind

/-- **The quotient is multiplicative** on matrices fixing the constants: `L_{UV} = L_U L_V`. -/
theorem quot_mul (A B : M3 K) (hA : FixesOne A) (hB : FixesOne B) :
    quot (mul3 A B) = mul2 (quot A) (quot B) := by
  have a0 := hA 0; have a1 := hA 1; have a2 := hA 2
  have b0 := hB 0; have b1 := hB 1; have b2 := hB 2
  simp only [quot, mul3, mul2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The transposition of the two leaves (`(1 2)`, fixing the hub). -/
def swapP : M3 K := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- Its quotient is `X = [[0, 1], [1, 0]]`: traceless with `q = 1`, the unit normal of the face. -/
theorem quot_swap : quot (swapP : M3 K) = (0, 1, 1, 0) := by
  simp only [quot, swapP]; simp; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The off-face mass of a gate on the face of `(1 2)`: `ℓ = tr(PU) = U₁₂ + U₂₁ + U₃₃`. -/
theorem offface_mass (U : M3 K) : tr3 (mul3 swapP U) = U 1 0 + U 0 1 + U 2 2 := by
  simp only [tr3, mul3, swapP]; simp; grind

/-- The face coordinates of the traceless part `L° = L − (tr L/2) I`: normal `n = (L₁₂ + L₂₁)/2`
(the `q`-pairing with `X`), tangent `t = (L₁₁ − L₂₂)/2` (with `diag(1, −1)`), skew
`z = (L₁₂ − L₂₁)/2` (with `J`); then `q(L°) = n² + t² − z²`. -/
def nrm (L : K × K × K × K) : K := (L.2.1 + L.2.2.1) / 2
def tan (L : K × K × K × K) : K := (L.1 - L.2.2.2) / 2
def skw (L : K × K × K × K) : K := (L.2.1 - L.2.2.1) / 2

theorem q_coords (L : K × K × K × K) :
    (L.1 - (L.1 + L.2.2.2) / 2) * (L.1 - (L.1 + L.2.2.2) / 2) + L.2.1 * L.2.2.1 =
      nrm L * nrm L + tan L * tan L - skw L * skw L := by
  simp only [nrm, tan, skw]; grind

/-- **The coordinate identity `n = −1/2 + ℓ/2`.** For a gate whose hub row sums to `1`, the normal
coordinate of its quotient on the face of `(1 2)` is `−1/2 + ℓ/2` with `ℓ = U₁₂ + U₂₁ + U₃₃` its
off-face mass. -/
theorem normal_is_leak (U : M3 K) (h : U 2 0 + U 2 1 + U 2 2 = 1) :
    nrm (quot U) = -1 / 2 + (U 0 1 + U 1 0 + U 2 2) / 2 := by
  simp only [nrm, quot]; grind

/-- On the path support with zero hub holding (`ℓ = 0`) the normal coordinate is `−1/2`. -/
theorem on_face (U : M3 K) (h : U 2 0 + U 2 1 + U 2 2 = 1) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0)
    (h22 : U 2 2 = 0) : nrm (quot U) = -1 / 2 := by
  rw [normal_is_leak U h, h01, h10, h22]; grind

end Field

end Coord

namespace Face
section Ordered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [Lean.Grind.OrderedRing K]

theorem sq_nn (t : K) : 0 ≤ t * t := by
  rcases (show 0 ≤ t ∨ t < 0 by grind) with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -t by grind) (show 0 < -t by grind); grind

/-- A symmetric `2 × 2` matrix `[[p, c], [c, d]]` with nonnegative diagonal and determinant is
positive semidefinite: `v^T P v ≥ 0`. -/
theorem psd_form (p c d v1 v2 : K) (hp : 0 ≤ p) (hd : 0 ≤ d) (hdet : 0 ≤ p * d - c * c) :
    0 ≤ p * v1 * v1 + 2 * c * v1 * v2 + d * v2 * v2 := by
  rcases (show 0 < p ∨ p = 0 by grind) with h | h
  · have e : p * (p * v1 * v1 + 2 * c * v1 * v2 + d * v2 * v2) =
        (p * v1 + c * v2) * (p * v1 + c * v2) + (p * d - c * c) * (v2 * v2) := by grind
    have a := sq_nn (p * v1 + c * v2)
    have b := Lean.Grind.OrderedRing.mul_nonneg hdet (sq_nn v2)
    refine Classical.byContradiction fun hn => ?_
    have := Lean.Grind.OrderedRing.mul_pos h (show 0 < -(p * v1 * v1 + 2 * c * v1 * v2 + d * v2 * v2) by grind)
    grind
  · subst h
    have : c * c ≤ 0 := by grind
    have hc : c = 0 := by
      have := sq_nn c
      refine Classical.byContradiction fun hn => ?_
      rcases (show 0 < c ∨ c < 0 by grind) with h' | h'
      · have := Lean.Grind.OrderedRing.mul_pos h' h'; grind
      · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -c by grind) (show 0 < -c by grind); grind
    subst hc
    have := Lean.Grind.OrderedRing.mul_nonneg hd (sq_nn v2)
    grind

/-- Nonnegative trace and determinant give nonnegative diagonal. -/
theorem diag_nn (p c d : K) (htr : 0 ≤ p + d) (hdet : 0 ≤ p * d - c * c) : 0 ≤ p ∧ 0 ≤ d := by
  have hc := sq_nn c
  constructor <;> refine Classical.byContradiction fun hn => ?_
  · have : d > 0 := by grind
    have := Lean.Grind.OrderedRing.mul_pos (show 0 < -p by grind) this
    grind
  · have : p > 0 := by grind
    have := Lean.Grind.OrderedRing.mul_pos this (show 0 < -d by grind)
    grind

/-- **The quantitative common-face theorem** (BM-008), in coordinates. The regular triangle has unit
normals `n₁ = (−1/2, √3/2)`, `n₂ = (−1/2, −√3/2)`, `n₃ = (1, 0)` (`ρ² = 3`). The coefficient vectors
`x, y` of two stochastic gates have barycentric weights `(1 + 2nᵢ·x)/3 ≥ 0`, and the Gram matrix
`SᵀS` of `S = [x, y]` satisfies `SᵀS ⪰ gI` (nonnegative diagonal and determinant of `SᵀS − gI`). With
`r² = 4g − 1`, `r ≥ 0`, and `g > (1 − r)²/2` (that is, `g > 2 − √3`): some face `i` has
`nᵢ·x + nᵢ·y ≤ −(1 + r)/2`, i.e. combined weight `wᵢ(x) + wᵢ(y) ≤ (1 − r)/3`. -/
theorem common_face (ρ g r x1 x2 y1 y2 : K) (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r) (hr2 : r * r = 4 * g - 1)
    (hthr : (1 - r) * (1 - r) / 2 < g)
    (hx : ∀ i : Nat, i < 3 → 0 ≤ 1 + 2 * ((if i = 0 then -1/2 else if i = 1 then -1/2 else 1) * x1 +
        (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * x2))
    (hy : ∀ i : Nat, i < 3 → 0 ≤ 1 + 2 * ((if i = 0 then -1/2 else if i = 1 then -1/2 else 1) * y1 +
        (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * y2))
    (h11 : 0 ≤ x1 * x1 + x2 * x2 - g) (h22 : 0 ≤ y1 * y1 + y2 * y2 - g)
    (hdet : 0 ≤ (x1 * x1 + x2 * x2 - g) * (y1 * y1 + y2 * y2 - g) - (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2)) :
    ∃ i : Nat, i < 3 ∧
      (if i = 0 then -1/2 else if i = 1 then -1/2 else 1) * (x1 + y1) +
        (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * (x2 + y2) ≤ -(1 + r) / 2 := by
  -- the three projections `aᵢ = nᵢ·x`, `bᵢ = nᵢ·y`
  have hx0 := hx 0 (by decide); have hx1 := hx 1 (by decide); have hx2 := hx 2 (by decide)
  have hy0 := hy 0 (by decide); have hy1 := hy 1 (by decide); have hy2 := hy 2 (by decide)
  simp at hx0 hx1 hx2 hy0 hy1 hy2
  -- `SSᵀ − gI` has the same trace and determinant as `SᵀS − gI`, hence it is PSD
  have tr' : 0 ≤ (x1 * x1 + y1 * y1 - g) + (x2 * x2 + y2 * y2 - g) := by grind
  have det' : 0 ≤ (x1 * x1 + y1 * y1 - g) * (x2 * x2 + y2 * y2 - g) -
      (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) := by
    have : (x1 * x1 + y1 * y1 - g) * (x2 * x2 + y2 * y2 - g) - (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) =
        (x1 * x1 + x2 * x2 - g) * (y1 * y1 + y2 * y2 - g) - (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) := by
      grind
    grind
  obtain ⟨d1, d2⟩ := diag_nn _ _ _ tr' det'
  -- `(nᵢ·x)² + (nᵢ·y)² ≥ g` for each unit normal
  have proj : ∀ u1 u2 : K, u1 * u1 + u2 * u2 = 1 →
      g ≤ (u1 * x1 + u2 * x2) * (u1 * x1 + u2 * x2) + (u1 * y1 + u2 * y2) * (u1 * y1 + u2 * y2) := by
    intro u1 u2 hu
    have hf := psd_form _ _ _ u1 u2 d1 d2 det'
    have e : (u1 * x1 + u2 * x2) * (u1 * x1 + u2 * x2) + (u1 * y1 + u2 * y2) * (u1 * y1 + u2 * y2) =
        ((x1 * x1 + y1 * y1 - g) * u1 * u1 + 2 * (x1 * x2 + y1 * y2) * u1 * u2 +
          (x2 * x2 + y2 * y2 - g) * u2 * u2) + g * (u1 * u1 + u2 * u2) := by grind
    rw [e, hu]; grind
  have p0 := proj (-1/2) (ρ / 2) (by grind)
  have p1 := proj (-1/2) (-(ρ / 2)) (by grind)
  have p2 := proj 1 0 (by grind)
  -- the Rayleigh bound in the direction `(1, 1)`: `|x + y|² ≥ 2g`
  have r11 : 0 ≤ (x1 * x1 + x2 * x2 - g) + 2 * (x1 * y1 + x2 * y2) + (y1 * y1 + y2 * y2 - g) := by
    have := psd_form _ _ _ 1 1 h11 h22 hdet; grind
  -- the branch for each face: `zᵢ = (aᵢ + bᵢ)/2` has `zᵢ ≤ −(1 + r)/4` or `zᵢ ≥ −(1 − r)/4`
  have branch : ∀ a b : K, 0 ≤ 1 + 2 * a → 0 ≤ 1 + 2 * b → g ≤ a * a + b * b →
      (a + b) / 2 ≤ -(1 + r) / 4 ∨ -(1 - r) / 4 ≤ (a + b) / 2 := by
    intro a b ha hb hab
    -- `|q| ≤ 1/2 + z`, so `z² + (1/2 + z)² ≥ g/2`
    have hq : (a - b) / 2 * ((a - b) / 2) ≤ (1 / 2 + (a + b) / 2) * (1 / 2 + (a + b) / 2) := by
      have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1 + 2 * a by grind) (show 0 ≤ 1 + 2 * b by grind)
      grind
    have hz : g / 2 ≤ (a + b) / 2 * ((a + b) / 2) + (1 / 2 + (a + b) / 2) * (1 / 2 + (a + b) / 2) := by
      grind
    -- `(z + (1 + r)/4)(z + (1 − r)/4) ≥ 0`
    have fac : 0 ≤ ((a + b) / 2 + (1 + r) / 4) * ((a + b) / 2 + (1 - r) / 4) := by grind
    rcases (show (a + b) / 2 + (1 + r) / 4 ≤ 0 ∨ 0 < (a + b) / 2 + (1 + r) / 4 by grind) with h | h
    · left; grind
    · right
      refine Classical.byContradiction fun hn => ?_
      have := Lean.Grind.OrderedRing.mul_pos h (show 0 < -((a + b) / 2 + (1 - r) / 4) by grind)
      grind
  have b0 := branch _ _ hx0 hy0 p0
  have b1 := branch _ _ hx1 hy1 p1
  have b2 := branch _ _ hx2 hy2 p2
  -- if every face is on the upper branch, `|m|² ≤ 4η²`, contradicting `|m|² ≥ g/2`
  refine Classical.byContradiction fun hall => ?_
  have nb : ∀ i : Nat, i < 3 → ¬ ((if i = 0 then -1/2 else if i = 1 then -1/2 else 1) * (x1 + y1) +
      (if i = 0 then ρ / 2 else if i = 1 then -(ρ / 2) else 0) * (x2 + y2) ≤ -(1 + r) / 2) :=
    fun i hi h => hall ⟨i, hi, h⟩
  have n0 := nb 0 (by decide); have n1 := nb 1 (by decide); have n2 := nb 2 (by decide)
  simp at n0 n1 n2
  -- each `zᵢ = nᵢ·m ≥ −η`, `η = (1 − r)/4`
  obtain ⟨z0, hz0⟩ : ∃ z : K, z = (-1/2 * x1 + ρ / 2 * x2 + (-1/2 * y1 + ρ / 2 * y2)) / 2 := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z : K, z = (-1/2 * x1 + -(ρ / 2) * x2 + (-1/2 * y1 + -(ρ / 2) * y2)) / 2 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z : K, z = (1 * x1 + 0 * x2 + (1 * y1 + 0 * y2)) / 2 := ⟨_, rfl⟩
  have u0 : -(1 - r) / 4 ≤ z0 := by rw [hz0]; rcases b0 with h | h <;> grind
  have u1 : -(1 - r) / 4 ≤ z1 := by rw [hz1]; rcases b1 with h | h <;> grind
  have u2 : -(1 - r) / 4 ≤ z2 := by rw [hz2]; rcases b2 with h | h <;> grind
  have hsum : z0 + z1 + z2 = 0 := by grind
  -- `Σ zᵢ² ≤ 6η²` from `(zᵢ + η)(zᵢ − 2η) ≤ 0`
  have e6 : ∀ z : K, -(1 - r) / 4 ≤ z → z ≤ 2 * ((1 - r) / 4) →
      z * z ≤ (1 - r) / 4 * z + 2 * ((1 - r) / 4) * ((1 - r) / 4) := by
    intro z h1 h2
    have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ z + (1 - r) / 4 by grind) (show 0 ≤ 2 * ((1 - r) / 4) - z by grind)
    grind
  have s0 := e6 z0 u0 (by grind); have s1 := e6 z1 u1 (by grind); have s2 := e6 z2 u2 (by grind)
  -- `Σ zᵢ² = (3/2)|m|²` and `|m|² = |x + y|²/4 ≥ g/2`
  have em : z0 * z0 + z1 * z1 + z2 * z2 =
      3 / 2 * (((x1 + y1) / 2) * ((x1 + y1) / 2) + ((x2 + y2) / 2) * ((x2 + y2) / 2)) := by
    rw [hz0, hz1, hz2]; grind
  obtain ⟨η, hη⟩ : ∃ η : K, η = (1 - r) / 4 := ⟨_, rfl⟩
  rw [← hη] at s0 s1 s2
  have sz : z0 * z0 + z1 * z1 + z2 * z2 ≤ 6 * (η * η) := by
    have : η * z0 + η * z1 + η * z2 = 0 := by
      have : η * (z0 + z1 + z2) = 0 := by rw [hsum]; grind
      grind
    grind
  obtain ⟨M, hM⟩ : ∃ M : K, M = ((x1 + y1) / 2) * ((x1 + y1) / 2) + ((x2 + y2) / 2) * ((x2 + y2) / 2) :=
    ⟨_, rfl⟩
  rw [← hM] at em
  have mle : M ≤ 4 * (η * η) := by grind
  have mge : g / 2 ≤ M := by rw [hM]; grind
  have : g ≤ (1 - r) * (1 - r) / 2 := by rw [hη] at mle; grind
  grind

end Ordered

end Face

namespace Tangent
section Ordered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [Lean.Grind.OrderedRing K]

theorem sq_nn (t : K) : 0 ≤ t * t := by
  rcases (show 0 ≤ t ∨ t < 0 by grind) with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -t by grind) (show 0 < -t by grind); grind

/-- For `0 ≤ σ`, `σ² ≤ t²` and `0 ≤ t` give `σ ≤ t`. -/
theorem le_of_sq (σ t : K) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (h : σ * σ ≤ t * t) : σ ≤ t := by
  refine Classical.byContradiction fun hn => ?_
  have := Lean.Grind.OrderedRing.mul_pos (show 0 < σ - t by grind) (show 0 < σ + t by grind)
  grind

/-- **The same-sign exclusion.** On the common face the normals satisfy `−1/2 ≤ n_g ≤ −1/2 + κ/2`
(`κ ≤ 1`), the Gram diagonal `q_g = n_g² + t_g² − z_g² ≥ g`, the tangents `|t_g| ≤ √3/2` (the triangle,
`ρ/2`, `ρ² = 3`), and the Rayleigh quotient in `(1, −1)/√2` is at least `g`: `q(L_A − L_B) ≥ 2g`. If
`(κ/2)² + (ρ/2 − σ)² < 2g` with `σ² = g − 1/4`, `σ ≥ 0`, then the tangents have opposite signs:
`t_A t_B < 0`. -/
theorem opposite_tangents (nA nB tA tB zA zB κ g ρ σ : K) (hκ : κ ≤ 1)
    (hnA : -1/2 ≤ nA ∧ nA ≤ -1/2 + κ/2) (hnB : -1/2 ≤ nB ∧ nB ≤ -1/2 + κ/2)
    (hA : g ≤ nA * nA + tA * tA - zA * zA) (hB : g ≤ nB * nB + tB * tB - zB * zB)
    (htA : tA * tA ≤ ρ / 2 * (ρ / 2)) (htB : tB * tB ≤ ρ / 2 * (ρ / 2)) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσ2 : σ * σ = g - 1/4)
    (hray : 2 * g ≤ (nA - nB) * (nA - nB) + (tA - tB) * (tA - tB) - (zA - zB) * (zA - zB))
    (hbound : (κ / 2) * (κ / 2) + (ρ / 2 - σ) * (ρ / 2 - σ) < 2 * g) :
    tA * tB < 0 := by
  -- `|t_g| ≥ σ`: `t² ≥ q − n² + z² ≥ g − 1/4`
  have nA2 : nA * nA ≤ 1/4 := by
    have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ nA + 1/2 by grind) (show 0 ≤ 1/2 - nA by grind); grind
  have nB2 : nB * nB ≤ 1/4 := by
    have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ nB + 1/2 by grind) (show 0 ≤ 1/2 - nB by grind); grind
  have zA2 := sq_nn zA; have zB2 := sq_nn zB
  have tA2 : σ * σ ≤ tA * tA := by grind
  have tB2 : σ * σ ≤ tB * tB := by grind
  -- `(Δn)² ≤ (κ/2)²`
  have dn : (nA - nB) * (nA - nB) ≤ (κ / 2) * (κ / 2) := by
    have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ κ / 2 - (nA - nB) by grind)
      (show 0 ≤ κ / 2 + (nA - nB) by grind)
    grind
  have dz := sq_nn (zA - zB)
  refine Classical.byContradiction fun hn => ?_
  have hsame : 0 ≤ tA * tB := by grind
  -- same sign: `|Δt| ≤ ρ/2 − σ`
  have dt : (tA - tB) * (tA - tB) ≤ (ρ / 2 - σ) * (ρ / 2 - σ) := by
    -- reduce to `|tA|, |tB| ∈ [σ, ρ/2]` with equal signs
    have key : ∀ a b : K, 0 ≤ a → 0 ≤ b → σ * σ ≤ a * a → σ * σ ≤ b * b →
        a * a ≤ ρ / 2 * (ρ / 2) → b * b ≤ ρ / 2 * (ρ / 2) →
        (a - b) * (a - b) ≤ (ρ / 2 - σ) * (ρ / 2 - σ) := by
      intro a b ha hb ha1 hb1 ha2 hb2
      have a1 := le_of_sq σ a hσ ha ha1; have b1 := le_of_sq σ b hσ hb hb1
      have a2 := le_of_sq a (ρ / 2) ha (by grind) ha2; have b2 := le_of_sq b (ρ / 2) hb (by grind) hb2
      have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ (ρ / 2 - σ) - (a - b) by grind)
        (show 0 ≤ (ρ / 2 - σ) + (a - b) by grind)
      grind
    rcases (show (0 ≤ tA ∧ 0 ≤ tB) ∨ (tA ≤ 0 ∧ tB ≤ 0) ∨ (0 < tA ∧ tB < 0) ∨ (tA < 0 ∧ 0 < tB) by
        grind) with h | h | h | h
    · exact key tA tB h.1 h.2 tA2 tB2 htA htB
    · have := key (-tA) (-tB) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      grind
    · have := Lean.Grind.OrderedRing.mul_pos h.1 (show 0 < -tB by grind); grind
    · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -tA by grind) h.2; grind
  grind

end Ordered

/-! ## The exclusion at the Gram floor `g = 2/5` -/

/-- **At `g = 2/5` the same-sign Rayleigh bound is far below `2g`.** With `κ = 1 − r`, `r² = 3/5`,
`σ² = 3/20`, `ρ² = 3` (all nonnegative), `(κ/2)² + (ρ/2 − σ)² ≤ 1/64 + 1/4 < 4/5`. -/
theorem floor_bound {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (r σ ρ : K) (hr : 0 ≤ r) (hr2 : r * r = 3/5)
    (hσ : 0 ≤ σ) (hσ2 : σ * σ = 3/20) (hρ : 0 ≤ ρ) (hρ2 : ρ * ρ = 3) :
    ((1 - r) / 2) * ((1 - r) / 2) + (ρ / 2 - σ) * (ρ / 2 - σ) < 2 * (2/5) := by
  have lo : ∀ x c : K, 0 ≤ x → 0 ≤ c → c * c ≤ x * x → c ≤ x := fun x c hx hc h => by
    refine Classical.byContradiction fun hn => ?_
    have := Lean.Grind.OrderedRing.mul_pos (show 0 < c - x by grind) (show 0 < c + x by grind); grind
  have r1 : 3/4 ≤ r := lo r (3/4) hr (by grind) (by grind)
  have r2 : r ≤ 1 := lo 1 r (by grind) hr (by grind)
  have σ1 : 3/8 ≤ σ := lo σ (3/8) hσ (by grind) (by grind)
  have ρ1 : ρ ≤ 7/4 := lo (7/4) ρ (by grind) hρ (by grind)
  have ρ0 : σ ≤ ρ / 2 := lo (ρ / 2) σ (by grind) hσ (by grind)
  have a := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ (1 - r) / 2 by grind) (show 0 ≤ 1/8 - (1 - r) / 2 by grind)
  have b := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ ρ / 2 - σ by grind) (show 0 ≤ 1/2 - (ρ / 2 - σ) by grind)
  grind

end Tangent

end ObeliskV6.Forms.CommonFace
