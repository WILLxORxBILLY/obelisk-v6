/-!
# Saturation forces the common path with zero hub holding (the saturation step at `k = 3`)

Lean core only, over an ordered field. The step on which `Forms.TriangleCapacity`'s necessity rests
(BM-016's common-face theorem, at the Gram floor `G ⪰ (2/5)I`), and the base case `k = 3` of the
memory lane's saturation lemma for `k`-gons.

**Setting.** Two traceless gates of a common three-state model, on one common transposition face,
written in orthonormal coordinates of that face: normal `n`, tangent `t`, skew `z`, with
`q = n² + t² − z²` (`Comp`, `q`, `pr`). On the face the normal component is `n_g = −1/2 + ℓ_g/2`,
`ℓ_g ≥ 0` the mass of the gate's three off-face entries (for the path `1 ↔ 3 ↔ 2`: `U₁₂, U₂₁, U₃₃`).

**Proved.**
* `pencil_min`, `det_le`: `q(D)·q(L_A + sD) − det G = (s·q(D) + p(A, D))²`, so for `q(D) > 0`,
  `𝓘 = 4 det G / q(D)` is four times the minimum of `q` on the pencil.
* `tangent_cancel`: if `u, v > 0`, `u + v = 1` and `u t_A + v t_B = 0`, then
  `q(uL_A + vL_B) = (−1/2 + (uℓ_A + vℓ_B)/2)² − (u z_A + v z_B)²`.
* `saturation`: with opposite tangent signs (such `u, v` exist) and weighted leakage below `2`,
  `𝓘 ≤ 1`, and **`𝓘 = 1` forces `ℓ_A = ℓ_B = 0`**: both gates lie on the path support with zero hub
  holding.

**Taken as hypotheses (not formalised here).** That a common face exists and is the one in these
coordinates, and that the tangent signs are opposite: BM-008's quantitative common-face theorem
(`min_i tr(P_i(U + V)) ≤ 1 − √(4g − 1)` for `g > 2 − √3`) and the same-sign Rayleigh exclusion at
`g = 2/5` (BM-011's tangent-localization argument); and the coordinate identity
`n_g = −1/2 + ℓ_g/2`. With them, `TriangleCapacity`'s criterion becomes an exact equivalence.
-/
namespace ObeliskV6.Forms.SaturationFace

section Ordered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [Lean.Grind.OrderedRing K]

theorem sq_nn (t : K) : 0 ≤ t * t := by
  rcases (show 0 ≤ t ∨ t < 0 by grind) with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -t by grind) (show 0 < -t by grind); grind

/-- A traceless gate on the common face, in its normal, tangent and skew coordinates; the
quadratic form is `q = n² + t² − z²`, the `q`-pairing `n n' + t t' − z z'`. -/
structure Comp (K : Type) where
  n : K
  t : K
  z : K

def q (L : Comp K) : K := L.n * L.n + L.t * L.t - L.z * L.z
def pr (L M : Comp K) : K := L.n * M.n + L.t * M.t - L.z * M.z
def comb (u v : K) (L M : Comp K) : Comp K := ⟨u * L.n + v * M.n, u * L.t + v * M.t, u * L.z + v * M.z⟩
def dif (L M : Comp K) : Comp K := ⟨M.n - L.n, M.t - L.t, M.z - L.z⟩

/-- **The pencil minimum.** For `q(D) > 0` (`D = L_B − L_A`), `det G / q(D)` is the minimum of `q`
on the pencil: `det G ≤ q(D) · q((1 − s)L_A + sL_B)` for every `s`, so `𝓘 = 4 det G/q(D) ≤
4 q(uL_A + vL_B)` whenever `u + v = 1`. -/
theorem pencil_min (A B : Comp K) (s : K) :
    q (dif A B) * q (comb (1 - s) s A B) - (q A * q B - pr A B * pr A B) =
      (s * q (dif A B) + (pr A B - q A)) * (s * q (dif A B) + (pr A B - q A)) := by
  obtain ⟨a1, a2, a3⟩ := A; obtain ⟨b1, b2, b3⟩ := B
  simp only [q, pr, comb, dif]; grind

theorem det_le (A B : Comp K) (s : K) :
    q A * q B - pr A B * pr A B ≤ q (dif A B) * q (comb (1 - s) s A B) := by
  have := pencil_min A B s
  have := sq_nn (s * q (dif A B) + (pr A B - q A))
  grind

/-- **Cancelling the tangent.** On the common face the normal components are `n_g = −1/2 + ℓ_g/2`,
`ℓ_g ≥ 0` the mass of the gate's off-face entries. If `u, v > 0`, `u + v = 1` and
`u t_A + v t_B = 0`, then `q(uL_A + vL_B) = (−1/2 + (uℓ_A + vℓ_B)/2)² − (u z_A + v z_B)²`, which is at
most `1/4` when `uℓ_A + vℓ_B ≤ 2`, with equality only if `uℓ_A + vℓ_B = 0` (when that weighted
leakage is below `2`) and `u z_A + v z_B = 0`. -/
theorem tangent_cancel (A B : Comp K) (lA lB u v : K) (huv : u + v = 1)
    (hnA : A.n = -1 / 2 + lA / 2) (hnB : B.n = -1 / 2 + lB / 2) (ht : u * A.t + v * B.t = 0) :
    q (comb u v A B) = (-1 / 2 + (u * lA + v * lB) / 2) * (-1 / 2 + (u * lA + v * lB) / 2) -
      (u * A.z + v * B.z) * (u * A.z + v * B.z) := by
  obtain ⟨a1, a2, a3⟩ := A; obtain ⟨b1, b2, b3⟩ := B
  simp only at hnA hnB ht
  simp only [q, comb]
  rw [ht, hnA, hnB]; grind

/-- **The saturation lemma at `k = 3`.** Two traceless gates on one common face with off-face
masses `ℓ_A, ℓ_B ≥ 0`, opposite tangent signs (so `u t_A + v t_B = 0` for some `u, v > 0`,
`u + v = 1`), weighted leakage `uℓ_A + vℓ_B < 2` and `q(D) > 0`: then `𝓘 = 4 det G / q(D) ≤ 1`, and
`𝓘 = 1` forces `ℓ_A = ℓ_B = 0`, i.e. both gates on the path support with zero hub holding. -/
theorem saturation (A B : Comp K) (lA lB u v : K) (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (hlA : 0 ≤ lA) (hlB : 0 ≤ lB) (hl2 : u * lA + v * lB < 2)
    (hnA : A.n = -1 / 2 + lA / 2) (hnB : B.n = -1 / 2 + lB / 2) (ht : u * A.t + v * B.t = 0)
    (hD : 0 < q (dif A B)) :
    4 * (q A * q B - pr A B * pr A B) ≤ q (dif A B) ∧
      (4 * (q A * q B - pr A B * pr A B) = q (dif A B) → lA = 0 ∧ lB = 0) := by
  have hc := tangent_cancel A B lA lB u v huv hnA hnB ht
  have hle := det_le A B v
  have e1 : comb (1 - v) v A B = comb u v A B := by
    simp only [comb]; rw [show 1 - v = u by grind]
  rw [e1, hc] at hle
  generalize hw : u * lA + v * lB = w at hle hl2
  have hw0 : 0 ≤ w := by
    have := Lean.Grind.OrderedRing.mul_nonneg ((show (0:K) ≤ u by grind)) hlA
    have := Lean.Grind.OrderedRing.mul_nonneg ((show (0:K) ≤ v by grind)) hlB
    grind
  have hz := sq_nn (u * A.z + v * B.z)
  -- `(−1/2 + w/2)² ≤ 1/4` for `0 ≤ w ≤ 2`
  have hsq : (-1 / 2 + w / 2) * (-1 / 2 + w / 2) ≤ 1 / 4 := by
    have := Lean.Grind.OrderedRing.mul_nonneg hw0 (show 0 ≤ 2 - w by grind)
    grind
  have key : q A * q B - pr A B * pr A B ≤ q (dif A B) * (1 / 4) := by
    have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ q (dif A B) by grind)
      (show 0 ≤ 1 / 4 - ((-1 / 2 + w / 2) * (-1 / 2 + w / 2) - (u * A.z + v * B.z) * (u * A.z + v * B.z)) by
        grind)
    grind
  refine ⟨by grind, fun heq => ?_⟩
  -- equality: `(−1/2 + w/2)² = 1/4`, so `w(2 − w) = 0`, so `w = 0`
  have hw : w = 0 := by
    have h1 : q (dif A B) * ((-1 / 2 + w / 2) * (-1 / 2 + w / 2) -
        (u * A.z + v * B.z) * (u * A.z + v * B.z)) ≥ q (dif A B) * (1 / 4) := by grind
    have h2 : (-1 / 2 + w / 2) * (-1 / 2 + w / 2) - (u * A.z + v * B.z) * (u * A.z + v * B.z) ≥ 1 / 4 := by
      refine Classical.byContradiction fun hn => ?_
      have := Lean.Grind.OrderedRing.mul_pos hD
        (show 0 < 1 / 4 - ((-1 / 2 + w / 2) * (-1 / 2 + w / 2) - (u * A.z + v * B.z) * (u * A.z + v * B.z)) by
          grind)
      grind
    have h3 : w * (2 - w) ≤ 0 := by grind
    have h4 := Lean.Grind.OrderedRing.mul_nonneg hw0 (show 0 ≤ 2 - w by grind)
    have h5 : w * (2 - w) = 0 := by grind
    refine Classical.byContradiction fun hn => ?_
    have := Lean.Grind.OrderedRing.mul_pos (show 0 < w by grind) (show 0 < 2 - w by grind)
    grind
  -- `uℓ_A + vℓ_B = 0` with positive weights and nonnegative masses
  have a := Lean.Grind.OrderedRing.mul_nonneg ((show (0:K) ≤ u by grind)) hlA
  have b := Lean.Grind.OrderedRing.mul_nonneg ((show (0:K) ≤ v by grind)) hlB
  have ua : u * lA = 0 := by grind
  have vb : v * lB = 0 := by grind
  constructor
  · refine Classical.byContradiction fun hn => ?_
    have := Lean.Grind.OrderedRing.mul_pos hu (show 0 < lA by grind); grind
  · refine Classical.byContradiction fun hn => ?_
    have := Lean.Grind.OrderedRing.mul_pos hv (show 0 < lB by grind); grind

end Ordered

end ObeliskV6.Forms.SaturationFace
