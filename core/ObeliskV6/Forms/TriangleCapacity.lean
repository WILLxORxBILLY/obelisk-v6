/-!
# The intrinsic triangle and its capacity: when the observable pencil has a native three-state lift

Lean core only. Sections 1–3 over any field of characteristic `0`, with an element `ρ`, `ρ² = 3`
(`√3`); section 4 over `ℚ`; section 5 over an ordered field. Source: the BM-017 package
(`obelisk-triangle-capacity-BM017.md`, appendices A and B), restated in this repository's words.
Extends `Forms.PencilInvariant` and `Forms.PathTrace`.

**The class.** Two traceless `2 × 2` gates `L_A, L_B`, centred preparations `±C₀[k, :]/2`, zero
offsets, the `q`-Gram matrix `G ⪰ (2/5)I` and the pencil scalar `𝓘 = 4 det G / q(L_B − L_A) = 1`
(saturation). A native realisation is a readout triangle in `[−1, 1]²` that holds the preparations
and is preserved by both gates.

**1. The construction.** `sq_rows`, `anticomm_rows`: Cayley–Hamilton, `L² = q(L)I` and
`LM + ML = tr(LM) I`; so `D² = hI`, `L₀² = I/4` and `L₀D + DL₀ = 0` at the pencil minimum `L₀`.
`eigenrows`: from `wL₀ = −w/2` and `v = wD/√h`: `vL₀ = v/2`, `wD = √h v`, `vD = √h w`. `vtx`: the
triangle `T*` with vertices `w`, `−w/2 ± (√3/2)v`. `vertex_action`: for `L_g = L₀ + s_g D`,
`k_g = s_g√h` and `c_g = ½ + k_g/√3`, the stochastic path `T(c_g)` acts on the three vertices exactly
as `L_g`.

**2. Sufficiency.** `barycentric`: with the facet functionals (`qⱼ·nᵢ = 1`, `qᵢ·nᵢ = −2`) and
vertices summing to zero, the weights `λᵢ = (1 − x·nᵢ)/3` sum to `1` and reproduce `x`; so a
preparation lies in `rT*` exactly when every `x·nᵢ ≤ r`, and its weights are the stochastic
preparation row. With `vertex_action`, a scale `B* ≤ r ≤ 1/A*` gives the native realisation:
realisation exists when `q(L_A), q(L_B) ≤ 1` and `Ξ = A*B* ≤ 1`.

**3. Invariance of `Ξ`.** `scale_invariant`: scaling the vertices by `μ` scales the facet
functionals by `1/μ`, so `Ξ` does not depend on the normalisation of `w`; `sign_swaps`: the sign of
`√h` (equivalently another pair of gates on the pencil) exchanges two vertices.

**4. The sheared pair.** `sheared_same`: before and after the shear `S = [[1, 1/2], [0, 1]]` both
gates have `q = 1/2` (eigenvalues `±1/√2`), `q`-pairing `0`, so `G = ½I` and `𝓘 = 1`; and
`sheared_capacity`: the sheared triangle has `A* = (1 + 2√3)/4 > 1` with `B* = 1`, so `Ξ > 1` and the
largest admissible contrast scale is `4/(1 + 2√3) = (8√3 − 4)/11`. The capacity carries information
that `G`, `𝓘` and the spectra do not.

**5. The symmetric orientation law.** `orientation_range`: for `L₀ = [[x, y], [y, −x]]`,
`u = |x|`, `v = |y|`, `u² + v² = ¼`, the quantity `m = max{2u, u + √3v}` lies in `[√3/2, 1]`; so
`d_max = 2/(1 + m)` lies in `[1, 8 − 4√3]`. `orientation_ends`: both ends are attained, at
`(u, v) = (½, 0)` and `(√3/4, ¼)`.

**Not proved here.** This module proves the algebraic pieces (`vertex_action`, `barycentric`,
`scale_invariant`, `sheared_same`, `sheared_capacity`, `orientation_range`); defining `A*, B*, Ξ`
explicitly and proving the full conditional native-realisation sufficiency theorem (existence of a
scale `r` with all state/preparation bounds and nonnegative stochastic gates) is a separate target.
*Necessity* (every native triangle is `±rT*`) rests on BM-016's common-face theorem (saturation
forces a common path support with zero hub holding, then uniform stationarity), which is not
formalised. The exclusion of BM-016's relaxed contrast point (appendices C and D) is
computer-assisted and stated only by the package. The word contrasts `C_AB = C_A C₀⁻¹ C_B` are the
Dynamics lane's `Forms.ContrastComposition`.

**Prior work.** Positive realisation through invariant polyhedral cones: Benvenuti–Farina, "A
Tutorial on the Positive Realization Problem", IEEE Trans. Automat. Control 49 (2004) 651–664;
quasi-realisations and the classical/quantum distinction: Monras–Winter, "Quantum learning of
classical stochastic processes: The completely positive realization problem", J. Math. Phys. 57
(2016) 015219, arXiv:1412.3634. The saturated triangle classification and the capacity product are
the package's.
-/
namespace ObeliskV6.Forms.TriangleCapacity

/-! ## 1. The construction -/

section Field
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- A traceless `2 × 2` matrix `[[a, b], [c, −a]]`. -/
structure TL (K : Type) where
  a : K
  b : K
  c : K

/-- `q(L) = tr(L²)/2 = a² + bc`, and twice the `q`-pairing, `p₂(L, M) = tr(LM)`. -/
def q (L : TL K) : K := L.a * L.a + L.b * L.c
def p2 (L M : TL K) : K := 2 * L.a * M.a + L.b * M.c + L.c * M.b

/-- A row `(x, y)` times a traceless matrix. -/
def act (x y : K) (L : TL K) : K × K := (x * L.a + y * L.c, x * L.b - y * L.a)

/-- `L + sD`. -/
def addS (L D : TL K) (s : K) : TL K := ⟨L.a + s * D.a, L.b + s * D.b, L.c + s * D.c⟩

/-- **Cayley–Hamilton.** `L² = q(L) I`, on rows. -/
theorem sq_rows (L : TL K) (x y : K) :
    act (act x y L).1 (act x y L).2 L = (q L * x, q L * y) := by
  simp only [act, q, Prod.mk.injEq]; constructor <;> grind

/-- `LM + ML = p₂(L, M) I`, on rows: with `p₂(L₀, D) = 0`, `L₀D + DL₀ = 0`. -/
theorem anticomm_rows (L M : TL K) (x y : K) :
    (act (act x y L).1 (act x y L).2 M).1 + (act (act x y M).1 (act x y M).2 L).1 = p2 L M * x ∧
    (act (act x y L).1 (act x y L).2 M).2 + (act (act x y M).1 (act x y M).2 L).2 = p2 L M * y := by
  simp only [act, p2]; constructor <;> grind

/-- **The eigenrows.** If `wL₀ = −w/2`, `L₀D + DL₀ = 0` (`p₂(L₀, D) = 0`), `D² = hI` and `v = wD/√h`
(`σ² = h`, `σ ≠ 0`), then `vL₀ = v/2`, `wD = σv` and `vD = σw`. -/
theorem eigenrows (L0 D : TL K) (w1 w2 σ : K) (hσ : σ ≠ 0) (hp : p2 L0 D = 0)
    (hw : act w1 w2 L0 = (-(w1 / 2), -(w2 / 2))) :
    let v1 := (act w1 w2 D).1 / σ
    let v2 := (act w1 w2 D).2 / σ
    act v1 v2 L0 = (v1 / 2, v2 / 2) ∧ act w1 w2 D = (σ * v1, σ * v2) ∧
      (σ * σ = q D → act v1 v2 D = (σ * w1, σ * w2)) := by
  intro v1 v2
  obtain ⟨L0a, L0b, L0c⟩ := L0; obtain ⟨Da, Db, Dc⟩ := D
  simp only [act, p2, q, v1, v2, Prod.mk.injEq] at hw hp ⊢
  obtain ⟨h1, h2⟩ := hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hh => ⟨?_, ?_⟩⟩ <;> grind

/-- The triangle `T*`: `q₃ = w`, `q₁ = −w/2 + (√3/2)v`, `q₂ = −w/2 − (√3/2)v` (`ρ² = 3`). -/
def vtx (ρ w1 w2 v1 v2 : K) (i : Nat) : K × K :=
  if i = 3 then (w1, w2)
  else if i = 1 then (-(w1 / 2) + ρ * v1 / 2, -(w2 / 2) + ρ * v2 / 2)
  else (-(w1 / 2) - ρ * v1 / 2, -(w2 / 2) - ρ * v2 / 2)

/-- **The vertex action.** With `wL₀ = −w/2`, `vL₀ = v/2`, `wD = σv`, `vD = σw`, the gate
`L = L₀ + sD`, `k = sσ`, and `c = ½ + k/√3 = ½ + kρ/3`: the stochastic path `T(c)` (rows
`(1 − c, 0, c)`, `(0, c, 1 − c)`, `(c, 1 − c, 0)`) acts on the three vertices exactly as `L`. -/
theorem vertex_action (L0 D : TL K) (s σ ρ w1 w2 v1 v2 : K) (hρ : ρ * ρ = 3)
    (hw : act w1 w2 L0 = (-(w1 / 2), -(w2 / 2))) (hv : act v1 v2 L0 = (v1 / 2, v2 / 2))
    (hwD : act w1 w2 D = (σ * v1, σ * v2)) (hvD : act v1 v2 D = (σ * w1, σ * w2)) :
    let c := 1 / 2 + s * σ * ρ / 3
    let L := addS L0 D s
    let V := vtx ρ w1 w2 v1 v2
    act (V 1).1 (V 1).2 L = ((1 - c) * (V 1).1 + c * (V 3).1, (1 - c) * (V 1).2 + c * (V 3).2) ∧
    act (V 2).1 (V 2).2 L = (c * (V 2).1 + (1 - c) * (V 3).1, c * (V 2).2 + (1 - c) * (V 3).2) ∧
    act (V 3).1 (V 3).2 L = (c * (V 1).1 + (1 - c) * (V 2).1, c * (V 1).2 + (1 - c) * (V 2).2) := by
  intro c L V
  obtain ⟨L0a, L0b, L0c⟩ := L0; obtain ⟨Da, Db, Dc⟩ := D
  simp only [act, Prod.mk.injEq] at hw hv hwD hvD
  obtain ⟨hw1, hw2⟩ := hw; obtain ⟨hv1, hv2⟩ := hv; obtain ⟨hd1, hd2⟩ := hwD; obtain ⟨he1, he2⟩ := hvD
  simp only [c, L, V, vtx, act, addS, Prod.mk.injEq]
  simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## 2. Sufficiency: barycentric preparations -/

/-- **Barycentric coordinates in the triangle.** If the vertices sum to zero and the facet
functionals satisfy `qⱼ·nᵢ = 1` (`j ≠ i`), `qᵢ·nᵢ = −2`, then for `x = αq₁ + βq₂` the weights
`λᵢ = (1 − x·nᵢ)/3` sum to `1` and reproduce `x`; so `x` lies in the triangle exactly when every
`x·nᵢ ≤ 1`, and its weights are the stochastic preparation row. -/
theorem barycentric (q1 q2 q3 n1 n2 n3 : K × K) (α β : K)
    (hs : q1.1 + q2.1 + q3.1 = 0 ∧ q1.2 + q2.2 + q3.2 = 0)
    (d : ∀ i j : Nat, i < 3 → j < 3 →
      let Q := [q1, q2, q3]; let N := [n1, n2, n3]
      (Q.getD j (0, 0)).1 * (N.getD i (0, 0)).1 + (Q.getD j (0, 0)).2 * (N.getD i (0, 0)).2 =
        if i = j then -2 else 1) :
    let x := (α * q1.1 + β * q2.1, α * q1.2 + β * q2.2)
    let l := fun (n : K × K) => (1 - (x.1 * n.1 + x.2 * n.2)) / 3
    l n1 + l n2 + l n3 = 1 ∧
      l n1 * q1.1 + l n2 * q2.1 + l n3 * q3.1 = x.1 ∧
      l n1 * q1.2 + l n2 * q2.2 + l n3 * q3.2 = x.2 := by
  intro x l
  have d00 := d 0 0 (by decide) (by decide); have d01 := d 0 1 (by decide) (by decide)
  have d02 := d 0 2 (by decide) (by decide); have d10 := d 1 0 (by decide) (by decide)
  have d11 := d 1 1 (by decide) (by decide); have d12 := d 1 2 (by decide) (by decide)
  have d20 := d 2 0 (by decide) (by decide); have d21 := d 2 1 (by decide) (by decide)
  have d22 := d 2 2 (by decide) (by decide)
  simp at d00 d01 d02 d10 d11 d12 d20 d21 d22
  obtain ⟨hs1, hs2⟩ := hs
  have h3 : (3 : K) ≠ 0 := by
    intro h; have := Lean.Grind.IsCharP.ofNat_eq_zero_iff (α := K) 0 3; simp at this; exact this h
  simp only [x, l]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## 3. Invariance of the capacity product -/

/-- **Scale and sign.** Scaling the vertices by `μ ≠ 0` scales the facet functionals by `1/μ`, so
each product (a vertex coordinate times a preparation's facet value) is unchanged; replacing `v` by
`−v` (the sign of `√h`, or another pair of gates on the pencil) exchanges `q₁` and `q₂`. -/
theorem scale_invariant (μ coord facet : K) (hμ : μ ≠ 0) : (μ * coord) * (facet / μ) = coord * facet := by
  grind

theorem sign_swaps (ρ w1 w2 v1 v2 : K) :
    vtx ρ w1 w2 (-v1) (-v2) 1 = vtx ρ w1 w2 v1 v2 2 ∧ vtx ρ w1 w2 (-v1) (-v2) 2 = vtx ρ w1 w2 v1 v2 1 ∧
      vtx ρ w1 w2 (-v1) (-v2) 3 = vtx ρ w1 w2 v1 v2 3 := by
  simp only [vtx]; simp; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

end Field

/-! ## 4. The sheared pair (rational part) -/

def LAs : TL Rat := ⟨-3 / 4, -1 / 8, 1 / 2⟩
def LBs : TL Rat := ⟨-1 / 4, -7 / 8, -1 / 2⟩
def LAo : TL Rat := ⟨-1 / 2, 1 / 2, 1 / 2⟩
def LBo : TL Rat := ⟨-1 / 2, -1 / 2, -1 / 2⟩

/-- **The sheared pair keeps everything but the triangle.** Before and after the shear
`S = [[1, 1/2], [0, 1]]`: both gates have `q = 1/2` (eigenvalues `±1/√2`) and `q`-pairing `0`, so
the Gram matrix is `½I` and `𝓘 = 4 det G / q(L_B − L_A) = 1`. -/
theorem sheared_same :
    q LAo = 1 / 2 ∧ q LBo = 1 / 2 ∧ p2 LAo LBo = 0 ∧
      q LAs = 1 / 2 ∧ q LBs = 1 / 2 ∧ p2 LAs LBs = 0 ∧
      q (⟨LBs.a - LAs.a, LBs.b - LAs.b, LBs.c - LAs.c⟩ : TL Rat) = 1 ∧
      4 * (q LAs * q LBs - (p2 LAs LBs / 2) * (p2 LAs LBs / 2)) /
        q (⟨LBs.a - LAs.a, LBs.b - LAs.b, LBs.c - LAs.c⟩ : TL Rat) = 1 := by
  simp only [q, p2, LAs, LBs, LAo, LBo]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 5. The capacity of the sheared triangle and the orientation law (ordered field) -/

section Ordered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [Lean.Grind.OrderedRing K]

theorem sqrt3_gt (ρ : K) (hρ : 0 < ρ) (h : ρ * ρ = 3) : 3 / 2 < ρ := by
  refine Classical.byContradiction fun hn => ?_
  have a : 0 ≤ 3 / 2 - ρ := by grind
  have b : 0 ≤ 3 / 2 + ρ := by grind
  have := Lean.Grind.OrderedRing.mul_nonneg a b
  have e : (3 / 2 - ρ) * (3 / 2 + ρ) = 9 / 4 - ρ * ρ := by grind
  grind

/-- **The sheared triangle.** Its vertices `QS` are `(−1/2, −1/4 + √3/2)`, `(−1/2, −1/4 − √3/2)`,
`(1, 1/2)`; the largest coordinate is `A* = 1/4 + √3/2 = (1 + 2√3)/4 > 1` (with `B* = 1`), so
`Ξ > 1`: no native three-state realisation, although Gram, `𝓘` and spectra are unchanged
(`sheared_same`). The largest admissible contrast scale is `4/(1 + 2√3) = (8√3 − 4)/11`. -/
theorem sheared_capacity (ρ : K) (hρ : 0 < ρ) (h : ρ * ρ = 3) :
    1 < 1 / 4 + ρ / 2 ∧ 1 / 2 < 1 / 4 + ρ / 2 ∧ (1 / 4 + ρ / 2 = (1 + 2 * ρ) / 4) ∧
      4 / (1 + 2 * ρ) = (8 * ρ - 4) / 11 := by
  have g := sqrt3_gt ρ hρ h
  have h1 : 1 + 2 * ρ ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, ?_⟩
  have : (1 + 2 * ρ) * (8 * ρ - 4) = 44 := by grind
  grind

/-- **The orientation law's range.** For `u, v ≥ 0` with `u² + v² = 1/4` (the minimum `L₀ = [[x, y],
[y, −x]]`, `u = |x|`, `v = |y|`), `m = max{2u, u + √3v}` lies in `[√3/2, 1]`. -/
theorem orientation_range (u v ρ : K) (hρ : 0 < ρ) (h3 : ρ * ρ = 3) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u * u + v * v = 1 / 4) :
    (2 * u) * (2 * u) ≤ 1 ∧ (u + ρ * v) * (u + ρ * v) ≤ 1 ∧
      (3 / 4 ≤ (2 * u) * (2 * u) ∨ 3 / 4 ≤ (u + ρ * v) * (u + ρ * v)) := by
  have sq : ∀ t : K, 0 ≤ t * t := fun t => by
    rcases (show 0 ≤ t ∨ t < 0 by grind) with h | h
    · exact Lean.Grind.OrderedRing.mul_nonneg h h
    · have := Lean.Grind.OrderedRing.mul_pos (show 0 < -t by grind) (show 0 < -t by grind); grind
  have vv := sq v
  have e1 : (2 * u) * (2 * u) = 1 - 4 * (v * v) := by grind
  refine ⟨by rw [e1]; grind, ?_, ?_⟩
  · have w := sq (ρ * u - v)
    have e2 : (u + ρ * v) * (u + ρ * v) + (ρ * u - v) * (ρ * u - v) = 1 := by grind
    grind
  · rcases (show ρ * v ≤ u ∨ u < ρ * v by grind) with h | h
    · left
      have hρv : 0 ≤ ρ * v := Lean.Grind.OrderedRing.mul_nonneg (by grind) hv
      have a := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ u - ρ * v by grind)
        (show 0 ≤ u + ρ * v by grind)
      have e3 : (u - ρ * v) * (u + ρ * v) = u * u - 3 * (v * v) := by grind
      grind
    · right
      have a := Lean.Grind.OrderedRing.mul_nonneg hu (show 0 ≤ ρ * v - u by grind)
      have e4 : (u + ρ * v) * (u + ρ * v) - 3 / 4 = 2 * (u * (ρ * v - u)) := by grind
      grind

/-- **The two ends are attained.** `(u, v) = (1/2, 0)` gives `m = 1` (`d_max = 1`); and
`(u, v) = (√3/4, 1/4)` gives `2u = u + √3v = √3/2` (`d_max = 2/(1 + √3/2) = 8 − 4√3`). -/
theorem orientation_ends (ρ : K) (h3 : ρ * ρ = 3) :
    ((1 : K) / 2) * (1 / 2) + 0 * 0 = 1 / 4 ∧ 2 * ((1 : K) / 2) = 1 ∧
      (ρ / 4) * (ρ / 4) + (1 / 4) * (1 / 4) = (1 : K) / 4 ∧ 2 * (ρ / 4) = ρ / 2 ∧
        ρ / 4 + ρ * (1 / 4) = ρ / 2 ∧ 2 / (1 + ρ / 2) = 8 - 4 * ρ := by
  have h1 : 1 + ρ / 2 ≠ 0 := by
    intro z
    have : ρ = -2 := by grind
    rw [this] at h3; grind
  refine ⟨by grind, by grind, by grind, by grind, by grind, ?_⟩
  have : (1 + ρ / 2) * (8 - 4 * ρ) = 2 := by grind
  grind

end Ordered

end ObeliskV6.Forms.TriangleCapacity
