import ObeliskV6.Forms.SharedPort

/-!
# Forms — ports as pairs of directions, the four distinctions as ports, and the cross-ratio

Lean core only. Rational arithmetic, on the traceless matrices of `Forms.Traceless`.

Directions are pairs `P = (P₁, P₂) ≠ 0` read up to scale; `[P, Q] = P₁Q₂ − P₂Q₁`
(`HarmonicQuadruple.bracket`; `[P, Q] = 0` is `BinaryForm.Same`).

**1. Elements up to scale are unordered pairs of directions.** `portElt P Q` is the traceless
element with `v ∧ Av = [P, v][Q, v]` (`fixPoly_portElt`).
* `ports_portElt`: its ports are exactly `[P]` and `[Q]`. `portElt_symm`: it depends on the pair
  unordered. `sq_portElt`: `sq = [P, Q]²/4`, so it is exterior exactly when `[P] ≠ [Q]` and on
  the boundary (nonzero, square zero) when `[P] = [Q]` (`portElt_boundary`).
* `exterior_is_portElt`: every exterior element with a rational port is `portElt P Q` for its two
  ports. `portElt_proportional_iff`: two exterior `portElt`s are proportional exactly when their
  unordered pairs of directions are equal. `share_iff_member`: sharing a port is sharing a member
  of the pair.
* The known shape, not proved here: unordered pairs of points of a circle form a Möbius band
  whose edge is the coincident pairs (the boundary up to scale); the interior up to scale is an
  open disk, and the two glue to the real projective plane.

**2. The four distinctions are the ports of the two dualities.**
`Zt = ⟨1, 0, 0⟩` and `Xt = ⟨0, 1, 1⟩` are the matrices `Z`, `X` (`Zt_matrix`, `Xt_matrix`); both
are exterior (`sq = 1`). `ports_Z`: the ports of `Z` are is = `[0:1]` and is not = `[1:0]`;
`ports_X`: the ports of `X` are both = `[1:1]` and neither = `[−1:1]`. Their cross-ratio is `−1`
(`HarmonicQuadruple.cross_ratio`, restated as `distinctions_cross_ratio`). `XZ_share_none`: `X`
and `Z` share no port; `comm_XZ`: `[X, Z] = 2XZ`, with square `−4`: an interior element.

**3. The cross-ratio of two exterior elements** (`crossRatio P Q R S = [P,R][Q,S]/([P,S][Q,R])`).
* `two_trace`: `2 tr(AB) = −([P,R][Q,S] + [P,S][Q,R])` for `A = portElt P Q`, `B = portElt R S`;
  `plucker`: `[P,Q][R,S] − [P,R][Q,S] + [P,S][Q,R] = 0`.
* `crossInv_eq`: the rational function of the matrix entries
  `crossInv A B = tr(AB)²/(tr(A²) tr(B²))` equals `((1 + χ)/(1 − χ))²`, `χ` the cross-ratio of the
  four ports. It is unchanged by `χ ↔ 1/χ`, which is what swapping the two ports of either
  element does (`crossRatio_swap_left`, `crossRatio_swap_right`); swapping the two elements leaves
  `χ` itself (`crossRatio_swap_pairs`).
* `crossRatio_map`: an invertible `g` multiplies every bracket by `det g` (`bracket_map`), so the
  cross-ratio of the ports is unchanged by conjugation.
* `sq_comm`: `[A, B]² = (tr(AB)² − tr(A²) tr(B²))·I`. So `crossInv_one_iff`: for exterior `A`,
  `B` with rational ports, `crossInv A B = 1` exactly when they share a port; and
  `crossRatio_degenerate_iff`: the cross-ratio is `0` or undefined exactly when a port is shared.
-/
namespace ObeliskV6.Forms.PortCrossRatio

open ObeliskV6.Forms.HarmonicQuadruple (bracket M2 X Z toRat infty one pt)
open ObeliskV6.Forms.BinaryForm (Same mlc mdc sq_pos sq_nn)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.SharedPort

theorem mul_ne {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro e; rcases Rat.mul_eq_zero.mp e with e | e; exact ha e; exact hb e

/-- The element whose fixed directions are `[P]` and `[Q]`. -/
def portElt (P Q : Rat × Rat) : Traceless :=
  ⟨(P.1 * Q.2 + P.2 * Q.1) / 2, -(P.1 * Q.1), P.2 * Q.2⟩

theorem fixPoly_portElt (P Q : Rat × Rat) (u w : Rat) :
    (portElt P Q).fixPoly u w = bracket P (u, w) * bracket Q (u, w) := by
  simp only [fixPoly, portElt, bracket]; grind

theorem portElt_symm (P Q : Rat × Rat) : portElt P Q = portElt Q P := by
  simp only [portElt, Traceless.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

theorem sq_portElt (P Q : Rat × Rat) : (portElt P Q).sq = bracket P Q * bracket P Q / 4 := by
  simp only [Traceless.sq, portElt, bracket]; grind

theorem ports_portElt (P Q : Rat × Rat) (u w : Rat) :
    (portElt P Q).fixPoly u w = 0 ↔ bracket P (u, w) = 0 ∨ bracket Q (u, w) = 0 := by
  rw [fixPoly_portElt]; exact ⟨Rat.mul_eq_zero.mp, fun h => Rat.mul_eq_zero.mpr h⟩

theorem portElt_exterior_iff (P Q : Rat × Rat) : Exterior (portElt P Q) ↔ bracket P Q ≠ 0 := by
  simp only [Exterior]; rw [sq_portElt]
  constructor
  · intro h e; rw [e] at h; grind
  · intro h; have := sq_pos _ h; grind

theorem portElt_boundary (P : Rat × Rat) (hP : P.1 ≠ 0 ∨ P.2 ≠ 0) :
    (portElt P P).sq = 0 ∧ portElt P P ≠ Traceless.zero := by
  refine ⟨by rw [sq_portElt]; simp only [bracket]; grind, fun e => ?_⟩
  have := congrArg Traceless.fixPoly e
  have h := congrFun (congrFun this P.2) (-P.1)
  rw [fixPoly_portElt] at h
  simp only [Traceless.fixPoly, Traceless.zero, bracket] at h
  have : (P.1 * P.1 + P.2 * P.2) * (P.1 * P.1 + P.2 * P.2) = 0 := by grind
  have hn := BinaryForm.norm_ne P.1 P.2 hP
  rcases Rat.mul_eq_zero.mp this with e | e <;> exact hn e

/-- Two traceless elements with the same fixed-direction quadratic are equal. -/
theorem eq_of_fixPoly (A B : Traceless) (h : ∀ u w, A.fixPoly u w = B.fixPoly u w) : A = B := by
  have h1 := h 1 0; have h2 := h 0 1; have h3 := h 1 1
  simp only [fixPoly] at h1 h2 h3
  obtain ⟨a, b, c⟩ := A; obtain ⟨a', b', c'⟩ := B
  simp only [Traceless.mk.injEq] at *
  refine ⟨by grind, by grind, by grind⟩

/-- **Every exterior element with a rational port is `portElt` of its two ports.** -/
theorem exterior_is_portElt (A : Traceless) (hA : Exterior A) (u w : Rat) (hp : Port A u w) :
    ∃ Q : Rat × Rat, A = portElt (u, w) Q ∧ bracket (u, w) Q ≠ 0 := by
  have hf := hp.2
  rw [fixPoly_toForm] at hf
  obtain ⟨α, β, hab⟩ := BinaryForm.factor_of_root (toForm A) u w hp.1 hf
  refine ⟨(β, -α), eq_of_fixPoly _ _ fun u' w' => ?_, ?_⟩
  · rw [fixPoly_toForm, hab, fixPoly_portElt]; simp only [bracket]; grind
  · intro e
    have : A.sq = 0 := by
      have k : A = portElt (u, w) (β, -α) :=
        eq_of_fixPoly _ _ fun u' w' => by
          rw [fixPoly_toForm, hab, fixPoly_portElt]; simp only [bracket]; grind
      rw [k, sq_portElt, e]; grind
    simp only [Exterior] at hA; grind

/-- `[P, v] = 0` and `[Q, v] = 0` for `v ≠ 0` give `[P, Q] = 0`. -/
theorem same_trans (P Q : Rat × Rat) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
    (h1 : bracket P (u, w) = 0) (h2 : bracket Q (u, w) = 0) : bracket P Q = 0 := by
  simp only [bracket] at *
  have k1 : u * (P.1 * Q.2 - P.2 * Q.1) = 0 := by grind
  have k2 : w * (P.1 * Q.2 - P.2 * Q.1) = 0 := by grind
  rcases hv with h | h
  · rcases Rat.mul_eq_zero.mp k1 with e | e; exact absurd e h; exact e
  · rcases Rat.mul_eq_zero.mp k2 with e | e; exact absurd e h; exact e

theorem bracket_anti (P Q : Rat × Rat) : bracket Q P = -bracket P Q := by
  simp only [bracket]; grind

def smul2 (k : Rat) (A : Traceless) : Traceless := ⟨k * A.a, k * A.b, k * A.c⟩

theorem fixPoly_smul (k : Rat) (A : Traceless) (u w : Rat) :
    (smul2 k A).fixPoly u w = k * A.fixPoly u w := by
  simp only [smul2, fixPoly]; grind

/-- A nonzero `P'` on the line of `P` is a multiple of it. -/
theorem multiple_of_same (P P' : Rat × Rat) (hP : P.1 ≠ 0 ∨ P.2 ≠ 0) (h : bracket P P' = 0) :
    ∃ μ : Rat, P' = (μ * P.1, μ * P.2) := by
  simp only [bracket] at h
  rcases hP with h1 | h2
  · refine ⟨P'.1 / P.1, ?_⟩
    simp only [Prod.ext_iff]; refine ⟨by grind, ?_⟩
    apply mlc _ _ _ h1; grind
  · refine ⟨P'.2 / P.2, ?_⟩
    simp only [Prod.ext_iff]; refine ⟨?_, by grind⟩
    apply mlc _ _ _ h2; grind

theorem portElt_scale (μ ν : Rat) (P Q : Rat × Rat) :
    portElt (μ * P.1, μ * P.2) (ν * Q.1, ν * Q.2) = smul2 (μ * ν) (portElt P Q) := by
  simp only [portElt, smul2, Traceless.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

/-- Unordered pairs of directions are equal. -/
def SamePair (P Q P' Q' : Rat × Rat) : Prop :=
  (bracket P P' = 0 ∧ bracket Q Q' = 0) ∨ (bracket P Q' = 0 ∧ bracket Q P' = 0)

/-- **Up to scale, an exterior element is its unordered pair of ports.** -/
theorem portElt_proportional_iff (P Q P' Q' : Rat × Rat)
    (hP : P.1 ≠ 0 ∨ P.2 ≠ 0) (hQ : Q.1 ≠ 0 ∨ Q.2 ≠ 0)
    (hP' : P'.1 ≠ 0 ∨ P'.2 ≠ 0) (hQ' : Q'.1 ≠ 0 ∨ Q'.2 ≠ 0)
    (hPQ : bracket P Q ≠ 0) (hPQ' : bracket P' Q' ≠ 0) :
    (∃ κ : Rat, κ ≠ 0 ∧ portElt P' Q' = smul2 κ (portElt P Q)) ↔ SamePair P Q P' Q' := by
  constructor
  · rintro ⟨κ, hκ, he⟩
    have port : ∀ v : Rat × Rat, (v.1 ≠ 0 ∨ v.2 ≠ 0) →
        ((bracket P v = 0 ∨ bracket Q v = 0) ↔ (bracket P' v = 0 ∨ bracket Q' v = 0)) := by
      intro v hv
      rw [← ports_portElt, ← ports_portElt, he, fixPoly_smul]
      exact ⟨fun h => by rw [h]; grind, fun h => by
        rcases Rat.mul_eq_zero.mp h with e | e; exact absurd e hκ; exact e⟩
    have bPP : bracket P P = 0 := by simp only [bracket]; grind
    have bQQ : bracket Q Q = 0 := by simp only [bracket]; grind
    have hp := (port P hP).mp (Or.inl bPP)
    have hq := (port Q hQ).mp (Or.inr bQQ)
    rcases hp with h1 | h1 <;> rcases hq with h2 | h2
    · exfalso; apply hPQ'
      -- `P` and `Q` on the line of `P'` would make `[P, Q] = 0`.
      have := same_trans P Q P'.1 P'.2 hP' (by rw [bracket_anti] at h1; grind)
        (by rw [bracket_anti] at h2; grind)
      exact absurd this hPQ
    · left; exact ⟨by rw [bracket_anti] at h1; grind, by rw [bracket_anti] at h2; grind⟩
    · right; exact ⟨by rw [bracket_anti] at h1; grind, by rw [bracket_anti] at h2; grind⟩
    · exfalso
      have := same_trans P Q Q'.1 Q'.2 hQ' (by rw [bracket_anti] at h1; grind)
        (by rw [bracket_anti] at h2; grind)
      exact hPQ this
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨μ, rfl⟩ := multiple_of_same P P' hP h1
      obtain ⟨ν, rfl⟩ := multiple_of_same Q Q' hQ h2
      refine ⟨μ * ν, fun e => ?_, portElt_scale μ ν P Q⟩
      rcases Rat.mul_eq_zero.mp e with e | e
      · subst e; rcases hP' with h | h <;> simp at h
      · subst e; rcases hQ' with h | h <;> simp at h
    · obtain ⟨μ, rfl⟩ := multiple_of_same P Q' hP h1
      obtain ⟨ν, rfl⟩ := multiple_of_same Q P' hQ h2
      refine ⟨ν * μ, fun e => ?_, by rw [portElt_scale ν μ Q P, portElt_symm Q P]⟩
      rcases Rat.mul_eq_zero.mp e with e | e
      · subst e; rcases hP' with h | h <;> simp at h
      · subst e; rcases hQ' with h | h <;> simp at h

/-- **Sharing a port is sharing a member.** -/
theorem share_iff_member (P Q R S : Rat × Rat) (u w : Rat) :
    ((portElt P Q).fixPoly u w = 0 ∧ (portElt R S).fixPoly u w = 0) ↔
      ((bracket P (u, w) = 0 ∨ bracket Q (u, w) = 0) ∧
        (bracket R (u, w) = 0 ∨ bracket S (u, w) = 0)) := by
  rw [ports_portElt, ports_portElt]

/-! ## 2. The four distinctions are the ports of the two dualities -/

def Zt : Traceless := ⟨1, 0, 0⟩
def Xt : Traceless := ⟨0, 1, 1⟩

theorem Zt_matrix : Zt.matrix = toRat Z := by
  simp only [Zt, Traceless.matrix, toRat, Z, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
theorem Xt_matrix : Xt.matrix = toRat X := by
  simp only [Xt, Traceless.matrix, toRat, X, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem X_Z_exterior : Zt.sq = 1 ∧ Xt.sq = 1 := by
  simp only [Zt, Xt, Traceless.sq]; constructor <;> grind

theorem ports_Z (u w : Rat) : Zt.fixPoly u w = 0 ↔ bracket HarmonicQuadruple.zero (u, w) = 0 ∨ bracket infty (u, w) = 0 := by
  have : Zt = smul2 2 (portElt HarmonicQuadruple.zero infty) := by
    simp only [Zt, smul2, portElt, HarmonicQuadruple.zero, infty, Traceless.mk.injEq]; refine ⟨by grind, by grind, by grind⟩
  rw [this, fixPoly_smul, fixPoly_portElt]
  constructor
  · intro h
    have : bracket HarmonicQuadruple.zero (u, w) * bracket infty (u, w) = 0 := by grind
    exact Rat.mul_eq_zero.mp this
  · intro h; rw [Rat.mul_eq_zero.mpr h]; grind

theorem ports_X (u w : Rat) : Xt.fixPoly u w = 0 ↔ bracket one (u, w) = 0 ∨ bracket (pt (-1)) (u, w) = 0 := by
  have : Xt = portElt one (pt (-1)) := by
    simp only [Xt, portElt, one, pt, Traceless.mk.injEq]; refine ⟨by grind, by grind, by grind⟩
  rw [this, fixPoly_portElt]
  exact ⟨Rat.mul_eq_zero.mp, Rat.mul_eq_zero.mpr⟩

/-- The cross-ratio `[P,R][Q,S]/([P,S][Q,R])`. -/
def crossRatio (P Q R S : Rat × Rat) : Rat :=
  bracket P R * bracket Q S / (bracket P S * bracket Q R)

theorem distinctions_cross_ratio : crossRatio HarmonicQuadruple.zero infty one (pt (-1)) = -1 := by
  simp only [crossRatio, bracket, HarmonicQuadruple.zero, infty, one, pt]; grind

/-- `X` and `Z` share no port. -/
theorem XZ_share_none (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) :
    ¬ (Xt.fixPoly u w = 0 ∧ Zt.fixPoly u w = 0) := by
  rintro ⟨h1, h2⟩
  simp only [Xt, Zt, Traceless.fixPoly] at h1 h2
  have : u * w = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · subst e; have : w * w = 0 := by grind
    rcases hv with h | h; exact h rfl
    exact h (by rcases Rat.mul_eq_zero.mp this with e | e <;> exact e)
  · subst e; have : u * u = 0 := by grind
    rcases hv with h | h
    · exact h (by rcases Rat.mul_eq_zero.mp this with e | e <;> exact e)
    · exact h rfl

/-- `[X, Z] = 2XZ`, an interior element (square `−4`). -/
theorem comm_XZ : comm Xt Zt = ⟨0, -2, 2⟩ ∧ (comm Xt Zt).sq = -4 ∧
    (⟨0, -2, 2⟩ : Traceless).matrix =
      ⟨2 * (toRat (X.mul Z)).a, 2 * (toRat (X.mul Z)).b, 2 * (toRat (X.mul Z)).c,
        2 * (toRat (X.mul Z)).d⟩ := by
  simp only [comm, Xt, Zt, Traceless.sq, Traceless.matrix, toRat, X, Z, M2.mul,
    Traceless.mk.injEq, M2.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind⟩, by grind, ⟨?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> grind

/-! ## 3. The cross-ratio of two exterior elements -/

theorem two_trace (P Q R S : Rat × Rat) :
    2 * trMul (portElt P Q) (portElt R S) =
      -(bracket P R * bracket Q S + bracket P S * bracket Q R) := by
  simp only [trMul, portElt, bracket]; grind

theorem plucker (P Q R S : Rat × Rat) :
    bracket P Q * bracket R S - bracket P R * bracket Q S + bracket P S * bracket Q R = 0 := by
  simp only [bracket]; grind

theorem trMul_self (A : Traceless) : trMul A A = 2 * A.sq := by
  simp only [trMul, Traceless.sq]; grind

/-- `tr(AB)²/(tr(A²) tr(B²))`, a rational function of the entries. -/
def crossInv (A B : Traceless) : Rat := trMul A B * trMul A B / (trMul A A * trMul B B)

/-- **The cross-ratio from the matrices.** `crossInv = ((1 + χ)/(1 − χ))²`. -/
theorem crossInv_eq (P Q R S : Rat × Rat) (hPQ : bracket P Q ≠ 0) (hRS : bracket R S ≠ 0)
    (hd : bracket P S * bracket Q R ≠ 0) :
    crossInv (portElt P Q) (portElt R S) =
      ((1 + crossRatio P Q R S) / (1 - crossRatio P Q R S)) *
        ((1 + crossRatio P Q R S) / (1 - crossRatio P Q R S)) := by
  have hpl := plucker P Q R S
  have ht := two_trace P Q R S
  simp only [crossInv, crossRatio]
  rw [trMul_self, trMul_self, sq_portElt, sq_portElt]
  generalize bracket P Q = pq at *
  generalize bracket R S = rs at *
  generalize bracket P R = pr at *
  generalize bracket Q S = qs at *
  generalize bracket P S = ps at *
  generalize bracket Q R = qr at *
  generalize trMul (portElt P Q) (portElt R S) = T at *
  -- `(1 + χ)/(1 − χ) = (ps qr + pr qs)/(ps qr − pr qs) = −2T/(−pq rs)`.
  have e1 : (1 + pr * qs / (ps * qr)) / (1 - pr * qs / (ps * qr)) = (2 * T) / (pq * rs) := by
    have hden : ps * qr - pr * qs ≠ 0 := by
      intro e; apply mul_ne hPQ hRS; grind
    have hpr : pq * rs ≠ 0 := mul_ne hPQ hRS
    rw [ObeliskV6.Forms.BinaryForm.ddi _ _ _ _ (by grind) hpr]
    grind
  rw [e1]
  have hpr : pq * rs ≠ 0 := mul_ne hPQ hRS
  grind

theorem crossRatio_swap_left (P Q R S : Rat × Rat) :
    crossRatio Q P R S = 1 / crossRatio P Q R S := by
  simp only [crossRatio]; grind

theorem crossRatio_swap_right (P Q R S : Rat × Rat) :
    crossRatio P Q S R = 1 / crossRatio P Q R S := by
  simp only [crossRatio]; grind

theorem crossRatio_swap_pairs (P Q R S : Rat × Rat) :
    crossRatio R S P Q = crossRatio P Q R S := by
  simp only [crossRatio, bracket]; grind

/-- `g P` for a matrix `g`. -/
def gapp (g : M2 Rat) (P : Rat × Rat) : Rat × Rat := (g.a * P.1 + g.b * P.2, g.c * P.1 + g.d * P.2)

theorem bracket_map (g : M2 Rat) (P Q : Rat × Rat) :
    bracket (gapp g P) (gapp g Q) = HarmonicQuadruple.det g * bracket P Q := by
  simp only [bracket, gapp, HarmonicQuadruple.det]; grind

/-- **Conjugation keeps the cross-ratio of the ports.** -/
theorem crossRatio_map (g : M2 Rat) (hg : HarmonicQuadruple.det g ≠ 0) (P Q R S : Rat × Rat) :
    crossRatio (gapp g P) (gapp g Q) (gapp g R) (gapp g S) = crossRatio P Q R S := by
  simp only [crossRatio, bracket_map]
  generalize HarmonicQuadruple.det g = d at *
  by_cases h : bracket P S * bracket Q R = 0
  · rcases Rat.mul_eq_zero.mp h with e | e <;> rw [e] <;> grind
  · rw [ddi _ _ _ _ (by grind) h]; grind
where ddi := ObeliskV6.Forms.BinaryForm.ddi

/-- `[A, B]² = (tr(AB)² − tr(A²) tr(B²))·I`. -/
theorem sq_comm (A B : Traceless) :
    (comm A B).sq = trMul A B * trMul A B - trMul A A * trMul B B := by
  simp only [Traceless.sq, comm, trMul]; grind

/-- **Degenerate exactly when a port is shared.** -/
theorem crossInv_one_iff (A B : Traceless) (hA : Exterior A) (hB : Exterior B)
    (u w : Rat) (pA : Port A u w) :
    crossInv A B = 1 ↔ ∃ u' w', Port A u' w' ∧ Port B u' w' := by
  have hAA : trMul A A ≠ 0 := by rw [trMul_self]; simp only [Exterior] at hA; grind
  have hBB : trMul B B ≠ 0 := by rw [trMul_self]; simp only [Exterior] at hB; grind
  have key : crossInv A B = 1 ↔ (comm A B).sq = 0 := by
    rw [sq_comm]; simp only [crossInv]
    constructor
    · intro h
      have : trMul A B * trMul A B = trMul A A * trMul B B := by
        have hm := mul_ne hAA hBB
        grind
      grind
    · intro h
      have hm := mul_ne hAA hBB
      grind
  rw [key]
  constructor
  · intro hsq
    by_cases hc : comm A B = Traceless.zero
    · -- Commuting: `B` keeps `A`'s eigenline through `u, w`.
      obtain ⟨l, hl⟩ := eigen_of_port A u w pA
      have e := commute_app A B hc u w
      rw [hl, app_smul] at e
      by_cases hs : Same u w (B.app u w).1 (B.app u w).2
      · exact ⟨u, w, pA, pA.1, (same_app_iff B u w).mp hs⟩
      · exact absurd (same_eigen_zero A l u w _ _ hl e hs) (exterior_ne_zero A hA)
    · exact (shares_one_backward A B hA hc hsq).1
  · rintro ⟨u', w', p1, p2⟩
    exact kernel_sq_zero _ u' w' p1.1 (comm_kills_common A B u' w' p1 p2)

theorem crossRatio_degenerate_iff (P Q R S : Rat × Rat) :
    (bracket P R * bracket Q S = 0 ∨ bracket P S * bracket Q R = 0) ↔
      (bracket P R = 0 ∨ bracket Q S = 0 ∨ bracket P S = 0 ∨ bracket Q R = 0) := by
  constructor
  · rintro (h | h) <;> rcases Rat.mul_eq_zero.mp h with e | e <;> simp [e]
  · rintro (h | h | h | h) <;> simp [h]

end ObeliskV6.Forms.PortCrossRatio
