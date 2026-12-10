import ObeliskV6.Forms.Traceless

/-!
# Forms — two exterior elements share one port exactly when their commutator squares to zero

Lean core only. Rational arithmetic, on the traceless 2 × 2 matrices of `Forms.Traceless`.

A *port* of a traceless `A` is a direction it fixes (`Port`): a nonzero `v` with `v ∧ Av = 0`,
equivalently `Av = λv` (`Traceless.fixed_iff_eigen`). `A` is *exterior* when `A² = sq A · I` with
`sq A > 0`. Two exterior elements *share exactly one port* (`SharesOne`) when they have a common
port and `A` has a port that is not a port of `B`.

**Proved.**
* `shares_one_iff`: for exterior `A`, `B`: they share exactly one port **if and only if**
  `[A, B] ≠ 0` and `[A, B]² = 0`.
* `shared_port_is_kernel`: then every common port is the kernel line of `[A, B]`, which is also
  its image (`Traceless.boundary_image_eq_kernel`).
* `boundary_is_commutator`: every nonzero square-zero element `N` is `[A, B]` for two exterior
  elements with `A² = B² = I` that share exactly one port. (`A` is the reflection fixing the
  kernel line `k` of `N`; `B = A + N/2`.)
* `boundary_iff_commutator`: **the boundary has two equal descriptions**: the nonzero elements
  of square zero, and the commutators of exterior pairs that share exactly one port.

The pieces: `comm_app` (`[A, B]v = A(Bv) − B(Av)`), `comm_kills_common` (a common port is
killed by the commutator), `kernel_sq_zero` (a traceless element with a nonzero kernel vector
squares to zero), `same_eigen_zero` (two independent eigenvectors with one eigenvalue force the
zero element), `tr_comm` and `Traceless.anticomm` (`A` anticommutes with `[A, B]`, so it keeps
its kernel), `second_port` (an exterior element with one rational port has a second, distinct
one).

`Obelisk.Readings.Games.TwoPort` is a 2 × 2 game between two strategies, not a pair of
directions; its objects do not carry ports, so the theorem is stated here on the matrices.

**Prior work.** Two `2 × 2` matrices share an eigenvector exactly when `det [A, B] = 0` (the
`2 × 2` case of Shemesh, "Common eigenvectors of two matrices", Linear Algebra Appl. 62 (1984)
11–18), and for traceless matrices Cayley–Hamilton gives `[A, B]² = −det [A, B] · I`; in
`sl(2, ℝ)` as `ℝ^{2,1}` it is the criterion for two hyperbolic lines to be parallel. So the
criterion is classical; this module adds the "exactly one" form, the shared port as the kernel of
the commutator, the converse for square-zero elements, and the proof over `ℚ` in Lean core.
-/
namespace ObeliskV6.Forms.SharedPort

open ObeliskV6.Forms.BinaryForm (Same mlc mdc sq_pos norm_ne)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless

/-- `v = (u, w)` is a port of `A`. -/
def Port (A : Traceless) (u w : Rat) : Prop := (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0

def Exterior (A : Traceless) : Prop := 0 < A.sq

/-- `A` and `B` share exactly one port. -/
def SharesOne (A B : Traceless) : Prop :=
  (∃ u w, Port A u w ∧ Port B u w) ∧ ∃ u w, Port A u w ∧ ¬ B.fixPoly u w = 0

/-! ## Pieces -/

theorem comm_app (A B : Traceless) (u w : Rat) :
    (comm A B).app u w =
      ((A.app (B.app u w).1 (B.app u w).2).1 - (B.app (A.app u w).1 (A.app u w).2).1,
       (A.app (B.app u w).1 (B.app u w).2).2 - (B.app (A.app u w).1 (A.app u w).2).2) := by
  simp only [comm, app, Prod.mk.injEq]; constructor <;> grind

theorem app_smul (A : Traceless) (l u w : Rat) :
    A.app (l * u) (l * w) = (l * (A.app u w).1, l * (A.app u w).2) := by
  simp only [app, Prod.mk.injEq]; constructor <;> grind

theorem eigen_of_port (A : Traceless) (u w : Rat) (h : Port A u w) :
    ∃ l, A.app u w = (l * u, l * w) := (fixed_iff_eigen A u w h.1).mp h.2

theorem port_of_eigen (A : Traceless) (u w l : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
    (h : A.app u w = (l * u, l * w)) : Port A u w := ⟨hv, (fixed_iff_eigen A u w hv).mpr ⟨l, h⟩⟩

/-- A common port is killed by the commutator. -/
theorem comm_kills_common (A B : Traceless) (u w : Rat) (hA : Port A u w) (hB : Port B u w) :
    (comm A B).app u w = (0, 0) := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w hA
  obtain ⟨m, hm⟩ := eigen_of_port B u w hB
  rw [comm_app, hl, hm, app_smul, app_smul, hl, hm]
  simp only [Prod.mk.injEq]; constructor <;> grind

/-- A traceless element with a nonzero kernel vector squares to zero. -/
theorem kernel_sq_zero (N : Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
    (h : N.app u w = (0, 0)) : N.sq = 0 := by
  simp only [app, Prod.mk.injEq] at h
  have e1 : N.sq * u = 0 := by simp only [Traceless.sq]; grind
  have e2 : N.sq * w = 0 := by simp only [Traceless.sq]; grind
  rcases hv with hu | hw
  · rcases Rat.mul_eq_zero.mp e1 with e | e; exact e; exact absurd e hu
  · rcases Rat.mul_eq_zero.mp e2 with e | e; exact e; exact absurd e hw

/-- Two independent eigenvectors with one eigenvalue force the zero element. -/
theorem same_eigen_zero (A : Traceless) (l u w u' w' : Rat)
    (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w'))
    (hd : ¬ Same u w u' w') : A = Traceless.zero := by
  simp only [app, Prod.mk.injEq] at h1 h2
  simp only [Same] at hd
  have k1 : (A.a - l) * (u * w' - w * u') = 0 := by grind
  have k2 : A.b * (u * w' - w * u') = 0 := by grind
  have k3 : A.c * (u * w' - w * u') = 0 := by grind
  have k4 : (A.a + l) * (u * w' - w * u') = 0 := by grind
  have z1 : A.a - l = 0 := by rcases Rat.mul_eq_zero.mp k1 with e | e; exact e; exact absurd e hd
  have z4 : A.a + l = 0 := by rcases Rat.mul_eq_zero.mp k4 with e | e; exact e; exact absurd e hd
  have z2 : A.b = 0 := by rcases Rat.mul_eq_zero.mp k2 with e | e; exact e; exact absurd e hd
  have z3 : A.c = 0 := by rcases Rat.mul_eq_zero.mp k3 with e | e; exact e; exact absurd e hd
  obtain ⟨a, b, c⟩ := A
  simp only [Traceless.zero, Traceless.mk.injEq]; refine ⟨by grind, z2, z3⟩

theorem exterior_ne_zero (A : Traceless) (h : Exterior A) : A ≠ Traceless.zero := by
  intro e; subst e; simp only [Exterior, Traceless.sq, Traceless.zero] at h; grind

/-- `tr(A [A, B]) = 0`. -/
theorem tr_comm (A B : Traceless) : trMul A (comm A B) = 0 := by
  simp only [trMul, comm]; grind

/-- If `tr(AN) = 0` then `A(Nv) = −N(Av)`. -/
theorem anticomm_app (A N : Traceless) (h : trMul A N = 0) (u w : Rat) :
    A.app (N.app u w).1 (N.app u w).2 = (-(N.app (A.app u w).1 (A.app u w).2).1,
      -(N.app (A.app u w).1 (A.app u w).2).2) := by
  simp only [trMul] at h
  simp only [app, Prod.mk.injEq]; constructor <;> grind

/-- `Same` read as the fixed-direction condition. -/
theorem same_app_iff (A : Traceless) (u w : Rat) :
    Same u w (A.app u w).1 (A.app u w).2 ↔ A.fixPoly u w = 0 := by
  rw [fixPoly_wedge]; simp only [Same]

/-- **A second port.** An exterior element with a rational port has a second, distinct one. -/
theorem second_port (A : Traceless) (hA : Exterior A) (u w : Rat) (hp : Port A u w) :
    ∃ u' w', Port A u' w' ∧ ¬ Same u w u' w' := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w hp
  -- `l² = sq A`, so `l ≠ 0`.
  have hl2 : l * l = A.sq := by
    have e : A.app (A.app u w).1 (A.app u w).2 = (A.sq * u, A.sq * w) := by
      simp only [app, Traceless.sq, Prod.mk.injEq]; constructor <;> grind
    rw [hl, app_smul, hl] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rcases hp.1 with hu | hw
    · apply mlc _ _ _ hu; grind
    · apply mlc _ _ _ hw; grind
  have hl0 : l ≠ 0 := by intro e; simp only [Exterior] at hA; rw [e] at hl2; grind
  -- `q = (A − l)(−w, u)`.
  let q : Rat × Rat := ((A.app (-w) u).1 - l * (-w), (A.app (-w) u).2 - l * u)
  have hq : A.app q.1 q.2 = (-l * q.1, -l * q.2) := by
    simp only [q, app, Prod.mk.injEq]
    simp only [app, Prod.mk.injEq] at hl
    have : A.a * A.a + A.b * A.c = l * l := by rw [hl2]; rfl
    constructor <;> grind
  have hJ : ¬ Same u w (-w) u := by
    simp only [Same]; intro e
    rcases hp.1 with hu | hw
    · have := sq_pos u hu; have := BinaryForm.sq_nn w; grind
    · have := sq_pos w hw; have := BinaryForm.sq_nn u; grind
  have hq0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    refine Classical.byContradiction fun hn => ?_
    have a1 : q.1 = 0 := Classical.byContradiction fun h => hn (Or.inl h)
    have a2 : q.2 = 0 := Classical.byContradiction fun h => hn (Or.inr h)
    have hJl : A.app (-w) u = (l * (-w), l * u) := by
      simp only [q] at a1 a2; simp only [Prod.ext_iff]; constructor <;> grind
    exact exterior_ne_zero A hA (same_eigen_zero A l u w (-w) u hl hJl hJ)
  refine ⟨q.1, q.2, port_of_eigen A q.1 q.2 (-l) hq0 hq, fun hs => ?_⟩
  -- `q ∥ v` would give `A q = l q` and `A q = −l q`, so `q = 0`.
  simp only [Same] at hs
  rcases hp.1 with hu | hw
  · -- `q = (q₁/u) v`.
    have hqv : q = (q.1 / u * u, q.1 / u * w) := by
      simp only [Prod.ext_iff]; constructor
      · grind
      · apply mlc _ _ _ hu; grind
    have e1 : A.app q.1 q.2 = (l * q.1, l * q.2) := by
      rw [hqv, app_smul, hl]; simp only [Prod.mk.injEq]; constructor <;> grind
    rw [hq] at e1; simp only [Prod.mk.injEq] at e1
    rcases hq0 with h | h
    · have : 2 * l * q.1 = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · rcases Rat.mul_eq_zero.mp e with e | e; grind; exact hl0 e
      · exact h e
    · have : 2 * l * q.2 = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · rcases Rat.mul_eq_zero.mp e with e | e; grind; exact hl0 e
      · exact h e
  · have hqv : q = (q.2 / w * u, q.2 / w * w) := by
      simp only [Prod.ext_iff]; constructor
      · apply mlc _ _ _ hw; grind
      · grind
    have e1 : A.app q.1 q.2 = (l * q.1, l * q.2) := by
      rw [hqv, app_smul, hl]; simp only [Prod.mk.injEq]; constructor <;> grind
    rw [hq] at e1; simp only [Prod.mk.injEq] at e1
    rcases hq0 with h | h
    · have : 2 * l * q.1 = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · rcases Rat.mul_eq_zero.mp e with e | e; grind; exact hl0 e
      · exact h e
    · have : 2 * l * q.2 = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · rcases Rat.mul_eq_zero.mp e with e | e; grind; exact hl0 e
      · exact h e

/-- If `[A, B] = 0`, `A(Bv) = B(Av)`. -/
theorem commute_app (A B : Traceless) (h : comm A B = Traceless.zero) (u w : Rat) :
    A.app (B.app u w).1 (B.app u w).2 = B.app (A.app u w).1 (A.app u w).2 := by
  have e := comm_app A B u w
  rw [h] at e
  simp only [app, Traceless.zero, Prod.mk.injEq] at e ⊢
  constructor <;> grind

/-! ## The theorem -/

theorem shares_one_forward (A B : Traceless) (hA : Exterior A) (hs : SharesOne A B) :
    comm A B ≠ Traceless.zero ∧ (comm A B).sq = 0 := by
  obtain ⟨⟨u, w, pA, pB⟩, ⟨u', w', qA, qB⟩⟩ := hs
  refine ⟨fun hc => ?_, kernel_sq_zero _ u w pA.1 (comm_kills_common A B u w pA pB)⟩
  obtain ⟨l, hl⟩ := eigen_of_port A u' w' qA
  have hBq := commute_app A B hc u' w'
  rw [hl, app_smul] at hBq
  -- `B q` is an eigenvector of `A` for `l`.
  by_cases hsame : Same u' w' (B.app u' w').1 (B.app u' w').2
  · exact qB ((same_app_iff B u' w').mp hsame)
  · exact exterior_ne_zero A hA (same_eigen_zero A l u' w' _ _ hl hBq hsame)

theorem shares_one_backward (A B : Traceless) (hA : Exterior A) (hc : comm A B ≠ Traceless.zero)
    (hsq : (comm A B).sq = 0) : SharesOne A B := by
  obtain ⟨hk, hkn⟩ := kerVec_spec (comm A B) hc hsq
  let k := kerVec (comm A B)
  -- `A` and `B` keep the kernel line of `[A, B]`.
  have keep : ∀ C : Traceless, trMul C (comm A B) = 0 → Port C k.1 k.2 := by
    intro C hC
    refine ⟨hkn, (same_app_iff C k.1 k.2).mp ?_⟩
    have h0 : (comm A B).app (C.app k.1 k.2).1 (C.app k.1 k.2).2 = (0, 0) := by
      have := anticomm_app C (comm A B) hC k.1 k.2
      -- `C (N k) = −N (C k)`, and `N k = 0`.
      rw [hk] at this
      simp only [app, Prod.mk.injEq] at this ⊢
      constructor <;> grind
    exact Classical.byContradiction fun hn => hc (kill_two _ _ _ _ _ hk h0 hn)
  have trB : trMul B (comm A B) = 0 := by simp only [trMul, comm]; grind
  have kA := keep A (tr_comm A B)
  have kB := keep B trB
  refine ⟨⟨k.1, k.2, kA, kB⟩, ?_⟩
  obtain ⟨u', w', qA, hd⟩ := second_port A hA k.1 k.2 kA
  refine ⟨u', w', qA, fun hqB => hc ?_⟩
  exact kill_two _ _ _ _ _ (comm_kills_common A B _ _ kA kB)
    (comm_kills_common A B u' w' qA ⟨qA.1, hqB⟩) hd

/-- **Two exterior elements share exactly one port iff their commutator is nonzero with square
zero.** -/
theorem shares_one_iff (A B : Traceless) (hA : Exterior A) :
    SharesOne A B ↔ comm A B ≠ Traceless.zero ∧ (comm A B).sq = 0 :=
  ⟨shares_one_forward A B hA, fun ⟨h1, h2⟩ => shares_one_backward A B hA h1 h2⟩

/-- **The shared port is the kernel of the commutator.** -/
theorem shared_port_is_kernel (A B : Traceless) (hA : Exterior A) (hs : SharesOne A B)
    (u w : Rat) (pA : Port A u w) (pB : Port B u w) :
    (comm A B).app u w = (0, 0) ∧
      Same u w (kerVec (comm A B)).1 (kerVec (comm A B)).2 := by
  obtain ⟨hc, hsq⟩ := shares_one_forward A B hA hs
  have h0 := comm_kills_common A B u w pA pB
  obtain ⟨hk, -⟩ := kerVec_spec (comm A B) hc hsq
  exact ⟨h0, Classical.byContradiction fun hn => hc (kill_two _ _ _ _ _ h0 hk hn)⟩

/-! ## Every boundary element is such a commutator -/

/-- Every nonzero square-zero element is `s · ⟨−k₁k₂, k₁², −k₂²⟩` with `k ≠ 0`. -/
theorem nil_param (N : Traceless) (hN : N ≠ Traceless.zero) (h : N.sq = 0) :
    ∃ s k1 k2 : Rat, (k1 ≠ 0 ∨ k2 ≠ 0) ∧ N = ⟨s * (-(k1 * k2)), s * (k1 * k1), s * (-(k2 * k2))⟩ := by
  obtain ⟨a, b, c⟩ := N
  simp only [Traceless.sq] at h
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      have : a * a = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
    subst ha
    have hc : c ≠ 0 := by intro e; subst e; exact hN rfl
    refine ⟨-c, 0, 1, Or.inr (by decide), ?_⟩
    simp only [Traceless.mk.injEq]; refine ⟨by grind, by grind, by grind⟩
  · refine ⟨1 / b, b, -a, Or.inl hb, ?_⟩
    simp only [Traceless.mk.injEq]
    refine ⟨by grind, by grind, ?_⟩
    have : c = -(a * a) / b := by grind
    rw [this]; grind

/-- The reflection fixing the line of `k`. -/
def reflect (k1 k2 : Rat) : Traceless :=
  ⟨(k1 * k1 - k2 * k2) / (k1 * k1 + k2 * k2), 2 * k1 * k2 / (k1 * k1 + k2 * k2),
    2 * k1 * k2 / (k1 * k1 + k2 * k2)⟩

/-- **Every boundary element is a commutator of two exterior elements with square `I`.** -/
theorem boundary_is_commutator (N : Traceless) (hN : N ≠ Traceless.zero) (h : N.sq = 0) :
    ∃ A B : Traceless, A.sq = 1 ∧ B.sq = 1 ∧ comm A B = N ∧ SharesOne A B := by
  obtain ⟨s, k1, k2, hk, rfl⟩ := nil_param N hN h
  have hK := norm_ne k1 k2 hk
  let A := reflect k1 k2
  let B : Traceless := ⟨A.a + s * (-(k1 * k2)) / 2, A.b + s * (k1 * k1) / 2,
    A.c + s * (-(k2 * k2)) / 2⟩
  have hA : A.sq = 1 := by
    simp only [A, reflect, Traceless.sq]
    generalize hK' : k1 * k1 + k2 * k2 = K at *
    have : (k1 * k1 - k2 * k2) * (k1 * k1 - k2 * k2) + 2 * k1 * k2 * (2 * k1 * k2) = K * K := by
      rw [← hK']; grind
    grind
  have hB : B.sq = 1 := by
    simp only [B, A, reflect, Traceless.sq]
    generalize hK' : k1 * k1 + k2 * k2 = K at *
    have : (k1 * k1 - k2 * k2) * (k1 * k1 - k2 * k2) + 2 * k1 * k2 * (2 * k1 * k2) = K * K := by
      rw [← hK']; grind
    grind
  have hc : comm A B = ⟨s * (-(k1 * k2)), s * (k1 * k1), s * (-(k2 * k2))⟩ := by
    simp only [B, A, reflect, comm, Traceless.mk.injEq]
    generalize hK' : k1 * k1 + k2 * k2 = K at *
    refine ⟨?_, ?_, ?_⟩ <;> grind
  refine ⟨A, B, hA, hB, hc, ?_⟩
  exact shares_one_backward A B (by simp only [Exterior]; rw [hA]; decide)
    (by rw [hc]; exact hN) (by rw [hc]; exact h)

/-- **The boundary, twice.** A traceless element is nonzero with square zero exactly when it is the
commutator of two exterior elements that share exactly one port. -/
theorem boundary_iff_commutator (N : Traceless) :
    (N ≠ Traceless.zero ∧ N.sq = 0) ↔
      ∃ A B : Traceless, Exterior A ∧ Exterior B ∧ SharesOne A B ∧ comm A B = N := by
  constructor
  · rintro ⟨hN, h⟩
    obtain ⟨A, B, hA, hB, hc, hs⟩ := boundary_is_commutator N hN h
    exact ⟨A, B, by simp only [Exterior]; rw [hA]; decide, by simp only [Exterior]; rw [hB]; decide,
      hs, hc⟩
  · rintro ⟨A, B, hA, -, hs, rfl⟩
    exact shares_one_forward A B hA hs

end ObeliskV6.Forms.SharedPort
