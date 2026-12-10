import ObeliskV6.Forms.Gauss
import ObeliskV6.Forms.PortCrossRatio

/-!
# Forms — changes of directions of a complex plane: fixed directions over `ℚ(i)`

Lean core only, over the Gaussian rationals `GQ` of `Forms.Gauss`. A traceless complex
`A = [[a, b], [c, −a]]` (`CT`) fixes the direction `v = (u, w)` when `v ∧ Av = 0`
(`fixPoly`, the same quadratic as `Forms.Traceless`); `A² = s·I` with `s = a² + bc` complex.

**1. Over the complex numbers there is no interior.**
* `eigen_vecs`: for `σ² = s`, `(b, σ − a)` and `(σ + a, c)` are eigenvectors for `σ`.
* `port_eigen_sq`: every port has eigenvalue `λ` with `λ² = s`; `same_eigen_same`: for `s ≠ 0`
  two ports with the same eigenvalue are the same direction. So `two_ports` (`s ≠ 0`, `σ² = s`):
  exactly two ports, one for `σ` and one for `−σ`; `one_port` (`s = 0`, `A ≠ 0`): exactly one;
  `A = 0`: every direction. Over `ℂ` a square root `σ` always exists, so the real trichotomy
  (two ports, one, none) becomes two, one, all: the real interior elements have two ports too.
* `conj_port`: the entrywise conjugate of `A` has the conjugate ports. For `A` with rational
  entries (the real slice) the pair of ports is therefore closed under conjugation:
  `real_exterior_ports_real` (`s > 0`, `σ` rational): both ports are real, each fixed by
  conjugation; `real_interior_ports_swap` (`s < 0`): the two ports are `v` and `v̄`, not the same
  direction: conjugation exchanges them. **Within the real slice, exterior and interior are
  "ports fixed by conjugation" and "ports exchanged by conjugation".** Off the real slice `s` is
  any complex number; its phase (real positive, real negative, not real) is the finer reading,
  with no real shadow for `s ∉ ℝ`.
* `J_ports`: `J = XZ` has the ports `[1 : i]` and `[1 : −i]`, exchanged by conjugation.

**2. The six ports of the three dualities.** `Y = iXZ` has the same ports as `J`
(`Y_ports`). `octahedron`: the ports of `Z` (`[1:0], [0:1]`), of `X` (`[1:1], [1:−1]`) and of `Y`
(`[1:i], [1:−i]`) are three pairs, each harmonic to each other (all three cross-ratios `−1`): on
the sphere of directions they are the six vertices of an octahedron (the configuration of three
mutually harmonic pairs).

**3. The shared-port theorem holds verbatim over the complex numbers.** With *exterior* read as
`s ≠ 0`: `shares_one_iff`: `A` (with `s ≠ 0`) and `B` share exactly one port if and only if
`[A, B] ≠ 0` and `[A, B]² = 0`; the shared port is the kernel of `[A, B]`
(`shared_port_kernel`). The proof is the real one with the order removed; the one change is the
choice of a second vector in `second_port` (over `ℂ`, `(−w, u)` can be parallel to `(u, w)`: it is
for `[1 : i]`).
-/
namespace ObeliskV6.Forms.ComplexChange

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)

/-- `[[a, b], [c, −a]]` over `ℚ(i)`. -/
structure CT where
  a : GQ
  b : GQ
  c : GQ
  deriving DecidableEq, Repr

namespace CT

def sq (A : CT) : GQ := A.a * A.a + A.b * A.c
def fixPoly (A : CT) (u w : GQ) : GQ := A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)
def app (A : CT) (u w : GQ) : GQ × GQ := (A.a * u + A.b * w, A.c * u - A.a * w)
def comm (A B : CT) : CT :=
  ⟨A.b * B.c - A.c * B.b, 2 * (A.a * B.b - A.b * B.a), 2 * (A.c * B.a - A.a * B.c)⟩
def trMul (A B : CT) : GQ := 2 * A.a * B.a + A.b * B.c + A.c * B.b
def zero : CT := ⟨0, 0, 0⟩
def conjCT (A : CT) : CT := ⟨conj A.a, conj A.b, conj A.c⟩

end CT

open CT

/-- `[v, v'] = 0`: the same direction. -/
def Same (u w u' w' : GQ) : Prop := u * w' - w * u' = 0

def Port (A : CT) (u w : GQ) : Prop := (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0

theorem fixPoly_wedge (A : CT) (u w : GQ) :
    A.fixPoly u w = u * (A.app u w).2 - w * (A.app u w).1 := by
  simp only [fixPoly, app]; grind

theorem same_app_iff (A : CT) (u w : GQ) :
    Same u w (A.app u w).1 (A.app u w).2 ↔ A.fixPoly u w = 0 := by
  rw [fixPoly_wedge]; simp only [Same]

/-! ## 1. Fixed directions -/

theorem app_smul (A : CT) (l u w : GQ) :
    A.app (l * u) (l * w) = (l * (A.app u w).1, l * (A.app u w).2) := by
  simp only [app, Prod.mk.injEq]; constructor <;> grind

theorem eigen_of_port (A : CT) (u w : GQ) (h : Port A u w) :
    ∃ l, A.app u w = (l * u, l * w) := by
  obtain ⟨hv, hf⟩ := h
  rw [fixPoly_wedge] at hf
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by rcases hv with h | h; exact absurd hu h; exact h
    refine ⟨(A.app u w).2 / w, ?_⟩
    have h1 : (A.app u w).1 = 0 := by
      subst hu
      have : w * (A.app 0 w).1 = 0 := by grind
      rcases GQ.mul_eq_zero this with e | e; exact absurd e hw; exact e
    simp only [Prod.ext_iff]; exact ⟨by rw [h1, hu]; grind, by grind⟩
  · refine ⟨(A.app u w).1 / u, ?_⟩
    simp only [Prod.ext_iff]; exact ⟨by grind, by grind⟩

theorem port_of_eigen (A : CT) (u w l : GQ) (hv : u ≠ 0 ∨ w ≠ 0)
    (h : A.app u w = (l * u, l * w)) : Port A u w := by
  refine ⟨hv, (same_app_iff A u w).mp ?_⟩
  rw [h]; simp only [Same]; grind

/-- **Eigenvectors from a square root of `s`.** -/
theorem eigen_vecs (A : CT) (σ : GQ) (hσ : σ * σ = A.sq) :
    A.app A.b (σ - A.a) = (σ * A.b, σ * (σ - A.a)) ∧
      A.app (σ + A.a) A.c = (σ * (σ + A.a), σ * A.c) := by
  simp only [sq] at hσ
  simp only [app, Prod.mk.injEq]; refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- Every port has an eigenvalue whose square is `s`. -/
theorem port_eigen_sq (A : CT) (u w l : GQ) (hv : u ≠ 0 ∨ w ≠ 0)
    (h : A.app u w = (l * u, l * w)) : l * l = A.sq := by
  have e : A.app (A.app u w).1 (A.app u w).2 = (A.sq * u, A.sq * w) := by
    simp only [app, sq, Prod.mk.injEq]; constructor <;> grind
  rw [h, app_smul, h] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  rcases hv with hu | hw
  · have : (l * l - A.sq) * u = 0 := by grind
    rcases GQ.mul_eq_zero this with e | e; grind; exact absurd e hu
  · have : (l * l - A.sq) * w = 0 := by grind
    rcases GQ.mul_eq_zero this with e | e; grind; exact absurd e hw

/-- Two independent eigenvectors with one eigenvalue force the zero element. -/
theorem same_eigen_zero (A : CT) (l u w u' w' : GQ)
    (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w'))
    (hd : ¬ Same u w u' w') : A = zero := by
  simp only [app, Prod.mk.injEq] at h1 h2
  simp only [Same] at hd
  have k1 : (A.a - l) * (u * w' - w * u') = 0 := by grind
  have k2 : A.b * (u * w' - w * u') = 0 := by grind
  have k3 : A.c * (u * w' - w * u') = 0 := by grind
  have k4 : (A.a + l) * (u * w' - w * u') = 0 := by grind
  have z1 : A.a - l = 0 := by rcases GQ.mul_eq_zero k1 with e | e; exact e; exact absurd e hd
  have z4 : A.a + l = 0 := by rcases GQ.mul_eq_zero k4 with e | e; exact e; exact absurd e hd
  have z2 : A.b = 0 := by rcases GQ.mul_eq_zero k2 with e | e; exact e; exact absurd e hd
  have z3 : A.c = 0 := by rcases GQ.mul_eq_zero k3 with e | e; exact e; exact absurd e hd
  obtain ⟨a, b, c⟩ := A
  simp only [zero, CT.mk.injEq]; refine ⟨by grind, z2, z3⟩

theorem ne_zero_of_sq (A : CT) (h : A.sq ≠ 0) : A ≠ zero := by
  intro e; subst e; apply h; simp only [sq, zero]; grind

/-- **For `s ≠ 0`, two ports with the same eigenvalue are the same direction.** -/
theorem same_eigen_same (A : CT) (hs : A.sq ≠ 0) (l u w u' w' : GQ)
    (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w')) : Same u w u' w' :=
  Classical.byContradiction fun hd => ne_zero_of_sq A hs (same_eigen_zero A l u w u' w' h1 h2 hd)

/-- **Two ports when `s ≠ 0`.** One for `σ`, one for `−σ`; every port is one of them. -/
theorem two_ports (A : CT) (hs : A.sq ≠ 0) (σ : GQ) (hσ : σ * σ = A.sq)
    (u w : GQ) (hp : Port A u w) :
    ∃ l, (l = σ ∨ l = -σ) ∧ A.app u w = (l * u, l * w) := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w hp
  have hl2 := port_eigen_sq A u w l hp.1 hl
  have : (l - σ) * (l + σ) = 0 := by grind
  rcases GQ.mul_eq_zero this with e | e
  · exact ⟨l, Or.inl (by grind), hl⟩
  · exact ⟨l, Or.inr (by grind), hl⟩

/-- The two ports for `σ` and `−σ` are different directions. -/
theorem two_ports_distinct (A : CT) (σ : GQ) (hσ0 : σ ≠ 0) (u w u' w' : GQ)
    (hv : u ≠ 0 ∨ w ≠ 0) (h1 : A.app u w = (σ * u, σ * w))
    (h2 : A.app u' w' = (-σ * u', -σ * w')) (hv' : u' ≠ 0 ∨ w' ≠ 0) : ¬ Same u w u' w' := by
  intro hs
  simp only [Same] at hs
  -- `v' = κ v`, then `σ v' = −σ v'`.
  simp only [app, Prod.mk.injEq] at h1 h2
  rcases hv with hu | hw
  · have hk : u' = u' / u * u ∧ w' = u' / u * w := ⟨by grind, by grind⟩
    have : 2 * σ * u' = 0 ∧ 2 * σ * w' = 0 := by
      obtain ⟨k1, k2⟩ := hk
      constructor <;> grind
    rcases hv' with h | h
    · rcases GQ.mul_eq_zero this.1 with e | e
      · rcases GQ.mul_eq_zero e with e | e; grind; exact hσ0 e
      · exact h e
    · rcases GQ.mul_eq_zero this.2 with e | e
      · rcases GQ.mul_eq_zero e with e | e; grind; exact hσ0 e
      · exact h e
  · have hk : u' = w' / w * u ∧ w' = w' / w * w := ⟨by grind, by grind⟩
    have : 2 * σ * u' = 0 ∧ 2 * σ * w' = 0 := by
      obtain ⟨k1, k2⟩ := hk
      constructor <;> grind
    rcases hv' with h | h
    · rcases GQ.mul_eq_zero this.1 with e | e
      · rcases GQ.mul_eq_zero e with e | e; grind; exact hσ0 e
      · exact h e
    · rcases GQ.mul_eq_zero this.2 with e | e
      · rcases GQ.mul_eq_zero e with e | e; grind; exact hσ0 e
      · exact h e

/-- **One port when `s = 0`, `A ≠ 0`.** -/
theorem one_port (A : CT) (hA : A ≠ zero) (hs : A.sq = 0) (u w u' w' : GQ)
    (h1 : Port A u w) (h2 : Port A u' w') : Same u w u' w' := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w h1
  obtain ⟨l', hl'⟩ := eigen_of_port A u' w' h2
  have e1 := port_eigen_sq A u w l h1.1 hl
  have e2 := port_eigen_sq A u' w' l' h2.1 hl'
  rw [hs] at e1 e2
  have z1 : l = 0 := by rcases GQ.mul_eq_zero e1 with e | e <;> exact e
  have z2 : l' = 0 := by rcases GQ.mul_eq_zero e2 with e | e <;> exact e
  subst z1 z2
  exact Classical.byContradiction fun hd => hA (same_eigen_zero A 0 u w u' w' hl hl' hd)

theorem zero_all_ports (u w : GQ) : zero.fixPoly u w = 0 := by simp only [fixPoly, zero]; grind

/-- **Conjugation carries ports to ports.** -/
theorem conj_port (A : CT) (u w : GQ) (h : A.fixPoly u w = 0) :
    (conjCT A).fixPoly (conj u) (conj w) = 0 := by
  have e : (conjCT A).fixPoly (conj u) (conj w) = conj (A.fixPoly u w) := by
    simp only [fixPoly, conjCT]; ext <;> simp <;> grind
  rw [e, h]; ext <;> simp

/-- A rational number in `ℚ(i)`. -/
def rq (q : Rat) : GQ := ⟨q, 0⟩

/-- The real slice: rational entries. -/
def ofReal (A : ObeliskV6.Forms.Traceless.Traceless) : CT := ⟨rq A.a, rq A.b, rq A.c⟩

theorem conj_ofReal (A : ObeliskV6.Forms.Traceless.Traceless) : conjCT (ofReal A) = ofReal A := by
  simp only [conjCT, ofReal, rq, CT.mk.injEq, conj]; refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp

theorem sq_ofReal (A : ObeliskV6.Forms.Traceless.Traceless) : (ofReal A).sq = rq A.sq := by
  simp only [sq, ofReal, rq, ObeliskV6.Forms.Traceless.Traceless.sq]; ext <;> simp <;> grind

/-- **Real exterior: both ports are real.** With `σ` rational, `σ² = s > 0`, the two ports
`(b, σ − a)` and `(σ + a, c)`-type vectors for `±σ` have rational entries: each is fixed by
conjugation. -/
theorem real_exterior_ports_real (A : ObeliskV6.Forms.Traceless.Traceless) (σ : Rat)
    (hσ : σ * σ = A.sq) :
    (ofReal A).app (rq A.b) (rq σ - rq A.a) = (rq σ * rq A.b, rq σ * (rq σ - rq A.a)) ∧
      conj (rq A.b) = rq A.b ∧ conj (rq σ - rq A.a) = rq σ - rq A.a := by
  have := (eigen_vecs (ofReal A) (rq σ) (by rw [sq_ofReal]; simp only [rq]; ext <;> simp <;> grind)).1
  refine ⟨this, ?_, ?_⟩ <;> ext <;> simp [rq] <;> grind

theorem fixPoly_scale (A : CT) (k u w : GQ) :
    A.fixPoly (k * u) (k * w) = k * k * A.fixPoly u w := by
  simp only [fixPoly]; grind

/-- On a real vector the complex quadratic is the real one. -/
theorem fixPoly_real (A : ObeliskV6.Forms.Traceless.Traceless) (x y : GQ) (hx : x.im = 0)
    (hy : y.im = 0) :
    ((ofReal A).fixPoly x y).re = A.fixPoly x.re y.re := by
  simp [fixPoly, ofReal, rq, ObeliskV6.Forms.Traceless.Traceless.fixPoly, hx, hy]; grind

/-- A real vector that is a root of a real interior element is zero. -/
theorem real_root_zero (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0) (x y : GQ)
    (hx : x.im = 0) (hy : y.im = 0) (hf : (ofReal A).fixPoly x y = 0) : x = 0 ∧ y = 0 := by
  have e := fixPoly_real A x y hx hy
  rw [hf] at e
  obtain ⟨a, b⟩ := ObeliskV6.Forms.Traceless.interior_no_port A h x.re y.re (by rw [← e]; rfl)
  exact ⟨by ext <;> simp [a, hx], by ext <;> simp [b, hy]⟩

/-- **Real interior: conjugation exchanges the two ports.** A port `v` of a rational `A` with
`sq A < 0` is never the same direction as its conjugate, and `v̄` is again a port. -/
theorem real_interior_ports_swap (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
    (u w : GQ) (hp : Port (ofReal A) u w) :
    Port (ofReal A) (conj u) (conj w) ∧ ¬ Same u w (conj u) (conj w) := by
  have cz : ∀ z : GQ, conj z = 0 → z = 0 := by
    intro z e; have := congrArg conj e; rw [GQ.conj_conj] at this; rw [this]; ext <;> simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact Or.inl fun e => h1 (cz u e)
    · exact Or.inr fun e => h1 (cz w e)
  · have := conj_port (ofReal A) u w hp.2; rwa [conj_ofReal] at this
  · intro hs
    -- `v̄ = κ v`.
    obtain ⟨κ, hκ⟩ : ∃ κ : GQ, conj u = κ * u ∧ conj w = κ * w := by
      simp only [Same] at hs
      rcases hp.1 with hu | hw
      · exact ⟨conj u / u, by grind, by grind⟩
      · exact ⟨conj w / w, by grind, by grind⟩
    -- `p = v + v̄ = (1 + κ) v` is real and a root, so zero.
    have p0 := real_root_zero A h (u + conj u) (w + conj w) (by simp <;> grind) (by simp <;> grind)
      (by rw [hκ.1, hκ.2, show u + κ * u = (1 + κ) * u by grind,
        show w + κ * w = (1 + κ) * w by grind, fixPoly_scale, hp.2]; grind)
    -- `q = i(v − v̄) = i(1 − κ) v` is real and a root, so zero.
    have q0 := real_root_zero A h (I * (u - conj u)) (I * (w - conj w))
      (by simp [GQ.I] <;> grind) (by simp [GQ.I] <;> grind)
      (by rw [hκ.1, hκ.2, show I * (u - κ * u) = (I * (1 - κ)) * u by grind,
        show I * (w - κ * w) = (I * (1 - κ)) * w by grind, fixPoly_scale, hp.2]; grind)
    -- Then `2u = p − i q = 0` and `2w = 0`.
    have hI : I * I = -1 := GQ.I_sq
    have u0 : u = 0 := by
      have : 2 * u = (u + conj u) - I * (I * (u - conj u)) := by grind
      rw [p0.1, q0.1] at this
      grind
    have w0 : w = 0 := by
      have : 2 * w = (w + conj w) - I * (I * (w - conj w)) := by grind
      rw [p0.2, q0.2] at this
      grind
    rcases hp.1 with h1 | h1 <;> contradiction

/-- `J = XZ`. -/
def J : CT := ⟨0, -1, 1⟩

/-- **The ports of `J`** are `[1 : i]` and `[1 : −i]`, conjugate to each other. -/
theorem J_ports : Port J 1 I ∧ Port J 1 (-I) ∧ ¬ Same 1 I 1 (-I) ∧ conj I = -I := by
  have hI : I * I = -1 := GQ.I_sq
  refine ⟨⟨Or.inl (by decide), ?_⟩, ⟨Or.inl (by decide), ?_⟩, ?_, GQ.conj_I⟩
  · simp only [fixPoly, J]; grind
  · simp only [fixPoly, J]; grind
  · simp only [Same]; intro e
    have := congrArg GQ.im e; simp [GQ.I] at this <;> grind

/-! ## 2. The six ports of the three dualities -/

/-- `Y = iXZ = [[0, −i], [i, 0]]`. -/
def Y : CT := ⟨0, -I, I⟩
def Zc : CT := ⟨1, 0, 0⟩
def Xc : CT := ⟨0, 1, 1⟩

/-- `[P, Q]` over `ℚ(i)`. -/
def br (P Q : GQ × GQ) : GQ := P.1 * Q.2 - P.2 * Q.1

def crossC (P Q R S : GQ × GQ) : GQ := br P R * br Q S / (br P S * br Q R)

def pZero : GQ × GQ := (0, 1)
def pInf : GQ × GQ := (1, 0)
def pOne : GQ × GQ := (1, 1)
def pMinus : GQ × GQ := (-1, 1)
def pI : GQ × GQ := (I, 1)
def pMinusI : GQ × GQ := (-I, 1)

theorem Y_ports : Port Y I 1 ∧ Port Y (-I) 1 ∧ Port J I 1 ∧ Port J (-I) 1 := by
  have hI : I * I = -1 := GQ.I_sq
  refine ⟨⟨Or.inr (by decide), ?_⟩, ⟨Or.inr (by decide), ?_⟩, ⟨Or.inr (by decide), ?_⟩,
    ⟨Or.inr (by decide), ?_⟩⟩ <;> simp only [fixPoly, Y, J] <;> grind

theorem XZ_ports : Port Zc 0 1 ∧ Port Zc 1 0 ∧ Port Xc 1 1 ∧ Port Xc (-1) 1 := by
  refine ⟨⟨Or.inr (by decide), ?_⟩, ⟨Or.inl (by decide), ?_⟩, ⟨Or.inl (by decide), ?_⟩,
    ⟨Or.inr (by decide), ?_⟩⟩ <;> simp only [fixPoly, Zc, Xc] <;> grind

/-- **The octahedron.** The three pairs of ports are mutually harmonic. -/
theorem octahedron :
    crossC pZero pInf pOne pMinus = -1 ∧ crossC pZero pInf pI pMinusI = -1 ∧
      crossC pOne pMinus pI pMinusI = -1 := by
  have hI : I * I = -1 := GQ.I_sq
  have hIne : I ≠ 0 := by intro e; have := congrArg GQ.im e; simp [GQ.I] at this
  simp only [crossC, br, pZero, pInf, pOne, pMinus, pI, pMinusI]
  refine ⟨by grind, by grind, ?_⟩
  have h2 : (1 + I) * (-1 - I) ≠ 0 := by
    intro e; have := congrArg GQ.im e; simp [GQ.I] at this <;> grind
  grind

/-! ## 3. The shared-port theorem over the complex numbers -/

def SharesOne (A B : CT) : Prop :=
  (∃ u w, Port A u w ∧ Port B u w) ∧ ∃ u w, Port A u w ∧ ¬ B.fixPoly u w = 0

theorem comm_app (A B : CT) (u w : GQ) :
    (comm A B).app u w =
      ((A.app (B.app u w).1 (B.app u w).2).1 - (B.app (A.app u w).1 (A.app u w).2).1,
       (A.app (B.app u w).1 (B.app u w).2).2 - (B.app (A.app u w).1 (A.app u w).2).2) := by
  simp only [comm, app, Prod.mk.injEq]; constructor <;> grind

theorem comm_kills_common (A B : CT) (u w : GQ) (hA : Port A u w) (hB : Port B u w) :
    (comm A B).app u w = (0, 0) := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w hA
  obtain ⟨m, hm⟩ := eigen_of_port B u w hB
  rw [comm_app, hl, hm, app_smul, app_smul, hl, hm]
  simp only [Prod.mk.injEq]; constructor <;> grind

theorem kernel_sq_zero (N : CT) (u w : GQ) (hv : u ≠ 0 ∨ w ≠ 0)
    (h : N.app u w = (0, 0)) : N.sq = 0 := by
  simp only [app, Prod.mk.injEq] at h
  have e1 : N.sq * u = 0 := by simp only [sq]; grind
  have e2 : N.sq * w = 0 := by simp only [sq]; grind
  rcases hv with hu | hw
  · rcases GQ.mul_eq_zero e1 with e | e; exact e; exact absurd e hu
  · rcases GQ.mul_eq_zero e2 with e | e; exact e; exact absurd e hw

theorem kill_two (A : CT) (u w u' w' : GQ) (h1 : A.app u w = (0, 0))
    (h2 : A.app u' w' = (0, 0)) (hd : ¬ Same u w u' w') : A = zero :=
  same_eigen_zero A 0 u w u' w' (by rw [h1]; simp only [Prod.mk.injEq]; constructor <;> grind)
    (by rw [h2]; simp only [Prod.mk.injEq]; constructor <;> grind) hd

def kerVec (A : CT) : GQ × GQ := if A.a = 0 ∧ A.b = 0 then (0, 1) else (A.b, -A.a)

theorem kerVec_spec (A : CT) (hA : A ≠ zero) (h : A.sq = 0) :
    A.app (kerVec A).1 (kerVec A).2 = (0, 0) ∧ ((kerVec A).1 ≠ 0 ∨ (kerVec A).2 ≠ 0) := by
  obtain ⟨a, b, c⟩ := A
  simp only [sq] at h
  unfold kerVec
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [and_self, ite_true, app, Prod.mk.injEq]
    refine ⟨⟨by grind, by grind⟩, Or.inr (by decide)⟩
  · simp only [hab, ite_false, app, Prod.mk.injEq]
    refine ⟨⟨by grind, ?_⟩, ?_⟩
    · have : c * b - a * -a = a * a + b * c := by grind
      rw [this, h]
    refine Classical.byContradiction fun hn => hab ⟨?_, ?_⟩
    · exact Classical.byContradiction fun ha => hn (Or.inr (by intro e; apply ha; grind))
    · exact Classical.byContradiction fun hb => hn (Or.inl hb)

theorem tr_comm (A B : CT) : trMul A (comm A B) = 0 := by simp only [trMul, comm]; grind

theorem anticomm_app (A N : CT) (h : trMul A N = 0) (u w : GQ) :
    A.app (N.app u w).1 (N.app u w).2 = (-(N.app (A.app u w).1 (A.app u w).2).1,
      -(N.app (A.app u w).1 (A.app u w).2).2) := by
  simp only [trMul] at h
  simp only [app, Prod.mk.injEq]; constructor <;> grind

theorem commute_app (A B : CT) (h : comm A B = zero) (u w : GQ) :
    A.app (B.app u w).1 (B.app u w).2 = B.app (A.app u w).1 (A.app u w).2 := by
  have e := comm_app A B u w
  rw [h] at e
  simp only [app, zero, Prod.mk.injEq] at e ⊢
  constructor <;> grind

/-- **A second port**, with the second vector chosen among `(1, 0)`, `(0, 1)`. -/
theorem second_port (A : CT) (hA : A.sq ≠ 0) (u w : GQ) (hp : Port A u w) :
    ∃ u' w', Port A u' w' ∧ ¬ Same u w u' w' := by
  obtain ⟨l, hl⟩ := eigen_of_port A u w hp
  have hl2 := port_eigen_sq A u w l hp.1 hl
  have hl0 : l ≠ 0 := by intro e; apply hA; rw [← hl2, e]; grind
  -- A vector `e` off the line of `v`.
  obtain ⟨e1, e2, he⟩ : ∃ e1 e2 : GQ, ¬ Same u w e1 e2 := by
    by_cases hw : w = 0
    · have hu : u ≠ 0 := by rcases hp.1 with h | h; exact h; exact absurd hw h
      exact ⟨0, 1, by simp only [Same]; intro e; apply hu; grind⟩
    · exact ⟨1, 0, by simp only [Same]; intro e; apply hw; grind⟩
  let q : GQ × GQ := ((A.app e1 e2).1 - l * e1, (A.app e1 e2).2 - l * e2)
  have hq : A.app q.1 q.2 = (-l * q.1, -l * q.2) := by
    simp only [q, app, Prod.mk.injEq]
    have : A.a * A.a + A.b * A.c = l * l := by rw [hl2]; rfl
    constructor <;> grind
  have hq0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    refine Classical.byContradiction fun hn => ?_
    have a1 : q.1 = 0 := Classical.byContradiction fun h => hn (Or.inl h)
    have a2 : q.2 = 0 := Classical.byContradiction fun h => hn (Or.inr h)
    have he' : A.app e1 e2 = (l * e1, l * e2) := by
      simp only [q] at a1 a2; simp only [Prod.ext_iff]; constructor <;> grind
    exact ne_zero_of_sq A hA (same_eigen_zero A l u w e1 e2 hl he' he)
  exact ⟨q.1, q.2, port_of_eigen A q.1 q.2 (-l) hq0 hq,
    two_ports_distinct A l hl0 u w q.1 q.2 hp.1 hl (by rw [hq]) hq0⟩

theorem shares_one_forward (A B : CT) (hA : A.sq ≠ 0) (hs : SharesOne A B) :
    comm A B ≠ zero ∧ (comm A B).sq = 0 := by
  obtain ⟨⟨u, w, pA, pB⟩, ⟨u', w', qA, qB⟩⟩ := hs
  refine ⟨fun hc => ?_, kernel_sq_zero _ u w pA.1 (comm_kills_common A B u w pA pB)⟩
  obtain ⟨l, hl⟩ := eigen_of_port A u' w' qA
  have hBq := commute_app A B hc u' w'
  rw [hl, app_smul] at hBq
  by_cases hsame : Same u' w' (B.app u' w').1 (B.app u' w').2
  · exact qB ((same_app_iff B u' w').mp hsame)
  · exact ne_zero_of_sq A hA (same_eigen_zero A l u' w' _ _ hl hBq hsame)

theorem shares_one_backward (A B : CT) (hA : A.sq ≠ 0) (hc : comm A B ≠ zero)
    (hsq : (comm A B).sq = 0) : SharesOne A B := by
  obtain ⟨hk, hkn⟩ := kerVec_spec (comm A B) hc hsq
  let k := kerVec (comm A B)
  have keep : ∀ C : CT, trMul C (comm A B) = 0 → Port C k.1 k.2 := by
    intro C hC
    refine ⟨hkn, (same_app_iff C k.1 k.2).mp ?_⟩
    have h0 : (comm A B).app (C.app k.1 k.2).1 (C.app k.1 k.2).2 = (0, 0) := by
      have := anticomm_app C (comm A B) hC k.1 k.2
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

/-- **The shared-port theorem, verbatim over `ℂ`.** -/
theorem shares_one_iff (A B : CT) (hA : A.sq ≠ 0) :
    SharesOne A B ↔ comm A B ≠ zero ∧ (comm A B).sq = 0 :=
  ⟨shares_one_forward A B hA, fun ⟨h1, h2⟩ => shares_one_backward A B hA h1 h2⟩

theorem shared_port_kernel (A B : CT) (hA : A.sq ≠ 0) (hs : SharesOne A B)
    (u w : GQ) (pA : Port A u w) (pB : Port B u w) :
    (comm A B).app u w = (0, 0) ∧ Same u w (kerVec (comm A B)).1 (kerVec (comm A B)).2 := by
  obtain ⟨hc, hsq⟩ := shares_one_forward A B hA hs
  have h0 := comm_kills_common A B u w pA pB
  obtain ⟨hk, -⟩ := kerVec_spec (comm A B) hc hsq
  exact ⟨h0, Classical.byContradiction fun hn => hc (kill_two _ _ _ _ _ h0 hk hn)⟩

end ObeliskV6.Forms.ComplexChange
