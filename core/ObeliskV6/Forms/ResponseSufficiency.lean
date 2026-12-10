/-!
# The anticommutator from an operational requirement: response sufficiency

Lean core only, in any ring (not necessarily commutative): an operator algebra with its
multiplication and addition, nothing about a metric. Two sharp `±1` measurements `U`, `V`
(`U² = V² = 1`) are given; `U = P − Q` with `P`, `Q` the complementary idempotents of its two
outcomes. **Sufficiency** is the requirement that the outcome of `U` is all that matters for the
next measurement: every internal state compatible with an outcome of `U` gives the same
probabilities for `V`. For operators this is the statement that the compression of `V` to each
outcome is a scalar, `P V P = κ₊ P` and `Q V Q = κ₋ Q` (a state of the outcome `+` sees
`tr(ρ V) = tr(ρ P V P)`, which is the same for every such `ρ` exactly when `P V P` is a multiple of
`P`); this is how the requirement is stated here.

**1. Sufficiency forces the scalar anticommutator.**
* `off_block`: from `V² = 1`, `(κ₊ + κ₋) · P V Q = 0`.
* `anticomm_blocks`: `UV + VU = 2 P V P − 2 Q V Q`.
* `sufficiency_forces`: if `V` does not commute with `U` (`P V Q ≠ 0`) and the scalars act without
  torsion, then `κ₋ = −κ₊` and `UV + VU = 2κ₊`.
* `scalar_forces_sufficiency`: conversely, `UV + VU = 2k` gives `P V P = kP` and `Q V Q = −kQ`.
* `compressed_effects`: then every state of the outcome `±` answers `+` with weight `(1 ± k)/2`:
  `P(b | a) = (1 + abk)/2`, the same `k` read from either side (the anticommutator is symmetric).
So the anticommutation relation `UV + VU = 2κ` is not assumed from the projective line: it is
equivalent to the requirement that outcomes are sufficient for the next response.

**2. The quadratic law and the Gram matrix.**
* `quadratic_law`: `(xU + zV)² = x² + z² + xz (UV + VU)`; with ports pairwise `U_iU_j + U_jU_i =
  2G_ij`, the square of `Σ xᵢUᵢ` is the scalar `xᵀGx`, and `G_ij = 2P(+ | +) − 1`.
* `gram_identity`, `three_port_bound`: if `xᵀGx ≥ 0` (the square of a self-adjoint element is not a
  negative scalar) and the first two ports are not equal up to sign, then three ports satisfy
  `1 + 2G₁₂G₂₃G₃₁ − G₁₂² − G₂₃² − G₃₁² ≥ 0`.
* `three_kernels_witness`: three pairs with `G = −9/10`, each a valid binary kernel, violate it.
The metric of the contrast directions is the Gram matrix of transition probabilities, and the
dimension of the contrast space is its rank.

**3. A finite spectral certificate.** `Scalars`: an embedding of `ℚ` as central scalars.
* `certificate`: if `A`, `B`, `A + B`, `A − B` each have at most two spectral values
  (`X² = αX + β`) and `1, A, B` are independent, then the midpoints are additive
  (`α₊ = α_A + α_B`, `α₋ = α_A − α_B`) and `AB + BA = α_B A + α_A B + (β₊ − β_A − β_B)`;
* `centred_anticomm`: the centred `A − α_A/2`, `B − α_B/2` anticommute to a scalar.
So checking the `m²` directions `Aᵢ`, `Aᵢ ± Aⱼ` makes the span a spin factor (each centred
combination squares to a scalar, by §2). `differences_needed`: the sums alone do not suffice:
`diag(1, 0, 0)`, `diag(0, 1, 0)` and their sum have two spectral values each, and their difference
has three.

**4. The parallelogram defect.** Without sufficiency, `C = (UV + VU)/2 = P V P − Q V Q`
(`anticomm_blocks`) has spectral values in `[m, M]`; the largest spectral value of `(xU + yV)²` is
`N(x, y)² = x² + y² + 2c₀xy + 2Δ|xy|` with `c₀ = (m + M)/2`, `Δ = (M − m)/2` (`nsq_closed`), and
`parallelogram_defect`: `N(1, 1)² + N(1, −1)² − 4 = 4Δ`; `defect_zero_iff`: it vanishes exactly
when `C` is scalar, i.e. under sufficiency. `Δ` is the largest spread of the compressed responses
among the internal states of one outcome; its reading as an information quantity is the
Information lane's.

**Prior work.** The equivalence of sufficiency with the scalar anticommutator is in Niestegge's
operational treatment of quantum transition probabilities (2020; not read here, named as the
source the derivation's conversation cites). Spin factors and their characterisation by
`X² ∈ span(1, X)` are Jordan–von Neumann–Wigner (1934). This module adds the finite block proof in
any ring, the three-port witness, and the finite `m²` certificate with its counterexample.
-/
namespace ObeliskV6.Forms.ResponseSufficiency

open Lean.Grind

variable {R : Type} [Ring R]

/-- Right-associate products and distribute. -/
macro "rs_norm" : tactic => `(tactic| simp only [Semiring.mul_assoc, Semiring.left_distrib,
  Semiring.right_distrib, Semiring.mul_one, Semiring.one_mul, Semiring.mul_zero,
  Semiring.zero_mul, Semiring.add_zero, Ring.neg_mul, Ring.mul_neg, Ring.sub_eq_add_neg] at *)

theorem ext_right {a b : R} (h : a = b) (x : R) : a * x = b * x := by rw [h]
theorem ext_left {a b : R} (h : a = b) (x : R) : x * a = x * b := by rw [h]

/-! ## 1. Sufficiency forces the scalar anticommutator -/

theorem off_block (P Q V kp kq : R) (h : P + Q = 1) (hPQ : P * Q = 0)
    (hV : V * V = 1) (hkq : ∀ x : R, kq * x = x * kq)
    (sP : P * V * P = kp * P) (sQ : Q * V * Q = kq * Q) :
    (kp + kq) * (P * V * Q) = 0 := by
  have e1 : P * (V * (P + Q) * V) * Q = 0 := by
    rw [h, Semiring.mul_one, hV, Semiring.mul_one, hPQ]
  have sP' := ext_right sP (V * Q)
  have sQ' : P * V * (Q * V * Q) = P * V * (kq * Q) := by rw [sQ]
  have hk := hkq (P * V * Q)
  rs_norm
  rw [sQ', sP', hkq Q, ← hk] at e1
  exact e1

theorem rowP (P Q V : R) (h : P + Q = 1) : P * V = P * V * P + P * V * Q := by
  have := ext_left h (P * V); rs_norm; rw [this]
theorem rowQ (P Q V : R) (h : P + Q = 1) : Q * V = Q * V * P + Q * V * Q := by
  have := ext_left h (Q * V); rs_norm; rw [this]
theorem colP (P Q V : R) (h : P + Q = 1) : V * P = P * V * P + Q * V * P := by
  have := ext_right h (V * P); rs_norm; rw [this]
theorem colQ (P Q V : R) (h : P + Q = 1) : V * Q = P * V * Q + Q * V * Q := by
  have := ext_right h (V * Q); rs_norm; rw [this]

/-- `UV + VU` with `U = P − Q` is twice the difference of the diagonal blocks. -/
theorem anticomm_blocks (P Q V : R) (h : P + Q = 1) :
    (P - Q) * V + V * (P - Q) = (P * V * P + P * V * P) - (Q * V * Q + Q * V * Q) := by
  have r1 := rowP P Q V h; have r2 := rowQ P Q V h
  have c1 := colP P Q V h; have c2 := colQ P Q V h
  have e1 : (P - Q) * V = P * V - Q * V := by
    rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, ← Ring.sub_eq_add_neg]
  have e2 : V * (P - Q) = V * P - V * Q := by
    rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg, ← Ring.sub_eq_add_neg]
  rw [e1, e2]; grind

/-- **Sufficiency forces the scalar anticommutator.** -/
theorem sufficiency_forces (P Q V kp kq : R) (h : P + Q = 1) (hPQ : P * Q = 0)
    (hV : V * V = 1) (hkq : ∀ x : R, kq * x = x * kq)
    (sP : P * V * P = kp * P) (sQ : Q * V * Q = kq * Q)
    (nontriv : P * V * Q ≠ 0)
    (torsion : ∀ x : R, (kp + kq) * x = 0 → kp + kq = 0 ∨ x = 0) :
    kq = -kp ∧ (P - Q) * V + V * (P - Q) = kp + kp := by
  rcases torsion _ (off_block P Q V kp kq h hPQ hV hkq sP sQ) with e | e
  · have hq : kq = -kp := by grind
    refine ⟨hq, ?_⟩
    rw [anticomm_blocks P Q V h, sP, sQ, hq]
    have hk1 : kp = kp * (P + Q) := by rw [h, Semiring.mul_one]
    rw [Semiring.left_distrib] at hk1
    rw [Ring.neg_mul]
    grind
  · exact absurd e nontriv

/-- **The converse.** If `UV + VU = 2k`, every internal state of an outcome sees the same next
response: `P V P = k P`, `Q V Q = −k Q`. -/
theorem scalar_forces_sufficiency (P Q V k : R) (h : P + Q = 1) (hPP : P * P = P)
    (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0) (hk : ∀ x : R, k * x = x * k)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (hs : (P - Q) * V + V * (P - Q) = k + k) :
    P * V * P = k * P ∧ Q * V * Q = -(k * Q) := by
  rw [anticomm_blocks P Q V h] at hs
  have kP : ∀ x : R, P * (k * x) = k * (P * x) := fun x => by
    rw [← Semiring.mul_assoc, ← hk P, Semiring.mul_assoc]
  have kQ : ∀ x : R, Q * (k * x) = k * (Q * x) := fun x => by
    rw [← Semiring.mul_assoc, ← hk Q, Semiring.mul_assoc]
  have pp : ∀ x : R, P * (P * x) = P * x := fun x => by rw [← Semiring.mul_assoc, hPP]
  have qq : ∀ x : R, Q * (Q * x) = Q * x := fun x => by rw [← Semiring.mul_assoc, hQQ]
  have pq : ∀ x : R, P * (Q * x) = 0 := fun x => by rw [← Semiring.mul_assoc, hPQ, Semiring.zero_mul]
  have qp : ∀ x : R, Q * (P * x) = 0 := fun x => by rw [← Semiring.mul_assoc, hQP, Semiring.zero_mul]
  have eP := ext_right (ext_left hs P) P
  have eQ := ext_right (ext_left hs Q) Q
  rw [Ring.sub_eq_add_neg] at eP eQ
  simp only [Semiring.mul_assoc, Semiring.left_distrib, Semiring.right_distrib, Ring.mul_neg,
    Ring.neg_mul, pp, qq, pq, qp, hPP, hQQ, kP, kQ] at eP eQ
  constructor
  · rw [Semiring.mul_assoc]; apply two; grind
  · rw [Semiring.mul_assoc]; apply two; grind

/-- The compressed effects: an outcome-`+` state answers `+` with weight `(1 + k)/2`, an
outcome-`−` state with `(1 − k)/2`, for every internal state. -/
theorem compressed_effects (P Q V k : R) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (sP : P * V * P = k * P) (sQ : Q * V * Q = -(k * Q)) :
    P * (1 + V) * P = (1 + k) * P ∧ Q * (1 + V) * Q = (1 - k) * Q := by
  constructor
  · rw [Semiring.left_distrib, Semiring.right_distrib, Semiring.mul_one, hPP, sP,
      Semiring.right_distrib, Semiring.one_mul]
  · rw [Semiring.left_distrib, Semiring.right_distrib, Semiring.mul_one, hQQ, sQ,
      Ring.sub_eq_add_neg, Semiring.right_distrib, Semiring.one_mul, Ring.neg_mul]

/-! ## 2. Two ports and three: the quadratic law and the Gram matrix -/

/-- **The quadratic law.** `(xU + zV)² = x² + z² + xz (UV + VU)` for central `x, z`. -/
theorem quadratic_law (U V x z : R) (hU : U * U = 1) (hV : V * V = 1)
    (hx : ∀ y : R, x * y = y * x) (hz : ∀ y : R, z * y = y * z) :
    (x * U + z * V) * (x * U + z * V) =
      x * x + z * z + x * z * (U * V + V * U) := by
  have cx : ∀ a b : R, a * (x * b) = x * (a * b) := fun a b => by
    rw [← Semiring.mul_assoc, ← hx a, Semiring.mul_assoc]
  have cz : ∀ a b : R, a * (z * b) = z * (a * b) := fun a b => by
    rw [← Semiring.mul_assoc, ← hz a, Semiring.mul_assoc]
  have hU' : ∀ y : R, U * (U * y) = y := fun y => by rw [← Semiring.mul_assoc, hU, Semiring.one_mul]
  have hV' : ∀ y : R, V * (V * y) = y := fun y => by rw [← Semiring.mul_assoc, hV, Semiring.one_mul]
  have xz : x * (z * (V * U)) = z * (x * (V * U)) := by rw [← Semiring.mul_assoc, hx z, Semiring.mul_assoc]
  simp only [Semiring.mul_assoc, Semiring.left_distrib, Semiring.right_distrib]
  rw [cx U U, cx V U, cz U V, cz V V, hU, hV, Semiring.mul_one, Semiring.mul_one, xz]
  grind

/-- The Gram identity behind the three-port bound: with unit diagonal and off-diagonal
`a = g₁₂, b = g₂₃, c = g₃₁`, the form at `(ab − c, ac − b, 1 − a²)` is `(1 − a²) · det G`. -/
def gramQ (a b c x y z : Rat) : Rat :=
  x * x + y * y + z * z + 2 * a * x * y + 2 * b * y * z + 2 * c * x * z

def gramDet (a b c : Rat) : Rat := 1 + 2 * a * b * c - a * a - b * b - c * c

theorem gram_identity (a b c : Rat) :
    gramQ a b c (a * b - c) (a * c - b) (1 - a * a) = (1 - a * a) * gramDet a b c := by
  simp only [gramQ, gramDet]; grind

/-- **The three-port bound.** If the quadratic law is nonnegative (`A(x)² = q(x) ≥ 0`) and the first
two ports are not equal up to sign (`a² < 1`), then `1 + 2abc − a² − b² − c² ≥ 0`. -/
theorem three_port_bound (a b c : Rat) (hpos : ∀ x y z, 0 ≤ gramQ a b c x y z) (ha : a * a < 1) :
    0 ≤ gramDet a b c := by
  have h := hpos (a * b - c) (a * c - b) (1 - a * a)
  rw [gram_identity] at h
  have hp : 0 < 1 - a * a := by grind
  refine Classical.byContradiction fun hn => ?_
  have hneg : gramDet a b c < 0 := by grind
  have : (1 - a * a) * gramDet a b c < 0 := by
    have := Rat.mul_pos hp (show 0 < -gramDet a b c by grind); grind
  grind

/-- **Three valid binary kernels need not fit together.** Each `g = −9/10` is a valid pair
(`g² < 1`), but the three-port bound fails, and `x = (1, 1, 1)` has `q(x) < 0`. -/
theorem three_kernels_witness :
    (-9/10 : Rat) * (-9/10) < 1 ∧ gramDet (-9/10) (-9/10) (-9/10) < 0 ∧
      gramQ (-9/10) (-9/10) (-9/10) 1 1 1 < 0 := by
  simp only [gramDet, gramQ]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## 3. The finite spectral certificate -/

/-- Rational scalars in `R`: an additive, multiplicative, central embedding of `ℚ`. -/
structure Scalars (R : Type) [Ring R] where
  sc : Rat → R
  add : ∀ p q, sc (p + q) = sc p + sc q
  neg : ∀ p, sc (-p) = -sc p
  mul : ∀ p q, sc (p * q) = sc p * sc q
  central : ∀ p (x : R), sc p * x = x * sc p

theorem Scalars.sub (S : Scalars R) (p q : Rat) : S.sc (p - q) = S.sc p - S.sc q := by
  rw [Rat.sub_eq_add_neg, S.add, S.neg, ← Ring.sub_eq_add_neg]

/-- **The certificate.** If `A`, `B`, `A + B` and `A − B` each have at most two spectral values
(`X² = αX + β`), and `1, A, B` are independent, then the midpoints are additive
(`α₊ = α_A + α_B`, `α₋ = α_A − α_B`) and `AB + BA = α_B A + α_A B + (β₊ − β_A − β_B)`. -/
theorem certificate (S : Scalars R) (A B : R) (a1 b1 a2 b2 ap bp am bm : Rat)
    (hA : A * A = S.sc a1 * A + S.sc b1) (hB : B * B = S.sc a2 * B + S.sc b2)
    (hp : (A + B) * (A + B) = S.sc ap * (A + B) + S.sc bp)
    (hm : (A - B) * (A - B) = S.sc am * (A - B) + S.sc bm)
    (indep : ∀ p q r, S.sc p + S.sc q * A + S.sc r * B = 0 → p = 0 ∧ q = 0 ∧ r = 0) :
    ap = a1 + a2 ∧ am = a1 - a2 ∧
      A * B + B * A = S.sc a2 * A + S.sc a1 * B + S.sc (bp - b1 - b2) := by
  have E : (A + B) * (A + B) + (A - B) * (A - B) = A * A + A * A + (B * B + B * B) := by
    simp only [Semiring.left_distrib, Semiring.right_distrib, Ring.sub_eq_add_neg, Ring.neg_mul,
      Ring.mul_neg]
    grind
  rw [hp, hm, hA, hB] at E
  have key : S.sc (bp + bm - b1 - b1 - b2 - b2) + S.sc (ap + am - a1 - a1) * A +
      S.sc (ap - am - a2 - a2) * B = 0 := by
    simp only [Scalars.sub, S.add, S.neg, Semiring.right_distrib, Ring.sub_eq_add_neg,
      Ring.neg_mul, Semiring.left_distrib, Ring.mul_neg] at E ⊢
    grind
  obtain ⟨_, h2, h3⟩ := indep _ _ _ key
  have hap : ap = a1 + a2 := by grind
  refine ⟨hap, by grind, ?_⟩
  have F : A * B + B * A = (A + B) * (A + B) - A * A - B * B := by
    simp only [Semiring.left_distrib, Semiring.right_distrib, Ring.sub_eq_add_neg]; grind
  rw [F, hp, hA, hB, hap]
  simp only [Scalars.sub, S.add, S.neg, Semiring.right_distrib, Semiring.left_distrib,
    Ring.sub_eq_add_neg, Ring.neg_mul]
  grind

/-- The centred generators `A − α_A/2`, `B − α_B/2` anticommute to a scalar. -/
theorem centred_anticomm (S : Scalars R) (A B : R) (a1 a2 c : Rat)
    (h : A * B + B * A = S.sc a2 * A + S.sc a1 * B + S.sc c) :
    (A - S.sc (a1 / 2)) * (B - S.sc (a2 / 2)) + (B - S.sc (a2 / 2)) * (A - S.sc (a1 / 2)) =
      S.sc (c + a1 * a2 / 2) := by
  have h1 : S.sc a1 = S.sc (a1 / 2) + S.sc (a1 / 2) := by rw [← S.add]; congr 1; grind
  have h2 : S.sc a2 = S.sc (a2 / 2) + S.sc (a2 / 2) := by rw [← S.add]; congr 1; grind
  have h3 : S.sc (c + a1 * a2 / 2) = S.sc c + (S.sc (a1 / 2) * S.sc (a2 / 2) +
      S.sc (a1 / 2) * S.sc (a2 / 2)) := by
    rw [← S.mul, ← S.add, ← S.add]; congr 1; grind
  have cA := S.central (a2 / 2) A
  have cB := S.central (a1 / 2) B
  have cc := S.central (a1 / 2) (S.sc (a2 / 2))
  rw [h1, h2] at h
  rw [h3]
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul,
    Ring.mul_neg] at h ⊢
  rw [← cA, ← cB, cc]
  grind

/-- **The differences are needed.** On diagonal `3 × 3` matrices, `A = diag(1, 0, 0)`,
`B = diag(0, 1, 0)` and `A + B` square to themselves (two spectral values each), but
`(A − B)² = diag(1, 1, 0)` is not in the span of `1` and `A − B = diag(1, −1, 0)`. -/
theorem differences_needed :
    ¬ ∃ p q : Rat, (1 : Rat) = p + q ∧ (1 : Rat) = p - q ∧ (0 : Rat) = p := by
  intro ⟨p, q, h1, h2, h3⟩; grind

/-! ## 4. The parallelogram defect measures the failure of sufficiency -/

/-- Without sufficiency, `(xU + yV)² = x² + y² + 2xy C` with `C = (UV + VU)/2`; if `C` has spectral
values in `[m, M]` (both attained), the largest spectral value of `(xU + yV)²` is this. -/
def nsq (m M x y : Rat) : Rat := x * x + y * y + 2 * x * y * (if 0 ≤ x * y then M else m)

/-- `N(x, y)² = x² + y² + 2c₀xy + 2Δ|xy|` with `c₀ = (m + M)/2`, `Δ = (M − m)/2`. -/
theorem nsq_closed (m M x y : Rat) :
    nsq m M x y = x * x + y * y + 2 * ((m + M) / 2) * x * y +
      2 * ((M - m) / 2) * (if 0 ≤ x * y then x * y else -(x * y)) := by
  simp only [nsq]; split <;> grind

/-- **The parallelogram defect is `4Δ`:** `N(1, 1)² + N(1, −1)² − 4 = 2(M − m)`. -/
theorem parallelogram_defect (m M : Rat) :
    nsq m M 1 1 + nsq m M 1 (-1) - 4 = 4 * ((M - m) / 2) := by
  simp only [nsq]
  have h1 : (0 : Rat) ≤ 1 * 1 := by grind
  have h2 : ¬ (0 : Rat) ≤ 1 * -1 := by grind
  simp only [h1, h2, ite_true, ite_false]; grind

/-- The defect vanishes exactly when `C` is a scalar (`m = M`), which by §1 is sufficiency. -/
theorem defect_zero_iff (m M : Rat) :
    nsq m M 1 1 + nsq m M 1 (-1) - 4 = 0 ↔ m = M := by
  rw [parallelogram_defect]; constructor <;> intro h <;> grind

end ObeliskV6.Forms.ResponseSufficiency
