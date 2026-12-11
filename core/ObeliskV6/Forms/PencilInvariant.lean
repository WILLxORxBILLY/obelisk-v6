/-!
# The gate-pencil invariant `𝓘(A, B) = tr([A, B]²) / (2 det(B − A))`

Lean core only. Sections 1–2 hold over any field of characteristic `0` (`Lean.Grind.Field`); the
three-state path is over `ℚ`. Source: the BM-012 package (`PENCIL-INVARIANT-THEOREM.md`); the
mathematics is restated here in this repository's words.

**1. Invariances.** For `2 × 2` matrices with `det(B − A) ≠ 0`:
* `inv_conj`: simultaneous similarity `P A P⁻¹, P B P⁻¹` (`P⁻¹ = adj P / det P`);
* `inv_tp`: simultaneous transposition;
* `inv_pencil`: any two distinct gates `A_s = A + s(B − A)`, `B_t = A + t(B − A)` of the same affine
  pencil (`[A_s, B_t] = (t − s)[A, B]`, `det(B_t − A_s) = (t − s)² det(B − A)`);
* `inv_lazy`: lazification `A ↦ (1 − l)I + lA` multiplies `𝓘` by `l²`: a change of clock is not an
  invariance;
* `inv_free`: for contrasts `A = C₀⁻¹C_A`, `B = C₀⁻¹C_B`,
  `𝓘 = −det N / (det(C₀)² det(C_B − C_A))` with `N = C_A adj(C₀) C_B − C_B adj(C₀) C_A`: a statistic of
  the measured contrasts, independent of the contrast-row basis and of the readout coordinates.

**2. The overlap identity.** `rank_one_overlap`: for rank-one `R₀, R₁` with traces `β, α` and
`k = tr(R₀R₁)`, `det(R₁ − R₀) = k − αβ` and `tr([R₀, R₁]²) = 2k(k − αβ)`. `inv_overlap`: for the
endpoint defects `R_i = I − A − t_i(B − A)` of rank one, `𝓘(A, B) = tr(R₀R₁)`.
`normal_form_unique`: with `R₀ = diag(β, 0)` the second endpoint is `[[k/β, x], [y, α − k/β]]` with
`xy` fixed by the invariants, and a diagonal change of basis carries any two such pairs onto each
other: `α, β, k` fix the endpoint pair up to simultaneous similarity.

**3. The reversible three-state path.** `T p q ρ s z`: the path `1 ↔ 3 ↔ 2` with stationary weights
`(p, q, ρ)`, `p + q + ρ = 1`, middle escape `s` and gate `z`. `path_identities`:
`δ₂(V − U) = −N d²` and `tr([U, V]²) = −2N s² d²` (`N = ρ/(pq)`, `d = z_A − z_B`, `δ₂` the sum of the
`2 × 2` principal minors); `path_invariant`: `tr([U, V]²) / (2δ₂(V − U)) = s²`, independently of the
stationary weights and of the gates. (The three-state quantities are those of the quotient action on
functions modulo constants: `U1 = V1 = 1` gives `(V − U)1 = 0` and `[U, V]1 = 0`, so `δ₂(V − U)` is the
quotient's determinant and `tr([U, V]²)` its trace of the squared commutator; this reading is the
package's, stated here and not formalised.)

**4. Not universal.** `not_universal`: two positive symmetric stochastic matrices with the uniform
stationary law have `𝓘 = 81/25 > 1`. So `𝓘 ≤ 1` holds in the constant-holding path class, not for all
three-state pairs.

**5. The invariant-one family (BM-014).** `weights`: from endpoint traces `α, β > 1` the weights
`ρ = (1 + 1/(α − 1) + 1/(β − 1))⁻¹`, `p = ρ/(α − 1)`, `q = ρ/(β − 1)` are positive and sum to `1`;
`family_invariant_one`: the reversible path with zero holding at the hub (`s = 1`), those weights and
gates `z_A = −t₀/(t₁ − t₀)`, `z_B = (1 − t₀)/(t₁ − t₀)` has `𝓘 = 1`, for every `α, β > 1` and pencil
roots `t₀ < t₁`. The BM-014 package proves, from named computer-assisted certificates
(`ONSET-PERSISTENCE-PROOF.md`: the onset LPs' unique optimal directions, the outward interval
inversion of the Jacobian of `(F, G, H)`, the strict local certificates, and BM-011's
classification), that at the design `a = 3/4`, `b = 4/(3√3)`, visibility `½`, on an interval
`μ_c ≤ μ < μ_c + η` after composition becomes active (`μ_c = d₃/e₂ ≈ 0.47744`), every global
minimiser lies in this family; that global statement is cited, not proved here, and what is proved
is that every member of the family has `𝓘 = 1`.

**Not proved here.** The full constructive recognition theorem (the explicit stationary weights
`π = (v/H, u/H, uv/H)` and gates from `α, β, s` and the pencil roots, with the diagonal
inequalities); the reduction of an arbitrary rank-one endpoint to `diag(β, 0)`; and the rigidity
transition at `a_c ≈ 0.748238826`, which is computer-assisted and belongs to the Dynamics lane
(`BoundaryMemory`, `CommonMemory`).

**Prior work.** `tr([A, B]²)` and `det(B − A)` are classical invariants of a pair of `2 × 2`
matrices (Fricke; the trace coordinates of pairs); the normalisation by the gate separation and its
stochastic reading (`𝓘 = s²`) are the BM-012 package's.
-/
namespace ObeliskV6.Forms.PencilInvariant

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

structure M (K : Type) where
  a : K
  b : K
  c : K
  d : K

def mul (A B : M K) : M K :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def sub (A B : M K) : M K := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩
def tr (A : M K) : K := A.a + A.d
def det (A : M K) : K := A.a * A.d - A.b * A.c
def comm (A B : M K) : M K := sub (mul A B) (mul B A)
def tp (A : M K) : M K := ⟨A.a, A.c, A.b, A.d⟩
def adj (A : M K) : M K := ⟨A.d, -A.b, -A.c, A.a⟩
def smul (k : K) (A : M K) : M K := ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩
def one : M K := ⟨1, 0, 0, 1⟩
def add (A B : M K) : M K := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩

/-- `𝓘(A, B) = tr([A, B]²) / (2 det(B − A))`. -/
def inv (A B : M K) : K := tr (mul (comm A B) (comm A B)) / (2 * det (sub B A))

/-- Conjugation `P A P⁻¹`, with `P⁻¹ = adj P / det P`. -/
def conj (P A : M K) : M K := smul (1 / det P) (mul (mul P A) (adj P))

/-! ## 1. Invariances -/

theorem num_conj (P A B : M K) (hP : det P ≠ 0) :
    tr (mul (comm (conj P A) (conj P B)) (comm (conj P A) (conj P B))) =
      tr (mul (comm A B) (comm A B)) := by
  obtain ⟨p, q, r, s⟩ := P; obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [det] at hP
  simp only [tr, mul, comm, sub, conj, smul, adj, det]
  grind

theorem den_conj (P A B : M K) (hP : det P ≠ 0) :
    det (sub (conj P B) (conj P A)) = det (sub B A) := by
  obtain ⟨p, q, r, s⟩ := P; obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [det] at hP
  simp only [sub, conj, smul, mul, adj, det]
  grind

/-- **Similarity.** -/
theorem inv_conj (P A B : M K) (hP : det P ≠ 0) : inv (conj P A) (conj P B) = inv A B := by
  simp only [inv]; rw [num_conj P A B hP, den_conj P A B hP]

/-- **Transposition.** -/
theorem inv_tp (A B : M K) : inv (tp A) (tp B) = inv A B := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [inv, tr, mul, comm, sub, tp, det]
  congr 1 <;> grind

/-- Points of the affine pencil through `A` and `B`. -/
def pen (A B : M K) (s : K) : M K := add A (smul s (sub B A))

theorem tr_sq_smul (k : K) (C : M K) : tr (mul (smul k C) (smul k C)) = k * k * tr (mul C C) := by
  obtain ⟨a, b, c, d⟩ := C; simp only [tr, mul, smul]; grind

theorem det_smul (k : K) (C : M K) : det (smul k C) = k * k * det C := by
  obtain ⟨a, b, c, d⟩ := C; simp only [det, smul]; grind

theorem two_ne : (2 : K) ≠ 0 := by
  intro h; have := Lean.Grind.IsCharP.ofNat_eq_zero_iff (α := K) 0 2; simp at this; exact this h

theorem ratio (k N D : K) (hk : k ≠ 0) : (k * N) / (2 * (k * D)) = N / (2 * D) := by
  have := two_ne (K := K)
  by_cases hD : D = 0
  · rw [hD]; grind
  · grind

theorem pen_comm (A B : M K) (s t : K) : comm (pen A B s) (pen A B t) = smul (t - s) (comm A B) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [comm, sub, mul, pen, add, smul, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem pen_sub (A B : M K) (s t : K) : sub (pen A B t) (pen A B s) = smul (t - s) (sub B A) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [sub, pen, add, smul, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The pencil.** `[A_s, B_t] = (t − s)[A, B]` and `det(B_t − A_s) = (t − s)² det(B − A)`, so any
two distinct gates on the line give the same `𝓘`. -/
theorem inv_pencil (A B : M K) (s t : K) (hst : s ≠ t) :
    inv (pen A B s) (pen A B t) = inv A B := by
  have hts : t - s ≠ 0 := by intro z; apply hst; grind
  simp only [inv]
  rw [pen_comm, tr_sq_smul, pen_sub, det_smul]
  have : (t - s) * (t - s) ≠ 0 := by intro z; apply hts; grind
  rw [show 2 * ((t - s) * (t - s) * det (sub B A)) = 2 * ((t - s) * (t - s) * det (sub B A)) from rfl]
  exact ratio _ _ _ this

/-- **Lazification** `A ↦ (1 − l) I + l A` multiplies `𝓘` by `l²`: a change of clock is not an
invariance. -/
theorem inv_lazy (A B : M K) (l : K) (hl : l ≠ 0) :
    inv (add (smul (1 - l) one) (smul l A)) (add (smul (1 - l) one) (smul l B)) = l * l * inv A B := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [inv, tr, mul, comm, sub, add, smul, one, det]
  by_cases hd : (e - a) * (h - d) - (f - b) * (g - c) = 0
  · have : ((1 - l) * 1 + l * e - ((1 - l) * 1 + l * a)) * ((1 - l) * 1 + l * h - ((1 - l) * 1 + l * d)) -
        ((1 - l) * 0 + l * f - ((1 - l) * 0 + l * b)) * ((1 - l) * 0 + l * g - ((1 - l) * 0 + l * c)) = 0 := by
      grind
    rw [this, hd]; grind
  · grind

theorem tr_comm_sq (A B : M K) : tr (mul (comm A B) (comm A B)) = -(2 * det (comm A B)) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [tr, mul, comm, sub, det]; grind

theorem det_mul (A B : M K) : det (mul A B) = det A * det B := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [det, mul]; grind

theorem det_adj (A : M K) : det (adj A) = det A := by
  obtain ⟨a, b, c, d⟩ := A; simp only [det, adj]; grind

/-- **Inverse-free form.** For contrasts `C₀` (invertible), `C_A`, `C_B` with `A = C₀⁻¹C_A`,
`B = C₀⁻¹C_B`: `𝓘 = −det N / (det(C₀)² det(C_B − C_A))`, `N = C_A adj(C₀) C_B − C_B adj(C₀) C_A`. -/
theorem inv_free (C0 CA CB : M K) (h0 : det C0 ≠ 0) :
    inv (smul (1 / det C0) (mul (adj C0) CA)) (smul (1 / det C0) (mul (adj C0) CB)) =
      -det (sub (mul (mul CA (adj C0)) CB) (mul (mul CB (adj C0)) CA)) /
        (det C0 * det C0 * det (sub CB CA)) := by
  have hc : comm (smul (1 / det C0) (mul (adj C0) CA)) (smul (1 / det C0) (mul (adj C0) CB)) =
      smul (1 / det C0 * (1 / det C0)) (mul (adj C0)
        (sub (mul (mul CA (adj C0)) CB) (mul (mul CB (adj C0)) CA))) := by
    obtain ⟨p, q, r, s⟩ := C0; obtain ⟨a, b, c, d⟩ := CA; obtain ⟨e, f, g, h⟩ := CB
    simp only [comm, sub, mul, smul, adj, det, M.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have hs : sub (smul (1 / det C0) (mul (adj C0) CB)) (smul (1 / det C0) (mul (adj C0) CA)) =
      smul (1 / det C0) (mul (adj C0) (sub CB CA)) := by
    obtain ⟨p, q, r, s⟩ := C0; obtain ⟨a, b, c, d⟩ := CA; obtain ⟨e, f, g, h⟩ := CB
    simp only [sub, mul, smul, adj, M.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  simp only [inv]
  rw [tr_comm_sq, hc, hs, det_smul, det_smul, det_mul, det_mul, det_adj]
  have := two_ne (K := K)
  generalize det C0 = δ at *
  generalize det (sub (mul (mul CA (adj C0)) CB) (mul (mul CB (adj C0)) CA)) = Nd
  generalize det (sub CB CA) = E
  by_cases hE : E = 0
  · rw [hE]; grind
  · grind

/-! ## 2. The defect-pencil overlap identity -/

/-- For rank-one `R₀, R₁` (`det = 0`) with traces `β, α` and `k = tr(R₀R₁)`:
`det(R₁ − R₀) = k − αβ` and `tr([R₀, R₁]²) = 2k(k − αβ)`. -/
theorem rank_one_overlap (R0 R1 : M K) (h0 : det R0 = 0) (h1 : det R1 = 0) :
    det (sub R1 R0) = tr (mul R0 R1) - tr R1 * tr R0 ∧
      tr (mul (comm R0 R1) (comm R0 R1)) = 2 * tr (mul R0 R1) * (tr (mul R0 R1) - tr R1 * tr R0) := by
  obtain ⟨a, b, c, d⟩ := R0; obtain ⟨e, f, g, h⟩ := R1
  simp only [det] at h0 h1
  simp only [det, sub, tr, mul, comm]
  constructor <;> grind

theorem pencil_comm (A B : M K) (t0 t1 : K) :
    comm (sub one (pen A B t0)) (sub one (pen A B t1)) = smul (t1 - t0) (comm A B) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [comm, sub, mul, one, pen, add, smul, M.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem pencil_det (A B : M K) (t0 t1 : K) :
    det (sub (sub one (pen A B t1)) (sub one (pen A B t0))) = (t1 - t0) * (t1 - t0) * det (sub B A) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B
  simp only [det, sub, one, pen, add, smul]; grind

/-- **`𝓘 = tr(R₀R₁)`** for the endpoint defects `R_i = I − A − t_i(B − A)` of rank one. -/
theorem inv_overlap (A B : M K) (t0 t1 : K) (ht : t0 ≠ t1)
    (h0 : det (sub one (pen A B t0)) = 0) (h1 : det (sub one (pen A B t1)) = 0)
    (hk : det (sub B A) ≠ 0) :
    inv A B = tr (mul (sub one (pen A B t0)) (sub one (pen A B t1))) := by
  obtain ⟨ed, en⟩ := rank_one_overlap _ _ h0 h1
  rw [pencil_comm, tr_sq_smul, pencil_det] at *
  have h10 : t1 - t0 ≠ 0 := by intro z; apply ht; grind
  have two := two_ne (K := K)
  generalize tr (mul (sub one (pen A B t0)) (sub one (pen A B t1))) = k at *
  generalize tr (sub one (pen A B t1)) * tr (sub one (pen A B t0)) = ab at *
  simp only [inv]
  generalize tr (mul (comm A B) (comm A B)) = N at *
  generalize det (sub B A) = D at *
  have hsq : (t1 - t0) * (t1 - t0) ≠ 0 := by intro z; apply h10; grind
  grind

/-! ## 2b. The normal form of the endpoint pair -/

/-- **Uniqueness of the normal form.** With `R₀ = diag(β, 0)` and second endpoints
`[[k/β, x], [y, α − k/β]]`, `[[k/β, x'], [y', α − k/β]]` with `xy = x'y'` (both determined by the
invariants `α, β, k`), the diagonal `P = diag(1, x'/x)` fixes `R₀` and carries the second onto the
first: the pair is fixed up to simultaneous similarity by `α = tr R₁`, `β = tr R₀`, `k = tr(R₀R₁)`. -/
theorem normal_form_unique (β k α x y x' y' : K) (hx : x ≠ 0) (hx' : x' ≠ 0)
    (hxy : x * y = x' * y') :
    conj ⟨1, 0, 0, x' / x⟩ ⟨β, 0, 0, 0⟩ = ⟨β, 0, 0, 0⟩ ∧
      conj ⟨1, 0, 0, x' / x⟩ ⟨k, x', y', α - k⟩ = ⟨k, x, y, α - k⟩ := by
  simp only [conj, smul, mul, adj, det, M.mk.injEq]
  have hl : x' / x ≠ 0 := by intro z; apply hx'; grind
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-! ## 3. The reversible three-state path: `𝓘 = s²` -/

/-- `3 × 3` matrices over `ℚ` as entry functions. -/
abbrev M3 := Nat → Nat → Rat

def mul3 (A B : M3) : M3 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
def sub3 (A B : M3) : M3 := fun i j => A i j - B i j
def tr3 (A : M3) : Rat := A 0 0 + A 1 1 + A 2 2
/-- `δ₂(X) = ((tr X)² − tr X²)/2`, the sum of the `2 × 2` principal minors. -/
def delta2 (X : M3) : Rat := (tr3 X * tr3 X - tr3 (mul3 X X)) / 2

/-- The path `1 ↔ 3 ↔ 2` with stationary weights `(p, q, ρ)`, middle escape `s` and gate `z`. -/
def T (p q ρ s z : Rat) : M3 := fun i j =>
  if i = 0 then (if j = 0 then 1 - ρ * z / p else if j = 1 then 0 else ρ * z / p)
  else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 - ρ * (s - z) / q else ρ * (s - z) / q)
  else (if j = 0 then z else if j = 1 then s - z else 1 - s)

/-- **The path identities.** For stationary weights `p + q + ρ = 1`, with `N = ρ/(pq)` and
`d = z_A − z_B`:
`δ₂(V − U) = −N d²` and `tr([U, V]²) = −2N s² d²`. -/
theorem path_identities (p q ρ s zA zB : Rat) (hp : p ≠ 0) (hq : q ≠ 0) (hsum : p + q + ρ = 1) :
    delta2 (sub3 (T p q ρ s zB) (T p q ρ s zA)) = -(ρ / (p * q)) * ((zA - zB) * (zA - zB)) ∧
      tr3 (mul3 (sub3 (mul3 (T p q ρ s zA) (T p q ρ s zB)) (mul3 (T p q ρ s zB) (T p q ρ s zA)))
        (sub3 (mul3 (T p q ρ s zA) (T p q ρ s zB)) (mul3 (T p q ρ s zB) (T p q ρ s zA)))) =
        -2 * (ρ / (p * q)) * (s * s) * ((zA - zB) * (zA - zB)) := by
  have hρ : ρ = 1 - p - q := by grind
  subst hρ
  simp only [delta2, sub3, mul3, tr3, T]
  simp
  constructor <;> grind

/-- **`𝓘 = s²`**, independently of the stationary weights and the gate positions. -/
theorem path_invariant (p q ρ s zA zB : Rat) (hp : p ≠ 0) (hq : q ≠ 0) (hρ : ρ ≠ 0)
    (hsum : p + q + ρ = 1) (hd : zA ≠ zB) :
    tr3 (mul3 (sub3 (mul3 (T p q ρ s zA) (T p q ρ s zB)) (mul3 (T p q ρ s zB) (T p q ρ s zA)))
        (sub3 (mul3 (T p q ρ s zA) (T p q ρ s zB)) (mul3 (T p q ρ s zB) (T p q ρ s zA)))) /
      (2 * delta2 (sub3 (T p q ρ s zB) (T p q ρ s zA))) = s * s := by
  obtain ⟨h1, h2⟩ := path_identities p q ρ s zA zB hp hq hsum
  rw [h1, h2]
  have hN : ρ / (p * q) ≠ 0 := by
    intro z; apply hρ
    have : p * q ≠ 0 := by intro z'; rcases Rat.mul_eq_zero.mp z' with e | e <;> contradiction
    grind
  have hd2 : (zA - zB) * (zA - zB) ≠ 0 := by
    intro z; rcases Rat.mul_eq_zero.mp z with e | e <;> exact hd (by grind)
  generalize ρ / (p * q) = N at *
  generalize (zA - zB) * (zA - zB) = D at *
  grind

/-! ## 4. `𝓘 ≤ 1` is not universal -/

def Ucx : M3 := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 14 / 15 else 1 / 30
def Dcx : M3 := fun i j =>
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then -1 else 0
def Vcx : M3 := fun i j => Ucx i j + Dcx i j / 100

/-- **Counterexample.** Two positive symmetric stochastic matrices with the uniform stationary law
have `𝓘 = 81/25 > 1`. -/
theorem not_universal :
    tr3 (mul3 (sub3 (mul3 Ucx Vcx) (mul3 Vcx Ucx)) (sub3 (mul3 Ucx Vcx) (mul3 Vcx Ucx))) /
      (2 * delta2 (sub3 Vcx Ucx)) = 81 / 25 := by
  simp only [tr3, mul3, sub3, delta2, Vcx, Ucx, Dcx]
  simp
  grind

/-! ## 5. The invariant-one family (composition onset, BM-014) -/

/-- The stationary weights reconstructed from the endpoint traces `α, β > 1`. -/
def rhoOf (α β : Rat) : Rat := 1 / (1 + 1 / (α - 1) + 1 / (β - 1))
def pOf (α β : Rat) : Rat := rhoOf α β / (α - 1)
def qOf (α β : Rat) : Rat := rhoOf α β / (β - 1)

theorem inv_pos' (x : Rat) (hx : 0 < x) : 0 < 1 / x := by
  refine Classical.byContradiction fun h => ?_
  have h1 : 0 ≤ -(1 / x) := by grind
  have := Rat.mul_nonneg (Rat.le_of_lt hx) h1
  have hx0 : x ≠ 0 := by grind
  have e : x * (1 / x) = 1 := by grind
  have e2 : x * -(1 / x) = -(x * (1 / x)) := by grind
  grind

/-- **The weights are a positive probability vector** whenever `α, β > 1`. -/
theorem weights (α β : Rat) (ha : 1 < α) (hb : 1 < β) :
    0 < pOf α β ∧ 0 < qOf α β ∧ 0 < rhoOf α β ∧ pOf α β + qOf α β + rhoOf α β = 1 := by
  have u := inv_pos' (α - 1) (by grind)
  have v := inv_pos' (β - 1) (by grind)
  have hH : 0 < 1 + 1 / (α - 1) + 1 / (β - 1) := by grind
  have hr := inv_pos' _ hH
  simp only [pOf, qOf, rhoOf]
  have hα : α - 1 ≠ 0 := by grind
  have hβ : β - 1 ≠ 0 := by grind
  refine ⟨?_, ?_, hr, ?_⟩
  · have := Rat.mul_pos hr u
    have e : 1 / (1 + 1 / (α - 1) + 1 / (β - 1)) / (α - 1) =
        1 / (1 + 1 / (α - 1) + 1 / (β - 1)) * (1 / (α - 1)) := by grind
    rw [e]; exact this
  · have := Rat.mul_pos hr v
    have e : 1 / (1 + 1 / (α - 1) + 1 / (β - 1)) / (β - 1) =
        1 / (1 + 1 / (α - 1) + 1 / (β - 1)) * (1 / (β - 1)) := by grind
    rw [e]; exact this
  · have hH' : 1 + 1 / (α - 1) + 1 / (β - 1) ≠ 0 := by grind
    grind

/-- **The invariant-one family.** For endpoint traces `α, β > 1` and pencil roots `t₀ < 0 < 1 < t₁`,
the reconstructed reversible path with zero holding at the hub (`s = 1`), weights `(p, q, ρ)` and
gates `z_A = −t₀/(t₁ − t₀)`, `z_B = (1 − t₀)/(t₁ − t₀)`, has `𝓘 = 1`. -/
theorem family_invariant_one (α β t0 t1 : Rat) (ha : 1 < α) (hb : 1 < β) (h01 : t0 < t1) :
    let zA := -t0 / (t1 - t0)
    let zB := (1 - t0) / (t1 - t0)
    tr3 (mul3 (sub3 (mul3 (T (pOf α β) (qOf α β) (rhoOf α β) 1 zA) (T (pOf α β) (qOf α β) (rhoOf α β) 1 zB))
          (mul3 (T (pOf α β) (qOf α β) (rhoOf α β) 1 zB) (T (pOf α β) (qOf α β) (rhoOf α β) 1 zA)))
        (sub3 (mul3 (T (pOf α β) (qOf α β) (rhoOf α β) 1 zA) (T (pOf α β) (qOf α β) (rhoOf α β) 1 zB))
          (mul3 (T (pOf α β) (qOf α β) (rhoOf α β) 1 zB) (T (pOf α β) (qOf α β) (rhoOf α β) 1 zA)))) /
      (2 * delta2 (sub3 (T (pOf α β) (qOf α β) (rhoOf α β) 1 zB) (T (pOf α β) (qOf α β) (rhoOf α β) 1 zA))) = 1 := by
  intro zA zB
  obtain ⟨hp, hq, hr, hsum⟩ := weights α β ha hb
  have hd : zA ≠ zB := by
    simp only [zA, zB]; intro h
    have : t1 - t0 ≠ 0 := by grind
    grind
  have := path_invariant (pOf α β) (qOf α β) (rhoOf α β) 1 zA zB (by grind) (by grind) (by grind) hsum hd
  rw [this]; grind

end ObeliskV6.Forms.PencilInvariant
