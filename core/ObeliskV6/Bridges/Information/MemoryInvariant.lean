import ObeliskV6.Forms.PortCrossRatio

/-!
# The classical-memory invariant and the causal action read one commutator square; on
# self-adjoint projectors the invariant is a transition probability, on idempotents a cross-ratio

Lean core only. Rationals. A join of the memory invariant of two gates (BM-012),
`𝓘(A, B) = tr([A, B]²) / (2 det(B − A))`, to the commutator square `q` that carries the causal
action of two dualities (`Analysis.Information.CausalAction`: `[A, B]² = qI`, `L = ½ max(q, 0)`).
Matrices are `Forms.HarmonicQuadruple.M2 Rat`.

Proved:
* `comm_sq`, `trace_comm_sq`: **for every `2 × 2` pair** the commutator squares to `qI`, with
  `q = −det [A, B]`, so `tr([A, B]²) = 2q`. `sqc_eq`: with `det(B − A) ≠ 0`,
  `q = 𝓘 · det(B − A)`: `𝓘` is the commutator square divided by the separation of the gates.
  `inv_shift`: `𝓘(λA + μI, λB + μI) = λ² 𝓘(A, B)` (common shift and scale).
* **Two dualities** (`IsDuality`: traceless, `A² = I`; `g = tr(AB)/2`): `duality_det_sub`
  `det(B − A) = 2(g − 1)`; `duality_inv` `𝓘 = 2(1 + g)`; `duality_inv_det_add` `𝓘 = −det(A + B)`;
  `duality_sqc` `q = 4(g² − 1) = 𝓘(𝓘 − 4)`; `duality_inv_add_neg` `𝓘(A, B) + 𝓘(A, −B) = 4`;
  `duality_inv_mul_neg` `𝓘(A, B) · 𝓘(A, −B) = −q`. `duality_elliptic_iff`: `q ≤ 0` exactly when
  `0 ≤ 𝓘 ≤ 4`. So with `CausalAction` (`L = ½ max(q, 0)` on dualities) the action is
  `½ max(𝓘(𝓘 − 4), 0)`, zero exactly on `0 ≤ 𝓘 ≤ 4`.
* **Which overlap.** `proj_inv`: for two rank-one idempotents (`IsRankOneProj`: `tr P = 1`,
  `P² = P`) with `det(Q − P) ≠ 0`, `𝓘(P, Q) = tr(PQ)`, and `proj_sqc`:
  `q = −tr(PQ)(1 − tr(PQ))`. For an idempotent with image `u` and kernel `k` (`along`),
  `trace_along`, `inv_along`: `tr(PQ)` is the **cross-ratio** `[k, v][l, u] / ([k, u][l, v])` of
  the two images and two kernels (`Forms.PortCrossRatio.crossRatio`). It is a **Born overlap**
  only for projectors self-adjoint for a symmetric form `G` (`gproj`, `gproj_selfAdjoint`):
  `trace_gproj`, `inv_gproj`: `𝓘 = (uᵀGv)² / ((uᵀGu)(vᵀGv))`, with
  `gram_gap`: `(uᵀGu)(vᵀGv) − (uᵀGv)² = det G · [u, v]²`, so the overlap is at most `1` for `G`
  positive definite. With `G = I` (`gproj_euclid`) this is the transition probability
  `⟨u, v⟩²/(|u|²|v|²)` of symmetric projectors.
* **Which gates BM-012 realises.** Its gates are reversible, so on functions modulo constants they
  are self-adjoint for the variance form of `π`, and not symmetric in coordinates. `path_gates`:
  for the path pair at `π` uniform, `s = 1`, `z = (1/4, 1/2)`, `b ≠ c`, but `G A` and `G B` are
  symmetric (`G = varUniform`). The pencil defects at the roots `t = −1, 3` are `2·gproj G (1, 2)`
  and `2·gproj G (2, 1)`, with Born overlap `1/4` in the variance form, so
  `𝓘 = tr R₀ · tr R₁ · overlap = 2 · 2 · 1/4 = 1`. So BM-012's `𝓘` is the product of the
  defect traces and a transition probability in the metric that `π` supplies; the bare
  `𝓘 = tr(PQ)` reading is a cross-ratio.
* **The memory optimum is a rotation of order three.** `duality_order_three`: two dualities with
  `𝓘 = 1` (`g = −½`) have `(AB)³ = I`. `transpositions_*`: the transpositions `(2 3)` and `(1 3)`
  of three states, acting on functions modulo constants, are dualities with `𝓘 = 1` whose product
  has order three (it is not `I`, its cube is). They are BM-012's path gates `T_s(z)` at `s = 1`,
  `π` uniform, `z = 0` and `z = s` (the closure of the family): the optimum `𝓘 = 1` is the
  standard representation of `S₃` on three states.
* **On the realizable regime the action vanishes.** `regime_elliptic`: `det(B − A) < 0 < 𝓘`
  gives `q < 0`. `path_witness`: the path pair at `π` uniform, `s = 1`, `z = (1/4, 1/2)` has
  quotient actions `[[1/2, −3/4], [−1/4, −1/2]]`, `[[0, −1/2], [−1/2, 0]]`, `𝓘 = 1`,
  `q = −3/16`. `commuting_witness`: the closed route (OPEN.md, "The classical-memory invariant as
  the causal action"): a commuting pair has `𝓘 = q = 0`.
-/
namespace ObeliskV6.Bridges.Information.MemoryInvariant

open ObeliskV6.Forms.HarmonicQuadruple (M2 det bracket)
open ObeliskV6.Forms.PortCrossRatio (crossRatio)

def sub (M N : M2 Rat) : M2 Rat := ⟨M.a - N.a, M.b - N.b, M.c - N.c, M.d - N.d⟩
def add (M N : M2 Rat) : M2 Rat := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def neg (M : M2 Rat) : M2 Rat := ⟨-M.a, -M.b, -M.c, -M.d⟩
def trace (M : M2 Rat) : Rat := M.a + M.d
/-- `λM + μI`. -/
def shift (l m : Rat) (M : M2 Rat) : M2 Rat := ⟨l * M.a + m, l * M.b, l * M.c, l * M.d + m⟩
def comm (A B : M2 Rat) : M2 Rat := sub (A.mul B) (B.mul A)
/-- `q`, with `[A, B]² = qI`. -/
def sqc (A B : M2 Rat) : Rat := -det (comm A B)
/-- The memory invariant `𝓘(A, B) = tr([A, B]²) / (2 det(B − A))`. -/
def inv (A B : M2 Rat) : Rat := trace ((comm A B).mul (comm A B)) / (2 * det (sub B A))
/-- `g = tr(AB)/2`. -/
def g (A B : M2 Rat) : Rat := trace (A.mul B) / 2

theorem comm_sq (A B : M2 Rat) : (comm A B).mul (comm A B) = ⟨sqc A B, 0, 0, sqc A B⟩ := by
  simp only [comm, sub, M2.mul, sqc, det, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem trace_comm_sq (A B : M2 Rat) : trace ((comm A B).mul (comm A B)) = 2 * sqc A B := by
  rw [comm_sq]; simp only [trace]; grind

theorem inv_eq (A B : M2 Rat) : inv A B = sqc A B / det (sub B A) := by
  simp only [inv, trace_comm_sq]
  by_cases h : det (sub B A) = 0
  · rw [h]; simp only [Rat.div_def, Rat.inv_zero, Rat.mul_zero]
  · grind

/-- **`q = 𝓘 · det(B − A)`.** -/
theorem sqc_eq (A B : M2 Rat) (h : det (sub B A) ≠ 0) : sqc A B = inv A B * det (sub B A) := by
  rw [inv_eq]; grind

theorem inv_shift (A B : M2 Rat) (l m : Rat) (hl : l ≠ 0) :
    inv (shift l m A) (shift l m B) = l * l * inv A B := by
  have hc : sqc (shift l m A) (shift l m B) = l * l * l * l * sqc A B := by
    simp only [sqc, comm, sub, M2.mul, det, shift]; grind
  have hd : det (sub (shift l m B) (shift l m A)) = l * l * det (sub B A) := by
    simp only [sub, det, shift]; grind
  rw [inv_eq, inv_eq, hc, hd]
  by_cases h : det (sub B A) = 0
  · rw [h]; simp only [Rat.mul_zero, Rat.div_def, Rat.inv_zero]
  · have : l * l ≠ 0 := fun e => hl (by grind)
    grind

/-! ## Two dualities -/

/-- A duality: traceless with `A² = I`, i.e. `d = −a`, `a² + bc = 1`. -/
structure IsDuality (A : M2 Rat) : Prop where
  traceless : A.d = -A.a
  square : A.a * A.a + A.b * A.c = 1

theorem duality_det_sub {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) :
    det (sub B A) = 2 * (g A B - 1) := by
  have h1 := hA.traceless; have h2 := hA.square; have h3 := hB.traceless; have h4 := hB.square
  simp only [det, sub, g, trace, M2.mul]; grind

theorem duality_sqc_g {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) :
    sqc A B = 4 * (g A B * g A B - 1) := by
  have h1 := hA.traceless; have h2 := hA.square; have h3 := hB.traceless; have h4 := hB.square
  simp only [sqc, comm, det, sub, g, trace, M2.mul]; grind

/-- **`𝓘 = 2(1 + g)`.** -/
theorem duality_inv {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) (h : g A B ≠ 1) :
    inv A B = 2 * (1 + g A B) := by
  rw [inv_eq, duality_sqc_g hA hB, duality_det_sub hA hB]
  have : g A B - 1 ≠ 0 := fun e => h (by grind)
  grind

/-- **`𝓘 = −det(A + B)`.** -/
theorem duality_inv_det_add {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) : inv A B = -det (add A B) := by
  rw [duality_inv hA hB h]
  have h1 := hA.traceless; have h2 := hA.square; have h3 := hB.traceless; have h4 := hB.square
  simp only [det, add, g, trace, M2.mul]; grind

/-- **`q = 𝓘(𝓘 − 4)`.** -/
theorem duality_sqc {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B) (h : g A B ≠ 1) :
    sqc A B = inv A B * (inv A B - 4) := by
  rw [duality_sqc_g hA hB, duality_inv hA hB h]; grind

theorem neg_duality {B : M2 Rat} (hB : IsDuality B) : IsDuality (neg B) :=
  ⟨by simp only [neg]; have := hB.traceless; grind, by simp only [neg]; have := hB.square; grind⟩

theorem g_neg (A B : M2 Rat) : g A (neg B) = -g A B := by
  simp only [g, trace, neg, M2.mul]; grind

/-- **`𝓘(A, B) + 𝓘(A, −B) = 4`.** -/
theorem duality_inv_add_neg {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) (h' : g A B ≠ -1) : inv A B + inv A (neg B) = 4 := by
  have hn : g A (neg B) ≠ 1 := by rw [g_neg]; grind
  rw [duality_inv hA hB h, duality_inv hA (neg_duality hB) hn, g_neg]; grind

/-- **`𝓘(A, B) · 𝓘(A, −B) = −q`.** -/
theorem duality_inv_mul_neg {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) (h' : g A B ≠ -1) : inv A B * inv A (neg B) = -sqc A B := by
  have hn : g A (neg B) ≠ 1 := by rw [g_neg]; grind
  rw [duality_inv hA hB h, duality_inv hA (neg_duality hB) hn, g_neg, duality_sqc_g hA hB]; grind

/-- **The action vanishes exactly on `0 ≤ 𝓘 ≤ 4`:** `q ≤ 0 ↔ 0 ≤ 𝓘 ∧ 𝓘 ≤ 4`. -/
theorem duality_elliptic_iff {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) : sqc A B ≤ 0 ↔ 0 ≤ inv A B ∧ inv A B ≤ 4 := by
  rw [duality_sqc hA hB h]
  generalize inv A B = x
  constructor
  · intro hx
    constructor
    · apply Classical.byContradiction; intro hn
      have h0 : x < 0 := Rat.not_le.mp hn
      have : 0 < (-x) * (4 - x) := Rat.mul_pos (by grind) (by grind)
      grind
    · apply Classical.byContradiction; intro hn
      have h0 : 4 < x := Rat.not_le.mp hn
      have : 0 < x * (x - 4) := Rat.mul_pos (by grind) (by grind)
      grind
  · intro ⟨h0, h4⟩
    have : 0 ≤ x * (4 - x) := Rat.mul_nonneg h0 (by grind)
    grind

/-! ## Rank-one projectors: the transition probability -/

/-- A rank-one projector: `tr P = 1`, `P² = P`. -/
structure IsRankOneProj (P : M2 Rat) : Prop where
  trace_one : P.a + P.d = 1
  idem : P.mul P = P

theorem proj_entry {P : M2 Rat} (hP : IsRankOneProj P) : P.a * P.a + P.b * P.c = P.a := by
  have := congrArg M2.a hP.idem; simpa [M2.mul] using this

/-- `2P − I` is a duality. -/
theorem proj_duality {P : M2 Rat} (hP : IsRankOneProj P) : IsDuality (shift 2 (-1) P) := by
  have h1 := hP.trace_one; have h2 := proj_entry hP
  exact ⟨by simp only [shift]; grind, by simp only [shift]; grind⟩

theorem proj_trace {P Q : M2 Rat} (hP : IsRankOneProj P) (hQ : IsRankOneProj Q) :
    g (shift 2 (-1) P) (shift 2 (-1) Q) = 2 * trace (P.mul Q) - 1 := by
  have h1 := hP.trace_one; have h3 := hQ.trace_one
  simp only [g, trace, shift, M2.mul]; grind

theorem proj_shift_back (P : M2 Rat) : shift (1 / 2) (1 / 2) (shift 2 (-1) P) = P := by
  cases P; simp only [shift, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The memory invariant of two rank-one projectors is their transition probability:**
`𝓘(P, Q) = tr(PQ)`. -/
theorem proj_inv {P Q : M2 Rat} (hP : IsRankOneProj P) (hQ : IsRankOneProj Q)
    (h : det (sub Q P) ≠ 0) : inv P Q = trace (P.mul Q) := by
  have hA := proj_duality hP; have hB := proj_duality hQ
  have hg : g (shift 2 (-1) P) (shift 2 (-1) Q) ≠ 1 := by
    intro e
    have hd := duality_det_sub hA hB
    rw [e] at hd
    apply h
    have : det (sub (shift 2 (-1) Q) (shift 2 (-1) P)) = 4 * det (sub Q P) := by
      simp only [det, sub, shift]; grind
    grind
  have e := inv_shift (shift 2 (-1) P) (shift 2 (-1) Q) (1 / 2) (1 / 2) (by grind)
  rw [proj_shift_back, proj_shift_back, duality_inv hA hB hg, proj_trace hP hQ] at e
  rw [e]; grind

/-- **`q = −tr(PQ)(1 − tr(PQ))`.** -/
theorem proj_sqc {P Q : M2 Rat} (hP : IsRankOneProj P) (hQ : IsRankOneProj Q)
    (h : det (sub Q P) ≠ 0) : sqc P Q = -(trace (P.mul Q) * (1 - trace (P.mul Q))) := by
  rw [sqc_eq P Q h, proj_inv hP hQ h]
  have h1 := hP.trace_one; have h2 := proj_entry hP
  have h3 := hQ.trace_one; have h4 := proj_entry hQ
  simp only [det, sub, trace, M2.mul]; grind

/-! ## The optimum `𝓘 = 1` is a rotation of order three -/

/-- **Two dualities with `𝓘 = 1` have `(AB)³ = I`.** -/
theorem duality_order_three {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) (h1 : inv A B = 1) : ((A.mul B).mul (A.mul B)).mul (A.mul B) = M2.one := by
  rw [duality_inv hA hB h] at h1
  have hg : g A B = -1 / 2 := by grind
  have t1 := hA.traceless; have t2 := hA.square; have t3 := hB.traceless; have t4 := hB.square
  simp only [g, trace, M2.mul] at hg
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨a', b', c', d'⟩ := B
  simp only at t1 t2 t3 t4 hg
  subst t1 t3
  simp only [M2.mul, M2.one, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The transposition `(2 3)` of three states on functions modulo constants, in the basis
`(f₁ − f₃, f₂ − f₃)`: BM-012's `T₁(0)` at `π` uniform. -/
def t23 : M2 Rat := ⟨1, -1, 0, -1⟩
/-- The transposition `(1 3)`: `T₁(1)` at `π` uniform. -/
def t13 : M2 Rat := ⟨-1, 0, -1, 1⟩

theorem transpositions_dualities : IsDuality t23 ∧ IsDuality t13 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

theorem transpositions_inv : g t23 t13 = -1 / 2 ∧ inv t23 t13 = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [duality_inv transpositions_dualities.1 transpositions_dualities.2 (by decide +kernel)]
  decide +kernel

theorem transpositions_order_three :
    t23.mul t13 ≠ M2.one ∧ ((t23.mul t13).mul (t23.mul t13)).mul (t23.mul t13) = M2.one := by
  decide +kernel

/-! ## The realizable regime is elliptic -/

/-- **`det(B − A) < 0 < 𝓘` gives `q < 0`**, so the causal action `½ max(q, 0)` is `0`. -/
theorem regime_elliptic (A B : M2 Rat) (hd : det (sub B A) < 0) (hI : 0 < inv A B) :
    sqc A B < 0 := by
  rw [sqc_eq A B (Rat.ne_of_lt hd)]
  have : 0 < inv A B * (-det (sub B A)) := Rat.mul_pos hI (by grind)
  grind

/-- BM-012's path pair at `π` uniform, `s = 1`, `z = (1/4, 1/2)` on functions modulo constants. -/
def pathA : M2 Rat := ⟨1 / 2, -3 / 4, -1 / 4, -1 / 2⟩
def pathB : M2 Rat := ⟨0, -1 / 2, -1 / 2, 0⟩

theorem path_witness :
    inv pathA pathB = 1 ∧ sqc pathA pathB = -3 / 16 ∧ det (sub pathB pathA) = -3 / 16 := by
  decide +kernel

/-- A commuting pair: `𝓘 = q = 0`. -/
theorem commuting_witness :
    inv ⟨2, 1, 0, 3⟩ ⟨5, 5, 0, 10⟩ = 0 ∧ sqc ⟨2, 1, 0, 3⟩ ⟨5, 5, 0, 10⟩ = 0 := by
  decide +kernel

/-! ## Which overlap: a cross-ratio for idempotents, a Born overlap for self-adjoint projectors -/

/-- `φ(x)`. -/
def pair (φ x : Rat × Rat) : Rat := φ.1 * x.1 + φ.2 * x.2
/-- The rank-one map `x ↦ φ(x) u`. -/
def idem (u φ : Rat × Rat) : M2 Rat := ⟨u.1 * φ.1, u.1 * φ.2, u.2 * φ.1, u.2 * φ.2⟩

theorem idem_proj {u φ : Rat × Rat} (h : pair φ u = 1) : IsRankOneProj (idem u φ) := by
  simp only [pair] at h
  refine ⟨by simp only [idem]; grind, ?_⟩
  simp only [idem, M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem trace_idem (u φ v ψ : Rat × Rat) :
    trace ((idem u φ).mul (idem v ψ)) = pair φ v * pair ψ u := by
  simp only [trace, idem, M2.mul, pair]; grind

/-- The rank-one idempotent with image `u` and kernel `k`: `x ↦ ([k, x]/[k, u]) u`. -/
def along (u k : Rat × Rat) : M2 Rat :=
  idem u (-k.2 / bracket k u, k.1 / bracket k u)

theorem along_proj {u k : Rat × Rat} (h : bracket k u ≠ 0) : IsRankOneProj (along u k) := by
  apply idem_proj; simp only [pair, bracket] at *; grind

/-- **For rank-one idempotents `tr(PQ)` is a cross-ratio:** with images `u, v` and kernels
`k, l`, `tr(PQ) = [k, v][l, u] / ([k, u][l, v])`, the cross-ratio of the four points. -/
theorem trace_along {u v k l : Rat × Rat} (hk : bracket k u ≠ 0) (hl : bracket l v ≠ 0) :
    trace ((along u k).mul (along v l)) = crossRatio k l v u := by
  rw [along, along, trace_idem]
  simp only [pair, crossRatio, bracket] at *; grind

/-- **`𝓘` of two rank-one idempotents is the cross-ratio of their images and kernels.** -/
theorem inv_along {u v k l : Rat × Rat} (hk : bracket k u ≠ 0) (hl : bracket l v ≠ 0)
    (h : det (sub (along v l) (along u k)) ≠ 0) :
    inv (along u k) (along v l) = crossRatio k l v u := by
  rw [proj_inv (along_proj hk) (along_proj hl) h, trace_along hk hl]

/-- The bilinear form `uᵀ G v`. -/
def gdot (G : M2 Rat) (u v : Rat × Rat) : Rat :=
  u.1 * (G.a * v.1 + G.b * v.2) + u.2 * (G.c * v.1 + G.d * v.2)

/-- The projector onto `u` self-adjoint for `G`: `x ↦ (uᵀGx / uᵀGu) u`. -/
def gproj (G : M2 Rat) (u : Rat × Rat) : M2 Rat :=
  idem u ((G.a * u.1 + G.c * u.2) / gdot G u u, (G.b * u.1 + G.d * u.2) / gdot G u u)

theorem gproj_pair (G : M2 Rat) (u x : Rat × Rat) :
    pair ((G.a * u.1 + G.c * u.2) / gdot G u u, (G.b * u.1 + G.d * u.2) / gdot G u u) x =
      gdot G u x / gdot G u u := by
  simp only [pair, gdot]; grind

theorem gproj_proj {G : M2 Rat} {u : Rat × Rat} (hn : gdot G u u ≠ 0) :
    IsRankOneProj (gproj G u) := by
  apply idem_proj; rw [gproj_pair G u u]; grind

/-- `gproj G u` is self-adjoint for `G`: `G P` is symmetric. -/
theorem gproj_selfAdjoint {G : M2 Rat} {u : Rat × Rat} (hG : G.b = G.c) :
    (G.mul (gproj G u)).b = (G.mul (gproj G u)).c := by
  simp only [gproj, idem, M2.mul, gdot]; grind

/-- **For `G`-self-adjoint projectors `tr(PQ)` is the Born overlap**
`(uᵀGv)² / ((uᵀGu)(vᵀGv))`. -/
theorem trace_gproj {G : M2 Rat} {u v : Rat × Rat} (hG : G.b = G.c) :
    trace ((gproj G u).mul (gproj G v)) = gdot G u v * gdot G u v / (gdot G u u * gdot G v v) := by
  rw [gproj, gproj, trace_idem, gproj_pair G u v, gproj_pair G v u]
  have : gdot G v u = gdot G u v := by simp only [gdot]; grind
  rw [this]
  by_cases hu : gdot G u u = 0
  · rw [hu]; simp only [Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.zero_mul]
  · by_cases hv : gdot G v v = 0
    · rw [hv]; simp only [Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    · grind

/-- **The overlap gap is the bracket:** `(uᵀGu)(vᵀGv) − (uᵀGv)² = det G · [u, v]²`, so for `G`
positive definite the overlap is at most `1`, and equal to `1` exactly on one line. -/
theorem gram_gap {G : M2 Rat} (hG : G.b = G.c) (u v : Rat × Rat) :
    gdot G u u * gdot G v v - gdot G u v * gdot G u v = det G * (bracket u v * bracket u v) := by
  simp only [gdot, det, bracket]; grind

/-- **`𝓘` of two `G`-self-adjoint rank-one projectors is their Born overlap.** -/
theorem inv_gproj {G : M2 Rat} {u v : Rat × Rat} (hG : G.b = G.c) (hu : gdot G u u ≠ 0)
    (hv : gdot G v v ≠ 0) (h : det (sub (gproj G v) (gproj G u)) ≠ 0) :
    inv (gproj G u) (gproj G v) = gdot G u v * gdot G u v / (gdot G u u * gdot G v v) := by
  rw [proj_inv (gproj_proj hu) (gproj_proj hv) h, trace_gproj hG]

/-- **Euclidean case:** for symmetric projectors (`G = I`) the overlap is `⟨u, v⟩²/(|u|²|v|²)`,
the transition probability. -/
theorem gproj_euclid (u v : Rat × Rat) :
    gdot M2.one u v = u.1 * v.1 + u.2 * v.2 ∧ (gproj M2.one u).b = (gproj M2.one u).c := by
  refine ⟨by simp only [gdot, M2.one]; grind, ?_⟩
  simp only [gproj, idem, gdot, M2.one]; grind

/-! ### Which gates BM-012 realises -/

/-- The variance form of the uniform law on three states, in the coordinates
`(f₁ − f₃, f₂ − f₃)` of functions modulo constants. -/
def varUniform : M2 Rat := ⟨2 / 9, -1 / 9, -1 / 9, 2 / 9⟩

/-- **BM-012's gates are self-adjoint for the variance form of `π`, not symmetric:** the path
pair has `b ≠ c` but `G A`, `G B` symmetric. Their pencil defects at the roots `t = −1, 3` of
`det(I − A − t(B − A))` are `2·gproj G (1, 2)` and `2·gproj G (2, 1)`, of trace `2`, with
Born overlap `1/4` in the variance form, and `𝓘 = 2 · 2 · 1/4 = 1`. -/
theorem path_gates :
    pathA.b ≠ pathA.c ∧ (varUniform.mul pathA).b = (varUniform.mul pathA).c ∧
    (varUniform.mul pathB).b = (varUniform.mul pathB).c ∧
    sub (sub M2.one pathA) (shift (-1) 0 (sub pathB pathA)) = shift 2 0 (gproj varUniform (1, 2)) ∧
    sub (sub M2.one pathA) (shift 3 0 (sub pathB pathA)) = shift 2 0 (gproj varUniform (2, 1)) ∧
    trace ((gproj varUniform (1, 2)).mul (gproj varUniform (2, 1))) = 1 / 4 ∧
    inv pathA pathB = 2 * 2 * (1 / 4) := by
  decide +kernel

end ObeliskV6.Bridges.Information.MemoryInvariant
