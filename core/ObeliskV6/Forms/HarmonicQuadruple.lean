/-!
# Forms — the harmonic quadruple and the algebra of its two swaps

Lean core only. Integer and rational arithmetic on explicit 2 × 2 matrices.

**Stated choices.** The four distinctions (is, is not; both, neither) are put on a projective
line, and each of the two dualities is asked to be a projective map that exchanges its own pair
and fixes each point of the other pair. A point of the line is a nonzero pair `(u, v)` read up to
scale; a projective map is an invertible 2 × 2 matrix read up to scale; `M` sends `p` to `q` when
`M p` is proportional to `q` (`Sends`, written as a vanishing 2 × 2 determinant, with no
division). Coordinates are chosen so that is = `0 = [0:1]`, is not = `∞ = [1:0]`,
both = `1 = [1:1]`; neither = `[c:1]` is left unknown.

**Proved.**
1. `neither_forced`: a map fixing `0` and `∞` and exchanging `1` with `c` forces `c² = 1`, so
   `c = −1` once neither differs from both. `cross_ratio`: the four points `0, ∞, 1, −1` have
   cross-ratio `−1` (a harmonic quadruple), written as an equation between products.
2. `first_swap_forced`, `second_swap_forced`: the two swaps are then forced up to scale:
   the one fixing `0, ∞` and exchanging `1, −1` is `Z = diag(1, −1)` (`x ↦ −x`); the one fixing
   `1, −1` and exchanging `0, ∞` is `X = [[0,1],[1,0]]` (`x ↦ 1/x`).
3. `swaps_commute_projectively`, `lifts_anticommute`, `lifts_do_not_commute`: `XZ` and `ZX` act
   on every point of the line alike, while `XZ = −ZX` as matrices. `X² = Z² = 1` and
   `(XZ)² = −1` (`XZ_sq`).
4. `Word`: the eight signed words `± X^i Z^j`. `word_mul_matrix`: their product rule is the
   matrix product; `word_matrix_injective`: the eight matrices are distinct; `word_group`: the
   words form a group; `word_dihedral`: it is the dihedral group of order 8 (`XZ` has order 4,
   `X` has order 2 and inverts it, and there are eight elements).
5. `invariant_form_iff`: a symmetric form `G = [[a, b], [b, d]]` with `XᵀGX = G` and `ZᵀGZ = G`
   is a multiple of the identity (`a = d`, `b = 0`), and every multiple of the identity is.
6. `square_round`: `(aX + bZ)² = (a² + b²)·1`. For the family of laws `XZ + ZX = 2c`
   (`CliffordC`, the four-dimensional algebra on `1, X, Z, XZ`, associative for every `c`:
   `mulC_assoc`), `square_c`: `(aX + bZ)² = (a² + 2cab + b²)·1`, and `round_iff`: the
   normalised family is unchanged by the quarter turn `(a, b) ↦ (−b, a)` exactly when `c = 0`.
7. **The matched control: the commuting law.** With `XZ = ZX` (`Comm`), `square_comm`:
   `(aX + bZ)² = (a² + b²)·1 + 2ab·XZ`, so the normalised probes in the span are exactly
   `±X, ±Z` (`comm_probes`); the responses of a state on the four joint outcomes fill the
   square `|x| ≤ 1, |z| ≤ 1` (`comm_response_square`, `comm_square_realised`), so the boundary
   is `max(|x|, |z|) = t`, a square pyramid. Under the anticommuting law the corner
   `(x, z) = (1, 1)` is not a state: `corner_not_state` (the matrix `½(I + X + Z)` has
   determinant `−1/4`). `cone_not_pyramid`: the point `(3/5, 4/5, t = 1)` is on the boundary of
   one law and strictly inside the other.
-/
namespace ObeliskV6.Forms.HarmonicQuadruple

/-! ## 2 × 2 matrices -/

/-- `[[a, b], [c, d]]`. -/
structure M2 (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

section Mat
variable {α : Type} [Mul α] [Add α] [Neg α] [OfNat α 0] [OfNat α 1]

def M2.mul (M N : M2 α) : M2 α :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def M2.neg (M : M2 α) : M2 α := ⟨-M.a, -M.b, -M.c, -M.d⟩

def M2.tr (M : M2 α) : M2 α := ⟨M.a, M.c, M.b, M.d⟩

def M2.one : M2 α := ⟨1, 0, 0, 1⟩

end Mat

/-- The swap of `0` and `∞`: `x ↦ 1/x`. -/
def X : M2 Int := ⟨0, 1, 1, 0⟩

/-- The swap of `1` and `−1`: `x ↦ −x`. -/
def Z : M2 Int := ⟨1, 0, 0, -1⟩

theorem X_sq : X.mul X = M2.one := by decide
theorem Z_sq : Z.mul Z = M2.one := by decide
theorem lifts_anticommute : X.mul Z = (Z.mul X).neg := by decide
theorem lifts_do_not_commute : X.mul Z ≠ Z.mul X := by decide
theorem XZ_sq : (X.mul Z).mul (X.mul Z) = (M2.one : M2 Int).neg := by decide

/-! ## The projective line -/

/-- `M` sends the point `[p₁ : p₂]` to `[q₁ : q₂]`: `M p` is proportional to `q`. -/
def Sends (M : M2 Rat) (p q : Rat × Rat) : Prop :=
  (M.a * p.1 + M.b * p.2) * q.2 - (M.c * p.1 + M.d * p.2) * q.1 = 0

/-- `[p₁ : p₂]` and `[q₁ : q₂]` are the same point. -/
def Same (p q : Rat × Rat) : Prop := p.1 * q.2 - p.2 * q.1 = 0

def zero : Rat × Rat := (0, 1)
def infty : Rat × Rat := (1, 0)
def one : Rat × Rat := (1, 1)
def pt (c : Rat) : Rat × Rat := (c, 1)

def det (M : M2 Rat) : Rat := M.a * M.d - M.b * M.c

def toRat (M : M2 Int) : M2 Rat := ⟨M.a, M.b, M.c, M.d⟩

/-- **Neither is forced to `−1`.** A projective map fixing `0` and `∞` and exchanging `1` with
`c` forces `c² = 1`; with neither distinct from both, `c = −1`. -/
theorem neither_forced (M : M2 Rat) (c : Rat) (hM : det M ≠ 0)
    (h0 : Sends M zero zero) (hi : Sends M infty infty)
    (h1 : Sends M one (pt c)) (hc : Sends M (pt c) one) (hne : c ≠ 1) : c = -1 := by
  simp only [Sends, zero, infty, one, pt, det] at *
  have hb : M.b = 0 := by grind
  have hcc : M.c = 0 := by grind
  have hd : M.d ≠ 0 := by intro h; apply hM; rw [hb, hcc, h]; grind
  have e1 : M.a = c * M.d := by grind
  have e2 : M.a * c = M.d := by grind
  have : (c * c - 1) * M.d = 0 := by grind
  have hcc : c * c - 1 = 0 := by
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hd
  have : (c - 1) * (c + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with h | h
  · exact absurd (by grind) hne
  · grind

/-- Determinant of two points, `[p, q] = p₁ q₂ − p₂ q₁`. -/
def bracket (p q : Rat × Rat) : Rat := p.1 * q.2 - p.2 * q.1

/-- **Harmonic.** For `(0, ∞; 1, −1)`, `[0,1][∞,−1] = −[0,−1][∞,1]`: cross-ratio `−1`. -/
theorem cross_ratio :
    bracket zero one * bracket infty (pt (-1)) = -(bracket zero (pt (-1)) * bracket infty one) ∧
      bracket zero (pt (-1)) * bracket infty one ≠ 0 := by
  simp only [bracket, zero, one, infty, pt]; constructor <;> grind

/-- **The first swap is `Z`.** Fixing `0`, `∞` and exchanging `1`, `−1` forces `M = a · Z`. -/
theorem first_swap_forced (M : M2 Rat) (h0 : Sends M zero zero) (hi : Sends M infty infty)
    (h1 : Sends M one (pt (-1))) : M.b = 0 ∧ M.c = 0 ∧ M.d = -M.a := by
  simp only [Sends, zero, infty, one, pt] at *
  refine ⟨by grind, by grind, by grind⟩

/-- **The second swap is `X`.** Exchanging `0`, `∞` and fixing `1` forces `M = b · X`; it then
also fixes `−1`. -/
theorem second_swap_forced (M : M2 Rat) (h0 : Sends M zero infty) (hi : Sends M infty zero)
    (h1 : Sends M one one) : M.a = 0 ∧ M.d = 0 ∧ M.c = M.b ∧ Sends M (pt (-1)) (pt (-1)) := by
  simp only [Sends, zero, infty, one, pt] at *
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- `Z` and `X` do realise the two swaps. -/
theorem swaps_realised :
    Sends (toRat Z) zero zero ∧ Sends (toRat Z) infty infty ∧ Sends (toRat Z) one (pt (-1)) ∧
      Sends (toRat Z) (pt (-1)) one ∧ Sends (toRat X) zero infty ∧ Sends (toRat X) infty zero ∧
      Sends (toRat X) one one ∧ Sends (toRat X) (pt (-1)) (pt (-1)) := by
  simp only [Sends, toRat, Z, X, zero, infty, one, pt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> grind

def apply (M : M2 Rat) (p : Rat × Rat) : Rat × Rat :=
  (M.a * p.1 + M.b * p.2, M.c * p.1 + M.d * p.2)

/-- **The swaps commute as maps of the line.** `XZ p` and `ZX p` are the same point for every
`p`. -/
theorem swaps_commute_projectively (p : Rat × Rat) :
    Same (apply (toRat (X.mul Z)) p) (apply (toRat (Z.mul X)) p) := by
  simp only [Same, apply, toRat, X, Z, M2.mul]; grind

/-! ## The eight signed words -/

/-- `(−1)^s X^i Z^j`. -/
structure Word where
  s : Bool
  i : Bool
  j : Bool
  deriving DecidableEq, Repr

def bv (b : Bool) : Int := if b then 1 else 0

/-- Reduce `X^i Z^j X^i' Z^j' = (−1)^{j i'} X^{i+i'} Z^{j+j'}`. -/
def Word.mul (w w' : Word) : Word :=
  ⟨xor (xor w.s w'.s) (w.j && w'.i), xor w.i w'.i, xor w.j w'.j⟩

def Word.one : Word := ⟨false, false, false⟩

def Word.inv (w : Word) : Word := ⟨xor w.s (w.i && w.j), w.i, w.j⟩

def allWords : List Word :=
  [false, true].flatMap fun s => [false, true].flatMap fun i => [false, true].map fun j => ⟨s, i, j⟩

def Mpow (M : M2 Int) (b : Bool) : M2 Int := if b then M else M2.one

def Word.matrix (w : Word) : M2 Int :=
  let m := (Mpow X w.i).mul (Mpow Z w.j)
  if w.s then m.neg else m

theorem word_mul_matrix :
    allWords.all (fun w => allWords.all fun w' =>
      (w.mul w').matrix == w.matrix.mul w'.matrix) = true := by decide

theorem word_matrix_injective :
    allWords.all (fun w => allWords.all fun w' => (w.matrix == w'.matrix) == (w == w')) = true := by
  decide

theorem word_all (w : Word) : w ∈ allWords := by
  obtain ⟨s, i, j⟩ := w; cases s <;> cases i <;> cases j <;> decide

theorem word_group :
    (∀ a b c : Word, (a.mul b).mul c = a.mul (b.mul c)) ∧
      (∀ a : Word, Word.one.mul a = a ∧ a.mul Word.one = a) ∧
      (∀ a : Word, a.mul a.inv = Word.one ∧ a.inv.mul a = Word.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _, _ | _⟩ := b <;>
      obtain ⟨_ | _, _ | _, _ | _⟩ := c <;> rfl
  · intro a; obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩
  · intro a; obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩

def wX : Word := ⟨false, true, false⟩
def wZ : Word := ⟨false, false, true⟩
def wXZ : Word := wX.mul wZ

/-- **Dihedral of order 8.** Eight elements; `XZ` has order 4, `X` has order 2, `X (XZ) X` is
the inverse of `XZ`, and `X` is not a power of `XZ`. -/
theorem word_dihedral :
    allWords.length = 8 ∧ allWords.Nodup ∧
      wXZ ≠ Word.one ∧ wXZ.mul wXZ ≠ Word.one ∧ (wXZ.mul wXZ).mul wXZ ≠ Word.one ∧
      ((wXZ.mul wXZ).mul wXZ).mul wXZ = Word.one ∧
      wX ≠ Word.one ∧ wX.mul wX = Word.one ∧ (wX.mul wXZ).mul wX = wXZ.inv ∧
      wX ∉ [Word.one, wXZ, wXZ.mul wXZ, (wXZ.mul wXZ).mul wXZ] := by decide

/-! ## The invariant form -/

/-- **Only multiples of the identity are invariant.** -/
theorem invariant_form_iff (a b d : Int) :
    ((toRat X).tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul (toRat X)) = ⟨a, b, b, d⟩ ∧
      (toRat Z).tr.mul ((⟨a, b, b, d⟩ : M2 Rat).mul (toRat Z)) = ⟨a, b, b, d⟩) ↔
      (a = d ∧ b = 0) := by
  simp only [toRat, X, Z, M2.tr, M2.mul, M2.mk.injEq]
  constructor
  · intro ⟨⟨h1, _, _, _⟩, ⟨_, h2, _, _⟩⟩
    refine ⟨?_, ?_⟩
    · have : (a : Rat) = d := by grind
      exact_mod_cast this
    · have : (b : Rat) = 0 := by grind
      exact_mod_cast this
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> grind

/-! ## Squares of probes -/

/-- `(aX + bZ)² = (a² + b²)·1`. -/
theorem square_round (a b : Int) :
    (⟨b, a, a, -b⟩ : M2 Int).mul ⟨b, a, a, -b⟩ = ⟨a * a + b * b, 0, 0, a * a + b * b⟩ ∧
      (⟨b, a, a, -b⟩ : M2 Int) = ⟨a * X.a + b * Z.a, a * X.b + b * Z.b, a * X.c + b * Z.c,
        a * X.d + b * Z.d⟩ := by
  simp only [M2.mul, X, Z, M2.mk.injEq]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> grind

/-- An element `e₀ + e₁ X + e₂ Z + e₃ XZ` of the algebra with `X² = Z² = 1`, `XZ + ZX = 2c`. -/
structure CliffordC where
  e0 : Rat
  e1 : Rat
  e2 : Rat
  e3 : Rat
  deriving DecidableEq, Repr

/-- The product, from `ZX = 2c − XZ`, `XZ·X = 2cX − Z`, `Z·XZ = 2cZ − X`, `XZ·Z = X`,
`X·XZ = Z`, `(XZ)² = 2c XZ − 1`. -/
def mulC (c : Rat) (p q : CliffordC) : CliffordC where
  e0 := p.e0 * q.e0 + p.e1 * q.e1 + p.e2 * q.e2 + 2 * c * p.e2 * q.e1 - p.e3 * q.e3
  e1 := p.e0 * q.e1 + p.e1 * q.e0 - p.e2 * q.e3 + p.e3 * q.e2 + 2 * c * p.e3 * q.e1
  e2 := p.e0 * q.e2 + p.e2 * q.e0 + p.e1 * q.e3 - p.e3 * q.e1 + 2 * c * p.e2 * q.e3
  e3 := p.e0 * q.e3 + p.e3 * q.e0 + p.e1 * q.e2 - p.e2 * q.e1 + 2 * c * p.e3 * q.e3

/-- The relations hold in `mulC c`. -/
theorem mulC_relations (c : Rat) :
    mulC c ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨1, 0, 0, 0⟩ ∧ mulC c ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨1, 0, 0, 0⟩ ∧
      mulC c ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ ∧
      mulC c ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨2 * c, 0, 0, -1⟩ := by
  simp only [mulC, CliffordC.mk.injEq]; grind

/-- The algebra is associative for every `c`. -/
theorem mulC_assoc (c : Rat) (p q r : CliffordC) :
    mulC c (mulC c p q) r = mulC c p (mulC c q r) := by
  simp only [mulC, CliffordC.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `(aX + bZ)² = (a² + 2cab + b²)·1`. -/
theorem square_c (c a b : Rat) :
    mulC c ⟨0, a, b, 0⟩ ⟨0, a, b, 0⟩ = ⟨a * a + 2 * c * a * b + b * b, 0, 0, 0⟩ := by
  simp only [mulC, CliffordC.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

def qc (c a b : Rat) : Rat := a * a + 2 * c * a * b + b * b

/-- **Round only at `c = 0`.** The quadratic `a² + 2cab + b²` is unchanged by the quarter turn
`(a, b) ↦ (−b, a)` for all `a, b` exactly when `c = 0`; at `c = 0` it is unchanged by every
rational rotation `(a, b) ↦ (pa − qb, qa + pb)`, `p² + q² = 1`. -/
theorem round_iff (c : Rat) : (∀ a b, qc c (-b) a = qc c a b) ↔ c = 0 := by
  constructor
  · intro h
    have := h 1 1
    simp only [qc] at this
    grind
  · rintro rfl a b; simp only [qc]; grind

theorem round_rotation (p q a b : Rat) (h : p * p + q * q = 1) :
    qc 0 (p * a - q * b) (q * a + p * b) = qc 0 a b := by
  simp only [qc]
  have : (p * a - q * b) * (p * a - q * b) + (q * a + p * b) * (q * a + p * b) =
      (p * p + q * q) * (a * a + b * b) := by grind
  grind

/-! ## The matched control: the commuting law -/

/-- An element `e₀ + e₁ X + e₂ Z + e₃ XZ` of the commuting algebra, `XZ = ZX`. -/
def mulComm (p q : CliffordC) : CliffordC where
  e0 := p.e0 * q.e0 + p.e1 * q.e1 + p.e2 * q.e2 + p.e3 * q.e3
  e1 := p.e0 * q.e1 + p.e1 * q.e0 + p.e2 * q.e3 + p.e3 * q.e2
  e2 := p.e0 * q.e2 + p.e2 * q.e0 + p.e1 * q.e3 + p.e3 * q.e1
  e3 := p.e0 * q.e3 + p.e3 * q.e0 + p.e1 * q.e2 + p.e2 * q.e1

/-- `(aX + bZ)² = (a² + b²)·1 + 2ab·XZ` when `XZ = ZX`. -/
theorem square_comm (a b : Rat) :
    mulComm ⟨0, a, b, 0⟩ ⟨0, a, b, 0⟩ = ⟨a * a + b * b, 0, 0, 2 * a * b⟩ := by
  simp only [mulComm, CliffordC.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Four probes.** In the commuting law, `(aX + bZ)² = 1` exactly for `±X, ±Z`. -/
theorem comm_probes (a b : Rat) :
    mulComm ⟨0, a, b, 0⟩ ⟨0, a, b, 0⟩ = ⟨1, 0, 0, 0⟩ ↔
      ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  rw [square_comm]
  simp only [CliffordC.mk.injEq]
  constructor
  · rintro ⟨h1, -, -, h2⟩
    have hab : a * b = 0 := by grind
    rcases Rat.mul_eq_zero.mp hab with ha | hb
    · subst ha
      have : (b - 1) * (b + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h
      · right; exact ⟨rfl, Or.inl (by grind)⟩
      · right; exact ⟨rfl, Or.inr (by grind)⟩
    · subst hb
      have : (a - 1) * (a + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h
      · left; exact ⟨Or.inl (by grind), rfl⟩
      · left; exact ⟨Or.inr (by grind), rfl⟩
  · rintro (⟨ha | ha, rfl⟩ | ⟨rfl, hb | hb⟩) <;> subst_vars <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A state of the commuting law: weights on the four joint outcomes `(±1, ±1)`. -/
structure CommState where
  pp : Rat
  pm : Rat
  mp : Rat
  mm : Rat

def CommState.Valid (w : CommState) : Prop :=
  0 ≤ w.pp ∧ 0 ≤ w.pm ∧ 0 ≤ w.mp ∧ 0 ≤ w.mm ∧ w.pp + w.pm + w.mp + w.mm = 1

def CommState.x (w : CommState) : Rat := w.pp + w.pm - w.mp - w.mm
def CommState.z (w : CommState) : Rat := w.pp - w.pm + w.mp - w.mm

/-- Every state of the commuting law has its responses in the square. -/
theorem comm_response_square (w : CommState) (hw : w.Valid) :
    -1 ≤ w.x ∧ w.x ≤ 1 ∧ -1 ≤ w.z ∧ w.z ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  simp only [CommState.x, CommState.z]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Every point of the square is the response of a state (the product of two coins). -/
theorem comm_square_realised (x z : Rat) (hx : -1 ≤ x ∧ x ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
    ∃ w : CommState, w.Valid ∧ w.x = x ∧ w.z = z := by
  refine ⟨⟨(1 + x) * (1 + z) / 4, (1 + x) * (1 - z) / 4, (1 - x) * (1 + z) / 4,
    (1 - x) * (1 - z) / 4⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have : 0 ≤ (1 + x) * (1 + z) := Rat.mul_nonneg (by grind) (by grind)
    grind
  · have : 0 ≤ (1 + x) * (1 - z) := Rat.mul_nonneg (by grind) (by grind)
    grind
  · have : 0 ≤ (1 - x) * (1 + z) := Rat.mul_nonneg (by grind) (by grind)
    grind
  · have : 0 ≤ (1 - x) * (1 - z) := Rat.mul_nonneg (by grind) (by grind)
    grind
  all_goals simp only [CommState.x, CommState.z]; grind

/-- The state `½(I + xX + zZ)` of the anticommuting law, as a matrix. -/
def rho (x z : Rat) : M2 Rat := ⟨(1 + z) / 2, x / 2, x / 2, (1 - z) / 2⟩

/-- `4 det ρ = 1 − x² − z²`. -/
theorem det_rho (x z : Rat) : 4 * det (rho x z) = 1 - x * x - z * z := by
  simp only [det, rho]; grind

/-- **The corner is not a state of the anticommuting law.** `det ½(I + X + Z) = −1/4 < 0`,
while the corner `(1, 1)` is the response of the commuting state that puts all weight on
`(+1, +1)`. -/
theorem corner_not_state :
    det (rho 1 1) < 0 ∧ ∃ w : CommState, w.Valid ∧ w.x = 1 ∧ w.z = 1 := by
  refine ⟨by simp only [det, rho]; grind, ⟨1, 0, 0, 0⟩, ?_, ?_, ?_⟩
  · simp only [CommState.Valid]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [CommState.x]; grind
  · simp only [CommState.z]; grind

/-- **Cone against pyramid.** At `(x, z, t) = (3/5, 4/5, 1)`: `x² + z² = t²` (on the cone of the
anticommuting law) while `max(|x|, |z|) = 4/5 < t` (strictly inside the pyramid of the commuting
law). -/
theorem cone_not_pyramid :
    (3 / 5 : Rat) * (3 / 5) + (4 / 5) * (4 / 5) = 1 * 1 ∧ (3 / 5 : Rat) < 1 ∧ (4 / 5 : Rat) < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Forms.HarmonicQuadruple
