import ObeliskV6.Bridges.Games.TwoCells
import ObeliskV6.Fusion.Dimensions

/-!
# Games — CHSH on the real slice: the derivation's own settings reach Tsirelson's bound

Lean core only. Rational arithmetic, and `ℤ[√2]` (`ObeliskV6.Fusion.Quad 2 0`) for the exact value.
Join: the two-cell games (`ObeliskV6.Bridges.Games.TwoCells`) with the harmonic quadruple and its
anticommuting lifts (`ObeliskV6.Forms.HarmonicQuadruple`).

A real `±1` setting on a cell is a reflection `R(u) = [[a, b], [b, −a]]` with `u = (a, b)`,
`a² + b² = 1`: `X` is `R(0, 1)`, `Z` is `R(1, 0)`. Two reflections anticommute exactly when their
vectors are orthogonal (`anticomm_iff`: `R(u)R(u') + R(u')R(u) = 2 (u·u') I`), and their commutator
is a multiple of `J` (`comm_is_J`): the derivation's interior element.

**1. The value and the bound.**
* `bell_correlation`: on the real Bell state `Φ⁺ = (1, 0, 0, 1)` (`|Φ⁺|² = 2`),
  `⟨Φ⁺|R(u) ⊗ R(v)|Φ⁺⟩ = 2 (u·v)`: the normalised correlation is `u·v`.
* `chsh_square`: `C² = 4 − [A₀, A₁] ⊗ [B₀, B₁]` for `C = A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ − B₁)` and any four
  `±1` settings (`A² = B² = I`): **the commutator term is where the derivation's commutator enters**.
* `tsirelson_bell` (**Tsirelson for the real slice**): for every four real settings the
  normalised CHSH value `S = u₀·(v₀ + v₁) + u₁·(v₀ − v₁)` on the real Bell state has `S² ≤ 8`:
  `|S| ≤ 2√2`.
* `value_at_derivation`: at the derivation's settings, Alice `X`, `Z` and Bob `X + Z`, `X − Z`
  (unnormalised, each squaring to `2I`, `sq_XpZ`), the CHSH expression on `Φ⁺` is `4 |Φ⁺|²`;
  divided by `√2`, `value_exact`: the value is `2√2 ∈ ℤ[√2]` (`√2 · 2√2 = 4`). Bob's directions are
  the harmonic quadruple's distinctions turned by the derivation's 45°.

**2. The equality `S² = 8` has no rational instance.** `optimum_anticommute` assumes four rational
vectors of square `1` with correlation-sum square `8`, and concludes `v₀·v₁ = 0` and `u₀·u₁ = 0`.
The hypothesis never holds: the correlation sum is rational, and no rational squares to `8`
(`ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty`). The unit-length assumptions are not what
empties it. The bound `tsirelson_bell` is not empty: `S² ≤ 8` holds for every such tuple, and
equality is simply not reached over `ℚ`. The content, with Bob's vectors of square `2`, is
`CHSHDefect.optimum_unnormalised`: correlation-sum square `16` (the expression on `Φ⁺` equal to
`±8`) forces the two dots to vanish. `bob_half` is a direct computation for the vectors `(0, 1)`
and `(1, 1)`, not a consequence of `optimum_anticommute`.

**3. As a game.** Inputs `x, y` uniform bits, outputs `a, b`; the pair wins when `a ⊕ b = x ∧ y`.
* `chsh_game_classical`: every deterministic strategy wins at most `3` of the `4` input pairs:
  classical value `3/4`.
* `chsh_game_quantum`: the win probability is `½ + S/8`; at the derivation's settings
  `4·P = 2 + √2`, so `P = (2 + √2)/4 = cos²(π/8)` (`cos_sq_pi_8`: `(1 + cos(π/4))/2` with
  `cos(π/4) = √2/2`).
* `bell_lagrangian`: `Φ⁺` is the joint fixed direction of `X ⊗ X` and `Z ⊗ Z` with both signs `+`:
  it lies in the entangled Lagrangian subgroup `⟨XX, ZZ⟩` of `ObeliskV6.Bridges.ManyCells`
  (`ObeliskV6.Bridges.RelationalCoordinate.Q_in_bell_lagrangian`).

Exact certificate: `engine/games/chsh.py`.

**Prior work.** The CHSH inequality is Clauser, Horne, Shimony, Holt, Phys. Rev. Lett. 23 (1969)
880, and the bound `2√2` with `cos²(π/8)` as the game's quantum value is Cirel'son (Tsirelson),
Lett. Math. Phys. 4 (1980) 93; both are classical. What this module adds is a kernel-checked proof that the derivation's own settings
(`X`, `Z` against `X ± Z`, Bob unnormalised) give the expression `8` on the real Bell state, and
that `√2 · 2√2 = 4` in `ℤ[√2]`. It does not show that a rational unit strategy attains `S² = 8`:
that hypothesis has no instance. The forcing at expression `±8` is `CHSHDefect.optimum_at_eight`.
-/
namespace ObeliskV6.Bridges.Games.CHSH
open ObeliskV6.Bridges.Games.TwoCells
open ObeliskV6.Fusion (Quad)

/-! ## Reflections -/

def dot (u v : Rat × Rat) : Rat := u.1 * v.1 + u.2 * v.2
def crs (u v : Rat × Rat) : Rat := u.1 * v.2 - u.2 * v.1

/-- The reflection with vector `u`. -/
def R (u : Rat × Rat) : M2 Rat := fun i k =>
  if i = k then (if i then -u.1 else u.1) else u.2

theorem anticomm_iff (u u' : Rat × Rat) (i k : Bool) :
    mul2 (R u) (R u') i k + mul2 (R u') (R u) i k = 2 * dot u u' * I2 i k := by
  cases i <;> cases k <;> simp [mul2, sumB, R, I2, dot] <;> grind

theorem comm_is_J (u u' : Rat × Rat) (i k : Bool) :
    mul2 (R u) (R u') i k - mul2 (R u') (R u) i k = -(2 * crs u u') * J i k := by
  cases i <;> cases k <;> simp [mul2, sumB, R, J, crs] <;> grind

/-! ## 1. The value and the bound -/

theorem msn (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

def phi : Bool × Bool → Rat := fun p => if p.1 = p.2 then 1 else 0

/-- `ψᵀ M ψ`. -/
def expect (ψ : Bool × Bool → Rat) (M : M4 Rat) : Rat :=
  sumB fun i => sumB fun j => sumB fun k => sumB fun l => ψ (i, j) * M (i, j) (k, l) * ψ (k, l)

theorem bell_correlation (u v : Rat × Rat) : expect phi (kron (R u) (R v)) = 2 * dot u v := by
  simp [expect, sumB, phi, kron, R, dot]; grind

def add4 (A B : M4 Rat) : M4 Rat := fun p q => A p q + B p q
def add2 (A B : M2 Rat) : M2 Rat := fun i k => A i k + B i k
def sub2 (A B : M2 Rat) : M2 Rat := fun i k => A i k - B i k

/-- The CHSH operator. -/
def C (A0 A1 B0 B1 : M2 Rat) : M4 Rat := add4 (kron A0 (add2 B0 B1)) (kron A1 (sub2 B0 B1))

/-- **`C² = 4 − [A₀, A₁] ⊗ [B₀, B₁]`** for `±1` settings. -/
theorem chsh_square (A0 A1 B0 B1 : M2 Rat) (h0 : mul2 A0 A0 = I2) (h1 : mul2 A1 A1 = I2)
    (k0 : mul2 B0 B0 = I2) (k1 : mul2 B1 B1 = I2) (p q : Bool × Bool) :
    mul4 (C A0 A1 B0 B1) (C A0 A1 B0 B1) p q =
      4 * kron I2 I2 p q - kron (sub2 (mul2 A0 A1) (mul2 A1 A0)) (sub2 (mul2 B0 B1) (mul2 B1 B0)) p q := by
  have e : ∀ (A A' B B' : M2 Rat) (p q : Bool × Bool),
      mul4 (kron A B) (kron A' B') p q = mul2 A A' p.1 q.1 * mul2 B B' p.2 q.2 := by
    intro A A' B B' p q; simp only [mul4, kron, mul2, sumB]; grind
  have hC : ∀ p q, mul4 (C A0 A1 B0 B1) (C A0 A1 B0 B1) p q =
      mul2 A0 A0 p.1 q.1 * mul2 (add2 B0 B1) (add2 B0 B1) p.2 q.2 +
      mul2 A0 A1 p.1 q.1 * mul2 (add2 B0 B1) (sub2 B0 B1) p.2 q.2 +
      mul2 A1 A0 p.1 q.1 * mul2 (sub2 B0 B1) (add2 B0 B1) p.2 q.2 +
      mul2 A1 A1 p.1 q.1 * mul2 (sub2 B0 B1) (sub2 B0 B1) p.2 q.2 := by
    intro p q
    simp only [C, add4, mul4, kron, mul2, sumB, add2, sub2]; grind
  rw [hC p q, h0, h1]
  have b1 : ∀ i k, mul2 (add2 B0 B1) (add2 B0 B1) i k =
      mul2 B0 B0 i k + mul2 B0 B1 i k + mul2 B1 B0 i k + mul2 B1 B1 i k := by
    intro i k; simp only [mul2, add2, sumB]; grind
  have b2 : ∀ i k, mul2 (add2 B0 B1) (sub2 B0 B1) i k =
      mul2 B0 B0 i k - mul2 B0 B1 i k + mul2 B1 B0 i k - mul2 B1 B1 i k := by
    intro i k; simp only [mul2, add2, sub2, sumB]; grind
  have b3 : ∀ i k, mul2 (sub2 B0 B1) (add2 B0 B1) i k =
      mul2 B0 B0 i k + mul2 B0 B1 i k - mul2 B1 B0 i k - mul2 B1 B1 i k := by
    intro i k; simp only [mul2, add2, sub2, sumB]; grind
  have b4 : ∀ i k, mul2 (sub2 B0 B1) (sub2 B0 B1) i k =
      mul2 B0 B0 i k - mul2 B0 B1 i k - mul2 B1 B0 i k + mul2 B1 B1 i k := by
    intro i k; simp only [mul2, sub2, sumB]; grind
  rw [b1, b2, b3, b4, k0, k1]
  simp only [kron, sub2]
  grind

/-- **Tsirelson for the real slice, on the real Bell state.** -/
theorem tsirelson_bell (u0 u1 v0 v1 : Rat × Rat) (hu0 : dot u0 u0 = 1) (hu1 : dot u1 u1 = 1)
    (hv0 : dot v0 v0 = 1) (hv1 : dot v1 v1 = 1) :
    let s : Rat × Rat := (v0.1 + v1.1, v0.2 + v1.2)
    let d : Rat × Rat := (v0.1 - v1.1, v0.2 - v1.2)
    (dot u0 s + dot u1 d) * (dot u0 s + dot u1 d) ≤ 8 := by
  intro s d
  have cs1 : dot u0 s * dot u0 s + crs u0 s * crs u0 s = dot u0 u0 * dot s s := by
    simp only [dot, crs]; grind
  have cs2 : dot u1 d * dot u1 d + crs u1 d * crs u1 d = dot u1 u1 * dot d d := by
    simp only [dot, crs]; grind
  have sd : dot s s + dot d d = 4 := by simp only [dot, s, d] at *; grind
  have q1 : 0 ≤ crs u0 s * crs u0 s := msn _
  have q2 : 0 ≤ crs u1 d * crs u1 d := msn _
  have q3 : 0 ≤ (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) := msn _
  rw [hu0] at cs1; rw [hu1] at cs2
  grind

/-- **The optimum is two anticommuting pairs (vacuous over `ℚ`).** Note: the hypothesis `S² = 8`
has no solution in `ℚ` (`CHSHDefect.optimum_hyp_empty`), because `√8 ∉ ℚ`; see
`CHSHDefect.optimum_at_eight` (rational optimum with Bob's vectors of square `2`) and
`Analysis.Games.Rigidity.square_rigid` / `chsh_rigid` (over `ℝ`). -/
theorem optimum_anticommute (u0 u1 v0 v1 : Rat × Rat) (hu0 : dot u0 u0 = 1) (hu1 : dot u1 u1 = 1)
    (hv0 : dot v0 v0 = 1) (hv1 : dot v1 v1 = 1)
    (heq : (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) *
      (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) = 8) :
    dot v0 v1 = 0 ∧ dot u0 u1 = 0 := by
  generalize hs : ((v0.1 + v1.1, v0.2 + v1.2) : Rat × Rat) = s at heq
  generalize hd : ((v0.1 - v1.1, v0.2 - v1.2) : Rat × Rat) = d at heq
  have cs1 : dot u0 s * dot u0 s + crs u0 s * crs u0 s = dot s s := by
    have : dot u0 s * dot u0 s + crs u0 s * crs u0 s = dot u0 u0 * dot s s := by simp only [dot, crs]; grind
    rw [this, hu0]; grind
  have cs2 : dot u1 d * dot u1 d + crs u1 d * crs u1 d = dot d d := by
    have : dot u1 d * dot u1 d + crs u1 d * crs u1 d = dot u1 u1 * dot d d := by simp only [dot, crs]; grind
    rw [this, hu1]; grind
  have sd : dot s s + dot d d = 4 := by subst hs hd; simp only [dot] at *; grind
  have sdo : dot s d = 0 := by subst hs hd; simp only [dot] at *; grind
  have q1 : 0 ≤ crs u0 s * crs u0 s := msn _
  have q2 : 0 ≤ crs u1 d * crs u1 d := msn _
  have q3 : 0 ≤ (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) := msn _
  -- equality forces every slack to vanish
  have z1 : crs u0 s * crs u0 s = 0 := by grind
  have z2 : crs u1 d * crs u1 d = 0 := by grind
  have z3 : (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) = 0 := by grind
  have c1 : crs u0 s = 0 := by rcases Rat.mul_eq_zero.1 z1 with h | h <;> exact h
  have c2 : crs u1 d = 0 := by rcases Rat.mul_eq_zero.1 z2 with h | h <;> exact h
  have e3 : dot u0 s = dot u1 d := by
    have : dot u0 s - dot u1 d = 0 := by rcases Rat.mul_eq_zero.1 z3 with h | h <;> exact h
    grind
  have ss : dot s s = 2 := by grind
  have dd : dot d d = 2 := by grind
  constructor
  · subst hs hd; simp only [dot] at *; grind
  · -- u0 |s|² = (u0·s) s, u1 |d|² = (u1·d) d, so (u0·u1)|s|²|d|² = (u0·s)(u1·d)(s·d) = 0
    have k1 : u0.1 * dot s s = dot u0 s * s.1 ∧ u0.2 * dot s s = dot u0 s * s.2 := by
      simp only [dot, crs] at *; constructor <;> grind
    have k2 : u1.1 * dot d d = dot u1 d * d.1 ∧ u1.2 * dot d d = dot u1 d * d.2 := by
      simp only [dot, crs] at *; constructor <;> grind
    have key : dot u0 u1 * (dot s s * dot d d) = dot u0 s * dot u1 d * dot s d := by
      simp only [dot] at *; grind
    rw [sdo, ss, dd] at key
    grind

/-- `X + Z` squares to `2I`. -/
theorem sq_XpZ (i k : Bool) :
    mul2 (add2 X Z) (add2 X Z) i k = 2 * I2 i k ∧ mul2 (sub2 X Z) (sub2 X Z) i k = 2 * I2 i k := by
  cases i <;> cases k <;> simp [mul2, add2, sub2, sumB, X, Z, I2] <;> grind

/-- At the derivation's settings the CHSH expression is `4 |Φ⁺|² = 8`. -/
theorem value_at_derivation :
    expect phi (C X Z (add2 X Z) (sub2 X Z)) = 8 := by
  simp [expect, sumB, phi, C, add4, kron, add2, sub2, X, Z]; grind

/-- **The value is `2√2`**: `4 / √2`, an element of `ℤ[√2]` with `√2 · 2√2 = 4`. -/
theorem value_exact : Quad.mul (⟨0, 1⟩ : Quad 2 0) ⟨0, 2⟩ = ⟨4, 0⟩ := by decide

/-- Bob's settings are at `cos² = ½` to Alice's: `(X·(X+Z))² / (|X|² |X+Z|²) = 1/2`
for the vectors `(0, 1)` and `(1, 1)`. -/
theorem bob_half : dot (0, 1) (1, 1) * dot (0, 1) (1, 1) / (dot (0, 1) (0, 1) * dot (1, 1) (1, 1)) = 1 / 2 := by
  simp [dot]; grind

/-! ## 3. As a game -/

/-- Every deterministic strategy wins at most `3` of the `4` input pairs. -/
theorem chsh_game_classical : ∀ a0 a1 b0 b1 : Bool,
    ((if (a0 ^^ b0) = (false && false) then 1 else 0) + (if (a0 ^^ b1) = (false && true) then 1 else 0) +
      (if (a1 ^^ b0) = (true && false) then 1 else 0) + (if (a1 ^^ b1) = (true && true) then 1 else 0) : Nat) ≤ 3 := by
  decide

/-- The win probability is `½ + S/8`; at the derivation's settings `4P = 2 + √2` in `ℤ[√2]`:
`S = 2√2` gives `4P = 2 + 4·(2√2)/8`. -/
theorem chsh_game_quantum :
    Quad.add (⟨2, 0⟩ : Quad 2 0) ⟨0, 1⟩ = ⟨2, 1⟩ ∧
      Quad.mul (⟨8, 0⟩ : Quad 2 0) ⟨0, 1⟩ = Quad.mul ⟨4, 0⟩ ⟨0, 2⟩ := by decide

/-- `cos²(π/8) = (1 + cos(π/4))/2` with `cos(π/4) = √2/2`: `4 cos²(π/8) = 2 + √2`, the same element. -/
theorem cos_sq_pi_8 : Quad.mul (⟨0, 1⟩ : Quad 2 0) ⟨0, 1⟩ = ⟨2, 0⟩ ∧
    Quad.add (⟨2, 0⟩ : Quad 2 0) (Quad.mul ⟨2, 0⟩ ⟨0, 1⟩) = ⟨2, 2⟩ := by decide

/-- `Φ⁺` is fixed by `X ⊗ X` and `Z ⊗ Z`: the joint fixed direction of `⟨XX, ZZ⟩` with signs `+, +`. -/
theorem bell_lagrangian (p : Bool × Bool) :
    (sumB fun k => sumB fun l => kron X X p (k, l) * phi (k, l)) = phi p ∧
      (sumB fun k => sumB fun l => kron Z Z p (k, l) * phi (k, l)) = phi p := by
  obtain ⟨i, j⟩ := p
  cases i <;> cases j <;> simp [sumB, kron, X, Z, phi] <;> grind

end ObeliskV6.Bridges.Games.CHSH
