import ObeliskV6.Bridges.WilsonLift

/-!
# Join: the higher-obstruction detector, and `Θ M Θ⁻¹ M⁻¹ = U⁻¹` in the junction group

Lean core only. The fourth-order gate module is `M₄ = ℤ/4²`, with basis `ê, m̂` and `f̂ = ê + m̂`.
Fibre orientation reversal acts on it by `−S`, `(x, y) ↦ (−y, −x)`. The junction group is the
crossed-module group `G = (M₄ ⋊ ℤ/4) / ⟨(−2f̂, 2)⟩`. Its elements are pairs `(v, ε)` with
`v ∈ ℤ/4²` and `ε ∈ ℤ/2`, and the product is
`(v, ε)(w, δ) = (v + (−S)^ε w + [ε = δ = 1] 2f̂, ε + δ)`. Write `t = (0, 1)`, which `Θ`
represents, and `P = 2f̂`, which is fermion parity. `ê`, `m̂` are represented by the dressed gates
`𝖤`, `𝖬`, and `f̂` by `𝖴 = 𝖤𝖬`.

**The group.**
* `G_group`: associativity, unit and inverses; `|G| = 32`.
* `t_sq`: `t² = P`.
* `U_sq`: `f̂² = P`.
* `commutator`: `t m̂ t⁻¹ m̂⁻¹ = −f̂ = f̂⁻¹`, which is `Θ 𝖬 Θ⁻¹ 𝖬⁻¹ = 𝖴⁻¹`.
* `conj_gates`: `t ê t⁻¹ = m̂⁻¹` and `t m̂ t⁻¹ = ê⁻¹`.
* `P_central`: `P` is central.
* `A4_normal`: `A₄ = ⟨f̂⟩` is normal.
* `quotient_abelian`, `pi1_orders`: `G/A₄` is abelian, with element orders
  `1, 2, 2, 2, 4, 4, 4, 4`. So `π₁ ≅ ℤ/4 × ℤ/2`.

**The curvatures.**
* `curvature_reversing`: with orientation reversal `−S` on the fibre, a connection `uê + vm̂` with
  `u + v` odd has curvature `(−S − I)(u, v) = −(u + v) f̂ = ±f̂`, whose double is `P`.
* `curvature_preserving`: with orientation preserved (`S`), `m̂` has curvature `ê − m̂`, and
  `2(ê − m̂) = P` too.

**The genus-one bundle.** The fibre is `Σ`, a torus with two discs removed, with
`H₁(Σ) = ⟨X, Y, D₀⟩`. Its reflection monodromy is `φ_*: X ↦ −X`, `Y ↦ Y + D₀`, `D₀ ↦ −D₀`. The
background is `χ = (1, 1, 2)` into `ℤ/4`.
* `chi_reversed`: `χ ∘ φ_* = −χ`.
* `mapping_torus`: `C F^k C⁻¹ = F^{−k}` in `E`. So `γ ↦ F^{χ(γ)}`, `s ↦ C` defines the
  background on the mapping torus.
* `boundary_klein`: its two boundary Klein bottles land on the stabilisers. On the real circle
  `s ↦ C ∈ H`; on the conjugate circle `s ↦ FC ∈ J`; and the fibre loop goes to `R = F^{χ(D₀)}`.
  These are the backgrounds `K_H`, `K_J` of `Bridges.KleinBackgrounds`, whose relative sign is `1`.

Derivation, not formalized: by relative fibre integration and the projection formula,
`z = p_! ε₃ = ℓ` and `p_! 𝔬₄ = s ℓ` on the base torus, so `∫ 𝔬₄ = 1`. A genus-zero fibre forces
`b = 0` on the base, so a handle is needed.
-/
namespace ObeliskV6.Bridges.CrossedJunction

open ObeliskV6.Bridges.QuaternionClass.Twisted
open ObeliskV6.Bridges.WilsonLift

/-- `G` as `Fin 32`: `16ε + 4x + y` is `(xê + ym̂, ε)`. -/
abbrev G := Fin 32

def ex (g : G) : Nat := g.val % 16 / 4
def ey (g : G) : Nat := g.val % 4
def eε (g : G) : Nat := g.val / 16

def mk (x y ε : Nat) : G := ⟨16 * (ε % 2) + 4 * (x % 4) + y % 4, by omega⟩

/-- `(v, ε)(w, δ) = (v + (−S)^ε w + [ε = δ = 1] 2f̂, ε + δ)`. -/
def gmul (g h : G) : G :=
  let wx := if eε g = 0 then ex h else 4 - ey h
  let wy := if eε g = 0 then ey h else 4 - ex h
  let c := if eε g = 1 ∧ eε h = 1 then 2 else 0
  mk (ex g + wx + c) (ey g + wy + c) (eε g + eε h)

def one : G := mk 0 0 0
def eh : G := mk 1 0 0
def mh : G := mk 0 1 0
def fh : G := mk 1 1 0
def t : G := mk 0 0 1
def P : G := mk 2 2 0

def ginv (g : G) : G := ((List.finRange 32).find? fun h => gmul g h = one).getD one

theorem G_group : (∀ a b c : G, gmul (gmul a b) c = gmul a (gmul b c)) ∧
    (∀ a : G, gmul one a = a ∧ gmul a one = a) ∧ (∀ a : G, gmul a (ginv a) = one) := by
  decide +kernel

theorem t_sq : gmul t t = P := by decide
theorem U_sq : gmul fh fh = P := by decide
theorem U_is_EM : gmul eh mh = fh := by decide

/-- `Θ 𝖬 Θ⁻¹ 𝖬⁻¹ = 𝖴⁻¹`. -/
theorem commutator : gmul (gmul (gmul t mh) (ginv t)) (ginv mh) = ginv fh := by decide

theorem conj_gates : gmul (gmul t eh) (ginv t) = ginv mh ∧ gmul (gmul t mh) (ginv t) = ginv eh := by
  decide

theorem P_central : ∀ g : G, gmul P g = gmul g P := by decide

/-- `A₄ = ⟨f̂⟩ = {0, f̂, 2f̂, 3f̂}`. -/
def inA4 (g : G) : Bool := eε g = 0 && ex g = ey g

theorem A4_normal : ∀ g a : G, inA4 a = true → inA4 (gmul (gmul g a) (ginv g)) = true := by
  decide +kernel

/-- `G/A₄` is abelian. -/
theorem quotient_abelian : ∀ g h : G,
    inA4 (gmul (gmul (gmul g h) (ginv g)) (ginv h)) = true := by
  decide +kernel

/-- The order of `g` modulo `A₄`. -/
def qorder (g : G) : Nat :=
  if inA4 g then 1 else if inA4 (gmul g g) then 2
  else if inA4 (gmul (gmul g g) (gmul g g)) then 4 else 0

/-- Element orders in `G/A₄` (each class has 4 representatives): `π₁ ≅ ℤ/4 × ℤ/2`. -/
theorem pi1_orders :
    ((List.finRange 32).map qorder).count 1 = 4 ∧ ((List.finRange 32).map qorder).count 2 = 12 ∧
      ((List.finRange 32).map qorder).count 4 = 16 := by
  decide

/-! ## Curvatures -/

/-- `−S − I` on `ℤ/4²`. -/
def revMinusI (u v : Nat) : Nat × Nat := ((4 * 4 - v - u) % 4, (4 * 4 - u - v) % 4)

theorem curvature_reversing : ∀ u v : Fin 4, (u.val + v.val) % 2 = 1 →
    revMinusI u.val v.val = ((4 - (u.val + v.val) % 4) % 4, (4 - (u.val + v.val) % 4) % 4) ∧
    ((2 * (revMinusI u.val v.val).1) % 4, (2 * (revMinusI u.val v.val).2) % 4) = (2, 2) := by
  decide

/-- `S − I` applied to `m̂ = (0, 1)` is `ê − m̂ = (1, 3)`, and its double is `2f̂`. -/
theorem curvature_preserving :
    ((1 + 4 - 0) % 4, (0 + 4 - 1) % 4) = (1, 3) ∧ ((2 * 1) % 4, (2 * 3) % 4) = (2, 2) := by
  decide

/-! ## The genus-one bundle -/

/-- `χ` on `(X, Y, D₀)`, in `ℤ/4`. -/
def χ (x y d : Int) : Int := (x + y + 2 * d) % 4

/-- `φ_*`: `X ↦ −X`, `Y ↦ Y + D₀`, `D₀ ↦ −D₀`, on coordinates. -/
def φ (x y d : Int) : Int × Int × Int := (-x, y, y - d)

theorem chi_reversed : ∀ x y d : Fin 4,
    (χ (φ x.val y.val d.val).1 (φ x.val y.val d.val).2.1 (φ x.val y.val d.val).2.2
      + χ x.val y.val d.val) % 4 = 0 := by
  decide

/-- `C F^k C⁻¹ = F^{−k}`: `F^k = k`, `C = 4`, `C⁻¹ = 12`. -/
theorem mapping_torus : ∀ k : Fin 4,
    emul (emul 4 ⟨k.val, by omega⟩) 12 = ⟨(4 - k.val) % 4, by omega⟩ := by
  decide

/-- The boundary circles: `s ↦ C ∈ H` on the real side, `s ↦ FC ∈ J` on the conjugate side, and
the fibre loop `D₀ ↦ F^{χ(D₀)} = F² = R`, in both stabilisers. -/
theorem boundary_klein : inH 4 = true ∧ inJ 5 = true ∧ χ 0 0 1 = 2 ∧ inH 2 = true ∧
    inJ 2 = true := by
  decide

end ObeliskV6.Bridges.CrossedJunction
