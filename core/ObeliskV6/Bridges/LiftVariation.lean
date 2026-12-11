import ObeliskV6.Bridges.WilsonLift

/-!
# Join: the branch response depends on the fourth-order lift through fermion parity

Lean core only. The scalar branch response on the positive-ray geometry is
`Ω(a, j)(g, h, k) = a(g) · t(j(h), j(k))`. Here `a` is the exchange character, `j` is a
fourth-order lift of conjugation `b` (`j mod 2 = b`), and `t(x, y) = [x + y ≥ 4]` is the carry of
`ℤ/4`, which represents the Bockstein `v̄_j`. Two lifts of the same `b` differ by
`j ↦ j + 2λ` with `λ` a `ℤ/2` character. On the effective group this is the lift multiplied by
fermion parity `P = T²` along `λ`.

**The variation law.** `bockstein_identity`: on the universal group `ℤ/2 × ℤ/4 × ℤ/2` with
coordinates `(a, j, λ)`, `t(j + 2λ) + t(j) + λ ∪ λ = δκ` with `κ = λ · ⌊j/2⌋`. Hence
`variation`: `Ω(a, j + 2λ) + Ω(a, j) = a ∪ λ ∪ λ + δ(a ∪ κ)`. The response changes by the class
`a λ²`.

**Backgrounds that lift to `E`.** `E = ℤ/4 ⋊ ℤ/4` (`Bridges.WilsonLift`), with `j` the
`C`-exponent.
* `pin_class_trivial`: `a² + ab = δθ` with `θ = r + a·b`, `r` the high bit of the `F`-exponent.
  This is the normal-plane Pin⁺ class `w₂ = a² + ab`, trivial on `E`.
* `swap_trivial`: `a ∪ b + b ∪ a = δ(a·b)`.
* `lift_invariant_E`: for every character `λ ∈ {a, b, a + b}` of `E`, `Ω(a, j + 2λ)` and
  `Ω(a, j)` differ by an explicit coboundary. Every background that lifts to `E` has a response
  that does not depend on the lift.

**The effective group.** `G_eff = ℤ/2 × ℤ/4^T` (`Gf`), with `a` the first coordinate and `j` the
second.
* `a_cubed_detected`: `a³` is not a coboundary. The 3-cycle `[P' | 1 | P'] + [P' | P' | P']` on
  the `ℤ/2` of `a` pairs to `1` with it. This is the fundamental class of `RP³`.
* `lift_changes_response`: `Ω(a, j + 2a)` and `Ω(a, j)` are not cohomologous on `G_eff`.
  Multiplying the lift by fermion parity along `a` changes the response, by `(−1)^{∫ a³} = −1` on
  `RP³`.

So the response is neither a bosonic response of `G_eff` alone nor independent of the lift. It
becomes lift-independent exactly where the Pin⁺ class `a² + ab` dies, on backgrounds that lift to
`E`.

Derivation, not formalized: on a closed 3-manifold with `w₁ = b`, the Wu formula gives
`∫ a λ² = ∫ (a² + ab) λ`. That is the form `Z(a, j + 2λ)/Z(a, j) = (−1)^{∫ w₂(N) λ}`.
-/
namespace ObeliskV6.Bridges.LiftVariation

open ObeliskV6.Bridges.WilsonLift
open ObeliskV6.Bridges.QuaternionClass.Twisted

/-- The carry of `ℤ/4`. -/
def t (x y : Nat) : Nat := if 4 ≤ x % 4 + y % 4 then 1 else 0

/-! ## The universal variation law -/

/-- `ℤ/2 × ℤ/4 × ℤ/2` as `Fin 16`: `8λ + 4a + j`. -/
abbrev Uv := Fin 16

def umul (g h : Uv) : Uv :=
  ⟨8 * ((g.val / 8 + h.val / 8) % 2) + 4 * ((g.val / 4 % 2 + h.val / 4 % 2) % 2)
    + (g.val % 4 + h.val % 4) % 4, by omega⟩

def ua (g : Uv) : Nat := g.val / 4 % 2
def uj (g : Uv) : Nat := g.val % 4
def ul (g : Uv) : Nat := g.val / 8

/-- The shifted lift `j + 2λ`. -/
def uJ (g : Uv) : Nat := (uj g + 2 * ul g) % 4

/-- `κ = λ · ⌊j/2⌋`. -/
def κ (g : Uv) : Nat := ul g * (uj g / 2)

/-- `t(j + 2λ) + t(j) + λ ∪ λ = δκ`: the Bockstein of `2λ`. -/
theorem bockstein_identity : ∀ g h : Uv,
    (t (uJ g) (uJ h) + t (uj g) (uj h) + ul g * ul h + d1 umul κ g h) % 2 = 0 := by
  decide

/-- `Ω(a, j + 2λ) + Ω(a, j) = a ∪ λ ∪ λ + δ(a ∪ κ)`. -/
theorem variation : ∀ g h k : Uv,
    (ua g * t (uJ h) (uJ k) + ua g * t (uj h) (uj k) + ua g * ul h * ul k
      + d2 umul (fun x y => ua x * κ y) g h k) % 2 = 0 := by
  decide +kernel

/-! ## Backgrounds that lift to `E` -/

/-- The `C`-exponent: the fourth-order lift of `b` on `E`. -/
def j (g : E) : Nat := g.val / 4

/-- `θ = r + a·b`. -/
def θ (g : E) : Nat := r g + a g * b g

/-- `a² + ab = δθ`: the normal-plane Pin⁺ class is trivial on `E`. -/
theorem pin_class_trivial : ∀ g h : E, (a g * a h + a g * b h + d1 emul θ g h) % 2 = 0 := by
  decide

/-- `a ∪ b + b ∪ a = δ(a·b)`. -/
theorem swap_trivial : ∀ g h : E,
    (a g * b h + b g * a h + d1 emul (fun x => a x * b x) g h) % 2 = 0 := by
  decide

/-- The response for the lift `j + 2λ` on `E`. -/
def ΩE (lc : E → Nat) (g h k : E) : Nat := a g * t ((j h + 2 * lc h) % 4) ((j k + 2 * lc k) % 4)

/-- The three characters `a`, `b`, `a + b`, with their cobounding 2-cochains for `a ∪ λ ∪ λ`. -/
def ηa (g h : E) : Nat := a g * θ h + a g * s h + θ g * b h
def ηb (g h : E) : Nat := a g * s h
def ηab (g h : E) : Nat := ηa g h + ηb g h + a g * (a h * b h)

def lab (g : E) : Nat := (a g + b g) % 2

/-- For every character `λ` of `E`, the responses for `j + 2λ` and `j` are cohomologous. -/
theorem lift_invariant_E :
    (∀ g h k : E, (ΩE a g h k + ΩE (fun _ => 0) g h k
      + d2 emul (fun x y => a x * (a y * (j y / 2)) + ηa x y) g h k) % 2 = 0) ∧
    (∀ g h k : E, (ΩE b g h k + ΩE (fun _ => 0) g h k
      + d2 emul (fun x y => a x * (b y * (j y / 2)) + ηb x y) g h k) % 2 = 0) ∧
    (∀ g h k : E, (ΩE lab g h k + ΩE (fun _ => 0) g h k
      + d2 emul (fun x y => a x * (lab y * (j y / 2)) + ηab x y) g h k) % 2 = 0) := by
  decide +kernel

/-! ## The effective group -/

/-- `a` on `G_eff`. -/
def ga (u : Gf) : Nat := u.val / 4

/-- `j` on `G_eff`. -/
def gj (u : Gf) : Nat := u.val % 4

/-- The response for the lift `j + 2λ` on `G_eff`. -/
def ΩG (lc : Gf → Nat) (g h k : Gf) : Nat :=
  ga g * t ((gj h + 2 * lc h) % 4) ((gj k + 2 * lc k) % 4)

/-- A cochain with odd pairing on a mod-2 cycle is not a coboundary. -/
theorem not_coboundary2 {n : Nat} (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Nat)
    (w : List (Fin n × Fin n × Fin n)) (Q : List (Fin n × Fin n))
    (hw : (faces2 mul w).Perm (Q ++ Q)) (odd : par3 f w % 2 = 1) :
    ¬ ∃ η : Fin n → Fin n → Nat, ∀ g h k, (f g h k + d2 mul η g h k) % 2 = 0 := by
  rintro ⟨η, hη⟩
  have e := sum_even (fun x : Fin n × Fin n × Fin n => f x.1 x.2.1 x.2.2 + d2 mul η x.1 x.2.1 x.2.2)
    w (fun x _ => hη _ _ _)
  rw [sum_add] at e
  have h2 : par3 (d2 mul η) w % 2 = 0 := by
    rw [par3_d2]; simp only [par2]; rw [sum_perm _ hw, sum_double]; omega
  simp only [par3] at odd h2
  omega

/-- The `RP³` cycle on the `ℤ/2` of `a`: `[P' | 1 | P'] + [P' | P' | P']`, `P' = (1, 0)`. -/
def rp3 : List (Gf × Gf × Gf) := [(4, 0, 4), (4, 4, 4)]

theorem rp3_closed : (faces2 gmul rp3).Perm ([(4, 4), (4, 4), (0, 4), (4, 0)]
    ++ [(4, 4), (4, 4), (0, 4), (4, 0)]) := by decide

/-- `a³` is not a coboundary on `G_eff`. -/
theorem a_cubed_detected :
    ¬ ∃ η : Gf → Gf → Nat, ∀ g h k, (ga g * ga h * ga k + d2 gmul η g h k) % 2 = 0 :=
  not_coboundary2 gmul (fun g h k => ga g * ga h * ga k) rp3 _ rp3_closed (by decide)

/-- `Ω(a, j + 2a) + Ω(a, j) = a³ + δ(a ∪ a·⌊j/2⌋)` on `G_eff`. -/
theorem variation_G : ∀ g h k : Gf,
    (ΩG ga g h k + ΩG (fun _ => 0) g h k + ga g * ga h * ga k
      + d2 gmul (fun x y => ga x * (ga y * (gj y / 2))) g h k) % 2 = 0 := by
  decide +kernel

/-- Multiplying the lift by fermion parity along `a` changes the response on `G_eff`. -/
theorem lift_changes_response :
    ¬ ∃ η : Gf → Gf → Nat, ∀ g h k,
      (ΩG ga g h k + ΩG (fun _ => 0) g h k + d2 gmul η g h k) % 2 = 0 := by
  rintro ⟨η, hη⟩
  apply a_cubed_detected
  refine ⟨fun x y => η x y + ga x * (ga y * (gj y / 2)), fun g h k => ?_⟩
  have h1 := hη g h k
  have h2 := variation_G g h k
  simp only [d2] at h1 h2 ⊢
  omega

end ObeliskV6.Bridges.LiftVariation
