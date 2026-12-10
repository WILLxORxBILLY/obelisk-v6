import ObeliskV6.Bridges.HermitianBoundary
import Obelisk.Readings.CliffordCube

/-!
# Join: the invariants are the strata of the spin factor, for every `n`

Lean core only. The general form of `Bridges.FormBoundary` (`n = 2`) and
`Bridges.HermitianBoundary` (`n = 3`), stated once over an ordered field, with no matrix of
size `2ⁿ`.

**The algebra.** `SF α n` is the spin factor `V_n = α·1 ⊕ αⁿ`: an element is `t·1 + Σ vᵢγᵢ`.
The symmetrised product (`jmul`) is `(s, u)∘(t, v) = (st + u·v, sv + tu)`; the Jordan norm is
`N(t, v) = t² − v·v` (`norm`).
* `jmul_comm`, `one_jmul`: commutative with unit `1`.
* `gamma_sq`: `γᵢ∘γᵢ = 1`; `gamma_anti`: `γᵢ∘γⱼ = 0` for `i ≠ j` (they anticommute).
* `jmul_self`: every element satisfies `a∘a − 2t·a + N(a)·1 = 0`; so `N` is the constant term of
  the minimal polynomial of a rank-two Jordan algebra. `norm_one = 1`, `norm_gamma = −1`.
* `psd_iff_dual`: the positive cone `0 ≤ t`, `0 ≤ N` (`PSD`) is exactly the set of `a` with
  `⟨a, b∘b⟩ ≥ 0` for every `b`: the cone dual to the squares, defined with no square root.

**The concrete realisation** (`Readings.CliffordCube`). `actF` is `Obelisk.CliffordCube.action`
indexed by `Fin n` (`action_eq_actF`). `actF_anticomm`: `(x·γ)(y·γ) + (y·γ)(x·γ) = 2(x·y)`;
`realise_jordan`: `a ↦ t + x·γ` carries `2(a∘b)` to `R(a)R(b) + R(b)R(a)`. So the abstract
spin factor is the Jordan algebra spanned by `1` and `n` anticommuting signed matrices.

**The main theorem, for every `n`.** A point `p = (r, θ, h)` is read with `x ∈ αⁿ`, `r ≥ 0`,
`r² = x·x` (`Reads`). For `c > 0` the state is `ρ = c(1 + x·γ)`, `ω = c·1`, and the remainder
`D = ρ − hω` (`remainder`, `remainder_eq`). `norm_remainder`: `N(D) = c²((1 − h)² − r²)`; at
`c = 1` exactly `(1 − h)² − r²` (`norm_remainder_one`). Then:
* `pointA_iff`: `r = 0 ∧ h = 1` ⟺ `D = 0`.
* `interface_iff`: `OnLateralInterface p` ⟺ `0 ≤ h ≤ 1`, `N(D) = 0`, `D ≠ 0`.
* `interior_iff`: `InInterior p` ⟺ `0 ≤ h` and `D` positive definite.
* `exterior_iff`: `IsExteriorSite p` ⟺ `0 ≤ h < 1` and `N(D) ≤ 0`;
  `strict_exterior_iff`: off `Γ₀` ⟺ `N(D) < 0`.
* `inCone_iff`: `InCone p` ⟺ `0 ≤ h ≤ 1` and `D` positive semidefinite.
* `isCell_iff`: `IsCell p` ⟺ `0 ≤ h < 1`, `N(D) ≤ 0` and `ρ` positive semidefinite.
The instances: `form_two` joins `n = 2`, `c = ½` to `BinaryForm.remainder` (`det`, `PSD`,
`PosDef` agree); `herm_three` joins `n = 3` to `HermitianBoundary.remainderH` (`detM`, `PSD`).

**The group.** `refl`: the reflection of `αⁿ` along any `u` with `u·u ≠ 0`
(`v ↦ v − 2(u·v)/(u·u) u`); `boost`: `(t, vᵢ) ↦ (Ct + Svᵢ, St + Cvᵢ)` with `C² − S² = 1`,
`C > 0`. Both keep `N` (`norm_refl`, `norm_boost`) and the positive cone (`psd_refl`,
`psd_boost`, `posDef_refl`, `posDef_boost`), so they keep every stratum. That reflections
generate `O(n)` (Cartan–Dieudonné) and that these, with the boosts, generate the orthochronous
group `O⁺(1, n)`, covered by `Pin(1, n)`, is classical and not restated here.

**What changes with `n`: the isotropic set.** A null ray is `ℓ = (1, u)` with `u·u = 1` (the
boundary of the cone, a rank-one element). It is isotropic for `D = (τ, x)` when `⟨D, ℓ⟩ = 0`.
`isotropic_sphere`: for `x·x ≠ 0`, `ℓ` is isotropic ⟺ `x·u = −τ` and
`|u − c|² = −N(D)/(x·x)`, `c = −(τ/(x·x)) x`: a sphere in the hyperplane `x·(u − c) = 0`
(`center_in_plane`) of radius² `−N(D)/(x·x)`. So an exterior element (`N < 0`) has a sphere
`S^(n−2)` of isotropic null rays (two points at `n = 2`, a circle at `n = 3`), a boundary element
exactly one (`isotropic_boundary`: the ray of `D` itself), an interior element none
(`isotropic_interior`). `hval_eq_pair`: the value `w†Qw` of `Forms.Hermitian` is `⟨Q, ℓ(w)⟩` for
the null element `ℓ(w)` (`bloch_null`); so `Hermitian.Z_isotropic_circle` is this sphere at
`n = 3`, `D = Z`: `Z_sphere`.
-/
namespace ObeliskV6.Bridges.SpinFactor

open Obelisk
open Lean.Grind

/-! ## The spin factor -/

section Algebra

variable {α : Type} [CommRing α]

abbrev Vec (α : Type) (n : Nat) := Fin n → α

def tail {n : Nat} (x : Vec α (n + 1)) : Vec α n := fun i => x i.succ

/-- The dot product of `αⁿ`. -/
def dot : (n : Nat) → Vec α n → Vec α n → α
  | 0, _, _ => 0
  | n + 1, u, v => u 0 * v 0 + dot n (tail u) (tail v)

theorem dot_comm (n : Nat) (u v : Vec α n) : dot n u v = dot n v u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot]; rw [ih]; grind

theorem dot_lin (n : Nat) (a b : α) (u v w : Vec α n) :
    dot n (fun i => a * u i + b * v i) w = a * dot n u w + b * dot n v w := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [dot]
    have e : tail (fun i => a * u i + b * v i) = fun i => a * tail u i + b * tail v i := rfl
    rw [e, ih]; grind

theorem dot_lin_right (n : Nat) (a b : α) (u v w : Vec α n) :
    dot n w (fun i => a * u i + b * v i) = a * dot n w u + b * dot n w v := by
  rw [dot_comm, dot_lin, dot_comm n u, dot_comm n v]

theorem dot_smul (n : Nat) (a : α) (u w : Vec α n) : dot n (fun i => a * u i) w = a * dot n u w := by
  have := dot_lin n a 0 u u w
  simp only [Semiring.zero_mul, Semiring.add_zero] at this
  rw [this]

theorem dot_zero_left (n : Nat) (w : Vec α n) : dot n (fun _ => 0) w = 0 := by
  have := dot_smul n 0 w w
  simp only [Semiring.zero_mul] at this
  exact this

theorem dot_zero_of (n : Nat) (u w : Vec α n) (h : ∀ i, u i = 0) : dot n u w = 0 := by
  have : u = fun _ => 0 := funext h
  rw [this, dot_zero_left]

/-- The basis vector `eᵢ`. -/
def basis {n : Nat} (i : Fin n) : Vec α n := fun j => if j = i then 1 else 0

theorem dot_basis (n : Nat) (i : Fin n) (w : Vec α n) : dot n (basis i) w = w i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [dot]
    cases i using Fin.cases with
    | zero =>
      have : tail (basis (0 : Fin (n + 1)) : Vec α (n + 1)) = fun _ => 0 := by
        funext j; simp only [tail, basis]; simp [Fin.succ_ne_zero]
      rw [this, dot_zero_left]; simp [basis]; grind
    | succ j =>
      have : tail (basis j.succ : Vec α (n + 1)) = basis j := by
        funext k; simp only [tail, basis, Fin.succ_inj]
      rw [this, ih]
      simp only [basis, (Fin.succ_ne_zero j).symm, ite_false, Semiring.zero_mul, tail]
      grind

theorem basis_self {n : Nat} (i : Fin n) : (basis i : Vec α n) i = 1 := by simp [basis]

/-- An element `t·1 + Σ vᵢγᵢ` of the spin factor `V_n`. -/
structure SF (α : Type) (n : Nat) where
  t : α
  v : Vec α n

omit [CommRing α] in
theorem SF.ext' {n : Nat} {a b : SF α n} (h1 : a.t = b.t) (h2 : ∀ i, a.v i = b.v i) : a = b := by
  obtain ⟨t, v⟩ := a; obtain ⟨t', v'⟩ := b
  simp only at h1 h2
  rw [h1, show v = v' from funext h2]

variable {n : Nat}

/-- The symmetrised product `(s, u)∘(t, v) = (st + u·v, sv + tu)`. -/
def jmul (a b : SF α n) : SF α n := ⟨a.t * b.t + dot n a.v b.v, fun i => a.t * b.v i + b.t * a.v i⟩

def one : SF α n := ⟨1, fun _ => 0⟩

def gamma (i : Fin n) : SF α n := ⟨0, basis i⟩

/-- The Jordan norm `N(t, v) = t² − v·v`. -/
def norm (a : SF α n) : α := a.t * a.t - dot n a.v a.v

/-- Half the trace pairing: `⟨a, b⟩ = st + u·v`. -/
def pair (a b : SF α n) : α := a.t * b.t + dot n a.v b.v

theorem jmul_comm (a b : SF α n) : jmul a b = jmul b a := by
  apply SF.ext' <;> simp only [jmul]
  · rw [dot_comm]; grind
  · intro i; grind

theorem one_jmul (a : SF α n) : jmul one a = a := by
  apply SF.ext' <;> simp only [jmul, one]
  · rw [dot_zero_left]; grind
  · intro i; grind

theorem gamma_sq (i : Fin n) : jmul (gamma i) (gamma i) = (one : SF α n) := by
  apply SF.ext' <;> simp only [jmul, gamma, one]
  · rw [dot_basis]; simp only [basis, ite_true]; grind
  · intro j; grind

theorem gamma_anti (i j : Fin n) (h : i ≠ j) : jmul (gamma i) (gamma j) = (⟨0, fun _ => 0⟩ : SF α n) := by
  apply SF.ext' <;> simp only [jmul, gamma]
  · rw [dot_basis]; simp only [basis, h, ite_false]; grind
  · intro k; grind

/-- **The minimal polynomial.** `a∘a = 2t·a − N(a)·1`. -/
theorem jmul_self (a : SF α n) :
    jmul a a = ⟨2 * a.t * a.t - norm a, fun i => 2 * a.t * a.v i - norm a * (one : SF α n).v i⟩ := by
  apply SF.ext' <;> simp only [jmul, norm, one]
  · grind
  · intro i; grind

theorem norm_one : norm (one : SF α n) = 1 := by
  simp only [norm, one]; rw [dot_zero_left]; grind

theorem norm_gamma (i : Fin n) : norm (gamma i : SF α n) = -1 := by
  simp only [norm, gamma]; rw [dot_basis]; simp only [basis, ite_true]; grind

/-- `⟨a, b∘b⟩ = t(s² + u·u) + 2s(v·u)`. -/
theorem pair_sq (a b : SF α n) :
    pair a (jmul b b) = a.t * (b.t * b.t + dot n b.v b.v) + 2 * b.t * dot n a.v b.v := by
  simp only [pair, jmul]
  have := dot_lin_right n b.t b.t b.v b.v a.v
  rw [this]; grind

end Algebra

/-! ## The order -/

section Order

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [OrderedRing α]

theorem sq_nonneg' (a : α) : 0 ≤ a * a := by
  rcases Std.le_total (a := 0) (b := a) with h | h
  · have := OrderedRing.mul_le_mul_of_nonneg_left h h; grind
  · have h' : 0 ≤ -a := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left h' h'; grind

theorem le_cases (a b : α) (h : a ≤ b) : a < b ∨ a = b := by
  rcases Std.lt_trichotomy (a := a) (b := b) with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · grind

omit [Std.LawfulOrderLT α] in
theorem mul_pos'' (a b : α) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have := OrderedRing.mul_lt_mul_of_pos_left hb ha; grind

theorem mul_nonneg'' (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hb ha; grind

/-- For `k > 0`: the sign of `kX` is the sign of `X`. -/
theorem pos_scale (k X : α) (hk : 0 < k) : (0 < k * X ↔ 0 < X) ∧ (0 ≤ k * X ↔ 0 ≤ X) ∧
    (k * X = 0 ↔ X = 0) ∧ (k * X ≤ 0 ↔ X ≤ 0) ∧ (k * X < 0 ↔ X < 0) := by
  rcases Std.lt_trichotomy (a := X) (b := 0) with e | e | e
  · have := mul_pos'' k (-X) hk (by grind)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> grind
  · have : k * X = 0 := by rw [e]; grind
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> grind
  · have := mul_pos'' k X hk e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> grind

/-- For `a, b ≥ 0`: `a < b ⟺ a² < b²`. -/
theorem lt_iff_sq (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b := by
  constructor
  · intro h
    have := mul_pos'' (b - a) (b + a) (by grind) (by grind)
    grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := mul_nonneg'' (a - b) (a + b) (by grind) (by grind)
    grind

theorem eq_iff_sq (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a * a = b * b := by
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 := lt_iff_sq a b ha hb
    have h2 := lt_iff_sq b a hb ha
    grind

theorem dot_self_nonneg (n : Nat) (x : Vec α n) : 0 ≤ dot n x x := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot]; have := sq_nonneg' (x 0); have := ih (tail x); grind

theorem dot_self_eq_zero (n : Nat) (x : Vec α n) (h : dot n x x = 0) : ∀ i, x i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [dot] at h
    have a := sq_nonneg' (x 0); have b := dot_self_nonneg n (tail x)
    have h0 : x 0 * x 0 = 0 := by grind
    have ht := ih (tail x) (by grind)
    intro i
    cases i using Fin.cases with
    | zero =>
      refine Classical.byContradiction fun hn => ?_
      have := (pos_scale (x 0 * x 0) 1 (by
        rcases Std.lt_trichotomy (a := x 0) (b := 0) with e | e | e
        · have := mul_pos'' (-x 0) (-x 0) (by grind) (by grind); grind
        · exact absurd e hn
        · exact mul_pos'' _ _ e e) |>.1).mpr (by grind)
      grind
    | succ j => exact ht j

variable {n : Nat}

/-- Positive semidefinite: `0 ≤ t` and `0 ≤ N`. -/
def PSD (a : SF α n) : Prop := 0 ≤ a.t ∧ 0 ≤ norm a
/-- Positive definite: `0 < t` and `0 < N`. -/
def PosDef (a : SF α n) : Prop := 0 < a.t ∧ 0 < norm a
def IsZero (a : SF α n) : Prop := a.t = 0 ∧ ∀ i, a.v i = 0

/-- **The positive cone is the dual of the squares.** -/
theorem psd_iff_dual (a : SF α n) : PSD a ↔ ∀ b : SF α n, 0 ≤ pair a (jmul b b) := by
  constructor
  · rintro ⟨ht, hN⟩ ⟨s, u⟩
    rw [pair_sq]
    simp only
    have hvv := dot_self_nonneg n a.v
    have huu := dot_self_nonneg n u
    simp only [norm] at hN
    rcases le_cases _ _ ht with tpos | t0
    · -- `|tu + sv|² ≥ 0`
      have key := dot_self_nonneg n (fun i => a.t * u i + s * a.v i)
      rw [dot_lin, dot_lin_right, dot_lin_right, dot_comm n a.v u] at key
      have hs := sq_nonneg' s
      have k2 := mul_nonneg'' (s * s) (a.t * a.t - dot n a.v a.v) hs (by grind)
      have e : a.t * (a.t * (s * s + dot n u u) + 2 * s * dot n a.v u) =
          a.t * a.t * (s * s) + (a.t * (a.t * dot n u u) + s * (a.t * dot n u a.v) +
            (a.t * (s * dot n a.v u) + s * (s * dot n a.v a.v))) -
            s * s * dot n a.v a.v + 0 * dot n u u := by
        rw [dot_comm n u a.v]; grind
      have : 0 ≤ a.t * (a.t * (s * s + dot n u u) + 2 * s * dot n a.v u) := by grind
      exact ((pos_scale a.t _ tpos).2.1).mp this
    · have hv0 : dot n a.v a.v = 0 := by rw [← t0] at hN; grind
      have z := dot_self_eq_zero n a.v hv0
      rw [dot_zero_of n a.v u z, ← t0]; grind
  · intro h
    have h1 := h one
    have e1 : jmul (one : SF α n) one = one := one_jmul one
    rw [e1] at h1
    simp only [pair, one] at h1
    rw [dot_comm, dot_zero_left] at h1
    have ht : 0 ≤ a.t := by grind
    have m : ∀ w w' : Vec α n, dot n w (fun i => -1 * w' i) = -1 * dot n w w' := fun w w' => by
      rw [dot_comm, dot_smul, dot_comm]
    refine ⟨ht, ?_⟩
    rcases le_cases _ _ ht with tpos | t0
    · have h2 := h ⟨a.t, fun i => -1 * a.v i⟩
      rw [pair_sq] at h2; simp only at h2
      simp only [m, dot_smul] at h2
      have : 0 ≤ a.t * norm a := by simp only [norm]; grind
      exact ((pos_scale a.t _ tpos).2.1).mp this
    · have h2 := h ⟨1, fun i => -1 * a.v i⟩
      rw [pair_sq] at h2; simp only at h2
      simp only [m, dot_smul] at h2
      rw [← t0] at h2
      have := dot_self_nonneg n a.v
      simp only [norm]; rw [← t0]; grind

/-! ## The main theorem, for every `n` -/

variable {Θ : Type}

/-- The dictionary: `r ≥ 0`, `r² = x·x`. -/
def Reads (p : Pt α Θ) (x : Vec α n) : Prop := 0 ≤ p.r ∧ p.r * p.r = dot n x x

/-- The state `ρ = c(1 + x·γ)`. -/
def rho (c : α) (x : Vec α n) : SF α n := ⟨c, fun i => c * x i⟩
/-- The comparison `ω = c·1`. -/
def omega (c : α) : SF α n := ⟨c, fun _ => 0⟩
/-- The remainder `D = ρ − hω`. -/
def remainder (c : α) (x : Vec α n) (h : α) : SF α n := ⟨c * (1 - h), fun i => c * x i⟩

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem remainder_eq (c : α) (x : Vec α n) (h : α) :
    remainder c x h = ⟨(rho c x).t - h * (omega c : SF α n).t,
      fun i => (rho c x).v i - h * (omega c : SF α n).v i⟩ := by
  apply SF.ext' <;> simp only [remainder, rho, omega]
  · grind
  · intro i; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem norm_remainder (c : α) (x : Vec α n) (h : α) :
    norm (remainder c x h) = c * c * ((1 - h) * (1 - h) - dot n x x) := by
  simp only [norm, remainder]
  rw [dot_smul, dot_comm, dot_smul]; grind

omit [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem norm_remainder_one (p : Pt α Θ) (x : Vec α n) (hv : Reads p x) :
    norm (remainder 1 x p.h) = (1 - p.h) * (1 - p.h) - p.r * p.r := by
  rw [norm_remainder, hv.2]; grind

omit [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem norm_at (p : Pt α Θ) (c : α) (x : Vec α n) (hv : Reads p x) :
    norm (remainder c x p.h) = c * c * ((1 - p.h) * (1 - p.h) - p.r * p.r) := by
  rw [norm_remainder, hv.2]

theorem pointA_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    (p.r = 0 ∧ p.h = 1) ↔ IsZero (remainder c x p.h) := by
  obtain ⟨hr, hrr⟩ := hv
  have s := fun X => (pos_scale c X hc).2.2.1
  simp only [IsZero, remainder]
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0] at hrr
    have z := dot_self_eq_zero n x (by grind)
    refine ⟨(s _).mpr (by grind), fun i => (s _).mpr (z i)⟩
  · rintro ⟨h1, h2⟩
    have hx : ∀ i, x i = 0 := fun i => (s _).mp (h2 i)
    rw [dot_zero_of n x x hx] at hrr
    have : p.r * p.r = 0 := hrr
    have := (eq_iff_sq p.r 0 hr (by grind)).mpr (by grind)
    exact ⟨this, by have := (s _).mp h1; grind⟩

theorem interior_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    InInterior p ↔ 0 ≤ p.h ∧ PosDef (remainder c x p.h) := by
  have hcc : 0 < c * c := mul_pos'' c c hc hc
  simp only [InInterior, PosDef]
  rw [norm_at p c x hv, (pos_scale _ _ hcc).1]
  simp only [remainder]; rw [(pos_scale _ _ hc).1]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have := (lt_iff_sq p.r (1 - p.h) h2 (by grind)).mp h3
    exact ⟨h0, by grind, by grind⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by grind, hv.1, (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mpr (by grind)⟩

theorem interface_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    OnLateralInterface p ↔
      0 ≤ p.h ∧ p.h ≤ 1 ∧ norm (remainder c x p.h) = 0 ∧ ¬ IsZero (remainder c x p.h) := by
  have hcc : 0 < c * c := mul_pos'' c c hc hc
  have hA := pointA_iff p c hc x hv
  simp only [OnLateralInterface]
  rw [norm_at p c x hv, (pos_scale _ _ hcc).2.2.1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by grind, by rw [h2]; grind, fun hz => ?_⟩
    have := hA.mpr hz; grind
  · rintro ⟨h0, h1, h2, h3⟩
    have e : p.r = 1 - p.h := (eq_iff_sq _ _ hv.1 (by grind)).mpr (by grind)
    refine ⟨h0, ?_, e⟩
    exact Classical.byContradiction fun hn => h3 (hA.mp ⟨by grind, by grind⟩)

theorem exterior_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ norm (remainder c x p.h) ≤ 0 := by
  have hcc : 0 < c * c := mul_pos'' c c hc hc
  simp only [IsExteriorSite]
  rw [norm_at p c x hv, (pos_scale _ _ hcc).2.2.2.1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, Classical.byContradiction fun hn => ?_⟩
    have : p.r < 1 - p.h := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mpr (by grind)
    grind
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, Classical.byContradiction fun hn => ?_⟩
    have := (lt_iff_sq p.r (1 - p.h) hv.1 (by grind)).mp (by grind)
    grind

theorem strict_exterior_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x)
    (h1 : p.h ≤ 1) : 1 - p.h < p.r ↔ norm (remainder c x p.h) < 0 := by
  have hcc : 0 < c * c := mul_pos'' c c hc hc
  rw [norm_at p c x hv, (pos_scale _ _ hcc).2.2.2.2, lt_iff_sq _ _ (by grind) hv.1]
  grind

/-- `D` is positive semidefinite exactly when `h ≤ 1 − r`. -/
theorem psd_iff_hmax (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) (h : α) :
    PSD (remainder c x h) ↔ h ≤ 1 - p.r := by
  have hcc : 0 < c * c := mul_pos'' c c hc hc
  simp only [PSD]
  rw [norm_remainder, ← hv.2, (pos_scale _ _ hcc).2.1]
  simp only [remainder]; rw [(pos_scale _ _ hc).2.1]
  constructor
  · rintro ⟨ht, hd⟩
    refine Classical.byContradiction fun hn => ?_
    have := (lt_iff_sq (1 - h) p.r (by grind) hv.1).mp (by grind)
    grind
  · intro hh
    refine ⟨by have := hv.1; grind, ?_⟩
    have k1 := mul_nonneg'' ((1 - h) - p.r) (1 - h) (by grind) (by have := hv.1; grind)
    have k2 := mul_nonneg'' ((1 - h) - p.r) p.r (by grind) hv.1
    grind

theorem inCone_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ PSD (remainder c x p.h) := by
  rw [psd_iff_hmax p c hc x hv]
  simp only [InCone]
  constructor
  · rintro ⟨a, b, _, d⟩; exact ⟨a, b, by grind⟩
  · rintro ⟨a, b, e⟩; exact ⟨a, b, hv.1, by grind⟩

/-- **Cells.** An exterior site is a cell exactly when `ρ` is positive semidefinite. -/
theorem isCell_iff (p : Pt α Θ) (c : α) (hc : 0 < c) (x : Vec α n) (hv : Reads p x) :
    IsCell p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ norm (remainder c x p.h) ≤ 0 ∧ PSD (rho c x) := by
  have st : PSD (rho c x) ↔ p.r ≤ 1 := by
    have e : rho c x = remainder c x 0 := by
      apply SF.ext' <;> simp only [rho, remainder]
      · grind
      · intro i; trivial
    rw [e, psd_iff_hmax p c hc x hv]; grind
  rw [st, IsCell, exterior_iff p c hc x hv]
  simp only [TwoSetpointAdmissible, InCone, radialSetpoint, verticalSetpoint]
  have := hv.1
  constructor
  · rintro ⟨⟨a, b, e⟩, _, ⟨_, _, _, d⟩⟩; exact ⟨a, b, e, by grind⟩
  · rintro ⟨a, b, e, d⟩
    have ext : IsExteriorSite p := (exterior_iff p c hc x hv).mpr ⟨a, b, e⟩
    have := ext.2.2
    exact ⟨⟨a, b, e⟩, ⟨a, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

/-! ## The group: reflections and boosts keep `N` and the strata -/

/-- The reflection along `u` (with `u·u ≠ 0`): `v ↦ v − 2(u·v)/(u·u) u`. -/
def refl (u : Vec α n) (a : SF α n) : SF α n :=
  ⟨a.t, fun i => 1 * a.v i + (-(2 * dot n u a.v / dot n u u)) * u i⟩

theorem dot_refl (u : Vec α n) (hu : dot n u u ≠ 0) (v : Vec α n) :
    dot n (fun i => 1 * v i + (-(2 * dot n u v / dot n u u)) * u i)
      (fun i => 1 * v i + (-(2 * dot n u v / dot n u u)) * u i) = dot n v v := by
  rw [dot_lin, dot_lin_right, dot_lin_right, dot_comm n u v]
  generalize hk : -(2 * dot n v u / dot n u u) = k
  have : k * dot n u u = -(2 * dot n v u) := by
    rw [← hk]
    have : 2 * dot n v u / dot n u u * dot n u u = 2 * dot n v u := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hu]; grind
    grind
  grind

theorem norm_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a : SF α n) : norm (refl u a) = norm a := by
  simp only [norm, refl]; rw [dot_refl u hu]

theorem psd_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a : SF α n) : PSD (refl u a) ↔ PSD a := by
  simp only [PSD]; rw [norm_refl u hu]; rfl

theorem posDef_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a : SF α n) :
    PosDef (refl u a) ↔ PosDef a := by
  simp only [PosDef]; rw [norm_refl u hu]; rfl

theorem refl_refl (u : Vec α n) (hu : dot n u u ≠ 0) (a : SF α n) : refl u (refl u a) = a := by
  apply SF.ext' <;> simp only [refl]
  intro i
  rw [dot_lin_right]
  have : 2 * dot n u u / dot n u u = 2 := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hu]; grind
  have e : -(2 * (1 * dot n u a.v + -(2 * dot n u a.v / dot n u u) * dot n u u) / dot n u u) =
      2 * dot n u a.v / dot n u u := by
    have : 2 * dot n u a.v / dot n u u * dot n u u = 2 * dot n u a.v := by
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hu]; grind
    have e2 : 1 * dot n u a.v + -(2 * dot n u a.v / dot n u u) * dot n u u = -dot n u a.v := by
      grind
    rw [e2]; grind
  rw [e]; grind

/-- The boost along `γᵢ`: `(t, vᵢ) ↦ (Ct + Svᵢ, St + Cvᵢ)`, other coordinates fixed. -/
def boost (C S : α) (i : Fin n) (a : SF α n) : SF α n :=
  ⟨C * a.t + S * a.v i, fun j => a.v j + (S * a.t + (C - 1) * a.v i) * basis i j⟩

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem dot_boost (C S : α) (i : Fin n) (t : α) (v : Vec α n) :
    dot n (fun j => v j + (S * t + (C - 1) * v i) * basis i j)
        (fun j => v j + (S * t + (C - 1) * v i) * basis i j) =
      dot n v v + ((S * t + C * v i) * (S * t + C * v i) - v i * v i) := by
  have e : (fun j => v j + (S * t + (C - 1) * v i) * basis i j) =
      fun j => 1 * v j + (S * t + (C - 1) * v i) * (basis i : Vec α n) j := by
    funext j; grind
  rw [e, dot_lin, dot_lin_right, dot_lin_right, dot_comm n v (basis i), dot_basis, dot_basis, basis_self]
  grind

theorem norm_boost (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) (a : SF α n) :
    norm (boost C S i a) = norm a := by
  simp only [norm, boost]; rw [dot_boost]
  have : (C * a.t + S * a.v i) * (C * a.t + S * a.v i) - (S * a.t + C * a.v i) * (S * a.t + C * a.v i)
      = (C * C - S * S) * (a.t * a.t - a.v i * a.v i) := by grind
  grind

/-- One coordinate is at most the whole: `vᵢ² ≤ v·v`. -/
theorem coord_le (n : Nat) (v : Vec α n) (i : Fin n) : v i * v i ≤ dot n v v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [dot]
    cases i using Fin.cases with
    | zero => have := dot_self_nonneg n (tail v); grind
    | succ j =>
      have h1 : v j.succ * v j.succ ≤ dot n (tail v) (tail v) := ih (tail v) j
      have := sq_nonneg' (v 0); grind

/-- The boost keeps the future cone: `t ≥ 0`, `N ≥ 0` give `Ct + Svᵢ ≥ 0`. -/
theorem boost_time (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1) (i : Fin n) (a : SF α n)
    (ha : PSD a) : 0 ≤ C * a.t + S * a.v i := by
  obtain ⟨ht, hN⟩ := ha
  simp only [norm] at hN
  have hc := coord_le n a.v i
  refine Classical.byContradiction fun hn => ?_
  -- `S vᵢ < −C t ≤ 0`, so `(S vᵢ)² > (C t)² ≥ S² vᵢ²`... compare squares
  have h1 : 0 ≤ C * a.t := mul_nonneg'' C a.t (by grind) ht
  have h2 : C * a.t < -(S * a.v i) := by grind
  have h3 := (lt_iff_sq (C * a.t) (-(S * a.v i)) h1 (by grind)).mp h2
  have k1 : S * a.v i * (S * a.v i) = S * S * (a.v i * a.v i) := by grind
  have k2 : C * a.t * (C * a.t) = C * C * (a.t * a.t) := by grind
  have hss := sq_nonneg' S
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left (show a.v i * a.v i ≤ a.t * a.t by grind) hss
  have tt := sq_nonneg' a.t
  have k3 : C * C * (a.t * a.t) = a.t * a.t + S * S * (a.t * a.t) := by
    rw [show C * C = 1 + S * S by grind]; grind
  grind

theorem psd_boost (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1) (i : Fin n) (a : SF α n)
    (ha : PSD a) : PSD (boost C S i a) :=
  ⟨boost_time C S hC hCS i a ha, by rw [norm_boost C S hCS]; exact ha.2⟩

theorem posDef_boost (C S : α) (hC : 0 < C) (hCS : C * C - S * S = 1) (i : Fin n) (a : SF α n)
    (ha : PosDef a) : PosDef (boost C S i a) := by
  have hN : 0 < norm (boost C S i a) := by rw [norm_boost C S hCS]; exact ha.2
  refine ⟨?_, hN⟩
  have h0 := boost_time C S hC hCS i a ⟨by have := ha.1; grind, by have := ha.2; grind⟩
  rcases le_cases _ _ h0 with e | e
  · exact e
  · -- `t' = 0` and `N > 0` cannot hold: `N = t'² − v'·v' ≤ 0`
    have := dot_self_nonneg n (boost C S i a).v
    simp only [norm] at hN
    have : (boost C S i a).t = 0 := e.symm
    rw [this] at hN; grind

/-- The inverse boost is the boost with `−S`. -/
theorem boost_inv (C S : α) (hCS : C * C - S * S = 1) (i : Fin n) (a : SF α n) :
    boost C (-S) i (boost C S i a) = a := by
  apply SF.ext' <;> simp only [boost]
  · simp only [basis, ite_true]; grind
  · intro j
    simp only [basis]
    by_cases h : j = i
    · subst h; simp only [ite_true]; grind
    · simp only [h, ite_false]; grind

/-! ## What changes with `n`: the isotropic null rays -/

/-- The null ray `ℓ = (1, u)`. -/
def ray (u : Vec α n) : SF α n := ⟨1, u⟩

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
theorem ray_null (u : Vec α n) (hu : dot n u u = 1) : norm (ray u) = 0 := by
  simp only [norm, ray]; rw [hu]; grind

/-- The centre `c = −(τ/(x·x)) x` of the isotropic sphere. -/
def center (D : SF α n) : Vec α n := fun i => (-(D.t / dot n D.v D.v)) * D.v i

theorem center_in_plane (D : SF α n) (hq : dot n D.v D.v ≠ 0) : dot n D.v (center D) = -D.t := by
  show dot n D.v (fun i => (-(D.t / dot n D.v D.v)) * D.v i) = -D.t
  rw [dot_comm, dot_smul]
  have : D.t / dot n D.v D.v * dot n D.v D.v = D.t := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hq]; grind
  grind

/-- **The isotropic null rays of `D` form a sphere** in the hyperplane `x·u = −τ`, centre `c`,
radius² `−N(D)/(x·x)`. -/
theorem isotropic_sphere (D : SF α n) (hq : dot n D.v D.v ≠ 0) (u : Vec α n) :
    (dot n u u = 1 ∧ pair D (ray u) = 0) ↔
      (dot n D.v u = -D.t ∧
        dot n (fun i => 1 * u i + (-1) * center D i) (fun i => 1 * u i + (-1) * center D i) =
          -norm D / dot n D.v D.v) := by
  have hc : dot n D.v (center D) = -D.t := center_in_plane D hq
  have hcc : dot n (center D) (center D) = D.t * D.t / dot n D.v D.v := by
    have e : center D = fun i => (-(D.t / dot n D.v D.v)) * D.v i := rfl
    conv => lhs; rw [e]
    rw [dot_smul, ← e, dot_comm, hc]
    simp only [Field.div_eq_mul_inv]; grind
  have expand : dot n (fun i => 1 * u i + (-1) * center D i) (fun i => 1 * u i + (-1) * center D i)
      = dot n u u - 2 * dot n u (center D) + dot n (center D) (center D) := by
    rw [dot_lin, dot_lin_right, dot_lin_right, dot_comm n (center D) u]; grind
  have cu : dot n u (center D) = -(D.t / dot n D.v D.v) * dot n D.v u := by
    show dot n u (fun i => (-(D.t / dot n D.v D.v)) * D.v i) = _
    rw [dot_comm, dot_smul]
  have nd : -norm D / dot n D.v D.v = 1 - D.t * D.t / dot n D.v D.v := by
    simp only [norm, Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hq
    grind
  rw [expand, hcc, cu, nd]
  simp only [pair, ray]
  constructor
  · rintro ⟨h1, h2⟩
    have : dot n D.v u = -D.t := by grind
    refine ⟨this, ?_⟩
    rw [this, h1]; simp only [Field.div_eq_mul_inv]; grind
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    refine ⟨?_, by grind⟩
    simp only [Field.div_eq_mul_inv] at h2; grind

/-- **Interior: no isotropic null ray.** -/
theorem isotropic_interior (D : SF α n) (hN : 0 < norm D) (u : Vec α n) :
    ¬ (dot n u u = 1 ∧ pair D (ray u) = 0) := by
  intro h
  by_cases hq : dot n D.v D.v = 0
  · have z := dot_self_eq_zero n D.v hq
    have := h.2; simp only [pair, ray] at this
    rw [dot_zero_of n D.v u z] at this
    simp only [norm] at hN; rw [hq] at hN
    have : D.t = 0 := by grind
    rw [this] at hN; grind
  · obtain ⟨_, h2⟩ := (isotropic_sphere D hq u).mp h
    have q0 : 0 < dot n D.v D.v := by
      have := dot_self_nonneg n D.v
      rcases le_cases _ _ this with e | e
      · exact e
      · exact absurd e.symm hq
    have s := dot_self_nonneg n (fun i => 1 * u i + (-1) * center D i)
    rw [h2] at s
    have : 0 < norm D / dot n D.v D.v := by
      have i0 : 0 < (dot n D.v D.v)⁻¹ := by
        refine Classical.byContradiction fun hn => ?_
        have hle : (dot n D.v D.v)⁻¹ ≤ 0 := by grind
        have := OrderedRing.mul_le_mul_of_nonneg_left hle (show 0 ≤ dot n D.v D.v by grind)
        rw [Field.mul_inv_cancel hq] at this; grind
      rw [Field.div_eq_mul_inv]; exact mul_pos'' _ _ hN i0
    have : -norm D / dot n D.v D.v = -(norm D / dot n D.v D.v) := by
      simp only [Field.div_eq_mul_inv]; grind
    grind

/-- **Boundary: exactly one isotropic null ray, the centre.** -/
theorem isotropic_boundary (D : SF α n) (hq : dot n D.v D.v ≠ 0) (hN : norm D = 0) (u : Vec α n) :
    (dot n u u = 1 ∧ pair D (ray u) = 0) ↔ ∀ i, u i = center D i := by
  rw [isotropic_sphere D hq u, hN]
  have z : -(0 : α) / dot n D.v D.v = 0 := by simp only [Field.div_eq_mul_inv]; grind
  rw [z]
  constructor
  · rintro ⟨_, h2⟩ i
    have := dot_self_eq_zero n _ h2 i
    grind
  · intro h
    have e : u = center D := funext h
    subst e
    refine ⟨center_in_plane D hq, ?_⟩
    apply dot_zero_of; intro i; grind

end Order

/-! ## The realisation by signed matrices (`Readings.CliffordCube`) -/

section Realise

open Obelisk.CliffordCube

variable {α : Type} [Field α]

/-- `CliffordCube.action`, indexed by `Fin n`. -/
def actF : (n : Nat) → Vec α n → State α n → State α n
  | 0, _, _, _ => 0
  | n + 1, x, f, (false, w) => actF n (tail x) (part f false) w + x 0 * f (true, w)
  | n + 1, x, f, (true, w) => x 0 * f (false, w) - actF n (tail x) (part f true) w

theorem action_eq_actF (v : List α) : action v = actF v.length (fun i => v.get i) := by
  induction v with
  | nil => funext f w; rfl
  | cons a v ih =>
    funext f w
    obtain ⟨s, w⟩ := w
    cases s <;> simp only [action, ih] <;> rfl

theorem actF_linear (n : Nat) (x : Vec α n) (a b : α) (f g : State α n) :
    actF n x (combine a f b g) = combine a (actF n x f) b (actF n x g) := by
  induction n with
  | zero => funext w; simp only [actF, combine]; grind
  | succ n ih =>
    funext ⟨s, w⟩
    cases s <;> simp only [actF, combine]
    all_goals first
      | rw [show part (combine a f b g) false = combine a (part f false) b (part g false) from rfl, ih]
      | rw [show part (combine a f b g) true = combine a (part f true) b (part g true) from rfl, ih]
    all_goals simp only [combine]; grind

/-- **Anticommutation.** `(x·γ)(y·γ) + (y·γ)(x·γ) = 2(x·y)`. -/
theorem actF_anticomm (n : Nat) (x y : Vec α n) (f : State α n) (w : Word n) :
    actF n x (actF n y f) w + actF n y (actF n x f) w = 2 * dot n x y * f w := by
  induction n with
  | zero => simp only [actF, dot]; grind
  | succ n ih =>
    have lo (z : Vec α (n + 1)) : part (actF (n + 1) z f) false =
        combine 1 (actF n (tail z) (part f false)) (z 0) (part f true) := by
      funext u; simp only [part, actF, combine]; grind
    have hi (z : Vec α (n + 1)) : part (actF (n + 1) z f) true =
        combine (z 0) (part f false) (-1) (actF n (tail z) (part f true)) := by
      funext u; simp only [part, actF, combine]; grind
    obtain ⟨s, u⟩ := w
    have i1 := ih (tail x) (tail y) (part f false) u
    have i2 := ih (tail x) (tail y) (part f true) u
    cases s <;> simp only [actF, dot, lo, hi, actF_linear, combine, part] at i1 i2 ⊢ <;> grind

/-- Linear in the vector. -/
theorem actF_vlin (n : Nat) (a b : α) (x y : Vec α n) (f : State α n) (w : Word n) :
    actF n (fun i => a * x i + b * y i) f w = a * actF n x f w + b * actF n y f w := by
  induction n with
  | zero => simp only [actF]; grind
  | succ n ih =>
    obtain ⟨s, u⟩ := w
    have i1 := ih (tail x) (tail y) (part f false) u
    have i2 := ih (tail x) (tail y) (part f true) u
    have e : tail (fun i => a * x i + b * y i) = fun i => a * tail x i + b * tail y i := rfl
    cases s <;> simp only [actF, e, i1, i2] <;> grind

/-- The realisation `R(t, x) = t + x·γ` on the states of the cube. -/
def realise {n : Nat} (a : SF α n) (f : State α n) : State α n := fun w => a.t * f w + actF n a.v f w

/-- **The realisation is a Jordan map**: `R(a)R(b) + R(b)R(a) = 2R(a∘b)`. -/
theorem realise_jordan {n : Nat} (a b : SF α n) (f : State α n) (w : Word n) :
    realise a (realise b f) w + realise b (realise a f) w = 2 * realise (jmul a b) f w := by
  have e1 : realise b f = combine b.t f 1 (actF n b.v f) := by
    funext u; simp only [realise, combine]; grind
  have e2 : realise a f = combine a.t f 1 (actF n a.v f) := by
    funext u; simp only [realise, combine]; grind
  have ac := actF_anticomm n a.v b.v f w
  have lin := actF_vlin n a.t b.t b.v a.v f w
  simp only [realise] at lin ⊢
  rw [e1, e2] at *
  simp only [actF_linear, combine, jmul] at *
  rw [lin]; grind

end Realise

/-! ## The instances `n = 2` and `n = 3` -/

section Instances

open ObeliskV6.Forms

def vec2 (x z : Rat) : Vec Rat 2 := fun i => if i = 0 then x else z
def vec3 (x y z : Rat) : Vec Rat 3 := fun i => if i = 0 then x else if i = 1 then y else z

theorem dot_two (u v : Vec Rat 2) : dot 2 u v = u 0 * v 0 + u 1 * v 1 := by
  show u 0 * v 0 + (u 1 * v 1 + 0) = u 0 * v 0 + u 1 * v 1
  rw [Rat.add_zero]

theorem dot_three (u v : Vec Rat 3) : dot 3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  show u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + 0)) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  rw [Rat.add_zero, Rat.add_assoc]

def toForm (a : SF Rat 2) : BinaryForm.Form := ⟨a.t, a.v 0, a.v 1⟩

/-- **`n = 2` is `FormBoundary`.** At `c = ½` the remainder is `BinaryForm.remainder`, the Jordan
norm is `det`, and positivity is positivity of the binary form. -/
theorem form_two (x z h : Rat) :
    toForm (remainder (1 / 2) (vec2 x z) h) = BinaryForm.remainder x z h ∧
      ∀ a : SF Rat 2, norm a = (toForm a).det ∧ (PSD a ↔ (toForm a).PSD) ∧
        (PosDef a ↔ (toForm a).PosDef) := by
  refine ⟨?_, fun a => ?_⟩
  · simp only [toForm, remainder, vec2, BinaryForm.remainder, BinaryForm.Form.mk.injEq]
    refine ⟨by grind, by simp; grind, by simp; grind⟩
  · have hn : norm a = (toForm a).det := by
      simp only [norm, toForm, BinaryForm.Form.det]; rw [dot_two]; grind
    refine ⟨hn, ?_, ?_⟩
    · rw [BinaryForm.psd_iff, PSD, ← hn]; rfl
    · rw [BinaryForm.posDef_iff, PosDef, ← hn]; rfl

def toHerm (a : SF Rat 3) : Hermitian.MC := Hermitian.herm a.t (a.v 0) (a.v 1) (a.v 2)

/-- **`n = 3` is `HermitianBoundary`.** At `c = ½` the remainder is `remainderH`, the Jordan norm
is `det`, and positivity is positivity of the Hermitian form. -/
theorem herm_three (x y z h : Rat) :
    toHerm (remainder (1 / 2) (vec3 x y z) h) = HermitianBoundary.remainderH x y z h ∧
      ∀ a : SF Rat 3, Hermitian.detM (toHerm a) = Hermitian.rq (norm a) ∧
        (PSD a ↔ Hermitian.PSD a.t (a.v 0) (a.v 1) (a.v 2)) := by
  refine ⟨?_, fun a => ?_⟩
  · simp only [toHerm, remainder, vec3, HermitianBoundary.remainderH]
    simp
    grind
  · have hn : norm a = a.t * a.t - a.v 0 * a.v 0 - a.v 1 * a.v 1 - a.v 2 * a.v 2 := by
      simp only [norm]; rw [dot_three]; grind
    refine ⟨by rw [toHerm, Hermitian.det_herm, hn], ?_⟩
    rw [Hermitian.psd_iff, PSD, hn]

/-- The null element of a spinor `w = (p + qi, r + si)`: `w w†` in the coordinates `(t, x, y, z)`. -/
def bloch (p q r s : Rat) : SF Rat 3 :=
  ⟨p * p + q * q + r * r + s * s,
    vec3 (2 * (p * r + q * s)) (2 * (p * s - q * r)) (p * p + q * q - r * r - s * s)⟩

theorem bloch_null (p q r s : Rat) : norm (bloch p q r s) = 0 := by
  simp only [norm, bloch]; rw [dot_three]; simp only [vec3]; simp; grind

/-- **`w†Qw = ⟨Q, w w†⟩`.** The value of a Hermitian form at a spinor is its pairing with the null
element of that spinor. -/
theorem hval_eq_pair (t x y z p q r s : Rat) :
    Hermitian.hval t x y z p q r s = pair ⟨t, vec3 x y z⟩ (bloch p q r s) := by
  simp only [Hermitian.hval, pair, bloch]; rw [dot_three]; simp only [vec3]; simp; grind

/-- **`Hermitian.Z_isotropic_circle` is the isotropic sphere at `n = 3`.** For `D = Z`, a null ray
`(1, u)` is isotropic exactly when `u₃ = 0` and `u₁² + u₂² = 1`: a circle; the spinors
`(1, a + bi)` with `a² + b² = 1` are the isotropic ones, and their null elements pair to zero
with `Z`. -/
theorem Z_sphere (u : Vec Rat 3) (a b : Rat) :
    ((dot 3 u u = 1 ∧ pair (⟨0, vec3 0 0 1⟩ : SF Rat 3) (ray u) = 0) ↔
      (u 2 = 0 ∧ u 0 * u 0 + u 1 * u 1 = 1)) ∧
    (pair (⟨0, vec3 0 0 1⟩ : SF Rat 3) (bloch 1 0 a b) = 0 ↔ a * a + b * b = 1) := by
  refine ⟨?_, ?_⟩
  · simp only [pair, ray]; rw [dot_three, dot_three]; simp only [vec3]; simp
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> grind
  · rw [← hval_eq_pair]; exact Hermitian.Z_isotropic_circle a b

end Instances

end ObeliskV6.Bridges.SpinFactor
