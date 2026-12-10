import Obelisk.Readings.SealedApex

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/SealedJordan.lean`, branch `claude/keen-faraday-045147` (v5 PR #71, open). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a sealed boundary and a harmonic law: the sealed `xz` mode in every symmetric cone. -/

/-!
# The sealed degree-two mode beyond the circular cone

`SealedApex` proves that `xz` is harmonic and has zero flux on the boundary `x² + y² = k² z²`
exactly when `k² = 1`. Read as a matrix `M = t I + x σ_z + y σ_x`, the slope-1 circular cone is the cone of
positive 2 × 2 real symmetric matrices, and `xz` is `tr (σ_z M²) / 4` with depth `t`. This file
proves the algebra of the generalisation to symmetric cones, in Lean core.

1. `Skeleton`. In any commutative algebra with unit `e` and an associative symmetric bilinear
   form, `mode a x = ⟨a, x∘x⟩` has gradient `2 a∘x` (`gradient`), flux `2⟨a, x∘c⟩` along any
   direction `c` (`flux`), second difference `2⟨a, h∘h⟩` (`second`), and a Laplacian over any
   weighted directions equal to `2⟨a, Σ wᵢ bᵢ∘bᵢ⟩` (`laplacian_eq`). So it is harmonic when the
   weighted squares are `κ e` and `⟨a, e⟩ = 0` (`harmonic`), and its flux vanishes where
   `x∘c = 0` (`sealed_of_zero_product`). The laws `K_s` (weight 1 on `e`, `s` on its complement)
   leak `2(1-s)/r ⟨a,x⟩⟨e,c⟩` there (`law_flux`), which vanishes iff `s = 1`
   (`only_unit_law_seals`). No Jordan identity, cone or positivity is used.
2. `spin3`. The slope-1 circular cone as the rank-two algebra `ℝ ⊕ ℝ²` is an instance: its weighted squares
   are `(3/2) e`, its boundary pairs have zero product, and `mode (0,1,0) (t,x,y) = 4·(xz)` at depth
   `t`.
3. `Lorentz`. The circular cone `|v|² = k² t²` in every dimension and along every horizontal
   direction `a`: `t ⟨a,v⟩` has every pure second difference zero, its boundary flux is
   `2 t ⟨a,v⟩ (1 - k²)`, and it vanishes on the whole boundary iff `k² = 1`. With `v = [x, y]` and
   `a = [1, 0]` this flux is `SealedApex.flux`.

4. `Sym`. The Casimir of the real symmetric `m × m` matrices at every `m`: over `E_ii` and
   `E_ij + E_ji`, with weights one over their norms 1 and 2, the squares sum to `(m+1)/2` times
   the identity (`Sym.casimir`, `Sym.norms`).

The skeleton takes two classical inputs as hypotheses. The first is the Casimir
`Σ bᵢ∘bᵢ / ⟨bᵢ,bᵢ⟩ = (n/r) e` of a simple Euclidean Jordan algebra. It is proved here for rank two
and for the real symmetric family; the matrix instance of `Data` that would join `Sym.casimir` to
`harmonic` is not written. The second is the zero product `x∘c = 0` for a boundary point `x` and a
normal `c` of its cone, which is proved here for the slope-1 circular cone (`spin3_wall_pair`) only. The note
`reviews/research-frontiers/sealed-mode-jordan.md` argues both by hand, and
`reviews/research-frontiers/sealed_mode_jordan.py` checks them in exact arithmetic on each
simple family at several sizes, the Albert algebra included.
-/
namespace Obelisk.SealedJordan
open Lean.Grind
open Obelisk.SealedApex (linearPart secondPart)

section Skeleton
variable {α : Type} [Field α]

/-- A commutative product with unit `e` and a symmetric bilinear form that is associative,
`⟨x∘y, z⟩ = ⟨x, y∘z⟩`. This is all the argument uses. -/
structure Data (α V : Type) [Field α] where
  add : V → V → V
  smul : α → V → V
  mul : V → V → V
  form : V → V → α
  e : V
  form_add : ∀ x y z, form (add x y) z = form x z + form y z
  form_smul : ∀ c x z, form (smul c x) z = c * form x z
  form_comm : ∀ x y, form x y = form y x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_smul : ∀ c x z, mul (smul c x) z = smul c (mul x z)
  form_assoc : ∀ x y z, form (mul x y) z = form x (mul y z)
  mul_e : ∀ x, mul e x = x

variable {V : Type} (D : Data α V)

/-- The candidate sealed mode `⟨a, x∘x⟩`. -/
def mode (a x : V) : α := D.form a (D.mul x x)

/-- The point `x + s h`. -/
def line (x h : V) (s : α) : V := D.add x (D.smul s h)

theorem form_add_right (x y z : V) : D.form x (D.add y z) = D.form x y + D.form x z := by
  rw [D.form_comm, D.form_add, D.form_comm y, D.form_comm z]

theorem form_smul_right (c : α) (x z : V) : D.form x (D.smul c z) = c * D.form x z := by
  rw [D.form_comm, D.form_smul, D.form_comm]

theorem mul_add_right (x y z : V) : D.mul x (D.add y z) = D.add (D.mul x y) (D.mul x z) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm y, D.mul_comm z]

theorem mul_smul_right (c : α) (x z : V) : D.mul x (D.smul c z) = D.smul c (D.mul x z) := by
  rw [D.mul_comm, D.mul_smul, D.mul_comm]

/-- Along a line the mode is quadratic: linear coefficient `2⟨a∘x, h⟩`, quadratic `⟨a, h∘h⟩`. -/
theorem expand (a x h : V) (s : α) :
    mode D a (line D x h s) =
      mode D a x + s * (2 * D.form (D.mul a x) h) + s * s * D.form a (D.mul h h) := by
  simp only [mode, line, D.mul_add, mul_add_right, D.mul_smul, mul_smul_right, form_add_right,
    form_smul_right]
  rw [D.mul_comm h x, D.form_assoc]
  grind

theorem second (a x h : V) :
    secondPart (fun s => mode D a (line D x h s)) = 2 * D.form a (D.mul h h) := by
  simp only [secondPart, expand]; grind

/-- `Σ wᵢ bᵢ∘bᵢ` over weighted directions. The empty sum is written `0 • e`. -/
def squares : List (α × V) → V
  | [] => D.smul 0 D.e
  | (w, b) :: L => D.add (D.smul w (D.mul b b)) (squares L)

/-- `Σ wᵢ ∂²_{bᵢ}` of the mode at `x`. With `wᵢ = 1/⟨bᵢ,bᵢ⟩` over an orthogonal basis this is
the flat Laplacian of the form. -/
def laplacian (a x : V) : List (α × V) → α
  | [] => 0
  | (w, b) :: L => w * secondPart (fun s => mode D a (line D x b s)) + laplacian a x L

theorem laplacian_eq (a x : V) (L : List (α × V)) :
    laplacian D a x L = 2 * D.form a (squares D L) := by
  induction L with
  | nil => simp only [laplacian, squares, form_smul_right]; grind
  | cons p L ih =>
    obtain ⟨w, b⟩ := p
    simp only [laplacian, squares, ih, second, form_add_right, form_smul_right]; grind

/-- If the weighted squares are `κ e`, the Laplacian is `2κ⟨a, e⟩`; zero for traceless `a`. -/
theorem harmonic (a x : V) (L : List (α × V)) (κ : α) (casimir : squares D L = D.smul κ D.e)
    (traceless : D.form a D.e = 0) : laplacian D a x L = 0 := by
  rw [laplacian_eq, casimir, form_smul_right, traceless]; grind

/-- The law with weight 1 along `e` and `s` on the form-complement of `e`, where `r = ⟨e, e⟩`:
`K_s y = s y + (1 - s) ⟨y, e⟩ e / r`. -/
def law (r s : α) (y : V) : V := D.add (D.smul s y) (D.smul ((1 - s) * D.form y D.e / r) D.e)

theorem law_flux (r s : α) (a x c : V) :
    D.form (law D r s (D.smul 2 (D.mul a x))) c =
      2 * s * D.form a (D.mul x c) + 2 * (1 - s) / r * D.form a x * D.form D.e c := by
  have he : D.form (D.mul a x) D.e = D.form a x := by
    rw [D.form_assoc, D.mul_comm, D.mul_e]
  simp only [law, D.form_add, D.form_smul, he, D.form_assoc]
  grind

variable [IsCharP α 0]

/-- The gradient of the mode is `2 a∘x`. -/
theorem gradient (a x h : V) :
    linearPart (fun s => mode D a (line D x h s)) = 2 * D.form (D.mul a x) h := by
  simp only [linearPart, expand]; grind

/-- Flux of the mode along `c` at `x`: twice `⟨a, x∘c⟩`. -/
theorem flux (a x c : V) :
    linearPart (fun s => mode D a (line D x c s)) = 2 * D.form a (D.mul x c) := by
  rw [gradient, D.form_assoc]

theorem sealed_of_zero_product (a x c : V) (h : D.mul x c = D.smul 0 c) :
    linearPart (fun s => mode D a (line D x c s)) = 0 := by
  rw [flux, h, form_smul_right]; grind

/-- At a boundary pair (`x∘c = 0`) where `⟨a,x⟩` and `⟨e,c⟩` are nonzero, the law `K_s` seals the
mode exactly when `s = 1`. -/
theorem only_unit_law_seals (r s : α) (a x c : V) (hr : r ≠ 0) (hxc : D.mul x c = D.smul 0 c)
    (hax : D.form a x ≠ 0) (hec : D.form D.e c ≠ 0) :
    D.form (law D r s (D.smul 2 (D.mul a x))) c = 0 ↔ s = 1 := by
  rw [law_flux, hxc, form_smul_right]
  constructor
  · intro h
    have h' : (1 - s) * (2 * D.form a x * D.form D.e c / r) = 0 := by grind
    rcases Field.of_mul_eq_zero h' with hs | hs
    · grind
    · have hinv : r⁻¹ ≠ 0 := by
        intro h0
        have : r * r⁻¹ = 1 := Field.mul_inv_cancel hr
        rw [h0] at this; grind
      have h2 : (2 : α) * D.form a x * D.form D.e c * r⁻¹ = 0 := by grind
      rcases Field.of_mul_eq_zero h2 with h3 | h3
      · rcases Field.of_mul_eq_zero h3 with h4 | h4
        · rcases Field.of_mul_eq_zero h4 with h5 | h5
          · grind
          · exact absurd h5 hax
        · exact absurd h4 hec
      · exact absurd h3 hinv
  · intro h; rw [h]; grind

end Skeleton

section Spin3
variable {α : Type} [Field α]

/-- The slope-1 circular cone as the rank-two Jordan algebra `ℝ ⊕ ℝ²`: a point is `(t, x, y)` with depth `t`,
`(t,v)∘(s,w) = (ts + v·w, tw + sv)` and `⟨x,y⟩ = tr (x∘y) = 2 (ts + v·w)`. Its positive cone is
`t ≥ |v|`, the matrices `t I + x σ_z + y σ_x ⪰ 0`. -/
def spin3 : Data α (α × α × α) where
  add := fun (a, b, c) (a', b', c') => (a + a', b + b', c + c')
  smul := fun k (a, b, c) => (k * a, k * b, k * c)
  mul := fun (a, b, c) (a', b', c') => (a * a' + b * b' + c * c', a * b' + a' * b, a * c' + a' * c)
  form := fun (a, b, c) (a', b', c') => 2 * (a * a' + b * b' + c * c')
  e := (1, 0, 0)
  form_add := by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨a'', b'', c''⟩; simp only; grind
  form_smul := by rintro k ⟨a, b, c⟩ ⟨a', b', c'⟩; simp only; grind
  form_comm := by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩; simp only; grind
  mul_comm := by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩; simp only [Prod.mk.injEq]; grind
  mul_add := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨a'', b'', c''⟩; simp only [Prod.mk.injEq]; grind
  mul_smul := by rintro k ⟨a, b, c⟩ ⟨a', b', c'⟩; simp only [Prod.mk.injEq]; grind
  form_assoc := by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨a'', b'', c''⟩; simp only; grind
  mul_e := by rintro ⟨a, b, c⟩; simp only [Prod.mk.injEq]; grind

/-- The traceless direction `σ_z` gives four times the sealed `xz` of `SealedApex`, depth `t`. -/
theorem spin3_mode (t x y : α) : mode spin3 (0, 1, 0) (t, x, y) = 4 * SealedApex.mode x y t := by
  simp only [mode, spin3, SealedApex.mode]; grind

/-- The three coordinate directions, each with weight `1/⟨b,b⟩ = 1/2`, square to `(3/2) e`:
the Casimir `(n/r) e` with `n = 3`, `r = 2`. -/
theorem spin3_casimir :
    squares spin3 [((1 : α)/2, (1, 0, 0)), ((1 : α)/2, (0, 1, 0)), ((1 : α)/2, (0, 0, 1))] =
      spin3.smul (3/2) spin3.e := by
  simp only [squares, spin3, Prod.mk.injEq]; grind

/-- On the boundary `t² = x² + y²`, take `c = (t, -x, -y)`: half the Euclidean gradient of
`t² - x² - y²`, so the inward normal there, and itself a boundary point. It pairs to zero with the
boundary point and has zero product with it. -/
theorem spin3_wall_pair (t x y : α) (wall : t * t = x * x + y * y) :
    spin3.form (t, x, y) (t, -x, -y) = 0 ∧
      spin3.mul (t, x, y) (t, -x, -y) = spin3.smul 0 (t, -x, -y) := by
  simp only [spin3, Prod.mk.injEq]; grind

theorem spin3_harmonic (a₁ a₂ : α) (p : α × α × α) :
    laplacian spin3 (0, a₁, a₂) p
      [((1 : α)/2, (1, 0, 0)), ((1 : α)/2, (0, 1, 0)), ((1 : α)/2, (0, 0, 1))] = 0 :=
  harmonic spin3 _ _ _ _ spin3_casimir (by simp only [spin3]; grind)

variable [IsCharP α 0]

theorem spin3_sealed (a₁ a₂ t x y : α) (wall : t * t = x * x + y * y) :
    linearPart (fun s => mode spin3 (0, a₁, a₂) (line spin3 (t, x, y) (t, -x, -y) s)) = 0 :=
  sealed_of_zero_product spin3 _ _ _ (spin3_wall_pair t x y wall).2

end Spin3

namespace Lorentz
variable {α : Type} [Field α]

/-- Euclidean product, truncated to the shorter list. -/
def dot : List α → List α → α
  | a :: as, v :: vs => a * v + dot as vs
  | _, _ => 0

/-- Add `s` to coordinate `i`. -/
def bump : List α → Nat → α → List α
  | [], _, _ => []
  | v :: vs, 0, s => (v + s) :: vs
  | v :: vs, i+1, s => v :: bump vs i s

/-- `g 0 + ⋯ + g (n-1)`. -/
def sumTo : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, g => g 0 + sumTo n (fun i => g (i+1))

/-- The unit vector of coordinate `j` in dimension `n`. -/
def unit : Nat → Nat → List α
  | 0, _ => []
  | n+1, 0 => 1 :: List.replicate n 0
  | n+1, j+1 => 0 :: unit n j

/-- The candidate mode `t ⟨a, v⟩`: depth `t`, horizontal vector `v`, horizontal direction `a`. -/
def mode (a : List α) (t : α) (v : List α) : α := t * dot a v

/-- The boundary polynomial of the cone `|v| = k t`. -/
def wall (k t : α) (v : List α) : α := dot v v - k * k * t * t

/-- Euclidean product of the gradients of `p` and `q` at `(t, v)`, coordinate by coordinate. -/
def flux (p q : α → List α → α) (t : α) (v : List α) : α :=
  linearPart (fun s => p (t + s) v) * linearPart (fun s => q (t + s) v) +
    sumTo v.length (fun i => linearPart (fun s => p t (bump v i s)) *
      linearPart (fun s => q t (bump v i s)))

/-- The coefficient of coordinate `i` in `⟨a, ·⟩`, read against `v`'s length. -/
def entry : List α → List α → Nat → α
  | a :: _, _ :: _, 0 => a
  | _ :: as, _ :: vs, i+1 => entry as vs i
  | _, _, _ => 0

theorem dot_nil (a : List α) : dot a [] = 0 := by cases a <;> rfl

theorem dot_bump (a v : List α) (i : Nat) (s : α) :
    dot a (bump v i s) = dot a v + s * entry a v i := by
  induction v generalizing a i with
  | nil => simp only [bump, dot_nil, entry]; grind
  | cons x xs ih =>
    cases a with
    | nil => cases i <;> simp only [dot, entry] <;> grind
    | cons a0 as =>
      cases i with
      | zero => simp only [bump, dot, entry]; grind
      | succ i => simp only [bump, dot, entry, ih]; grind

/-- Every pure second difference of the mode vanishes, so it is harmonic for every diagonal
law, the isotropic one included. -/
theorem second_depth (a v : List α) (t : α) : secondPart (fun s => mode a (t + s) v) = 0 := by
  simp only [secondPart, mode]; grind

theorem second_horizontal (a v : List α) (t : α) (i : Nat) :
    secondPart (fun s => mode a t (bump v i s)) = 0 := by
  simp only [secondPart, mode, dot_bump]; grind

theorem length_unit (n j : Nat) : (unit n j : List α).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => cases j <;> simp [unit, ih]

theorem dot_zeros (a : List α) (n : Nat) : dot a (List.replicate n 0) = 0 := by
  induction n generalizing a with
  | zero => exact dot_nil a
  | succ n ih => cases a <;> simp only [List.replicate_succ, dot, ih] <;> grind

theorem dot_unit (a : List α) (n j : Nat) (hj : j < n) : dot a (unit n j) = a.getD j 0 := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases a <;> simp only [unit, dot, dot_zeros, List.getD_nil, List.getD_cons_zero] <;> grind
    | succ j =>
      cases a with
      | nil => simp only [dot, List.getD_nil]
      | cons x xs => simp only [unit, dot, List.getD_cons_succ, ih xs j (by omega)]; grind

theorem dot_unit_self (n j : Nat) (hj : j < n) : dot (unit n j : List α) (unit n j) = 1 := by
  rw [dot_unit _ n j hj]
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp only [unit, List.getD_cons_zero]
    | succ j => simp only [unit, List.getD_cons_succ]; exact ih j (by omega)

theorem index_of_entry (a : List α) (j : Nat) (hj : a.getD j 0 ≠ 0) : j < a.length := by
  induction a generalizing j with
  | nil => simp only [List.getD_nil] at hj; exact absurd rfl hj
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.getD_cons_succ] at hj; have := ih j hj; simp; omega

theorem dot_scale (a v : List α) (c : α) : dot a (v.map (c * ·)) = c * dot a v := by
  induction v generalizing a with
  | nil => simp only [List.map_nil, dot_nil]; grind
  | cons x xs ih => cases a <;> simp only [List.map_cons, dot, ih] <;> grind

theorem dot_comm (a v : List α) : dot a v = dot v a := by
  induction a generalizing v with
  | nil => simp only [dot, dot_nil]
  | cons x xs ih => cases v <;> simp only [dot, ih] <;> grind

variable [IsCharP α 0]

theorem horizontal_sum (a v : List α) (k t : α) :
    sumTo v.length (fun i => linearPart (fun s => mode a t (bump v i s)) *
      linearPart (fun s => wall k t (bump v i s))) = 2 * t * dot a v := by
  induction v generalizing a with
  | nil => simp only [List.length_nil, sumTo, dot_nil]; grind
  | cons x xs ih =>
    have tail : (fun i => linearPart (fun s => mode a t (bump (x :: xs) (i+1) s)) *
        linearPart (fun s => wall k t (bump (x :: xs) (i+1) s))) =
        (fun i => linearPart (fun s => mode a.tail t (bump xs i s)) *
          linearPart (fun s => wall k t (bump xs i s))) := by
      funext i
      cases a <;> simp only [linearPart, mode, wall, bump, dot, List.tail] <;> grind
    simp only [List.length_cons, sumTo]
    rw [tail, ih]
    cases a <;> simp only [linearPart, mode, wall, bump, dot, List.tail] <;> grind

/-- The boundary flux of `t ⟨a, v⟩` on the cone `|v| = k t`, in every dimension. -/
theorem flux_value (a v : List α) (k t : α) :
    flux (mode a) (wall k) t v = 2 * t * dot a v * (1 - k * k) := by
  simp only [flux, horizontal_sum]
  simp only [linearPart, mode, wall]; grind

/-- In three dimensions with `a = [1, 0]` this is the flux of `SealedApex`. -/
theorem three_dimensions (k x y z : α) :
    flux (mode [1, 0]) (wall k) z [x, y] = SealedApex.flux k x y z := by
  rw [flux_value, SealedApex.flux_value]; simp only [dot]; grind

variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Zero flux on the whole boundary at positive depth holds exactly at unit slope. The dimension is
that of the direction `a`, which needs one nonzero coordinate; each dimension separately. -/
theorem sealed_iff (a : List α) (j : Nat) (hj : a.getD j 0 ≠ 0) (k : α) (hk : 0 < k) :
    (∀ (t : α) (v : List α), v.length = a.length → 0 < t → wall k t v = 0 →
      flux (mode a) (wall k) t v = 0) ↔ k * k = 1 := by
  have hjn := index_of_entry a j hj
  constructor
  · intro h
    have hu := dot_unit_self (α := α) a.length j hjn
    have hw : wall k 1 ((unit a.length j).map (k * ·)) = 0 := by
      simp only [wall, dot_scale]; rw [dot_comm, dot_scale, hu]; grind
    have e := h 1 _ (by simp [length_unit]) (by grind) hw
    rw [flux_value, dot_scale, dot_unit _ _ _ hjn] at e
    have e' : (k * a.getD j 0) * (2 * (1 - k * k)) = 0 := by grind
    rcases Field.of_mul_eq_zero e' with h1 | h1
    · rcases Field.of_mul_eq_zero h1 with h2 | h2
      · grind
      · exact absurd h2 hj
    · grind
  · intro h t v _ _ _
    rw [flux_value, h]; grind

end Lorentz

namespace Sym
variable {α : Type} [Field α]

/-! The real symmetric `n × n` matrices, the cone of positive matrices. A matrix is a function
`Nat → Nat → α` read on its leading `n × n` block. The theorem `casimir` is the Casimir
`Σ bᵢ∘bᵢ / ⟨bᵢ,bᵢ⟩ = (n/r) e` of this family for every `n`, with `n/r = (n+1)/2`: the hypothesis
that `harmonic` takes, proved here as an identity of matrices. Joining the two needs the matrix
instance of `Data`, which is not written. -/

/-- `g 0 + ⋯ + g (n-1)`, summed from the end. -/
def msum : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, g => msum n g + g n

theorem msum_add (n : Nat) (f g : Nat → α) : msum n (fun k => f k + g k) = msum n f + msum n g := by
  induction n with
  | zero => simp only [msum]; grind
  | succ n ih => simp only [msum, ih]; grind

theorem msum_single (n m : Nat) (c : α) :
    msum n (fun k => if k = m then c else 0) = if m < n then c else 0 := by
  induction n with
  | zero => simp only [msum]; grind
  | succ n ih => simp only [msum, ih]; split <;> split <;> split <;> grind

/-- Matrix product of the n × n leading blocks. -/
def mmul (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) : α := msum n (fun k => X i k * Y k j)

/-- Jordan product. -/
def jmul (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) : α := (mmul n X Y i j + mmul n Y X i j) / 2

def E (p q : Nat) (k l : Nat) : α := if k = p ∧ l = q then 1 else 0

theorem mmul_E (n p q u v k l : Nat) :
    mmul n (E p q) (E u v) k l = if k = p ∧ l = v ∧ q = u ∧ q < n then (1 : α) else 0 := by
  simp only [mmul, E]
  have : (fun m => (if k = p ∧ m = q then (1:α) else 0) * (if m = u ∧ l = v then 1 else 0)) =
      (fun m => if m = q then (if k = p ∧ q = u ∧ l = v then (1:α) else 0) else 0) := by
    funext m; split <;> split <;> split <;> grind
  rw [this, msum_single]; split <;> split <;> grind

theorem msum_congr (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i = g i) : msum n f = msum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [msum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- `n` as an element of the field. -/
def num : Nat → α
  | 0 => 0
  | n+1 => num n + 1

theorem msum_const (n : Nat) (c : α) : msum n (fun _ => c) = num n * c := by
  induction n with
  | zero => simp only [msum, num]; grind
  | succ n ih => rw [msum, ih, num]; grind

theorem msum_smul (n : Nat) (c : α) (f : Nat → α) : msum n (fun k => c * f k) = c * msum n f := by
  induction n with
  | zero => simp only [msum]; grind
  | succ n ih => simp only [msum, ih]; grind

/-- The off-diagonal basis element `E_pq + E_qp`. -/
def B (p q : Nat) (k l : Nat) : α := E p q k l + E q p k l

variable [IsCharP α 0] in
theorem jmul_self (n : Nat) (X : Nat → Nat → α) (k l : Nat) : jmul n X X k l = mmul n X X k l := by
  simp only [jmul]; grind

variable [IsCharP α 0] in
theorem diag_square (n i k l : Nat) (hi : i < n) :
    jmul n (E i i) (E i i) k l = (E i i k l : α) := by
  rw [jmul_self, mmul_E]; simp only [E]; split <;> split <;> grind

variable [IsCharP α 0] in
theorem off_square (n i j k l : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    jmul n (B i j) (B i j) k l = (E i i k l + E j j k l : α) := by
  rw [jmul_self]
  have : (mmul n (B i j) (B i j) k l : α) =
      mmul n (E i j) (E i j) k l + mmul n (E i j) (E j i) k l +
      (mmul n (E j i) (E i j) k l + mmul n (E j i) (E j i) k l) := by
    simp only [mmul, B]
    rw [← msum_add, ← msum_add, ← msum_add]
    congr 1; funext m; grind
  rw [this, mmul_E, mmul_E, mmul_E, mmul_E]; simp only [E]
  split <;> split <;> split <;> split <;> split <;> split <;> grind

/-- `Σ_{i<n} E_ii` and `Σ_{i<j<n} (E_ii + E_jj)` at entry `(k,l)`. -/
theorem diag_sum (n k l : Nat) :
    msum n (fun i => (E i i k l : α)) = if k = l ∧ k < n then 1 else 0 := by
  have : (fun i => (E i i k l : α)) = (fun i => if i = k then (if l = k then 1 else 0) else 0) := by
    funext i; simp only [E]; split <;> split <;> grind
  rw [this, msum_single]; split <;> split <;> grind

theorem pair_sum (n k l : Nat) :
    msum n (fun j => msum j (fun i => (E i i k l + E j j k l : α))) =
      num (n - 1) * (if k = l ∧ k < n then 1 else 0) := by
  induction n with
  | zero => simp only [msum]; grind
  | succ n ih =>
    simp only [msum]
    rw [ih, msum_add, diag_sum, msum_const]
    simp only [E]
    cases n with
    | zero => simp only [num, Nat.add_sub_cancel]; split <;> split <;> split <;> grind
    | succ n => simp only [num, Nat.add_sub_cancel]; split <;> split <;> split <;> grind

variable [IsCharP α 0] in
theorem off_sum (n j k l : Nat) (hj : j < n) :
    msum j (fun i => (1/2 : α) * jmul n (B i j) (B i j) k l) =
      (1/2 : α) * msum j (fun i => (E i i k l + E j j k l : α)) := by
  rw [msum_smul]
  congr 1
  exact msum_congr j _ _ (fun i hi => off_square n i j k l (by omega) hj (by omega))

/-- The trace of the leading `n × n` block. -/
def tr (n : Nat) (X : Nat → Nat → α) : α := msum n (fun k => X k k)

theorem tr_E (n i : Nat) (hi : i < n) : tr n (E i i : Nat → Nat → α) = 1 := by
  have : (fun k => (E i i k k : α)) = (fun k => if k = i then 1 else 0) := by
    funext k; simp only [E]; split <;> split <;> grind
  simp only [tr]; rw [this, msum_single]; split <;> grind

variable [IsCharP α 0] in
/-- The weights: `⟨E_ii, E_ii⟩ = tr (E_ii∘E_ii) = 1` and `⟨B_ij, B_ij⟩ = 2` for `i ≠ j`. -/
theorem norms (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    tr n (jmul n (E i i) (E i i) : Nat → Nat → α) = 1 ∧
      tr n (jmul n (B i j) (B i j) : Nat → Nat → α) = 2 := by
  constructor
  · have : (fun k => (jmul n (E i i) (E i i) k k : α)) = (fun k => E i i k k) := by
      funext k; exact diag_square n i k k hi
    simp only [tr]; rw [this]; exact tr_E n i hi
  · have : (fun k => (jmul n (B i j) (B i j) k k : α)) = (fun k => E i i k k + E j j k k) := by
      funext k; exact off_square n i j k k hi hj hij
    simp only [tr]; rw [this, msum_add]
    have h1 := tr_E (α := α) n i hi; have h2 := tr_E (α := α) n j hj
    simp only [tr] at h1 h2; rw [h1, h2]; grind

variable [IsCharP α 0] in
/-- The Casimir of the real symmetric `n × n` matrices: over the basis `E_ii` (norm 1) and
`E_ij + E_ji`, `i < j` (norm 2), the weighted squares sum to `(n+1)/2` times the identity. That
the basis is orthogonal is standard and is not proved here. -/
theorem casimir (n k l : Nat) :
    msum n (fun i => jmul n (E i i) (E i i) k l) +
      msum n (fun j => msum j (fun i => (1/2 : α) * jmul n (B i j) (B i j) k l)) =
    if k = l ∧ k < n then (num n + 1) / 2 else 0 := by
  rw [msum_congr n _ (fun i => (E i i k l : α)) (fun i hi => diag_square n i k l hi),
    msum_congr n _ _ (fun j hj => off_sum n j k l hj), msum_smul, pair_sum, diag_sum]
  cases n with
  | zero => split <;> grind
  | succ n => simp only [num, Nat.add_sub_cancel]; split <;> grind

end Sym

end Obelisk.SealedJordan
