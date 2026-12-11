import ObeliskV6.Bridges.QuaternionClass

/-!
# Join: three anomalies of `Q₈ × ℤ/2` that no abelian subgroup sees

Lean core only. `G = Q₈ × ℤ/2` as `Fin 16`, with `8e + q` standing for `(q, e)` and `q` the
`Q₈` element of `Bridges.QuaternionClass`. Its characters are `x`, `y` (from `Q₈`) and `a` (the
`ℤ/2`). Three cup products, each a cocycle mod `2` (`cocycles`):
* `[x x y]`, the `Q₈` class of `Bridges.QuaternionClass` pulled back;
* `[x a a]`;
* `[y a a]`.

**Independent and nonzero** (`independent`). For every nonzero combination
`e₁[x x y] + e₂[x a a] + e₃[y a a]`, half of it is not a coboundary in `ℚ/ℤ`. The witnesses are
three integral 3-cycles, each pairing to `1/2` with exactly one of the classes and to `0` with the
other two:
* `cyc_xxy = [i|i|j] + [i|j|k] − [j|j|j] + [j|k|k]`, four terms;
* `cyc_xaa`, fifteen terms;
* `cyc_yaa`, eighteen terms.

**Missed by every abelian subgroup** (`blind_xxy`, `blind_xaa`, `blind_yaa`). Every commuting
triple lies in `⟨i⟩ × ℤ/2`, `⟨j⟩ × ℤ/2` or `⟨k⟩ × ℤ/2` (`commuting_triples`). On each, each class
is the coboundary of an explicit table. Five tables take values in `{0, 1/2}`. The other four need
quarters: `[x a a]` on `⟨i⟩ × ℤ/2` and `⟨k⟩ × ℤ/2`, and `[y a a]` on `⟨j⟩ × ℤ/2` and
`⟨k⟩ × ℤ/2`.

So the classes of `H³(Q₈ × ℤ/2; ℚ/ℤ)` that no abelian subgroup sees contain a copy of `(ℤ/2)³`.
The upper bound, that there are no others, is the Gödel lane's Smith-form computation and is not
formalized here.
-/
namespace ObeliskV6.Bridges.QuaternionShaThree

open ObeliskV6.Bridges.QuaternionClass

abbrev G := Fin 16

def gm (g h : G) : G :=
  ⟨8 * ((g.val / 8 + h.val / 8) % 2) + (mul ⟨g.val % 8, by omega⟩ ⟨h.val % 8, by omega⟩).val,
    by have := (mul ⟨g.val % 8, by omega⟩ ⟨h.val % 8, by omega⟩).isLt; omega⟩

def X (g : G) : Nat := x ⟨g.val % 8, by omega⟩
def Y (g : G) : Nat := y ⟨g.val % 8, by omega⟩
def A (g : G) : Nat := g.val / 8

theorem homs : ∀ g h : G, X (gm g h) = (X g + X h) % 2 ∧ Y (gm g h) = (Y g + Y h) % 2 ∧
    A (gm g h) = (A g + A h) % 2 := by
  decide

theorem bits : ∀ g : G, X g ≤ 1 ∧ Y g ≤ 1 ∧ A g ≤ 1 := by decide

/-- A cup product of three characters, valued in `ℤ/2`. -/
def cup3 (f₁ f₂ f₃ : G → Nat) (g h k : G) : Nat := f₁ g * f₂ h * f₃ k

def cxxy : G → G → G → Nat := cup3 X X Y
def cxaa : G → G → G → Nat := cup3 X A A
def cyaa : G → G → G → Nat := cup3 Y A A

theorem cup3_cocycle (f₁ f₂ f₃ : G → Nat)
    (h₁ : ∀ g h, f₁ (gm g h) = (f₁ g + f₁ h) % 2) (h₂ : ∀ g h, f₂ (gm g h) = (f₂ g + f₂ h) % 2)
    (h₃ : ∀ g h, f₃ (gm g h) = (f₃ g + f₃ h) % 2)
    (b₁ : ∀ g, f₁ g ≤ 1) (b₂ : ∀ g, f₂ g ≤ 1) (b₃ : ∀ g, f₃ g ≤ 1) (g h k l : G) :
    (cup3 f₁ f₂ f₃ h k l + cup3 f₁ f₂ f₃ (gm g h) k l + cup3 f₁ f₂ f₃ g (gm h k) l
      + cup3 f₁ f₂ f₃ g h (gm k l) + cup3 f₁ f₂ f₃ g h k) % 2 = 0 := by
  simp only [cup3, h₁, h₂, h₃]
  have := b₁ g; have := b₁ h; have := b₂ h; have := b₂ k; have := b₃ k; have := b₃ l
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₁ g) with e1 | e1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₁ h) with e2 | e2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₂ h) with e3 | e3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₂ k) with e4 | e4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₃ k) with e5 | e5 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (b₃ l) with e6 | e6 <;>
  simp [e1, e2, e3, e4, e5, e6]

theorem cocycles (g h k l : G) :
    (cxxy h k l + cxxy (gm g h) k l + cxxy g (gm h k) l + cxxy g h (gm k l) + cxxy g h k) % 2 = 0 ∧
    (cxaa h k l + cxaa (gm g h) k l + cxaa g (gm h k) l + cxaa g h (gm k l) + cxaa g h k) % 2 = 0 ∧
    (cyaa h k l + cyaa (gm g h) k l + cyaa g (gm h k) l + cyaa g h (gm k l) + cyaa g h k) % 2 = 0 :=
  ⟨cup3_cocycle _ _ _ (fun g h => (homs g h).1) (fun g h => (homs g h).1)
      (fun g h => (homs g h).2.1) (fun g => (bits g).1) (fun g => (bits g).1)
      (fun g => (bits g).2.1) g h k l,
   cup3_cocycle _ _ _ (fun g h => (homs g h).1) (fun g h => (homs g h).2.2)
      (fun g h => (homs g h).2.2) (fun g => (bits g).1) (fun g => (bits g).2.2)
      (fun g => (bits g).2.2) g h k l,
   cup3_cocycle _ _ _ (fun g h => (homs g h).2.1) (fun g h => (homs g h).2.2)
      (fun g h => (homs g h).2.2) (fun g => (bits g).2.1) (fun g => (bits g).2.2)
      (fun g => (bits g).2.2) g h k l⟩

/-- No twist. -/
def one : G → Int := fun _ => 1

/-- A combination `e₁[x x y] + e₂[x a a] + e₃[y a a]`. -/
def comb (e₁ e₂ e₃ : Nat) (g h k : G) : Nat := e₁ * cxxy g h k + e₂ * cxaa g h k + e₃ * cyaa g h k

def cyc_xxy : List (Int × G × G × G) :=
  [(1, 1, 1, 2), (1, 1, 2, 3), (-1, 2, 2, 2), (1, 2, 3, 3)]

theorem cyc_xxy_closed : (bd gm one cyc_xxy).Perm (posPart (bd gm one cyc_xxy) ++
    (posPart (bd gm one cyc_xxy)).map negc) := by
  decide +kernel

def cyc_xaa : List (Int × G × G × G) :=
  [(1, 1, 2, 8), (1, 1, 3, 8), (1, 1, 6, 8), (-1, 1, 8, 2), (-1, 1, 8, 3), (-1, 1, 8, 6),
   (1, 1, 8, 9), (-1, 2, 1, 8), (1, 2, 8, 1), (1, 8, 1, 2), (1, 8, 1, 3), (1, 8, 1, 6),
   (-1, 8, 1, 8), (-1, 8, 2, 1), (1, 9, 8, 1)]

theorem cyc_xaa_closed : (bd gm one cyc_xaa).Perm (posPart (bd gm one cyc_xaa) ++
    (posPart (bd gm one cyc_xaa)).map negc) := by
  decide +kernel

def cyc_yaa : List (Int × G × G × G) :=
  [(-1, 1, 1, 8), (1, 1, 2, 8), (1, 1, 3, 8), (1, 1, 6, 8), (1, 1, 8, 1), (-1, 1, 8, 2),
   (-1, 1, 8, 3), (-1, 1, 8, 6), (-1, 2, 1, 8), (1, 2, 2, 8), (1, 2, 8, 1), (1, 2, 8, 10),
   (-1, 8, 1, 1), (1, 8, 1, 2), (1, 8, 1, 3), (1, 8, 1, 6), (-1, 8, 2, 1), (1, 8, 10, 10)]

theorem cyc_yaa_closed : (bd gm one cyc_yaa).Perm (posPart (bd gm one cyc_yaa) ++
    (posPart (bd gm one cyc_yaa)).map negc) := by
  decide +kernel

theorem pairings : ∀ e₁ e₂ e₃ : Fin 2,
    pair3 (half (comb e₁ e₂ e₃)) cyc_xxy = (e₁.val : Rat) / 2 ∧
    pair3 (half (comb e₁ e₂ e₃)) cyc_xaa = (e₂.val : Rat) / 2 ∧
    pair3 (half (comb e₁ e₂ e₃)) cyc_yaa = (e₃.val : Rat) / 2 := by
  decide +kernel

theorem half_not_int (M : Int) : ((1 : Nat) : Rat) / 2 ≠ M := by
  intro h
  have h2 : ((1 : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast at h ⊢; grind
  have := Rat.intCast_inj.mp h2
  omega

/-- Every nonzero combination of the three classes is nonzero in `H³(Q₈ × ℤ/2; ℚ/ℤ)`. -/
theorem independent (e₁ e₂ e₃ : Fin 2) (hne : e₁.val + e₂.val + e₃.val ≠ 0) :
    ¬ ∃ η : G → G → Rat, ∀ g h k : G,
      ∃ m : Int, half (comb e₁ e₂ e₃) g h k - δ2 gm one η g h k = m := by
  have hp := pairings e₁ e₂ e₃
  by_cases h1 : e₁.val = 1
  · exact not_coboundary_of gm one _ cyc_xxy cyc_xxy_closed fun M hM => by
      rw [hp.1, h1] at hM; exact half_not_int M hM
  by_cases h2 : e₂.val = 1
  · exact not_coboundary_of gm one _ cyc_xaa cyc_xaa_closed fun M hM => by
      rw [hp.2.1, h2] at hM; exact half_not_int M hM
  have h3 : e₃.val = 1 := by omega
  exact not_coboundary_of gm one _ cyc_yaa cyc_yaa_closed fun M hM => by
    rw [hp.2.2, h3] at hM; exact half_not_int M hM

/-- `⟨i⟩ × ℤ/2`, `⟨j⟩ × ℤ/2`, `⟨k⟩ × ℤ/2`. -/
def si (g : G) : Bool := g.val % 4 = 0 || g.val % 4 = 1
def sj (g : G) : Bool := g.val % 4 = 0 || g.val % 4 = 2
def sk (g : G) : Bool := g.val % 4 = 0 || g.val % 4 = 3

theorem commuting_triples : ∀ g h k : G, gm g h = gm h g → gm h k = gm k h → gm g k = gm k g →
    (si g && si h && si k) = true ∨ (sj g && sj h && sj k) = true ∨
      (sk g && sk h && sk k) = true := by
  decide +kernel

def t_xxy_i : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_xxy_i : quarterTriv gm one cxxy si t_xxy_i = true := by
  decide +kernel

def t_xxy_j : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_xxy_j : quarterTriv gm one cxxy sj t_xxy_j = true := by
  decide +kernel

def t_xxy_k : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2]

theorem triv_xxy_k : quarterTriv gm one cxxy sk t_xxy_k = true := by
  decide +kernel

def t_xaa_i : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 3, 0, 0, 0, 3, 0, 0, 2, 3, 0, 0, 2, 3, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0,
   0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 3, 0, 0, 0, 3, 0, 0, 2, 3, 0, 0, 2, 3, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_xaa_i : quarterTriv gm one cxaa si t_xaa_i = true := by
  decide +kernel

def t_xaa_j : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_xaa_j : quarterTriv gm one cxaa sj t_xaa_j = true := by
  decide +kernel

def t_xaa_k : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 3, 0, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1,
   0, 0, 0, 3, 0, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2,
   0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_xaa_k : quarterTriv gm one cxaa sk t_xaa_k = true := by
  decide +kernel

def t_yaa_i : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_yaa_i : quarterTriv gm one cyaa si t_yaa_i = true := by
  decide +kernel

def t_yaa_j : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 3, 0, 0, 0, 3, 0, 2, 0, 3, 0, 2, 0, 3, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 3, 0, 0, 0, 3, 0, 2, 0, 3, 0, 2, 0, 3, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_yaa_j : quarterTriv gm one cyaa sj t_yaa_j = true := by
  decide +kernel

def t_yaa_k : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 3, 0, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1,
   0, 0, 0, 3, 0, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2,
   0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem triv_yaa_k : quarterTriv gm one cyaa sk t_yaa_k = true := by
  decide +kernel

/-- `[x x y]/2` is a coboundary on every abelian subset. -/
theorem blind_xxy (S : G → Bool) (hS : ∀ a b, S a = true → S b = true → gm a b = gm b a) :
    ∃ η : G → G → Rat, ∀ g h k : G, S g = true → S h = true → S k = true →
      ∃ m : Int, half cxxy g h k - δ2 gm one η g h k = m := by
  rcases in_one_of_three gm si sj sk S commuting_triples hS with h | h | h
  · exact blind_of_sub gm one cxxy si S t_xxy_i h triv_xxy_i
  · exact blind_of_sub gm one cxxy sj S t_xxy_j h triv_xxy_j
  · exact blind_of_sub gm one cxxy sk S t_xxy_k h triv_xxy_k

/-- `[x a a]/2` is a coboundary on every abelian subset. -/
theorem blind_xaa (S : G → Bool) (hS : ∀ a b, S a = true → S b = true → gm a b = gm b a) :
    ∃ η : G → G → Rat, ∀ g h k : G, S g = true → S h = true → S k = true →
      ∃ m : Int, half cxaa g h k - δ2 gm one η g h k = m := by
  rcases in_one_of_three gm si sj sk S commuting_triples hS with h | h | h
  · exact blind_of_sub gm one cxaa si S t_xaa_i h triv_xaa_i
  · exact blind_of_sub gm one cxaa sj S t_xaa_j h triv_xaa_j
  · exact blind_of_sub gm one cxaa sk S t_xaa_k h triv_xaa_k

/-- `[y a a]/2` is a coboundary on every abelian subset. -/
theorem blind_yaa (S : G → Bool) (hS : ∀ a b, S a = true → S b = true → gm a b = gm b a) :
    ∃ η : G → G → Rat, ∀ g h k : G, S g = true → S h = true → S k = true →
      ∃ m : Int, half cyaa g h k - δ2 gm one η g h k = m := by
  rcases in_one_of_three gm si sj sk S commuting_triples hS with h | h | h
  · exact blind_of_sub gm one cyaa si S t_yaa_i h triv_yaa_i
  · exact blind_of_sub gm one cyaa sj S t_yaa_j h triv_yaa_j
  · exact blind_of_sub gm one cyaa sk S t_yaa_k h triv_yaa_k

end ObeliskV6.Bridges.QuaternionShaThree
