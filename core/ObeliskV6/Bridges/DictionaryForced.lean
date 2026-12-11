import ObeliskV6.Bridges.OneForm
import ObeliskV6.Bridges.SymmetryDictionary
import ObeliskV6.Forms.SquareClass

/-!
# Join: the Galois dictionary is the unique sign action of exchange and conjugation

Lean core only. Joins `Bridges.OneForm.isotropic_iff` (a port exists exactly when `−det` is a
square, so the port field is `k(√(−det))`) and `Forms.SquareClass.J_port_iff` (`J` has a port
exactly when `−1` is a square, so conjugation's field is `k(√(−1))`) to the sign automorphisms
of the biquadratic algebra `k[√p, √q]`.

**The stated reading of the two roots.** `p` is the port class and `q = −1` is `J`'s class. The
chain's second name `q = 2` is the same automorphism precisely when `−1` is twice a square.

**Proved.**
* `act_mul`: each of the four sign maps (`√p ↦ ±√p`, `√q ↦ ±√q`) is an algebra automorphism.
* `only_port`, `only_conj`: when `2 ≠ 0`, the only sign automorphism that sends `√p` to `−√p` and
  fixes `√q` is that one, and the only one that fixes `√p` and sends `√q` to `−√q` is that one.
  (`−1 = 1` in characteristic `2`, so the two signs are not distinct there.)
* `dictionary_forced`: when `2 ≠ 0`, a homomorphism from the Klein group of exchange and
  conjugation to these four automorphisms, sending exchange to the first and conjugation to the
  second, is the dictionary `exchange ↔ (flip √p)`, `conjugation ↔ (flip √q)`. With the two
  readings above this is `x ↔ [−det]` and `y ↔ [−1]`.
* `dictionary_acts`: the dictionary itself satisfies the two action conditions.
* `port_root`, `conj_root`: the two readings, which are `isotropic_iff` and `J_port_iff`.
* `same_auto`: if `−1 = 2 s²`, the element `s √2` squares to `−1` and the flip of `√2` negates it,
  so `y ↔ [2]` and `y ↔ [−1]` are the same automorphism.
* `rat_not_same`: over `ℚ` there is no such `s`. The `[2]` name is not the forced one there.

Not built here:
* a proof that every algebra automorphism of `Biquad F`, not only the sign ones, is a sign map;
* a derivation of the four generator-action hypotheses (`hExB..hCC`) from Obelisk's geometry alone
  (`dictionary_forced` proves uniqueness of the homomorphism *given* those prescribed generator
  actions, where `dictionary` is the identity on `Bool × Bool`);
* descent from the formal 4-dimensional algebra `Biquad F` to an actual biquadratic field
  extension `F(√p, √q)/F`, which additionally requires quadratic independence `[p], [q], [pq] ≠ [1]`
  (for `p = q = −1` over `ℚ`, `Biquad ℚ` admits independent sign flips while the field `ℚ(i)` has
  only one nontrivial automorphism).
-/
namespace ObeliskV6.Bridges.DictionaryForced

open ObeliskV6.Forms.SquareClass

variable {F : Type} [Lean.Grind.Field F]

/-- `a + b √p + c √q + d √p √q`. -/
structure Biquad (F : Type) where
  a : F
  b : F
  c : F
  d : F

def mul (p q : F) (x y : Biquad F) : Biquad F where
  a := x.a * y.a + p * x.b * y.b + q * x.c * y.c + p * q * x.d * y.d
  b := x.a * y.b + x.b * y.a + q * x.c * y.d + q * x.d * y.c
  c := x.a * y.c + x.c * y.a + p * x.b * y.d + p * x.d * y.b
  d := x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b

def sgn (ε : Bool) : F := if ε then (-1 : F) else (1 : F)

theorem sgn_sq (ε : Bool) : sgn ε * sgn ε = (1 : F) := by
  cases ε <;> simp [sgn] <;> grind

/-- The sign automorphism `(ε, δ)`: `√p ↦ (−1)^ε √p`, `√q ↦ (−1)^δ √q`. -/
def act (ε δ : Bool) (v : Biquad F) : Biquad F where
  a := v.a
  b := sgn ε * v.b
  c := sgn δ * v.c
  d := sgn ε * sgn δ * v.d

theorem act_mul (p q : F) (ε δ : Bool) (x y : Biquad F) :
    act ε δ (mul p q x y) = mul p q (act ε δ x) (act ε δ y) := by
  cases ε <;> cases δ <;> simp only [act, mul, sgn, Biquad.mk.injEq] <;> grind

theorem act_comp (ε δ ε' δ' : Bool) (v : Biquad F) :
    act ε δ (act ε' δ' v) = act (ε ^^ ε') (δ ^^ δ') v := by
  cases ε <;> cases δ <;> cases ε' <;> cases δ' <;> simp only [act, sgn, Biquad.mk.injEq] <;> grind

/-- `√p` and `√q` as elements. -/
def Xb : Biquad F := ⟨(0 : F), (1 : F), (0 : F), (0 : F)⟩
def Yb : Biquad F := ⟨(0 : F), (0 : F), (1 : F), (0 : F)⟩

theorem neg_one_ne (h2 : (2 : F) ≠ 0) : (-1 : F) ≠ 1 := by
  intro h
  apply h2
  grind

/-- **Only one sign map flips `√p` and fixes `√q`.** Needs `2 ≠ 0`, so `−1 ≠ 1`. -/
theorem only_port (h2 : (2 : F) ≠ 0) (ε δ : Bool)
    (hb : (act ε δ Xb).b = (-1 : F)) (hc : (act ε δ Yb).c = (1 : F)) :
    ε = true ∧ δ = false := by
  have hne := neg_one_ne h2
  cases ε <;> cases δ
  · simp [act, Xb, Yb, sgn] at hb hc; grind
  · simp [act, Xb, Yb, sgn] at hb hc; grind
  · simp [act, Xb, Yb, sgn] at hb hc; exact ⟨rfl, rfl⟩
  · simp [act, Xb, Yb, sgn] at hb hc; grind

/-- **Only one sign map fixes `√p` and flips `√q`.** -/
theorem only_conj (h2 : (2 : F) ≠ 0) (ε δ : Bool)
    (hb : (act ε δ Xb).b = (1 : F)) (hc : (act ε δ Yb).c = (-1 : F)) :
    ε = false ∧ δ = true := by
  have hne := neg_one_ne h2
  cases ε <;> cases δ
  · simp [act, Xb, Yb, sgn] at hb hc; grind
  · simp [act, Xb, Yb, sgn] at hb hc; exact ⟨rfl, rfl⟩
  · simp [act, Xb, Yb, sgn] at hb hc; grind
  · simp [act, Xb, Yb, sgn] at hb hc; grind

def xor2 (g h : Bool × Bool) : Bool × Bool := (g.1 ^^ h.1, g.2 ^^ h.2)

/-- Exchange is `(true, false)`, conjugation is `(false, true)`, product is xor. -/
def dictionary (g : Bool × Bool) : Bool × Bool := g

theorem dictionary_hom (g h : Bool × Bool) :
    dictionary (xor2 g h) = xor2 (dictionary g) (dictionary h) := by
  simp [dictionary, xor2]

/-- **The dictionary is the unique such homomorphism.** -/
theorem dictionary_forced (h2 : (2 : F) ≠ 0) (φ : Bool × Bool → Bool × Bool)
    (hmul : ∀ g h, φ (xor2 g h) = xor2 (φ g) (φ h))
    (hExB : (act (φ (true, false)).1 (φ (true, false)).2 Xb).b = (-1 : F))
    (hExC : (act (φ (true, false)).1 (φ (true, false)).2 Yb).c = (1 : F))
    (hCB : (act (φ (false, true)).1 (φ (false, true)).2 Xb).b = (1 : F))
    (hCC : (act (φ (false, true)).1 (φ (false, true)).2 Yb).c = (-1 : F))
    (g : Bool × Bool) : φ g = dictionary g := by
  have hEx : φ (true, false) = (true, false) := by
    have h := only_port h2 (φ (true, false)).1 (φ (true, false)).2 hExB hExC
    exact Prod.ext h.1 h.2
  have hC : φ (false, true) = (false, true) := by
    have h := only_conj h2 (φ (false, true)).1 (φ (false, true)).2 hCB hCC
    exact Prod.ext h.1 h.2
  have h0 : φ (false, false) = (false, false) := by
    simpa [xor2, Bool.xor_self] using hmul (false, false) (false, false)
  have h11 : φ (true, true) = (true, true) := by
    simpa [xor2, hEx, hC] using hmul (true, false) (false, true)
  rcases g with ⟨b1, b2⟩
  cases b1 <;> cases b2
  · simpa [dictionary] using h0
  · simpa [dictionary] using hC
  · simpa [dictionary] using hEx
  · simpa [dictionary] using h11

/-- The dictionary meets the two action conditions. -/
theorem dictionary_acts :
    (act (dictionary (true, false)).1 (dictionary (true, false)).2 Xb).b = (-1 : F) ∧
      (act (dictionary (true, false)).1 (dictionary (true, false)).2 Yb).c = (1 : F) ∧
      (act (dictionary (false, true)).1 (dictionary (false, true)).2 Xb).b = (1 : F) ∧
      (act (dictionary (false, true)).1 (dictionary (false, true)).2 Yb).c = (-1 : F) := by
  simp [dictionary, act, Xb, Yb, sgn]; grind

/-! ## The two roots are the port class and `J`'s class -/

theorem port_root (h2 : (2 : F) ≠ 0) (t x z : F) :
    ObeliskV6.Bridges.OneForm.Isotropic t x z ↔
      IsSquare (-ObeliskV6.Bridges.OneForm.det t x z) :=
  ObeliskV6.Bridges.OneForm.isotropic_iff h2 t x z

theorem conj_root (h2 : (2 : F) ≠ 0) :
    (∃ u w : F, IsPort (J : T F) u w) ↔ IsSquare (-1 : F) :=
  J_port_iff h2

/-! ## `y ↔ [2]` is the same map exactly when `−1 = 2s²` -/

/-- `a + b √2`. -/
def mul2 (x y : F × F) : F × F := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def flip2 (x : F × F) : F × F := (x.1, -x.2)

/-- **If `−1 = 2s²`, then `s √2` squares to `−1` and flipping `√2` negates it.** -/
theorem same_auto (s : F) (h : -1 = 2 * (s * s)) :
    mul2 (0, s) (0, s) = (-1, 0) ∧ flip2 (0, s) = (0, -s) := by
  constructor
  · simp [mul2]
    grind
  · simp [flip2]

/-- **Over `ℚ`, `−1` is not twice a square, so `y ↔ [2]` is not `y ↔ [−1]`.** -/
theorem rat_not_same : ¬ ∃ s : Rat, -1 = 2 * (s * s) := by
  rintro ⟨s, hs⟩
  by_cases hz : s = 0
  · have h0 : (-1 : Rat) = 0 := by simpa [hz] using hs
    have h1 : (1 : Rat) = 0 := by grind
    exact Lean.Grind.Field.zero_ne_one (h1.symm)
  · apply ObeliskV6.Bridges.SymmetryDictionary.rat_two_ne_minus_one
    refine ⟨s⁻¹, ?_⟩
    have h1 : (1 : Rat) = (-2 : Rat) * (s * s) := by grind
    have hinv : s * s⁻¹ = 1 := Rat.mul_inv_cancel _ hz
    grind

end ObeliskV6.Bridges.DictionaryForced
