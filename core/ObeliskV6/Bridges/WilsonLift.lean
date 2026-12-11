import ObeliskV6.Bridges.QuaternionClass

/-!
# Join: the relative markings of the branch, and the one bit that escapes the Wilson charges

Lean core only. The group is `E = ℤ/4 ⋊ ℤ/4 = ⟨F, C | F⁴ = C⁴ = 1, CFC⁻¹ = F⁻¹⟩`, as in
`Bridges.QuaternionClass.Twisted`: `Fin 16`, with `4j + i` standing for `F^i C^j`. Its characters
are `a = i mod 2` (field exchange) and `b = j mod 2` (conjugation). The branch circle has two
kinds of normal ray, with abelian stabilisers `H = {i even} = ⟨F², C⟩` and
`J = {i ≡ j mod 2} = ⟨F², FC⟩`. Each detects the central `R = F²` through
`r = ⌊i/2⌋ mod 2`, which is a character on `H` and on `J` (`r_char`) and not on `E`.

**The fibre product.** `G_f = ℤ/2 × ℤ/4^T` with `P = T²` is the fermionic group, and the 32-element
fibre product `E ×_K G_f` over the Klein group `K = (a, b)` is split:
`(g, ε) ↦ (g, p(g) P^ε)` is an isomorphism `E × ℤ/2 → E ×_K G_f` (`fibre_split`). No new extension
is needed.

**The Wilson charges.** `𝒲 = {1, e, m, f} ≅ (ℤ/2)²` with conjugation exchanging `e` and `m`
(`ρ`). The channel `p : 𝒲 → ℤ/2` reads the `m`-bit. A degree-one marking `ε` lifts to a closed
charge cochain `q` (`q(gh) = q(g) + ρ_g q(h)`, `p ∘ q = ε`) only if `b ∪ ε` is a coboundary,
because the `f`-part of the law reads `η(gh) = η(g) + η(h) + b(g) ε(h)` (`fbit_law`).
* `b_lifts`: conjugation lifts, with `q(C^j) = 1, m, f, e`, because `b ∪ b = δs` for the high bit
  `s` of `j` (`bb_coboundary`).
* `a_no_lift`: exchange does not lift. `b ∪ a` pairs to `1` with the 2-cycle
  `[F²C³ | F²C³] + [F³C³ | F³C³]`.

**The three relative markings.** In the relative cohomology of `(BE, BH ⊔ BJ)`, with `∂` the
connecting map, the markings are
* `ε₁ = ∂(0, r_J b)`;
* `ε₂ = ∂(r_H b, r_J b)`;
* `ε₃ = ℓ ∂(r_H, 0)`, the branch-circle sign, where `ℓ` detects the circle.

The lifting obstruction of `∂x` is `∂(b x)`. It vanishes exactly when `b x` is a restriction from
`E` up to coboundaries on `H` and `J`.
* `lift_one`, `lift_two`: `b ∪ r ∪ b` is an explicit coboundary on `J` and on `H`. So
  `b ε₁ = b ε₂ = 0`, and both markings lift to closed Wilson-charge cochains.
* `branch_obstruction`: `(b ∪ r_H, 0)` is not the restriction of any 2-cocycle of `E`, modulo
  coboundaries on `H` and `J`. The certificate is a 3-chain of `E` with three terms whose boundary
  is a 2-cycle on `H` plus a 2-cycle on `J`, and `b ∪ r` pairs to `1` with the `H` part. So
  `𝔬₄ = b ε₃ = ℓ ∂(b r_H, 0) ≠ 0`, and `ε₃` has no closed Wilson lift.
* `branch_obstruction_J`, `branch_obstruction_both`: the same holds for `(0, b r_J)` and
  `(b r_H, b r_J)`, the other representatives of the branch-circle sign. The obstruction does not
  depend on the representative.

So of the three relative-only markings exactly two are Wilson charges, and `ℛ/ℛ_Wilson = ℤ/2`: one
bit escapes the toric-code Wilson charges.

Derivation, not formalized:
* Equivariant excision identifies `H^n(𝒳, 𝒰; U(1)_b)` with `H^n(𝒫) ⊕ H^{n−1}(𝒫)` for
  `𝒫 = (BE, BH ⊔ BJ)`. Here `𝒳` is the homotopy quotient of the positive-ray geometry and `𝒰` its
  unbranched part.
* The Bockstein dimension count then gives `H³(𝒳, 𝒰; U(1)_b) ≅ ℤ/4² ⊕ ℤ/2²`.
* The factor `ℓ` in `ε₃` comes from the `S¹` of that splitting.
-/
namespace ObeliskV6.Bridges.WilsonLift

open ObeliskV6.Bridges.QuaternionClass.Twisted

/-! ## Mod-2 pairings of cochains with chains -/

section Generic

variable {n : Nat}

/-- Sum of a 1-cochain over a list of points. -/
def par1 (f : Fin n → Nat) (L : List (Fin n)) : Nat := (L.map f).sum

/-- Sum of a 2-cochain over a list of pairs. -/
def par2 (f : Fin n → Fin n → Nat) (L : List (Fin n × Fin n)) : Nat :=
  (L.map fun p => f p.1 p.2).sum

/-- Sum of a 3-cochain over a list of triples. -/
def par3 (f : Fin n → Fin n → Fin n → Nat) (L : List (Fin n × Fin n × Fin n)) : Nat :=
  (L.map fun t => f t.1 t.2.1 t.2.2).sum

/-- The coboundary of a 1-cochain, without signs (read mod 2). -/
def d1 (mul : Fin n → Fin n → Fin n) (β : Fin n → Nat) (g h : Fin n) : Nat :=
  β h + β (mul g h) + β g

/-- The coboundary of a 2-cochain, without signs (read mod 2). -/
def d2 (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Nat) (g h k : Fin n) : Nat :=
  c h k + c (mul g h) k + c g (mul h k) + c g h

/-- The faces of a list of pairs. -/
def faces1 (mul : Fin n → Fin n → Fin n) (z : List (Fin n × Fin n)) : List (Fin n) :=
  z.flatMap fun p => [p.2, mul p.1 p.2, p.1]

/-- The faces of a list of triples. -/
def faces2 (mul : Fin n → Fin n → Fin n) (w : List (Fin n × Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  w.flatMap fun t => [(t.2.1, t.2.2), (mul t.1 t.2.1, t.2.2), (t.1, mul t.2.1 t.2.2),
    (t.1, t.2.1)]

theorem par2_d1 (mul : Fin n → Fin n → Fin n) (β : Fin n → Nat) (z : List (Fin n × Fin n)) :
    par2 (d1 mul β) z = par1 β (faces1 mul z) := by
  induction z with
  | nil => rfl
  | cons p z ih =>
    simp only [par2, par1, faces1, List.flatMap_cons, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, List.map_nil, List.sum_nil, d1] at ih ⊢
    omega

theorem par3_d2 (mul : Fin n → Fin n → Fin n) (c : Fin n → Fin n → Nat)
    (w : List (Fin n × Fin n × Fin n)) : par3 (d2 mul c) w = par2 c (faces2 mul w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [par3, par2, faces2, List.flatMap_cons, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, List.map_nil, List.sum_nil, d2] at ih ⊢
    omega

theorem sum_perm {α : Type} (f : α → Nat) {L M : List α} (h : L.Perm M) :
    (L.map f).sum = (M.map f).sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | swap a b l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => omega

theorem sum_double {α : Type} (f : α → Nat) (L : List α) :
    ((L ++ L).map f).sum = 2 * (L.map f).sum := by
  simp only [List.map_append, List.sum_append]; omega

/-- A sum whose every term is even is even. -/
theorem sum_even {α : Type} (f : α → Nat) (L : List α) (h : ∀ x ∈ L, f x % 2 = 0) :
    (L.map f).sum % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_add {α : Type} (f g : α → Nat) (L : List α) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; omega

end Generic

/-! ## The group, its characters and stabilisers -/

/-- `a`: the parity of the `F`-exponent (field exchange). -/
def a (g : E) : Nat := (g.val % 4) % 2

/-- `b`: the parity of the `C`-exponent (conjugation). -/
def b (g : E) : Nat := (g.val / 4) % 2

/-- `r = ⌊i/2⌋ mod 2`, the high bit of the `F`-exponent. -/
def r (g : E) : Nat := (g.val % 4) / 2

/-- `s`: the high bit of the `C`-exponent. -/
def s (g : E) : Nat := (g.val / 4) / 2

/-- The real-ray stabiliser `H = ⟨F², C⟩`. -/
def inH (g : E) : Bool := (g.val % 4) % 2 = 0

/-- The conjugate-ray stabiliser `J = ⟨F², FC⟩`. -/
def inJ (g : E) : Bool := (g.val % 4) % 2 = (g.val / 4) % 2

theorem a_hom : ∀ g h : E, a (emul g h) = (a g + a h) % 2 := by decide
theorem b_hom : ∀ g h : E, b (emul g h) = (b g + b h) % 2 := by decide

theorem stabilisers : (∀ g h : E, inH g = true → inH h = true →
      inH (emul g h) = true ∧ emul g h = emul h g) ∧
    (∀ g h : E, inJ g = true → inJ h = true → inJ (emul g h) = true ∧ emul g h = emul h g) := by
  decide

/-- `r` is a character on `H` and on `J`, and not on `E`. -/
theorem r_char : (∀ g h : E, inH g = true → inH h = true → r (emul g h) = (r g + r h) % 2) ∧
    (∀ g h : E, inJ g = true → inJ h = true → r (emul g h) = (r g + r h) % 2) ∧
    r (emul 1 1) ≠ (r 1 + r 1) % 2 := by
  decide

/-! ## The fibre product `E ×_K G_f` -/

/-- `G_f = ℤ/2 × ℤ/4^T` as `Fin 8`: `4x + j`. -/
abbrev Gf := Fin 8

def gmul (u v : Gf) : Gf :=
  ⟨4 * ((u.val / 4 + v.val / 4) % 2) + (u.val % 4 + v.val % 4) % 4, by omega⟩

/-- `p : E → G_f`, `F^i C^j ↦ (i mod 2, j)`. -/
def pE (g : E) : Gf := ⟨4 * a g + g.val / 4, by unfold a; omega⟩

/-- Both maps to `K = (ℤ/2)²`. -/
def toKE (g : E) : Nat × Nat := (a g, b g)
def toKG (u : Gf) : Nat × Nat := (u.val / 4, (u.val % 4) % 2)

/-- `(g, ε) ↦ (g, p(g) P^ε)`, with `P = T² = (0, 2)`. -/
def split (g : E) (ε : Fin 2) : E × Gf := (g, gmul (pE g) (if ε.val = 0 then 0 else 2))

theorem pE_hom : ∀ g h : E, pE (emul g h) = gmul (pE g) (pE h) := by decide

/-- The splitting map lands in the fibre product, is a homomorphism, and is a bijection onto the
32 elements of `E ×_K G_f`. -/
theorem fibre_split :
    (∀ g ε, toKE (split g ε).1 = toKG (split g ε).2) ∧
    (∀ g ε h δ, split (emul g h) ⟨(ε.val + δ.val) % 2, by omega⟩ =
      ((emul (split g ε).1 (split h δ).1), gmul (split g ε).2 (split h δ).2)) ∧
    (∀ g ε h δ, split g ε = split h δ → g = h ∧ ε = δ) ∧
    (∀ g : E, ∀ u : Gf, toKE g = toKG u → ∃ ε, split g ε = (g, u)) := by
  decide +kernel

/-! ## Wilson charges -/

/-- `𝒲 = {1, f, m, e}` as `Fin 4`: bit `2` is `m`, bit `1` is `f`, and `e = m + f`. -/
abbrev W := Fin 4

def wadd (x y : W) : W := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

def mbit (x : W) : Nat := x.val / 2
def fbit (x : W) : Nat := x.val % 2

/-- Conjugation exchanges `e` and `m`: `ρ_g(m) = m + b(g) f`, `ρ_g(f) = f`. -/
def ρ (g : E) (x : W) : W := if b g = 1 ∧ mbit x = 1 then wadd x 1 else x

/-- A crossed homomorphism `q : E → 𝒲`. -/
def Crossed (q : E → W) : Prop := ∀ g h : E, q (emul g h) = wadd (q g) (ρ g (q h))

/-- The `f`-bit of the law. -/
theorem fbit_law : ∀ g : E, ∀ x y : W,
    fbit (wadd x (ρ g y)) = (fbit x + fbit y + b g * mbit y) % 2 ∧
    mbit (wadd x (ρ g y)) = (mbit x + mbit y) % 2 := by
  decide

/-- `b ∪ b = δs`: conjugation is the reduction of the `ℤ/4` character `j`. -/
theorem bb_coboundary : ∀ g h : E, (b g * b h + d1 emul s g h) % 2 = 0 := by decide

/-- The lift of `b`: `q(F^i C^j) = 1, m, f, e` for `j = 0, 1, 2, 3`. -/
def qb (g : E) : W := ⟨[0, 2, 1, 3].getD (g.val / 4) 0 % 4, Nat.mod_lt _ (by decide)⟩

theorem b_lifts : (∀ g h : E, qb (emul g h) = wadd (qb g) (ρ g (qb h))) ∧
    ∀ g : E, mbit (qb g) = b g := by
  decide

/-- The 2-cycle `[F²C³ | F²C³] + [F³C³ | F³C³]`. -/
def zA : List (E × E) := [(14, 14), (15, 15)]

theorem zA_closed : (faces1 emul zA).Perm ([14, 8, 15] ++ [14, 8, 15]) := by decide

/-- Exchange has no closed Wilson lift: `b ∪ a` is not a coboundary. -/
theorem a_no_lift : ¬ ∃ q : E → W, Crossed q ∧ ∀ g, mbit (q g) = a g := by
  rintro ⟨q, hq, hm⟩
  have key : ∀ g h : E, (b g * a h + d1 emul (fun x => fbit (q x)) g h) % 2 = 0 := by
    intro g h
    have := (fbit_law g (q g) (q h)).1
    rw [← hq g h, hm h] at this
    simp only [d1]
    have hb : b g ≤ 1 := by unfold b; omega
    have ha : a h ≤ 1 := by unfold a; omega
    have hf1 : fbit (q g) ≤ 1 := by unfold fbit; omega
    have hf2 : fbit (q h) ≤ 1 := by unfold fbit; omega
    have hf3 : fbit (q (emul g h)) ≤ 1 := by unfold fbit; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h1 | h1 <;>
      simp_all <;> omega
  have hsum := sum_even _ zA (fun p _ => key p.1 p.2)
  rw [sum_add] at hsum
  have h2 : (zA.map fun p => d1 emul (fun x => fbit (q x)) p.1 p.2).sum % 2 = 0 := by
    have := par2_d1 emul (fun x => fbit (q x)) zA
    simp only [par2, par1] at this
    rw [this, sum_perm _ zA_closed, sum_double]; omega
  have h3 : (zA.map fun p => b p.1 * a p.2).sum = 1 := by decide
  omega

/-! ## The three relative markings -/

/-- `b ∪ r ∪ b`. -/
def brb (g h k : E) : Nat := b g * r h * b k

/-- A 2-cochain on `J` with coboundary `b ∪ r ∪ b`. -/
def ηJ : List (E × E) :=
  [(5, 7), (5, 15), (7, 7), (7, 15), (8, 2), (8, 7), (8, 10), (8, 15), (10, 2), (10, 7),
   (10, 10), (10, 15), (13, 2), (13, 10), (15, 2), (15, 10)]

/-- A 2-cochain on `H` with coboundary `b ∪ r ∪ b`. -/
def ηH : List (E × E) :=
  [(4, 6), (4, 14), (6, 6), (6, 14), (8, 2), (8, 6), (8, 10), (8, 14), (10, 2), (10, 6),
   (10, 10), (10, 14), (12, 2), (12, 10), (14, 2), (14, 10)]

def ind (L : List (E × E)) (g h : E) : Nat := if L.contains (g, h) then 1 else 0

/-- `b ε₁ = ∂(0, b r_J b) = 0`: on `J`, `b ∪ r ∪ b` is the coboundary of `ηJ`. -/
theorem lift_one : ∀ g h k : E, inJ g = true → inJ h = true → inJ k = true →
    (brb g h k + d2 emul (ind ηJ) g h k) % 2 = 0 := by
  decide +kernel

/-- `b ε₂ = ∂(b r_H b, b r_J b) = 0`: on `H`, `b ∪ r ∪ b` is the coboundary of `ηH`. -/
theorem lift_two : ∀ g h k : E, inH g = true → inH h = true → inH k = true →
    (brb g h k + d2 emul (ind ηH) g h k) % 2 = 0 := by
  decide +kernel

/-- `b ∪ r`. -/
def br (g h : E) : Nat := b g * r h

/-- The statement that `(xH, xJ)` is a restriction from `E` modulo coboundaries:
`c|_H = xH + δβH`, `c|_J = xJ + δβJ`, for a 2-cocycle `c` of `E`. -/
def InImage (xH xJ : E → E → Nat) : Prop :=
  ∃ (c : E → E → Nat) (βH βJ : E → Nat), (∀ g h k : E, d2 emul c g h k % 2 = 0) ∧
    (∀ g h : E, inH g = true → inH h = true → (c g h + d1 emul βH g h + xH g h) % 2 = 0) ∧
    (∀ g h : E, inJ g = true → inJ h = true → (c g h + d1 emul βJ g h + xJ g h) % 2 = 0)

/-- The general certificate: a 3-chain `w` of `E` whose faces are `zH ++ zJ` up to pairs, with `zH`
a 2-cycle on `H`, `zJ` a 2-cycle on `J`, and `xH`, `xJ` pairing oddly. -/
theorem not_in_image (xH xJ : E → E → Nat) (w : List (E × E × E)) (zH zJ Q D : List (E × E))
    (QH QJ : List E)
    (hw : (faces2 emul w ++ (D ++ D)).Perm (zH ++ zJ ++ (Q ++ Q)))
    (hH : (faces1 emul zH).Perm (QH ++ QH)) (hJ : (faces1 emul zJ).Perm (QJ ++ QJ))
    (sH : ∀ p ∈ zH, inH p.1 = true ∧ inH p.2 = true)
    (sJ : ∀ p ∈ zJ, inJ p.1 = true ∧ inJ p.2 = true)
    (odd : (par2 xH zH + par2 xJ zJ) % 2 = 1) : ¬ InImage xH xJ := by
  rintro ⟨c, βH, βJ, hc, hcH, hcJ⟩
  -- the cocycle pairs evenly with the boundary of `w`
  have h1 : (par2 c zH + par2 c zJ) % 2 = 0 := by
    have ev : par2 c (faces2 emul w) % 2 = 0 := by
      rw [← par3_d2]; exact sum_even _ w (fun t _ => hc t.1 t.2.1 t.2.2)
    have ev' : ((faces2 emul w).map fun p => c p.1 p.2).sum % 2 = 0 := ev
    have hp := sum_perm (fun p : E × E => c p.1 p.2) hw
    simp only [List.map_append, List.sum_append] at hp
    show ((zH.map fun p => c p.1 p.2).sum + (zJ.map fun p => c p.1 p.2).sum) % 2 = 0
    revert ev' hp
    generalize (List.map (fun p => c p.fst p.snd) (faces2 emul w)).sum = A
    generalize (List.map (fun p => c p.fst p.snd) D).sum = B
    generalize (List.map (fun p => c p.fst p.snd) zH).sum = C
    generalize (List.map (fun p => c p.fst p.snd) zJ).sum = C'
    generalize (List.map (fun p => c p.fst p.snd) Q).sum = C''
    intro h1 h2
    omega
  have h2 : (par2 c zH + par2 (d1 emul βH) zH + par2 xH zH) % 2 = 0 := by
    have := sum_even (fun p : E × E => c p.1 p.2 + d1 emul βH p.1 p.2 + xH p.1 p.2) zH
      (fun p hp => hcH p.1 p.2 (sH p hp).1 (sH p hp).2)
    simp only [par2]
    rw [sum_add, sum_add] at this
    exact this
  have h3 : (par2 c zJ + par2 (d1 emul βJ) zJ + par2 xJ zJ) % 2 = 0 := by
    have := sum_even (fun p : E × E => c p.1 p.2 + d1 emul βJ p.1 p.2 + xJ p.1 p.2) zJ
      (fun p hp => hcJ p.1 p.2 (sJ p hp).1 (sJ p hp).2)
    simp only [par2]
    rw [sum_add, sum_add] at this
    exact this
  have h4 : par2 (d1 emul βH) zH % 2 = 0 := by
    rw [par2_d1]; simp only [par1]; rw [sum_perm _ hH, sum_double]; omega
  have h5 : par2 (d1 emul βJ) zJ % 2 = 0 := by
    rw [par2_d1]; simp only [par1]; rw [sum_perm _ hJ, sum_double]; omega
  omega

/-- The certificate for the branch-circle sign. -/
def wB : List (E × E × E) := [(14, 14, 15), (14, 15, 12), (15, 12, 12)]
def zHB : List (E × E) := [(12, 12), (14, 14)]
def zJB : List (E × E) := [(8, 15), (15, 8)]
def QB : List (E × E) := [(14, 15), (14, 11), (15, 12), (11, 12)]

theorem wB_faces : (faces2 emul wB ++ ([] ++ [])).Perm (zHB ++ zJB ++ (QB ++ QB)) := by
  decide +kernel
theorem zHB_closed : (faces1 emul zHB).Perm ([12, 8, 14] ++ [12, 8, 14]) := by decide
theorem zJB_closed : (faces1 emul zJB).Perm ([15, 7, 8] ++ [15, 7, 8]) := by decide
theorem zHB_in : ∀ p ∈ zHB, inH p.1 = true ∧ inH p.2 = true := by decide
theorem zJB_in : ∀ p ∈ zJB, inJ p.1 = true ∧ inJ p.2 = true := by decide

/-- `𝔬₄ = b ε₃ ≠ 0`: `(b ∪ r_H, 0)` is not a restriction from `E`. -/
theorem branch_obstruction : ¬ InImage br (fun _ _ => 0) :=
  not_in_image _ _ wB zHB zJB QB [] _ _ wB_faces zHB_closed zJB_closed zHB_in zJB_in (by decide)

/-- The same for `(b ∪ r_H, b ∪ r_J)`. -/
theorem branch_obstruction_both : ¬ InImage br br :=
  not_in_image _ _ wB zHB zJB QB [] _ _ wB_faces zHB_closed zJB_closed zHB_in zJB_in (by decide)

/-- The certificate for `(0, b ∪ r_J)`. -/
def wJ : List (E × E × E) := [(14, 13, 15), (14, 15, 2), (15, 12, 2), (15, 14, 15), (15, 15, 12)]
def zHJ : List (E × E) := [(8, 12), (10, 8), (12, 2), (14, 10)]
def zJJ : List (E × E) := [(10, 8), (13, 15), (15, 2), (15, 15)]
def QJ' : List (E × E) :=
  [(9, 15), (14, 13), (11, 2), (14, 15), (15, 14), (15, 12), (15, 11)]

theorem wJ_faces :
    (faces2 emul wJ ++ ([(10, 8)] ++ [(10, 8)])).Perm (zHJ ++ zJJ ++ (QJ' ++ QJ')) := by
  decide +kernel
theorem zHJ_closed :
    (faces1 emul zHJ).Perm ([12, 4, 8, 2, 10, 14] ++ [12, 4, 8, 2, 10, 14]) := by decide +kernel
theorem zJJ_closed :
    (faces1 emul zJJ).Perm ([8, 2, 10, 15, 15, 13] ++ [8, 2, 10, 15, 15, 13]) := by decide +kernel
theorem zHJ_in : ∀ p ∈ zHJ, inH p.1 = true ∧ inH p.2 = true := by decide
theorem zJJ_in : ∀ p ∈ zJJ, inJ p.1 = true ∧ inJ p.2 = true := by decide

/-- The same for `(0, b ∪ r_J)`. -/
theorem branch_obstruction_J : ¬ InImage (fun _ _ => 0) br :=
  not_in_image _ _ wJ zHJ zJJ QJ' [(10, 8)] _ _ wJ_faces zHJ_closed zJJ_closed zHJ_in zJJ_in
    (by decide)

end ObeliskV6.Bridges.WilsonLift
