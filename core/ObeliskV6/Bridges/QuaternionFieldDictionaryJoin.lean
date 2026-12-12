import ObeliskV6.Bridges.DictionaryForced
import ObeliskV6.Bridges.QuaternionFieldAnomaly
import ObeliskV6.Cited.QuaternionEmbedding

/-!
# Join: over characteristic `11`, `QuaternionFieldAnomaly`'s `[2]` dictionary is `DictionaryForced`'s `[−1]` dictionary

Lean core only. Joins `Bridges.DictionaryForced` (where the forced Klein-group sign homomorphism on
`F[√p, √q]` assigns exchange to `x ↔ [−det]` and conjugation to `y ↔ [−1]`, and `y ↔ [2]` is the
same automorphism when `−1 = 2 s²`), `Bridges.QuaternionFieldAnomaly` (which expresses the
finite-group anomaly `β = [x ∪ x ∪ y / 2]` on `Gal(L/k) = Q₈` over `k = 𝔽₁₁(t)` through the
characters `x ↔ [t]`, `y ↔ [2]`), and `Cited.QuaternionEmbedding` (Faddeev's residue criterion and
Witt's `Q₈`-embedding criterion over `𝔽₁₁(t)`).

**Forced:** Over `𝔽₁₁` (`Fin 11`) and over every field `F` (`[Lean.Grind.Field F]`) of
characteristic `11` (`(11 : F) = 0`) — including `QuaternionFieldAnomaly`'s rational function field
`𝔽₁₁(t)` in `Cited.QuaternionEmbedding` — no separate `[2]` vs `[−1]` dictionary choice exists:
* `(2 : F) ≠ 0`, `(4 : F) ≠ 0`, `(8 : F) ≠ 0`, and `−1 = 2 · 4 · 4` (`32 + 1 = 33 = 3 · 11 = 0`),
  with inverse relation `2 = (−1) · 8 · 8` (`64 + 2 = 66 = 6 · 11 = 0`).
* Consequently `[2] = [−1]` in `F× / (F×)²` (`SameSq (2 : F) (-1 : F)` and
  `SameSq (-1 : F) (2 : F)`), and by `DictionaryForced.same_auto` at `s = 4`, `(0, 4)` in
  `F[√2]` squares to `(−1, 0)` while `flip2` negates it (`char11_same_auto_four`).
* At the biquadratic algebra level, `embedForced` (`√(−1) ↦ 4 √2`, with explicit inverse
  `unembedForced` using `3 · 4 = 12 = 1` in characteristic `11`) is a `Bool × Bool`-equivariant
  algebra isomorphism `(Biquad F, mul p (−1)) ≃ (Biquad F, mul p 2)` intertwining every sign
  automorphism `DictionaryForced.act ε δ` identically (`char11_embedForced_mul`,
  `char11_embedForced_act`). Thus `QuaternionFieldAnomaly`'s `[2]` dictionary (`y ↔ [2]`)
  coincides identically with `DictionaryForced`'s forced `[−1]` dictionary (`y ↔ [−1]`) over every
  characteristic-`11` field extension, whereas over `ℚ` `DictionaryForced.rat_not_same` forbids
  square-class equivalence (`rat_not_sameSq`).
-/
namespace ObeliskV6.Bridges.QuaternionFieldDictionaryJoin

open ObeliskV6.Forms.SquareClass
open ObeliskV6.Bridges.DictionaryForced
open ObeliskV6.Cited.QuaternionEmbedding

/-! ## `𝔽₁₁` (`Fin 11`) arithmetic witnesses -/

theorem f11_four_ne_zero : (4 : Fin 11) ≠ 0 := by decide

theorem f11_neg_one_eq_two_four_sq : (-1 : Fin 11) = 2 * (4 : Fin 11) * (4 : Fin 11) := by decide

theorem f11_two_eq_neg_one_eight_sq : (2 : Fin 11) = (-1 : Fin 11) * (8 : Fin 11) * (8 : Fin 11) := by
  decide

/-- In `𝔽₁₁`, the solutions to `−1 = 2 s²` are `s = 4` and `s = 7 = −4`. -/
theorem f11_same_auto_roots :
    (List.finRange 11).filter (fun s : Fin 11 => (-1 : Fin 11) == 2 * (s * s)) = [4, 7] := by
  decide

/-- Unconditional inhabited witness joining the `𝔽₁₁` square-class identity `−1 = 2 · 4²`, the
vanishing of the `𝔽₁₁(t)` `Q₈`-embedding obstruction (`Cited.QuaternionEmbedding.obstruction`), and
`QuaternionFieldAnomaly.beta_symbols` on `Q₈`. -/
theorem f11_dictionary_witness :
    (4 : Fin 11) ≠ 0 ∧
      (-1 : Fin 11) = 2 * (4 : Fin 11) * (4 : Fin 11) ∧
      (2 : Fin 11) = (-1 : Fin 11) * (8 : Fin 11) * (8 : Fin 11) ∧
      classSign obstruction = 1 ∧
      (∀ g h k : QuaternionClass.Q,
        (QuaternionClass.c3 g h k + QuaternionFieldAnomaly.sym g h k +
          QuaternionFieldAnomaly.sy h k +
          QuaternionFieldAnomaly.sy (QuaternionClass.mul g h) k +
          QuaternionFieldAnomaly.sy g (QuaternionClass.mul h k) +
          QuaternionFieldAnomaly.sy g h) % 2 = 0) := by
  decide

/-! ## Multiplicative square-class equivalence `F× / (F×)²` -/

section Field

variable {F : Type} [Lean.Grind.Field F]

/-- `a` and `b` represent the same class `[a] = [b]` in `F× / (F×)²`: both are nonzero and
`a = b · s²` for some `s ∈ F×`. -/
def SameSq (a b : F) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∃ s : F, s ≠ 0 ∧ a = b * (s * s)

theorem sameSq_refl {a : F} (ha : a ≠ 0) : SameSq a a :=
  ⟨ha, ha, 1, fun h1 => @Lean.Grind.Field.zero_ne_one F _ h1.symm, by grind⟩

theorem sameSq_symm {a b : F} (h : SameSq a b) : SameSq b a := by
  rcases h with ⟨ha, hb, s, hs, hab⟩
  have hinv : s * s⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hs
  refine ⟨hb, ha, s⁻¹, ?_, ?_⟩
  · intro h0
    rw [h0] at hinv
    have h01 : (0 : F) = 1 := by grind
    exact Lean.Grind.Field.zero_ne_one h01
  · grind

theorem sameSq_trans {a b c : F} (h1 : SameSq a b) (h2 : SameSq b c) : SameSq a c := by
  rcases h1 with ⟨ha, _, s, hs, hab⟩
  rcases h2 with ⟨_, hc, t, ht, hbc⟩
  refine ⟨ha, hc, s * t, ?_, by grind⟩
  intro hst
  rcases mul_eq_zero' hst with e | e
  · exact hs e
  · exact ht e

/-- For `a, b ∈ F×`, `[a] = [b]` in `F× / (F×)²` iff `a · b` is a square in `F`. -/
theorem sameSq_iff_mul_square {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    SameSq a b ↔ IsSquare (a * b) := by
  constructor
  · rintro ⟨_, _, s, _, hab⟩
    exact ⟨b * s, by grind⟩
  · rintro ⟨u, hu⟩
    have hbinv : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
    refine ⟨ha, hb, u * b⁻¹, ?_, ?_⟩
    · intro h0
      have hu0 : u = 0 := by
        have : u = (u * b⁻¹) * b := by grind
        rw [h0] at this
        grind
      have hab0 : a * b = 0 := by rw [hu, hu0]; grind
      rcases mul_eq_zero' hab0 with e | e
      · exact ha e
      · exact hb e
    · grind

/-! ## Characteristic-`11` fields (including `𝔽₁₁` and `𝔽₁₁(t)`) -/

theorem ofNat_expand :
    (2 : F) = 1 + 1 ∧
      (3 : F) = (2 : F) + 1 ∧
      (4 : F) = (3 : F) + 1 ∧
      (8 : F) = (4 : F) + (4 : F) ∧
      (11 : F) = (8 : F) + (3 : F) := by
  have s := @Lean.Grind.Semiring.ofNat_succ F _
  have h1 : (OfNat.ofNat 1 : F) = 1 := rfl
  have h2 : (2 : F) = 1 + 1 := s 1
  have h3 : (3 : F) = (2 : F) + 1 := s 2
  have h4 : (4 : F) = (3 : F) + 1 := s 3
  have h5 : (5 : F) = (4 : F) + 1 := s 4
  have h6 : (6 : F) = (5 : F) + 1 := s 5
  have h7 : (7 : F) = (6 : F) + 1 := s 6
  have h8 : (8 : F) = (7 : F) + 1 := s 7
  have h9 : (9 : F) = (8 : F) + 1 := s 8
  have h10 : (10 : F) = (9 : F) + 1 := s 9
  have h11 : (11 : F) = (10 : F) + 1 := s 10
  exact ⟨h2, h3, h4, by grind, by grind⟩

theorem char11_four_mul_three_one (h11 : (11 : F) = 0) :
    (4 : F) * ((3 : F) * (1 : F)) = (1 : F) := by
  have h : ∀ c : F, (4 : F) * ((3 : F) * c) = c := fun c => by
    have ⟨e2, e3, e4, e8, e11⟩ := ofNat_expand (F := F)
    grind
  exact h 1

theorem char11_four_ne_zero (h11 : (11 : F) = 0) : (4 : F) ≠ 0 := by
  intro h4
  have h1 := char11_four_mul_three_one h11
  rw [h4, Lean.Grind.Semiring.zero_mul] at h1
  exact Lean.Grind.Field.zero_ne_one h1

theorem char11_three_ne_zero (h11 : (11 : F) = 0) : (3 : F) ≠ 0 := by
  intro h3
  have h1 := char11_four_mul_three_one h11
  rw [h3, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.mul_zero] at h1
  exact Lean.Grind.Field.zero_ne_one h1

theorem char11_two_ne_zero (h11 : (11 : F) = 0) : (2 : F) ≠ 0 := by
  have h42 : (4 : F) = (2 : F) * (2 : F) := by grind
  intro h2
  apply char11_four_ne_zero h11
  rw [h42, h2, Lean.Grind.Semiring.zero_mul]

theorem char11_eight_ne_zero (h11 : (11 : F) = 0) : (8 : F) ≠ 0 := by
  have h824 : (8 : F) = (2 : F) * (4 : F) := by grind
  intro h8
  rw [h824] at h8
  rcases mul_eq_zero' h8 with e | e
  · exact char11_two_ne_zero h11 e
  · exact char11_four_ne_zero h11 e

theorem char11_neg_one_ne_zero : (-1 : F) ≠ 0 := by
  intro h
  have h1 : (1 : F) = 0 := by grind
  exact Lean.Grind.Field.zero_ne_one h1.symm

/-- **Over any field `F` of characteristic `11`, `−1 = 2 · 4 · 4`** (`32 + 1 = 33 = 3 · 11 = 0`). -/
theorem char11_neg_one_eq_two_four_sq (h11 : (11 : F) = 0) :
    (-1 : F) = 2 * (4 : F) * (4 : F) := by
  have ⟨e2, e3, e4, e8, e11⟩ := ofNat_expand (F := F)
  grind

theorem char11_neg_one_eq_two_mul_four_sq (h11 : (11 : F) = 0) :
    (-1 : F) = 2 * ((4 : F) * (4 : F)) := by
  have := char11_neg_one_eq_two_four_sq h11
  grind

theorem char11_two_eq_neg_one_mul_eight_sq (h11 : (11 : F) = 0) :
    (2 : F) = (-1 : F) * ((8 : F) * (8 : F)) := by
  have ⟨e2, e3, e4, e8, e11⟩ := ofNat_expand (F := F)
  grind

/-- **By `DictionaryForced.same_auto` with `s = 4`, `(0, 4) = 4 √2` squares to `(−1, 0)` and
`flip2` negates it over every characteristic-`11` field `F`.** -/
theorem char11_same_auto_four (h11 : (11 : F) = 0) :
    mul2 (0, (4 : F)) (0, (4 : F)) = (-1, 0) ∧ flip2 (0, (4 : F)) = (0, -(4 : F)) :=
  same_auto (4 : F) (char11_neg_one_eq_two_mul_four_sq h11)

/-- **Over every characteristic-`11` field extension `F` (including `𝔽₁₁` and `𝔽₁₁(t)`),
`[−1] = [2]` in `F× / (F×)²`.** -/
theorem char11_two_sameSq_neg_one (h11 : (11 : F) = 0) :
    SameSq (-1 : F) (2 : F) ∧ SameSq (2 : F) (-1 : F) :=
  ⟨⟨char11_neg_one_ne_zero, char11_two_ne_zero h11, 4, char11_four_ne_zero h11,
      char11_neg_one_eq_two_mul_four_sq h11⟩,
    ⟨char11_two_ne_zero h11, char11_neg_one_ne_zero, 8, char11_eight_ne_zero h11,
      char11_two_eq_neg_one_mul_eight_sq h11⟩⟩

/-- Map `(Biquad F, mul p (−1))` (`F[√p, √(−1)]`) to `(Biquad F, mul p 2)` (`F[√p, √2]`) by
sending `√(−1) ↦ 4 √2`. -/
def embedForced (v : Biquad F) : Biquad F where
  a := v.a
  b := v.b
  c := (4 : F) * v.c
  d := (4 : F) * v.d

/-- Explicit inverse `(Biquad F, mul p 2) → (Biquad F, mul p (−1))` using `3 · 4 = 12 = 1` in
characteristic `11`. -/
def unembedForced (v : Biquad F) : Biquad F where
  a := v.a
  b := v.b
  c := (3 : F) * v.c
  d := (3 : F) * v.d

theorem char11_embedForced_left_inv (h11 : (11 : F) = 0) (v : Biquad F) :
    unembedForced (embedForced v) = v := by
  have ⟨e2, e3, e4, e8, e11⟩ := ofNat_expand (F := F)
  cases v
  simp only [embedForced, unembedForced, Biquad.mk.injEq, true_and]
  exact ⟨by grind, by grind⟩

theorem char11_embedForced_right_inv (h11 : (11 : F) = 0) (v : Biquad F) :
    embedForced (unembedForced v) = v := by
  have ⟨e2, e3, e4, e8, e11⟩ := ofNat_expand (F := F)
  cases v
  simp only [embedForced, unembedForced, Biquad.mk.injEq, true_and]
  exact ⟨by grind, by grind⟩

/-- **`embedForced` is an algebra isomorphism `(Biquad F, mul p (−1)) ≃ (Biquad F, mul p 2)` over
every characteristic-`11` field `F` (for any `p ∈ F`, including `p = t` in `𝔽₁₁(t)`).** -/
theorem char11_embedForced_mul (h11 : (11 : F) = 0) (p : F) (x y : Biquad F) :
    embedForced (DictionaryForced.mul p (-1 : F) x y) =
      DictionaryForced.mul p (2 : F) (embedForced x) (embedForced y) := by
  have hm1 := char11_neg_one_eq_two_mul_four_sq h11
  simp only [embedForced, DictionaryForced.mul, Biquad.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **`embedForced` intertwines every Klein-group sign automorphism `DictionaryForced.act ε δ`
with zero change to `(ε, δ)`**: `y ↔ [2]` and `y ↔ [−1]` are the identical `Bool × Bool` action. -/
theorem char11_embedForced_act (ε δ : Bool) (v : Biquad F) :
    embedForced (DictionaryForced.act ε δ v) = DictionaryForced.act ε δ (embedForced v) := by
  cases ε <;> cases δ <;> simp only [embedForced, DictionaryForced.act, sgn, Biquad.mk.injEq] <;> grind

/-- **Full characteristic-`11` dictionary join.** Over any characteristic-`11` field `F`
(`(11 : F) = 0`, including `𝔽₁₁(t)`):
1. `[2] = [−1]` in `F× / (F×)²` (`SameSq`), with `(4 : F) ≠ 0` and `−1 = 2 · 4 · 4`;
2. `DictionaryForced.same_auto` holds at `s = 4`, and `DictionaryForced.dictionary` is the unique
   Klein-group sign homomorphism (`2 ≠ 0`);
3. `embedForced` identifies `F[√t, √(−1)]` with `F[√t, √2]` equivariantly under `act ε δ`, while
   `Cited.QuaternionEmbedding` and `QuaternionFieldAnomaly.beta_symbols` express `β` on `Q₈`
   through that common class `[2] = [−1]`. -/
theorem char11_dictionary_coincides (h11 : (11 : F) = 0) (t : F) :
    (4 : F) ≠ 0 ∧
      (-1 : F) = 2 * (4 : F) * (4 : F) ∧
      SameSq (2 : F) (-1 : F) ∧
      mul2 (0, (4 : F)) (0, (4 : F)) = (-1, 0) ∧
      flip2 (0, (4 : F)) = (0, -(4 : F)) ∧
      (∀ x y : Biquad F,
        embedForced (DictionaryForced.mul t (-1 : F) x y) =
          DictionaryForced.mul t (2 : F) (embedForced x) (embedForced y)) ∧
      (∀ ε δ : Bool, ∀ v : Biquad F,
        embedForced (DictionaryForced.act ε δ v) = DictionaryForced.act ε δ (embedForced v)) ∧
      classSign obstruction = 1 :=
  ⟨char11_four_ne_zero h11,
    char11_neg_one_eq_two_four_sq h11,
    (char11_two_sameSq_neg_one h11).2,
    (char11_same_auto_four h11).1,
    (char11_same_auto_four h11).2,
    char11_embedForced_mul h11 t,
    char11_embedForced_act,
    QuaternionDomainWall.obstruction_residues⟩

end Field

/-! ## Contrast over `ℚ`: `[2] ≠ [−1]` in `ℚ× / (ℚ×)²` -/

/-- **Over `ℚ`, `DictionaryForced.rat_not_same` forbids `[2] = [−1]` in `ℚ× / (ℚ×)²`.** -/
theorem rat_not_sameSq : ¬ SameSq (-1 : Rat) (2 : Rat) ∧ ¬ SameSq (2 : Rat) (-1 : Rat) := by
  have h1 : ¬ SameSq (-1 : Rat) (2 : Rat) := by
    rintro ⟨_, _, s, _, hs⟩
    exact rat_not_same ⟨s, hs⟩
  exact ⟨h1, fun h2 => h1 (sameSq_symm h2)⟩

/-- Over `ℚ`, no element `(0, s) = s √2` of `ℚ[√2]` squares to `(−1, 0)`. -/
theorem rat_no_mul2_neg_one : ¬ ∃ s : Rat, mul2 (0, s) (0, s) = (-1, 0) := by
  rintro ⟨s, hs⟩
  simp only [mul2, Prod.mk.injEq] at hs
  exact rat_not_same ⟨s, by grind⟩

end ObeliskV6.Bridges.QuaternionFieldDictionaryJoin
