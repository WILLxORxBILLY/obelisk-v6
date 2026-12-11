import Mathlib

/-!
# Memory as holonomy: what two ports cost together beyond what each costs alone

Mathlib. Continues `Obelisk.Readings.Dynamics.Interface`, whose least memory for an interface is
the quotient of a component by interchange. Here the component's actions are invertible, so they
generate a group `Γ`; a port `A` is the subgroup its actions generate, and the memory a port needs
alone (the orbit of the start under `A`) is at most `|A|`. The question: when a component faces two
ports `A`, `B` with `A ⊔ B = Γ`, how much more than the two port memories can it need?

**Proved.**
* `hol_cover`: every element of `Γ` is `a b c` with `a ∈ A`, `b ∈ B` and `c` in the holonomy
  `N`, the normal closure of the loops `a b a⁻¹ b⁻¹` (`a ∈ A`, `b ∈ B`): modulo `N` the two ports
  commute (`commute_mod`), so their products already give everything.
* `card_le_holonomy`: **`|Γ| ≤ |A| · |B| · |N|`.** The excess over the two ports is at most the
  holonomy. `hol_le_commutator`: `N ≤ [Γ, Γ]`, so the commutator subgroup bounds it too, more
  coarsely.
* `card_le_flat`: **commuting ports cost nothing beyond the product:** if every element of `A`
  commutes with every element of `B`, the loops are trivial, `N = 1`, and `|Γ| ≤ |A| · |B|`.
* `orbit_le`: every orbit has at most `|Γ|` points, so these bound the joint memory of every
  component on which `Γ` acts.
* `heisenberg_sharp`: **the bound is attained.** The Heisenberg group mod 3, `H₃`, with ports `⟨x⟩`
  and `⟨y⟩`: each port 3, the group 27, the holonomy 3, and `27 = 3 · 3 · 3`. Acting on
  itself, a component needs 3 states for either port alone and 27 for both.

**What is classical and what is new.** The group theory is classical and elementary: modulo the
normal closure of the commutators of two subgroups, the subgroups commute and their product is the
whole group. The new part is the per-port accounting: memory computed one port at a time does not
add up to the memory for both, and the price is exactly this holonomy, attained by `H₃`.

**Prior work.** Krohn–Rhodes–Zeiger theory (Zeiger 1967) decomposes an automaton through
the groups its transformations generate; compositional minimisation (Graf and Steffen, CAV 1990)
reduces components with respect to their interfaces. The per-port accounting here, with the
commutator as the price of reasoning one port at a time, is what this module adds.
-/

namespace ObeliskV6.Analysis.Memory.PortHolonomy

open Subgroup

section General

variable {Γ : Type*} [Group Γ]

/-- The loops of the two ports, `a b a⁻¹ b⁻¹`. -/
def loops (A B : Subgroup Γ) : Set Γ := {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b * a⁻¹ * b⁻¹}

/-- The holonomy: the normal closure of the loops. -/
def hol (A B : Subgroup Γ) : Subgroup Γ := normalClosure (loops A B)

instance hol_normal (A B : Subgroup Γ) : (hol A B).Normal := normalClosure_normal

theorem commute_mod (A B : Subgroup Γ) {a b : Γ} (ha : a ∈ A) (hb : b ∈ B) :
    (a : Γ ⧸ hol A B) * (b : Γ ⧸ hol A B) = (b : Γ ⧸ hol A B) * (a : Γ ⧸ hol A B) := by
  have hm : a * b * a⁻¹ * b⁻¹ ∈ hol A B := subset_normalClosure ⟨a, ha, b, hb, rfl⟩
  have h1 : ((a * b * a⁻¹ * b⁻¹ : Γ) : Γ ⧸ hol A B) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
  generalize (a : Γ ⧸ hol A B) = x at *
  generalize (b : Γ ⧸ hol A B) = y at *
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [h1, one_mul]

/-- The elements that are `a b` modulo the holonomy. -/
def cover (A B : Subgroup Γ) : Subgroup Γ where
  carrier := {g | ∃ a ∈ A, ∃ b ∈ B, (g : Γ ⧸ hol A B) = (a : Γ ⧸ hol A B) * (b : Γ ⧸ hol A B)}
  mul_mem' := by
    rintro g h ⟨a, ha, b, hb, hg⟩ ⟨a', ha', b', hb', hh⟩
    refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
    simp only [QuotientGroup.mk_mul, hg, hh]
    rw [mul_assoc (a : Γ ⧸ hol A B), ← mul_assoc (b : Γ ⧸ hol A B), ← commute_mod A B ha' hb]
    group
  one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
  inv_mem' := by
    rintro g ⟨a, ha, b, hb, hg⟩
    refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    simp only [QuotientGroup.mk_inv, hg, mul_inv_rev]
    exact (commute_mod A B (A.inv_mem ha) (B.inv_mem hb)).symm

theorem le_cover (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤) : (⊤ : Subgroup Γ) ≤ cover A B := by
  rw [← hAB]
  refine sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, by simp⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, by simp⟩)

/-- **Every element is `a b c`** with `c` in the holonomy. -/
theorem hol_cover (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤) (g : Γ) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ hol A B, g = a * b * c := by
  obtain ⟨a, ha, b, hb, hg⟩ := le_cover A B hAB (mem_top g)
  refine ⟨a, ha, b, hb, (a * b)⁻¹ * g, ?_, by group⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
    hg, inv_mul_cancel]

/-- **The excess is the holonomy:** `|Γ| ≤ |A| · |B| · |N|`, `N` the normal closure of the loops
`a b a⁻¹ b⁻¹`. -/
theorem card_le_holonomy [Finite Γ] (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤) :
    Nat.card Γ ≤ Nat.card A * Nat.card B * Nat.card (hol A B) := by
  let f : A × B × hol A B → Γ := fun p => (p.1 : Γ) * p.2.1 * p.2.2
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hol_cover A B hAB g
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
  have := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_prod, mul_assoc] using this

/-- The holonomy lies in the commutator subgroup, so `|Γ| ≤ |A| · |B| · |[Γ, Γ]|` too. -/
theorem hol_le_commutator (A B : Subgroup Γ) : hol A B ≤ commutator Γ := by
  refine normalClosure_le_normal ?_
  rintro g ⟨a, -, b, -, rfl⟩
  rw [← commutatorElement_def]
  exact commutator_mem_commutator (mem_top a) (mem_top b)

/-- **Commuting ports cost nothing beyond the product:** the loops are trivial, so the holonomy is,
and `|Γ| ≤ |A| · |B|`. -/
theorem card_le_flat [Finite Γ] (A B : Subgroup Γ) (hAB : A ⊔ B = ⊤)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : Nat.card Γ ≤ Nat.card A * Nat.card B := by
  have hbot : hol A B = ⊥ := by
    rw [eq_bot_iff]
    refine normalClosure_le_normal ?_
    rintro g ⟨a, ha, b, hb, rfl⟩
    show _ ∈ (⊥ : Subgroup Γ)
    rw [hc a ha b hb, Subgroup.mem_bot]; group
  have h := card_le_holonomy A B hAB
  rw [hbot, Subgroup.card_bot, mul_one] at h
  exact h

/-- Every orbit has at most `|Γ|` points: the bounds hold for every component `Γ` acts on. -/
theorem orbit_le [Finite Γ] {X : Type*} [MulAction Γ X] (x : X) :
    Nat.card (MulAction.orbit Γ x) ≤ Nat.card Γ := by
  let f : Γ → MulAction.orbit Γ x := fun g => ⟨g • x, MulAction.mem_orbit x g⟩
  exact Nat.card_le_card_of_surjective f (fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩)

end General

/-! ## The Heisenberg group mod 3 -/

/-- `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')`. -/
@[ext]
structure H3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

instance : Mul H3 := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩
instance : One H3 := ⟨⟨0, 0, 0⟩⟩
instance : Inv H3 := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.a * g.b⟩⟩

theorem mul_def (g h : H3) : g * h = ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩ := rfl
theorem one_def : (1 : H3) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (g : H3) : g⁻¹ = ⟨-g.a, -g.b, -g.c + g.a * g.b⟩ := rfl

instance : Group H3 :=
  Group.ofLeftAxioms
    (fun g h k => by ext <;> simp only [mul_def] <;> ring)
    (fun g => by ext <;> simp only [mul_def, one_def] <;> ring)
    (fun g => by ext <;> simp only [mul_def, inv_def, one_def] <;> ring)

def X : H3 := ⟨1, 0, 0⟩
def Y : H3 := ⟨0, 1, 0⟩
def Z : H3 := ⟨0, 0, 1⟩

theorem X_pow (n : ℕ) : X ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [mul_def, X]

theorem Y_pow (n : ℕ) : Y ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [mul_def, Y]

theorem Z_pow (n : ℕ) : Z ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [mul_def, Z]

theorem commutator_XY : X * Y * X⁻¹ * Y⁻¹ = Z := by
  ext <;> simp [mul_def, inv_def, X, Y, Z]

theorem card_H3 : Nat.card H3 = 27 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem order_three (g : H3) (hg : g ≠ 1) (h3 : g ^ 3 = 1) : Nat.card (zpowers g) = 3 := by
  rw [Nat.card_zpowers]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime h3 hg

theorem port_X : Nat.card (zpowers X) = 3 :=
  order_three X (by decide) (by rw [X_pow]; decide)

theorem port_Y : Nat.card (zpowers Y) = 3 :=
  order_three Y (by decide) (by rw [Y_pow]; decide)

theorem generate : zpowers X ⊔ zpowers Y = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hX : X ∈ zpowers X ⊔ zpowers Y :=
    (le_sup_left : zpowers X ≤ zpowers X ⊔ zpowers Y) (mem_zpowers X)
  have hY : Y ∈ zpowers X ⊔ zpowers Y :=
    (le_sup_right : zpowers Y ≤ zpowers X ⊔ zpowers Y) (mem_zpowers Y)
  have hZ : Z ∈ zpowers X ⊔ zpowers Y := by
    rw [← commutator_XY]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hX hY)
      (Subgroup.inv_mem _ hX)) (Subgroup.inv_mem _ hY)
  have key : g = X ^ g.a.val * Y ^ g.b.val * Z ^ (g.c - g.a * g.b).val := by
    rw [X_pow, Y_pow, Z_pow]
    ext <;> simp [mul_def]
  rw [key]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hX _)
    (Subgroup.pow_mem _ hY _)) (Subgroup.pow_mem _ hZ _)

/-- The centre line `{(0, 0, c)}`. -/
def centre : Subgroup H3 where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, mul_def]; exact ⟨by rw [h1, h3]; ring, by rw [h2, h4]; ring⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, inv_def]; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

theorem commutator_le_centre : commutator H3 ≤ centre := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  simp only [commutatorElement_def, centre, Subgroup.mem_mk, mul_def, inv_def]
  constructor <;> ring

theorem card_centre : Nat.card centre = 3 := by
  have : centre = zpowers Z := by
    apply le_antisymm
    · rintro g ⟨h1, h2⟩
      refine ⟨(g.c.val : ℤ), ?_⟩
      show Z ^ ((g.c.val : ℕ) : ℤ) = g
      rw [zpow_natCast, Z_pow]
      ext <;> simp [h1, h2]
    · rw [zpowers_le]; exact ⟨rfl, rfl⟩
  rw [this]
  exact order_three Z (by decide) (by rw [Z_pow]; decide)

theorem card_hol : Nat.card (hol (zpowers X) (zpowers Y)) = 3 := by
  apply le_antisymm
  · rw [← card_centre]
    exact Subgroup.card_le_of_le ((hol_le_commutator _ _).trans commutator_le_centre)
  · have h := card_le_holonomy (zpowers X) (zpowers Y) generate
    rw [card_H3, port_X, port_Y] at h
    omega

/-- **The bound is attained:** each port 3, both 27, and `27 = 3 · 3 · |N|`. -/
theorem heisenberg_sharp :
    Nat.card (zpowers X) = 3 ∧ Nat.card (zpowers Y) = 3 ∧ Nat.card H3 = 27 ∧
      Nat.card (hol (zpowers X) (zpowers Y)) = 3 ∧
      Nat.card H3 = Nat.card (zpowers X) * Nat.card (zpowers Y) *
        Nat.card (hol (zpowers X) (zpowers Y)) := by
  refine ⟨port_X, port_Y, card_H3, card_hol, ?_⟩
  rw [port_X, port_Y, card_H3, card_hol]

end ObeliskV6.Analysis.Memory.PortHolonomy
