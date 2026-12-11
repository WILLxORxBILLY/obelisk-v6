import Obelisk.Readings.Locality
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. Sites are cells, named by the lower setpoint, and touch by a ratio `ρ`: the cone of the touching rule, `A` unreachable, the sharp reach (v6 `Readings.ScaleCone` restates part of it). -/

/-!
# a local Hamiltonian spreads support one step per commutator

The exact, clock-free core of the Lieb–Robinson bound. Sites carry only a "touches" relation
`adj` (no distance, no angle). Operators carry a support predicate. The Hamiltonian is a list of
terms, each living on a set of mutually touching sites. Then the k-th nested commutator of the
Hamiltonian with `a` is supported in the k-step neighbourhood of `a`'s support, and so commutes
with everything supported outside it.

Lean core, no Mathlib. Not in the library.
-/
namespace ObeliskPairing.CellSites.Locality

/-- What "operators with supports" must satisfy. `SuppIn a X` reads "a acts only on X". -/
abbrev LocalAlgebra (S : Type) (Op : Type) := Obelisk.Readings.Locality.LocalAlgebra S Op

section Copied
variable {S Op : Type}

abbrev nbhd (adj : S → S → Prop) (X : S → Prop) : S → Prop :=
  Obelisk.Readings.Locality.nbhd adj X

abbrev ball (adj : S → S → Prop) : Nat → (S → Prop) → (S → Prop) :=
  Obelisk.Readings.Locality.ball adj

abbrev IsLocal (adj : S → S → Prop) (T : S → Prop) : Prop :=
  Obelisk.Readings.Locality.IsLocal adj T

abbrev ad (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) : Op :=
  Obelisk.Readings.Locality.ad A H a

abbrev adPow (A : LocalAlgebra S Op) (H : List (Op × (S → Prop))) : Nat → Op → Op :=
  Obelisk.Readings.Locality.adPow A H

theorem ad_supp (A : LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
    A.SuppIn (ad A H a) (nbhd adj X) :=
  Obelisk.Readings.Locality.ad_supp A adj H hH a X ha

theorem adPow_supp (A : LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
    A.SuppIn (adPow A H k a) (ball adj k X) :=
  Obelisk.Readings.Locality.adPow_supp A adj H hH a X ha k

theorem outside_cone_commutes (A : LocalAlgebra S Op) (adj : S → S → Prop)
    (H : List (Op × (S → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal adj t.2)
    (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
    (hfar : ∀ s, ¬ (ball adj k X s ∧ Y s)) :
    A.br (adPow A H k a) b = A.zero :=
  Obelisk.Readings.Locality.outside_cone_commutes A adj H hH a b X Y ha hb k hfar

end Copied

end ObeliskPairing.CellSites.Locality


/-!
# the cell-site model: sites are cells, named by the lower setpoint; the upper setpoint is the state

Depths are naturals on a common scale (no metric, order and integer ratios only).
The one declared datum is the aspect bound ρ = p/q ≥ 1.
-/
namespace ObeliskPairing.CellSites.Cells
open ObeliskPairing.CellSites.Locality

/-- The declared aspect bound ρ = p / q, with ρ ≥ 1. -/
structure Ratio where
  p : Nat
  q : Nat
  q_pos : 0 < q
  q_le_p : q ≤ p

/-- A cell: lower setpoint `x`, upper setpoint `y`. -/
structure Cell where
  x : Nat
  y : Nat

/-- Admissible under ρ: x ≤ y ≤ ρ x. -/
def Bounded (r : Ratio) (c : Cell) : Prop := c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x

/-- The #39 condition: the two cells can exchange upper setpoints. -/
def Crossed (c d : Cell) : Prop := c.x ≤ d.y ∧ d.x ≤ c.y

/-- Two sites touch: their depths are within a factor ρ. Independent of the pairing. -/
def touches (r : Ratio) (x u : Nat) : Prop := r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x

/-- **Step.** Bounded cells that can cross sit at touching sites. -/
theorem crossed_touches (r : Ratio) (c d : Cell) (hc : Bounded r c) (hd : Bounded r d)
    (h : Crossed c d) : touches r c.x d.x :=
  ⟨Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) h.1) hd.2,
   Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) h.2) hc.2⟩

/-- **A legal swap acts only on touching sites.** If two cells exchange upper setpoints and
both results are admissible, their sites touch. -/
theorem swap_touches (r : Ratio) (c d : Cell) (hc : c.x ≤ c.y) (hd : d.x ≤ d.y)
    (h1 : Bounded r ⟨c.x, d.y⟩) (h2 : Bounded r ⟨d.x, c.y⟩) : touches r c.x d.x :=
  ⟨Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hc) h2.2,
   Nat.le_trans (Nat.mul_le_mul (Nat.le_refl r.q) hd) h1.2⟩

theorem touches_refl (r : Ratio) (x : Nat) : touches r x x :=
  ⟨Nat.mul_le_mul r.q_le_p (Nat.le_refl x), Nat.mul_le_mul r.q_le_p (Nat.le_refl x)⟩

theorem touches_symm (r : Ratio) {x u : Nat} (h : touches r x u) : touches r u x := ⟨h.2, h.1⟩

/-- A swap term on two touching sites is local in the sense of the cone lemma. -/
theorem swap_term_local (r : Ratio) (x u : Nat) (h : touches r x u) :
    IsLocal (touches r) (fun s => s = x ∨ s = u) := by
  intro s t hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h
  · exact Or.inr (touches_symm r h)
  · exact Or.inl rfl

/-- The depth cone: within a factor ρ^k of `x0` on both sides. -/
def Cone (r : Ratio) (k x0 u : Nat) : Prop :=
  r.q ^ k * x0 ≤ r.p ^ k * u ∧ r.q ^ k * u ≤ r.p ^ k * x0

theorem grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
    q ^ (k + 1) * a ≤ p ^ (k + 1) * c :=
  calc q ^ (k + 1) * a = q * (q ^ k * a) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ q * (p ^ k * b) := Nat.mul_le_mul (Nat.le_refl _) h1
    _ = p ^ k * (q * b) := by ac_rfl
    _ ≤ p ^ k * (p * c) := Nat.mul_le_mul (Nat.le_refl _) h2
    _ = p ^ (k + 1) * c := by rw [Nat.pow_succ]; ac_rfl

theorem grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
    q ^ (k + 1) * a ≤ p ^ (k + 1) * c :=
  calc q ^ (k + 1) * a = q ^ k * (q * a) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ q ^ k * (p * b) := Nat.mul_le_mul (Nat.le_refl _) h1
    _ = p * (q ^ k * b) := by ac_rfl
    _ ≤ p * (p ^ k * c) := Nat.mul_le_mul (Nat.le_refl _) h2
    _ = p ^ (k + 1) * c := by rw [Nat.pow_succ]; ac_rfl

/-- **k steps stay within a factor ρ^k in depth.** -/
theorem ball_in_cone (r : Ratio) (x0 : Nat) :
    ∀ k u, ball (touches r) k (fun s => s = x0) u → Cone r k x0 u := by
  intro k
  induction k with
  | zero =>
    intro u h
    have e : u = x0 := h
    subst e
    exact ⟨by simp, by simp⟩
  | succ k ih =>
    intro u h
    have hpq : ∀ z, r.q * z ≤ r.p * z := fun z => Nat.mul_le_mul r.q_le_p (Nat.le_refl z)
    rcases h with h | ⟨t, ht, htu⟩
    · have c := ih u h
      exact ⟨grow1 c.1 (hpq u), grow2 (hpq u) c.2⟩
    · have c := ih t ht
      exact ⟨grow1 c.1 htu.1, grow2 htu.2 c.2⟩

/-- **The cone for operators.** With a Hamiltonian whose terms sit on touching sites,
`k` commutators of an operator living at depth `x0` live within a factor ρ^k of `x0`. -/
theorem cell_cone {Op : Type} (r : Ratio) (A : LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
    (hH : ∀ t, t ∈ H → A.SuppIn t.1 t.2 ∧ IsLocal (touches r) t.2)
    (a : Op) (x0 : Nat) (ha : A.SuppIn a (fun s => s = x0)) (k : Nat) :
    A.SuppIn (adPow A H k a) (Cone r k x0) :=
  A.mono (adPow_supp A (touches r) H hH a _ ha k) (ball_in_cone r x0 k)

/-- **A is never reached.** No number of steps from a positive depth reaches depth 0. -/
theorem apex_unreachable (r : Ratio) (x0 : Nat) (hx0 : 0 < x0) (k : Nat) :
    ¬ ball (touches r) k (fun s => s = x0) 0 := by
  intro h
  have c := (ball_in_cone r x0 k 0 h).1
  have hp : 0 < r.q ^ k * x0 := Nat.mul_pos (Nat.pow_pos (n := k) r.q_pos) hx0
  simp at c
  omega

/-- **Zero departure is motionless.** Cells with x = y can cross only at the same depth. -/
theorem flat_cells_cross_iff (x u : Nat) : Crossed ⟨x, x⟩ ⟨u, u⟩ ↔ x = u := by
  simp only [Crossed]; omega

/-- **Sharp.** At ρ = 3 (p = 3, q = 1), depth 3^k is reached from depth 1 in k steps,
and nothing deeper is. -/
def three : Ratio := ⟨3, 1, by decide, by decide⟩

theorem sharp_reach (k : Nat) : ball (touches three) k (fun s => s = 1) (3 ^ k) := by
  induction k with
  | zero => show 3 ^ 0 = 1; rfl
  | succ k ih =>
    refine Or.inr ⟨3 ^ k, ih, ?_⟩
    show 1 * 3 ^ k ≤ 3 * 3 ^ (k + 1) ∧ 1 * 3 ^ (k + 1) ≤ 3 * 3 ^ k
    rw [Nat.pow_succ]; omega

theorem sharp_bound (k u : Nat) (h : ball (touches three) k (fun s => s = 1) u) : u ≤ 3 ^ k := by
  have c := (ball_in_cone three 1 k u h).2
  show u ≤ 3 ^ k
  simpa [three] using c

end ObeliskPairing.CellSites.Cells

