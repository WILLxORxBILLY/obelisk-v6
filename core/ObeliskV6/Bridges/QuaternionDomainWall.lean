import ObeliskV6.Bridges.QuaternionBoundaries
import ObeliskV6.Cited.QuaternionEmbedding

/-!
# Join: the twist is forced — the nappe's wall carries the boundary anomaly

Lean core only. Joins the invariants (`Bridges.ConeSign`: the cone's exchange `F` and conjugation
`c` lift to `Q₈`; `Bridges.OneForm.nappe_invisible`: the nappe `M ↦ −M` is the orientation bit the
form does not give) and the field (`Cited.QuaternionEmbedding`) to the twist `ω` of
`Bridges.QuaternionFourClass`.

**The group.** `Q₈` is the spin lift of `K = ⟨F, c⟩`. The nappe acts as the scalar `−1`, so it
commutes with `F` and `c` (`nappe_central`): a central `ℤ/2`. **The stated choice** of this join
is to take that central bit as the group factor `t`, so `G = Q₈ × ⟨nappe⟩`.

**The field gives `Q₈`** (`field_gives_Q8`). Over `𝔽₁₁(t)` the obstruction
`(2, t) + (2, 2) + (t, t)` to lifting `k(√2, √t)` to a `Q₈`-extension has square residues at
`t = 0` and `t = ∞` (`obstruction_residues`), so it vanishes by Faddeev, and Witt's criterion gives
the `Q₈`-extension. The symbol `(2, t)` alone has a nonsquare residue (`symbol_2t_nonzero`): the
quaternion algebra is not split.

**The twist is forced.** The slant of a class along the nappe is its reduction to the nappe's
wall. On `Q₈ × 0`:
* `slant_unique`: `ω` slants to `x ∪ x ∪ y` (the boundary anomaly `β`) as a cochain mod `2`, and the
  abelian-detected generators `x ∪ a³`, `y ∪ a³` slant to `0`.
* `slant_cob`: the slant of a coboundary is a coboundary (`t` is central), so the slant pairing
  `sp` with `QuaternionClass.cyc` is defined on classes (`sp_cob`, `sp_int`).
* `sp_om`: `sp ω ≡ −3/2` modulo `ℤ`, not an integer.
* **`forced_twist`** (under Künneth, `SpannedBy3`): a class that every abelian subgroup misses and
  whose wall reduction pairs to a non-integer is `ω`. **`forced_zero`**: if instead the pairing is an
  integer, the class is `0`. So the twist is determined by the boundary anomaly. `ω ≠ 0` exactly
  because `β ≠ 0`.

Open join: the untwisted `β` on `Q₈` from the `Q₈`-extension of `𝔽₁₁(t)` (`x ↔ [t]`,
`y ↔ [2]`); the field's Kummer carry gives the twisted version on `E` (`Bridges.KummerAnomaly`).
-/
namespace ObeliskV6.Bridges.QuaternionDomainWall

open ObeliskV6.Cited.PointedMorita
open ObeliskV6.Cited.QuaternionEmbedding
open ObeliskV6.Bridges.QuaternionClass (Q mul c3 cyc pair3 pair2 δ2 one)
open ObeliskV6.Bridges.QuaternionFourClass (G gmul om xa3 ya3 tt half4 univ Mi Mj only_blind)
open ObeliskV6.Bridges.QuaternionBoundaries (slant emb)

/-! ## The nappe is central -/

/-- `ConeSign`'s coordinates `(m₁, m₂, δ₁, δ₂)`: `F` reverses `δ₁, δ₂`; `c` reverses `m₂, δ₂`. -/
def actF (v : Int × Int × Int × Int) : Int × Int × Int × Int := (v.1, v.2.1, -v.2.2.1, -v.2.2.2)
def actC (v : Int × Int × Int × Int) : Int × Int × Int × Int := (v.1, -v.2.1, v.2.2.1, -v.2.2.2)
/-- The nappe: the scalar `−1`. -/
def nappe (v : Int × Int × Int × Int) : Int × Int × Int × Int := (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

theorem nappe_central (v : Int × Int × Int × Int) :
    nappe (actF v) = actF (nappe v) ∧ nappe (actC v) = actC (nappe v) ∧ nappe (nappe v) = v := by
  simp [nappe, actF, actC]

/-! ## The field gives `Q₈` -/

theorem obstruction_residues : classSign obstruction = 1 := by decide

theorem symbol_2t_nonzero : classSign [(1, 0, 0, 1)] = -1 := by decide

/-- **Under Faddeev and Witt: `𝔽₁₁(√2, √t)` lies in a `Q₈`-extension of `𝔽₁₁(t)`.** -/
theorem field_gives_Q8 (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
    (hF : FaddeevSymbols isZero) (hW : WittQ8 isZero hasQ8) : hasQ8 :=
  hW (hF _ obstruction_residues)

/-! ## The slant along the nappe -/

/-- **On `Q₈ × 0`: `ω` slants to `x ∪ x ∪ y` mod `2`; `x ∪ a³` and `y ∪ a³` slant to `0`.** -/
theorem slant_unique : ∀ p q r : Q,
    slant om (emb 0 p) (emb 0 q) (emb 0 r) % 2 = c3 p q r % 2 ∧
    slant xa3 (emb 0 p) (emb 0 q) (emb 0 r) = 0 ∧ slant ya3 (emb 0 p) (emb 0 q) (emb 0 r) = 0 := by
  decide

theorem tt_central : ∀ g : G, gmul tt g = gmul g tt := by decide

theorem emb_hom : ∀ p q : Q, gmul (emb 0 p) (emb 0 q) = emb 0 (mul p q) := by decide

/-- The slant of a rational 4-cochain along `t`. -/
def slantQ (f : G → G → G → G → Rat) (p q r : G) : Rat :=
  f tt p q r - f p tt q r + f p q tt r - f p q r tt

/-- The slant of a 3-cochain along `t`. -/
def islant (η : G → G → G → Rat) (p q : G) : Rat := η tt p q - η p tt q + η p q tt

/-- **The slant of a coboundary is minus the coboundary of the slant** (`t` central). -/
theorem slant_cob (η : G → G → G → Rat) (p q r : G) :
    slantQ (cob3 gmul η) p q r =
      -(islant η q r - islant η (gmul p q) r + islant η p (gmul q r) - islant η p q) := by
  simp only [slantQ, cob3, islant, tt_central]
  grind

/-- The slant pairing with the fundamental class of `S³/Q₈`, on `Q₈ × 0`. -/
def sp (f : G → G → G → G → Rat) : Rat :=
  pair3 (fun p q r => slantQ f (emb 0 p) (emb 0 q) (emb 0 r)) cyc

theorem pair3_congr (f g : Q → Q → Q → Rat) (h : ∀ a b d, f a b d = g a b d)
    (c : List (Int × Q × Q × Q)) : pair3 f c = pair3 g c := by
  have : f = g := funext fun a => funext fun b => funext fun d => h a b d
  rw [this]

theorem sp_cob (η : G → G → G → Rat) : sp (cob3 gmul η) = 0 := by
  have h : ∀ p q r : Q, slantQ (cob3 gmul η) (emb 0 p) (emb 0 q) (emb 0 r) =
      δ2 mul one (fun a b => -islant η (emb 0 a) (emb 0 b)) p q r := by
    intro p q r
    rw [slant_cob]
    simp only [δ2, one, emb_hom]
    push_cast
    grind
  unfold sp
  rw [pair3_congr _ _ h, QuaternionClass.pair_delta,
    QuaternionClass.pair2_perm _ QuaternionClass.cyc_closed, QuaternionClass.pair2_cancel]

theorem pair3_add (f g : Q → Q → Q → Rat) (c : List (Int × Q × Q × Q)) :
    pair3 (fun a b d => f a b d + g a b d) c = pair3 f c + pair3 g c := by
  induction c with
  | nil => simp [pair3]; grind
  | cons t c ih =>
    simp only [pair3, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; grind

theorem sp_add (f g : G → G → G → G → Rat) :
    sp (fun a b d e => f a b d e + g a b d e) = sp f + sp g := by
  unfold sp
  rw [← pair3_add]
  apply pair3_congr
  intro a b d
  simp only [slantQ]
  grind

/-- Cochains that differ by integers have slant pairings that differ by an integer. -/
theorem sp_int (f g : G → G → G → G → Rat)
    (h : ∀ a b d e : G, ∃ m : Int, f a b d e - g a b d e = m) : ∃ M : Int, sp f - sp g = M := by
  apply QuaternionClass.pair3_int
  intro a b d
  obtain ⟨m1, h1⟩ := h tt (emb 0 a) (emb 0 b) (emb 0 d)
  obtain ⟨m2, h2⟩ := h (emb 0 a) tt (emb 0 b) (emb 0 d)
  obtain ⟨m3, h3⟩ := h (emb 0 a) (emb 0 b) tt (emb 0 d)
  obtain ⟨m4, h4⟩ := h (emb 0 a) (emb 0 b) (emb 0 d) tt
  refine ⟨m1 - m2 + m3 - m4, ?_⟩
  simp only [slantQ]
  push_cast
  grind

/-- `sp ω ≡ −3/2` modulo `ℤ`: it differs from `QuaternionBoundaries.slantPair ω 0 = −3/2` (the
same slant with signs dropped) by an integer. -/
theorem sp_om : ∃ N : Int, sp (half4 om) = -3 / 2 + N := by
  have hp := (QuaternionBoundaries.slant_pairings).1
  simp only [List.cons.injEq] at hp
  obtain ⟨M, hM⟩ : ∃ M : Int, sp (half4 om) - QuaternionBoundaries.slantPair om 0 = M := by
    apply QuaternionClass.pair3_int
    intro a b d
    refine ⟨-((om (emb 0 a) tt (emb 0 b) (emb 0 d) : Nat) : Int) -
      ((om (emb 0 a) (emb 0 b) (emb 0 d) tt : Nat) : Int), ?_⟩
    simp only [slantQ, half4, QuaternionClass.half, slant]
    push_cast
    grind
  exact ⟨M, by rw [hp.1] at hM; grind⟩

theorem not_int_of_three_halves (r : Rat) (M N : Int) (hr : r = -3 / 2 + N) (hM : r = M) :
    False := by
  have h2 : ((-3 : Int) : Rat) = ((2 * (M - N) : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp h2
  omega

/-- **Under Künneth: a class blind to every abelian subgroup whose wall reduction pairs to a
non-integer is `ω`.** -/
theorem forced_twist (hK : SpannedBy3 gmul (half4 om) (half4 xa3) (half4 ya3))
    (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f) (hs : ∀ M : Int, sp f ≠ M) :
    TrivialOn gmul univ (fun g h k l => f g h k l - half4 om g h k l) := by
  rcases only_blind hK f hf hi hj with h0 | h1
  · exfalso
    obtain ⟨η, hη⟩ := h0
    obtain ⟨M, hM⟩ := sp_int f (cob3 gmul η) fun a b d e => hη a b d e rfl rfl rfl rfl
    rw [sp_cob] at hM
    exact hs M (by grind)
  · exact h1

/-- **Under Künneth: a class blind to every abelian subgroup whose wall reduction pairs to an
integer is `0`.** -/
theorem forced_zero (hK : SpannedBy3 gmul (half4 om) (half4 xa3) (half4 ya3))
    (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f) (hs : ∃ M : Int, sp f = M) :
    TrivialOn gmul univ f := by
  rcases only_blind hK f hf hi hj with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨η, hη⟩ := h1
    obtain ⟨N, hN⟩ := sp_int f (fun a b d e => half4 om a b d e + cob3 gmul η a b d e)
      fun a b d e => by
        obtain ⟨m, hm⟩ := hη a b d e rfl rfl rfl rfl
        exact ⟨m, by grind⟩
    rw [sp_add, sp_cob] at hN
    obtain ⟨N', hN'⟩ := sp_om
    obtain ⟨M, hM⟩ := hs
    exact not_int_of_three_halves (sp f) M (N + N') (by push_cast; grind) hM

end ObeliskV6.Bridges.QuaternionDomainWall
