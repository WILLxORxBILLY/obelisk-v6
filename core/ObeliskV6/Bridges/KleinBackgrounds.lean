import ObeliskV6.Bridges.WilsonLift

/-!
# Join: two Klein bottles that every full-group class confuses and the relative sign separates

Lean core only. `E = ℤ/4 ⋊ ℤ/4` with conjugation `b` acting on `U(1)` by inversion (`U(1)_b`), the
stabilisers `H = ⟨F², C⟩`, `J = ⟨F², FC⟩` and `r` from `Bridges.WilsonLift`. The Klein bottle has
`π₁ = ⟨u, v | u v u⁻¹ = v⁻¹⟩`, with `u` reversing orientation. Two backgrounds:
* `K_H`: `u ↦ C`, `v ↦ R = F²`, a background on the real-ray stabiliser;
* `K_J`: `u ↦ FC`, `v ↦ R`, a background on the conjugate-ray stabiliser.
Both satisfy the relation (`klein_relations`), and `u` acts on `U(1)_b` by inversion, as
orientation reversal does.

**The certificates.** Integral twisted chains, with boundary
`∂[g | h] = (−1)^{b(g)} [h] − [gh] + [g]`:
* `KH = [R | C] + [RC | R]` and `KJ = [R | FC] + [F³C | R]` are twisted 2-cycles (`KH_cycle`,
  `KJ_cycle`): the fundamental classes of the two Klein bottles.
* `N = −[F | F | C] + [F | F | FC] + [F | F²C | F²]` has `∂N = KH − KJ` (`N_boundary`). It is an
  explicit bordism, over `BE`, between the two backgrounds.

**Every full-group counterterm confuses them.** `full_group_blind`: for every 2-cochain `η` of `E`
with values in `ℚ` whose twisted coboundary is integral, `⟨η, KH⟩ ≡ ⟨η, KJ⟩ (mod ℤ)`. So every class
of `H²(E; U(1)_b)` gives the two backgrounds the same amplitude.

**The relative sign separates them.** `relative_sign`: `⟨b ∪ r, KH⟩ = 1` and `⟨b ∪ r, KJ⟩ = 1`.
`b ∪ r` restricts to a class on `H` and on `J`, and it is not a restriction from `E`
(`WilsonLift.branch_obstruction`). Evaluated on the relative cycle `(N; KH, KJ)`, the marking
`(b r_H, 0)` reads `1`. On `S¹ × N` the obstruction `𝔬₄ = ℓ ∂(b r_H, 0)` integrates to `1`. With
the other representative `(b r_H, b r_J)` the reading is `1 + 1 = 0` from the two ends. Shifting the
marking by that representative leaves the value of `𝔬₄` on `S¹ × N` unchanged, so the reading does
not depend on the representative.

So the charge obstruction of `Bridges.WilsonLift` is detected by two Klein-bottle backgrounds that
are bordant over `BE`, and that no full-group counterterm separates. Since `w₂ = b² = 0`
(`WilsonLift.bb_coboundary`), the bordism carries a Pin⁺ structure. Adding Pin⁺ structure does
not remove the obstruction.

Derivation, not formalized:
* The Serre spectral sequence of `BSpin → 𝒳_Pin → 𝒳` is injective on `H⁴(𝒳, 𝒰; 𝔽₂)`, since
  `H^{1,2,3}(BSpin; 𝔽₂) = 0`. That is the universal Pin⁺ no-go.
* The chain `N` is realised by the mapping torus of the twice-punctured torus.
-/
namespace ObeliskV6.Bridges.KleinBackgrounds

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionClass.Twisted
open ObeliskV6.Bridges.WilsonLift

/-- The twist of `U(1)_b`. -/
def sgb (g : E) : Int := if b g = 1 then -1 else 1

/-- `u v u⁻¹ = v⁻¹` for `(u, v) = (C, R)` and `(FC, R)`; `C⁻¹ = C³`, `(FC)⁻¹ = F C³`; `R² = 1`. -/
theorem klein_relations :
    emul 4 12 = 0 ∧ emul (emul 4 2) 12 = 2 ∧ emul 5 13 = 0 ∧ emul (emul 5 2) 13 = 2 ∧
      emul 2 2 = 0 ∧ b 4 = 1 ∧ b 5 = 1 ∧ b 2 = 0 := by
  decide

/-- The twisted boundary of a 2-chain. -/
def bd1 (c : List (Int × E × E)) : List (Int × E) :=
  c.flatMap fun t => [(t.1 * sgb t.2.1, t.2.2), (-t.1, emul t.2.1 t.2.2), (t.1, t.2.1)]

def neg1 (t : Int × E) : Int × E := (-t.1, t.2)

/-- `K_H = [R | C] + [RC | R]`. -/
def KH : List (Int × E × E) := [(1, 2, 4), (1, 6, 2)]

/-- `K_J = [R | FC] + [F³C | R]`. -/
def KJ : List (Int × E × E) := [(1, 2, 5), (1, 7, 2)]

theorem KH_in : ∀ t ∈ KH, inH t.2.1 = true ∧ inH t.2.2 = true := by decide
theorem KJ_in : ∀ t ∈ KJ, inJ t.2.1 = true ∧ inJ t.2.2 = true := by decide

theorem KH_cycle :
    (bd1 KH).Perm ([(1, 4), (1, 2), (1, 6)] ++ [(1, 4), (1, 2), (1, 6)].map neg1) := by
  decide
theorem KJ_cycle :
    (bd1 KJ).Perm ([(1, 5), (1, 2), (1, 7)] ++ [(1, 5), (1, 2), (1, 7)].map neg1) := by
  decide

/-- The bordism `N`. -/
def N : List (Int × E × E × E) := [(-1, 1, 1, 4), (1, 1, 1, 5), (1, 1, 6, 2)]

def NP : List (Int × E × E) := [(1, 1, 1), (1, 1, 5), (1, 1, 6), (1, 1, 4)]

/-- `∂N = K_H − K_J`, up to terms that cancel in pairs. -/
theorem N_boundary : (bd emul sgb N).Perm (KH ++ KJ.map negc ++ (NP ++ NP.map negc)) := by
  decide +kernel

theorem pair2_append (η : E → E → Rat) (L M : List (Int × E × E)) :
    pair2 η (L ++ M) = pair2 η L + pair2 η M := by
  simp [pair2, List.map_append, List.sum_append]

theorem pair2_neg (η : E → E → Rat) (L : List (Int × E × E)) :
    pair2 η (L.map negc) = - pair2 η L := by
  induction L with
  | nil => simp [pair2]
  | cons t L ih =>
    simp only [pair2, List.map_cons, List.sum_cons, negc] at ih ⊢
    rw [ih]; push_cast; grind

/-- Every `U(1)_b` 2-cocycle of `E` gives the two Klein bottles the same amplitude. -/
theorem full_group_blind (η : E → E → Rat)
    (hη : ∀ g h k : E, ∃ m : Int, δ2 emul sgb η g h k = m) :
    ∃ m : Int, pair2 η KH - pair2 η KJ = m := by
  obtain ⟨M, hM⟩ := pair3_int (δ2 emul sgb η) (fun _ _ _ => 0) N
    (fun a b d => by obtain ⟨m, hm⟩ := hη a b d; exact ⟨m, by rw [hm]; grind⟩)
  refine ⟨M, ?_⟩
  have h0 : pair3 (fun _ _ _ => (0 : Rat)) N = 0 := by simp [pair3, N]; grind
  rw [h0, pair_delta, pair2_perm η N_boundary, pair2_append, pair2_append, pair2_append,
    pair2_neg, pair2_neg] at hM
  grind

/-- The relative sign `b ∪ r` reads `1` on each Klein bottle. -/
theorem relative_sign :
    (KH.map fun t => b t.2.1 * r t.2.2).sum = 1 ∧ (KJ.map fun t => b t.2.1 * r t.2.2).sum = 1 := by
  decide

end ObeliskV6.Bridges.KleinBackgrounds
