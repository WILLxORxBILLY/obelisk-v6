import ObeliskV6.Bridges.QuaternionFieldAnomaly
import ObeliskV6.Bridges.QuaternionDomainWall
import ObeliskV6.Bridges.OmegaExtension
import ObeliskV6.Bridges.QuaternionPartitionFunction
import ObeliskV6.Bridges.QuaternionSETBoundaries
import ObeliskV6.Bridges.KummerAnomaly
import ObeliskV6.Bridges.QuaternionSandwich

/-!
# Join: the fusion 2-category of the boundary, as one stated object

Lean core only. This module assembles, into one datum, the fusion 2-category that the derivation
produces for the boundary between the two fields. Lean has no fusion 2-categories here. `C` is a
pointed datum: the group of simple objects, its product, the associator class, and the two
identifications this join chooses. The properties of `C` are proved, or cited as hypotheses.

## The derivation chain

1. **The group.**
   * `Q₈` is the spin lift of the cone's exchange and conjugation (`ConeSign.quaternion_lift`,
     `w₂ = a² + ab + b²`).
   * The nappe `M ↦ −M` is the orientation bit that the form does not give
     (`OneForm.nappe_invisible`). It commutes with both lifts (`QuaternionDomainWall.nappe_central`),
     so it is a central `ℤ/2`.
   * `G = Q₈ × ⟨nappe⟩`.
2. **The field gives `Q₈`.** Over `𝔽₁₁(t)` the obstruction `(2, t) + (2, 2) + (t, t)` vanishes
   (`QuaternionDomainWall.obstruction_residues`, with Faddeev cited). By Witt's criterion (cited,
   `Cited.QuaternionEmbedding`), `k(√2, √t)` lies in a `Q₈`-extension (`field_gives_Q8`).
3. **The finite-group class `β` on `Q₈`.** On the finite group `Q₈` (with `x ↔ [t]` and `y ↔ [2]`
   identifying its mod-2 characters with the biquadratic square classes), the obstruction dies in
   `H²(Q₈, ℤ/2)` (`QuaternionFieldAnomaly.w2_dies`), leaving the nonzero **finite-group** class
   `β = [x ∪ x ∪ y / 2] ∈ H³(Q₈, ℚ/ℤ)` (`symbol_class_nonzero`). **Cohomology caveat:** over the
   global function field `k = 𝔽₁₁(t)`, `H³(k, ℤ/2) = 0` (`cd₂(k) = 2`), so inflation along
   `G_k ↠ Q₈` sends `β` to `0` (and `(2, 2)` splits over `k` even though `y² ≠ 0` on `Q₈`); `β`
   lives on the finite quotient `Q₈`, not as a nonzero degree-3 arithmetic symbol over `k`. Its
   twisted twin on `E = Gal(𝔽₁₁⁴(t^{1/4})/𝔽₁₁(t))` is the Kummer carry cupped with exchange
   (`KummerAnomaly.kummer_not_coboundary`).
4. **`ω` is forced on the nappe's wall.** A class that every abelian subgroup misses, and whose
   reduction to the nappe's wall pairs to a non-integer, is `ω = β ∪ a`
   (`QuaternionDomainWall.forced_twist`, under Künneth `SpannedBy3`).

## The object `C = 2Vect^ω_G`

* **Simple objects:** the 16 elements of `G`, all invertible; fusion is the group law
  (`simples_invertible`, `fusion_assoc`, `nonabelian`).
* **Associator class:** `ω = (x ∪ x ∪ y ∪ a)/2`. It is a cocycle, not zero, and a coboundary on
  every abelian subset (`QuaternionFourClass.om_cocycle`, `not_coboundary`, `abelian_blind`).
* **The two stated identifications** are fields of the datum:
  * `nappe`: the nappe bit as the group factor; it is central and a homomorphism
    (`nappe_is_factor`);
  * `galois`: the action on `(√t, √2)`, that is `x ↔ [t]` and `y ↔ [2]`. It is a homomorphism onto
    `(ℤ/2)²` that kills the nappe (`galois_dictionary`).
* **Cited** (`Cited.PointedMorita`):
  * Künneth, `SpannedBy3`: `H⁴(G; U(1)) ≅ (ℤ/2)³`;
  * Décoppet's Prop. 5.3.9, `PointedMoritaCriterion`;
  * his Rem. 5.3.5, `CentreDetectsMorita`. This is a conjecture.
* **`boundary_two_category`**, under these, and under Faddeev and Witt:
  * the `Q₈`-extension exists;
  * `C` is not Morita equivalent to `2Vect_G`, while every abelian sub-2-category is;
  * the Drinfeld centres of `C` and `2Vect_G` differ;
  * every class missed by `⟨i⟩ × ℤ/2` and `⟨j⟩ × ℤ/2` is `0` or `ω`, so `ω` is the unique
    abelian-blind twist;
  * such a class whose reduction to the nappe's wall pairs to a non-integer is `ω`: the twist is
    forced by the boundary anomaly.
* **The theories differ, unconditionally** (`theories_differ`). The Dijkgraaf–Witten partition
  function on `S¹ × S³/Q₈` is `Z_ω = 16` and `Z_0 = 40` (`QuaternionPartitionFunction`). This rests
  only on reading that sum as Dijkgraaf–Witten's `Z`. Décoppet's Rem. 5.3.5 is still needed, but only
  for the stronger claim that the two Drinfeld centres are inequivalent as braided 2-categories.
* **Boundaries**, stated in their modules:
  * subgroup type, `QuaternionBoundaries`: `(Q₈, 0)` and `(Q₈, β)` agree on every abelian probe,
    and under `ω` the nappe glues them (`slant_om`, `twisted_pairings`);
  * with braided data, `QuaternionSETBoundaries`: `ω` hides `η` on `S³/Q₈`, and the connected sum
    separates it (`pairing_connected_sum`).
* **The `1+1`-dimensional reduction (slant product, not restriction):** under the standard
  inclusion `ι : Q₈ ↪ Q₈ × ℤ/2` (`q ↦ (q, 0)`), ordinary restriction kills `ω` (`ι* ω = 0`, since
  `ι* a = 0`). The nonzero 3-class `β` is obtained instead by the **slant product** along the
  central nappe element `t` (compactification with nontrivial nappe holonomy): `ι*(i_t ω) = β`
  (`QuaternionBoundaries.slant_om`). `QuaternionSandwich` gives its boundaries under Ostrik: they
  agree on every abelian probe and differ at the boundary that gauges all of `Q₈`.

**The swap** (`Bridges.SwapExtension`, `Bridges.OmegaExtension`). The exchange of the two fields
is an outer automorphism `σ` of `G` that preserves `ω`. `ω` extends to `Gt = G ⋊ ⟨σ⟩`, giving
`2Vect^Ω_{Gt}`, a `ℤ/2`-graded extension of `C`. Its swap sector maps onto the `D₈` mirror of
`Bridges.MirrorTwoCategory`, with the mirror's non-invertible defect and its fusion support.
-/
namespace ObeliskV6.Bridges.BoundaryTwoCategory

open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Cited.PointedMorita

/-- A pointed fusion 2-category datum: simple objects `Fin n` with a product and a unit, the
associator class (a `ℚ/ℤ`-valued 4-cochain), and the two identifications the derivation chooses. -/
structure PointedDatum (n : Nat) where
  mul : Fin n → Fin n → Fin n
  unit : Fin n
  assoc : Fin n → Fin n → Fin n → Fin n → Rat
  /-- The nappe bit, taken as the group factor. -/
  nappe : Fin n → Nat
  /-- The action on `(√t, √2)`: `x ↔ [t]`, `y ↔ [2]`. -/
  galois : Fin n → Nat × Nat

/-- `C = 2Vect^ω_{Q₈ × ⟨nappe⟩}`. -/
def C : PointedDatum 16 where
  mul := gmul
  unit := 0
  assoc := half4 om
  nappe := aa
  galois := fun g => (QuaternionClass.x (pq g), QuaternionClass.y (pq g))

/-- Every simple object is invertible. -/
theorem simples_invertible : ∀ g : G, ∃ h : G, C.mul g h = C.unit ∧ C.mul h g = C.unit := by
  decide

theorem fusion_assoc : (∀ a b c : G, C.mul (C.mul a b) c = C.mul a (C.mul b c)) ∧
    ∀ a : G, C.mul C.unit a = a ∧ C.mul a C.unit = a := by
  decide +kernel

theorem nonabelian : C.mul 1 2 ≠ C.mul 2 1 := by decide

/-- The nappe is a central `ℤ/2` factor: a homomorphism onto `ℤ/2`, and the element `tt` with
`nappe = 1` and trivial `Q₈` part commutes with everything. -/
theorem nappe_is_factor : (∀ g h : G, C.nappe (C.mul g h) = (C.nappe g + C.nappe h) % 2) ∧
    C.nappe tt = 1 ∧ pq tt = 0 ∧ ∀ g : G, C.mul tt g = C.mul g tt := by
  decide

/-- The dictionary `x ↔ [t]`, `y ↔ [2]`: a homomorphism onto `(ℤ/2)²`, trivial on the nappe. -/
theorem galois_dictionary :
    (∀ g h : G, (C.galois (C.mul g h)).1 = ((C.galois g).1 + (C.galois h).1) % 2 ∧
        (C.galois (C.mul g h)).2 = ((C.galois g).2 + (C.galois h).2) % 2) ∧
      C.galois tt = (0, 0) ∧ C.galois 1 = (1, 0) ∧ C.galois 2 = (0, 1) := by
  decide

/-- The associator class: a cocycle, not zero, and a coboundary on every abelian subset. -/
theorem associator :
    (∀ g h k l m : G, (om h k l m + om (gmul g h) k l m + om g (gmul h k) l m
      + om g h (gmul k l) m + om g h k (gmul l m) + om g h k l) % 2 = 0) ∧
    ¬ TrivialOn C.mul univ C.assoc ∧
    ∀ A : G → Bool, (∀ a b, A a = true → A b = true → gmul a b = gmul b a) →
      TrivialOn C.mul A C.assoc :=
  ⟨om_cocycle, not_coboundary, abelian_blind⟩

/-- **The fusion 2-category of the boundary.** Under Faddeev and Witt (the field), Künneth
(`SpannedBy3`), Décoppet's Prop. 5.3.9 and his Rem. 5.3.5:
the field gives the `Q₈`-extension; `C` is not Morita equivalent to `2Vect_G` while every abelian
sub-2-category is; the Drinfeld centres differ; and `ω` is the unique abelian-blind twist. -/
theorem boundary_two_category
    (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
    (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
    (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
    (hK : SpannedBy3 gmul (half4 om) (half4 xa3) (half4 ya3))
    (morita : (G → Bool) → (G → G → G → G → Rat) → Prop)
    (hD : ∀ A, PointedMoritaCriterion gmul A (morita A))
    (centreEquiv : (G → G → G → G → Rat) → Prop)
    (hC : CentreDetectsMorita centreEquiv (morita univ)) :
    hasQ8 ∧
    (¬ morita univ C.assoc ∧
      ∀ A : G → Bool, (∀ a b, A a = true → A b = true → gmul a b = gmul b a) →
        morita A C.assoc) ∧
    ¬ centreEquiv C.assoc ∧
    (∀ f : G → G → G → G → Rat, CocycleQZ gmul f → TrivialOn gmul Mi f → TrivialOn gmul Mj f →
      TrivialOn gmul univ f ∨ TrivialOn gmul univ (fun g h k l => f g h k l - C.assoc g h k l)) ∧
    ∀ f : G → G → G → G → Rat, CocycleQZ gmul f → TrivialOn gmul Mi f → TrivialOn gmul Mj f →
      (∀ M : Int, QuaternionDomainWall.sp f ≠ M) →
      TrivialOn gmul univ (fun g h k l => f g h k l - C.assoc g h k l) :=
  ⟨QuaternionDomainWall.field_gives_Q8 isZero hasQ8 hF hW,
   invisible_twist morita hD,
   centres_differ (morita univ) centreEquiv (hD univ) hC,
   fun f hf hi hj => only_blind hK f hf hi hj,
   fun f hf hi hj hs => QuaternionDomainWall.forced_twist hK f hf hi hj hs⟩

/-- **`β` comes from the field**: on `Q₈`, `x ∪ x ∪ y = ((2, t) + (2, 2)) ∪ [2] + δ(s ∪ y)` mod 2,
and this symbol class is not zero in `H³(Q₈; ℚ/ℤ)`. -/
theorem beta_from_field :
    (∀ g h k : QuaternionClass.Q, (QuaternionClass.c3 g h k + QuaternionFieldAnomaly.sym g h k
      + QuaternionFieldAnomaly.sy h k + QuaternionFieldAnomaly.sy (QuaternionClass.mul g h) k
      + QuaternionFieldAnomaly.sy g (QuaternionClass.mul h k)
      + QuaternionFieldAnomaly.sy g h) % 2 = 0) ∧
    ¬ ∃ η : QuaternionClass.Q → QuaternionClass.Q → Rat, ∀ g h k : QuaternionClass.Q,
      ∃ m : Int, QuaternionClass.half QuaternionFieldAnomaly.sym g h k
        - QuaternionClass.δ2 QuaternionClass.mul QuaternionClass.one η g h k = m :=
  ⟨QuaternionFieldAnomaly.beta_symbols, QuaternionFieldAnomaly.symbol_class_nonzero⟩

/-- **The swap**: `σ` is an outer involution of `G` that preserves `ω`, and `ω` extends to
`G ⋊ ⟨σ⟩`. -/
theorem swap_extends :
    (∀ g h : G, SwapExtension.sigma (gmul g h) = gmul (SwapExtension.sigma g) (SwapExtension.sigma h))
    ∧ TrivialOn gmul univ (half4 SwapExtension.omMove)
    ∧ TrivialOn gmul univ (half4 OmegaExtension.OmegaMinus) :=
  ⟨SwapExtension.sigma_aut.1, SwapExtension.sigma_preserves_omega, OmegaExtension.Omega_extends⟩

/-- **The twisted and untwisted theories differ:** `16 · Z(S¹ × S³/Q₈)` is `256` with `ω` and `640`
without, so `Z_ω = 16 ≠ 40 = Z_0`. -/
theorem theories_differ :
    QuaternionPartitionFunction.sixteenZ om QuaternionClass.cyc QuaternionPartitionFunction.homsG
        = 256 ∧
      QuaternionPartitionFunction.sixteenZ (fun _ _ _ _ => 0) QuaternionClass.cyc
        QuaternionPartitionFunction.homsG = 640 :=
  ⟨QuaternionPartitionFunction.partition_S1_S3Q8.2.1, QuaternionPartitionFunction.partition_S1_S3Q8.1⟩

end ObeliskV6.Bridges.BoundaryTwoCategory
