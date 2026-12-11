import ObeliskV6.Bridges.KramersWannierSeams

/-!
# Join: Kramers seams on a relational graph, and the binary holonomy that transgression supplies

Lean core only, for any finite graph: vertices `Fin V`, and an edge list of endpoint pairs.

**The stated choice:** representing each half-edge by a Kramers pair of Majoranas with two binary
edge signs `(z₀, z₁) ∈ ℤ/2 × ℤ/2`, exchanged by time reversal `T` and shifted simultaneously by
local vertex gradings `z_i ↦ z_i + δg`. Each
half-edge carries a Kramers pair of Majoranas. Each edge `e` carries two seam signs: `z₀(e)` for
the pair `S_{e,0} = iγ_{v,e,0}γ_{w,e,0}`, and `z₁(e)` for `S_{e,1}`. Time reversal exchanges them:
`T S_{e,0} T⁻¹ = S_{e,1}`. The local grading `P_v` at a vertex flips both signs on every incident
edge. This is the gauge action `z_i ↦ z_i + δg` for `g ∈ C⁰(Γ; ℤ/2)`. The edge parity is
`d = z₀ + z₁`, and the total parity is `(−1)^{Σ_e d_e}`.

* `d_invariant`: `d` is gauge-invariant, and `z₀` is defined up to `im δ`. So the seam labels are
  classified by `([z₀], d) ∈ H¹(Γ) ⊕ C¹(Γ)`.
* `T_action`: `T` sends `([z₀], d) ↦ ([z₀ + d], d)`. A class is `T`-invariant exactly when
  `[d] = 0`.
* `compensated_fixes`: if `δg = d`, then the compensated reversal `T_g = P_g T` fixes every label.
  So `T_g² = 1` on the labels.
* `eulerian_even`: on a graph where every vertex has even degree, every coboundary has an even
  number of nonzero edges. So odd total parity forces `[d] ≠ 0` (`odd_parity_obstructs`), and then
  no compensated reversal exists.
* `realisation`: the transgressed family has `z₀ = z₁ = θ`. Then `d = 0` and the total parity is
  `+1`, and the seam holonomy along a cycle is `Σ_{e ∈ γ} θ_e`. Every binary class `θ ∈ H¹(Γ; ℤ/2)`
  is realised this way.

Derivation, not formalized: the transgression `z_Φ = Φ*ε₃ / [Σ, ∂Σ]` of the branch-circle sign
`ε₃` of `Bridges.WilsonLift`, over the family `Σ = S¹ × [0, 1]` from a real ray to a conjugate
ray, gives `z_Φ = θ` for the background `Γ → B⟨R⟩` given by `θ`. That is the holonomy
`W_γ = (−1)^{∫_γ θ}`.
-/
namespace ObeliskV6.Bridges.SeamClasses

variable {V : Nat}

/-- The coboundary of a vertex cochain on an edge `(v, w)`. -/
def δ (g : Fin V → Bool) (e : Fin V × Fin V) : Bool := g e.1 ^^ g e.2

/-- A seam label: the two signs on each edge. -/
structure Label (V : Nat) where
  z₀ : Fin V × Fin V → Bool
  z₁ : Fin V × Fin V → Bool

/-- The gauge action of the local gradings. -/
def gauge (g : Fin V → Bool) (L : Label V) : Label V :=
  ⟨fun e => L.z₀ e ^^ δ g e, fun e => L.z₁ e ^^ δ g e⟩

/-- Time reversal exchanges the two signs. -/
def T (L : Label V) : Label V := ⟨L.z₁, L.z₀⟩

/-- The edge parity `d = z₀ + z₁`. -/
def d (L : Label V) (e : Fin V × Fin V) : Bool := L.z₀ e ^^ L.z₁ e

theorem d_invariant (g : Fin V → Bool) (L : Label V) (e : Fin V × Fin V) :
    d (gauge g L) e = d L e := by
  simp only [d, gauge]; cases L.z₀ e <;> cases L.z₁ e <;> cases δ g e <;> rfl

theorem T_action (L : Label V) (e : Fin V × Fin V) :
    (T L).z₀ e = (L.z₀ e ^^ d L e) ∧ d (T L) e = d L e := by
  simp only [T, d]; cases L.z₀ e <;> cases L.z₁ e <;> decide

/-- If `δg = d`, the compensated reversal fixes every label. -/
theorem compensated_fixes (g : Fin V → Bool) (L : Label V) (hg : ∀ e, δ g e = d L e) :
    ∀ e, (gauge g (T L)).z₀ e = L.z₀ e ∧ (gauge g (T L)).z₁ e = L.z₁ e := by
  intro e
  have h := hg e
  simp only [gauge, T, d] at h ⊢
  rw [h]
  cases L.z₀ e <;> cases L.z₁ e <;> decide

/-- The number of edges at a vertex. -/
def deg (E : List (Fin V × Fin V)) (v : Fin V) : Nat :=
  (E.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum

/-- The number of edges on which `δg` is nonzero, mod 2, is `Σ_v g(v) deg(v)`, mod 2. -/
theorem coboundary_count (g : Fin V → Bool) (E : List (Fin V × Fin V)) :
    (E.map fun e => if δ g e then 1 else 0).sum % 2 =
      (E.map fun e => (if g e.1 then 1 else 0) + (if g e.2 then 1 else 0)).sum % 2 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : (if δ g e then 1 else 0) % 2 =
        ((if g e.1 then 1 else 0) + (if g e.2 then 1 else 0)) % 2 := by
      unfold δ; cases g e.1 <;> cases g e.2 <;> rfl
    omega

/-- `Σ_e (g(s e) + g(t e)) = Σ_v g(v) deg(v)`. -/
theorem handshake (g : Fin V → Bool) (E : List (Fin V × Fin V)) :
    (E.map fun e => (if g e.1 then 1 else 0) + (if g e.2 then 1 else 0)).sum =
      ((List.finRange V).map fun v => (if g v then 1 else 0) * deg E v).sum := by
  induction E with
  | nil =>
    simp only [List.map_nil, List.sum_nil, deg, Nat.mul_zero]
    have z : ∀ L : List (Fin V), 0 = (L.map fun _ => (0 : Nat)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]
    exact z _
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [deg, List.map_cons, List.sum_cons]
    have key : ∀ (L : List (Fin V)) , L.Nodup →
        (L.map fun v => (if g v then 1 else 0) *
          ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) +
            (E.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum)).sum =
        (L.map fun v => (if g v then 1 else 0) *
          (E.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum).sum +
        (if e.1 ∈ L ∧ g e.1 then 1 else 0) + (if e.2 ∈ L ∧ g e.2 then 1 else 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons v L ihL =>
        have hv : v ∉ L := (List.nodup_cons.mp hL).1
        have ih' := ihL (List.nodup_cons.mp hL).2
        simp only [List.map_cons, List.sum_cons, ih', List.mem_cons]
        by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> cases hg : g v <;>
          simp_all [Nat.mul_add] <;> omega
    rw [key _ (List.nodup_finRange V)]
    simp [List.mem_finRange]
    omega

/-- On an even graph every coboundary has an even number of nonzero edges. -/
theorem eulerian_even (E : List (Fin V × Fin V)) (heven : ∀ v, deg E v % 2 = 0)
    (g : Fin V → Bool) : (E.map fun e => if δ g e then 1 else 0).sum % 2 = 0 := by
  rw [coboundary_count, handshake]
  have : ∀ L : List (Fin V),
      (L.map fun v => (if g v then 1 else 0) * deg E v).sum % 2 = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons v L ih =>
      simp only [List.map_cons, List.sum_cons]
      have := heven v
      cases g v <;> simp <;> omega
  exact this _

/-- On an even graph, odd total parity obstructs `d = δg`. -/
theorem odd_parity_obstructs (E : List (Fin V × Fin V)) (heven : ∀ v, deg E v % 2 = 0)
    (L : Label V) (hodd : (E.map fun e => if d L e then 1 else 0).sum % 2 = 1) :
    ¬ ∃ g : Fin V → Bool, ∀ e, δ g e = d L e := by
  rintro ⟨g, hg⟩
  have := eulerian_even E heven g
  simp only [hg] at this
  omega

/-- The transgressed family `z₀ = z₁ = θ` has `d = 0`, and its seam sign on each edge is `θ`. -/
theorem realisation (θ : Fin V × Fin V → Bool) :
    ∀ e, d ⟨θ, θ⟩ e = false ∧ (⟨θ, θ⟩ : Label V).z₀ e = θ e := by
  intro e; simp [d]

/-- **Join to `Bridges.KramersWannierSeams`:** on adjacent vertices `(i, i + 1)` of a finite chain,
the vertex coboundary `δ` applied to the prefix potential `KramersWannierSeams.Z X` recovers `X i`. -/
theorem delta_prefix_eq_seam (X : Nat → Bool) (i : Nat) (hi : i < V) (hi1 : i + 1 < V) :
    δ (fun v : Fin V => ObeliskV6.Bridges.KramersWannierSeams.Z X v.val) (⟨i, hi⟩, ⟨i + 1, hi1⟩) =
      X i := by
  simp only [δ]
  exact (ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary X i).symm

end ObeliskV6.Bridges.SeamClasses
