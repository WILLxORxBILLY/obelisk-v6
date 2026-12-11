import ObeliskV6.Forms.SquareClass

/-!
# Forms — Lagrangian subgroups are ports: the sandwich's boundary data is the form's square class

Lean core only. A rank-two metric group with odd order is a plane `F²` over a field with a
nondegenerate quadratic form `q(u, v) = A u² + 2B uv + C v²`; its Lagrangian subgroups (the gapped
boundaries of the abelian sandwich, `ObeliskV6.Bridges`) are the lines `L` with `L = L^⊥`.

* `lagrangian_iff_isotropic`: over any field, for nondegenerate `q` (`AC − B² ≠ 0`), a line is
  Lagrangian exactly when it is isotropic (`q = 0` on it): in dimension two an isotropic line is its
  own orthogonal complement.
* **`lagrangian_iff_square`: a Lagrangian line exists exactly when `B² − AC` (`= −det`) is a square**
  (`2 ≠ 0`; it is the port problem of `[[−B, −C], [A, B]]`, `SquareClass.port_iff_square`). So the
  boundary data of the sandwich in rank two is the same square class that decides the cone's strata
  (`Bridges.OneForm.isotropic_iff`): anisotropic — no gapped boundary (the interior); isotropic — the
  boundaries are the ports.
* Finite instances, checked by evaluation over `𝔽_p = Fin p`: `toric5`: the toric-code form
  `q = uv` over `𝔽₅` has exactly `8 = 2·(5 − 1)` isotropic nonzero vectors (the lines `e`, `m`);
  `aniso3`: `q = u² + v²` over `𝔽₃` has none (`−1` is not a square mod `3`: no gapped boundary);
  `iso5`: `q = u² + v²` over `𝔽₅` has `8` (`−1 = 2²` mod `5`: two boundaries).

**Characteristic two.** The `ℤ/2` toric code itself lives over `𝔽₂`, where `q` is not determined by
its bilinear form; the extra datum is the quadratic refinement (the spin boundary, C27). The
hypothesis `2 ≠ 0` of the foundation (`Bridges.OneForm`) is exactly where that refinement is absent.

That a metric group has a Lagrangian subgroup exactly when its Witt class is trivial, and the
classification of rank-two metric groups, are classical (Drinfeld–Gelaki–Nikshych–Ostrik, *On
braided fusion categories I*, 2010; Davydov–Müger–Nikshych–Ostrik, *The Witt group of non-degenerate
braided fusion categories*, 2013). What is added: the identification, in core Lean, with the port
theorem of the cone. This is object-level boundary data only; associators and the higher structure
of the fusion 2-category are not touched.
-/
namespace ObeliskV6.Forms.LagrangianPorts

open Lean.Grind
open ObeliskV6.Forms.SquareClass

section General
variable {F : Type} [Field F]

def q (A B C u v : F) : F := A * (u * u) + 2 * B * (u * v) + C * (v * v)
def bil (A B C u v u' v' : F) : F := A * (u * u') + B * (u * v' + v * u') + C * (v * v')

/-- The line through `(u, v)` is Lagrangian: isotropic, and everything orthogonal to it lies on it. -/
def Lagrangian (A B C u v : F) : Prop :=
  bil A B C u v u v = 0 ∧ ∀ u' v' : F, bil A B C u v u' v' = 0 → u * v' - v * u' = 0

theorem bil_self (A B C u v : F) (_h2 : (2 : F) ≠ 0) : bil A B C u v u v = 0 ↔ q A B C u v = 0 := by
  simp only [bil, q]
  constructor <;> intro h <;> grind

/-- **In dimension two, for nondegenerate `q`, a line is Lagrangian exactly when it is isotropic.** -/
theorem lagrangian_iff_isotropic (A B C u v : F) (h2 : (2 : F) ≠ 0) (hnd : A * C - B * B ≠ 0)
    (hp : u ≠ 0 ∨ v ≠ 0) : Lagrangian A B C u v ↔ q A B C u v = 0 := by
  constructor
  · rintro ⟨h, -⟩; exact (bil_self A B C u v h2).mp h
  · intro hq
    refine ⟨(bil_self A B C u v h2).mpr hq, fun u' v' h => ?_⟩
    -- `(α, β) = M p ≠ 0`, and both `p` and `p'` lie in its kernel
    have hself := (bil_self A B C u v h2).mpr hq
    simp only [bil] at h hself
    have k1 : (A * u + B * v) * (u * v' - v * u') = 0 := by grind
    have k2 : (B * u + C * v) * (u * v' - v * u') = 0 := by grind
    rcases mul_eq_zero' k1 with e1 | e1
    · rcases mul_eq_zero' k2 with e2 | e2
      · exfalso
        -- `M p = 0` with `det M ≠ 0` forces `p = 0`
        have hu : (A * C - B * B) * u = 0 := by grind
        have hv : (A * C - B * B) * v = 0 := by grind
        rcases hp with hp | hp
        · rcases mul_eq_zero' hu with e | e
          · exact hnd e
          · exact hp e
        · rcases mul_eq_zero' hv with e | e
          · exact hnd e
          · exact hp e
      · exact e2
    · exact e1

/-- **A Lagrangian line exists exactly when `B² − AC` is a square.** -/
theorem lagrangian_iff_square (A B C : F) (h2 : (2 : F) ≠ 0) (hnd : A * C - B * B ≠ 0) :
    (∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ Lagrangian A B C u v) ↔ IsSquare (B * B - A * C) := by
  have hsq : (⟨-B, -C, A⟩ : T F).sq = B * B - A * C := by simp only [T.sq]; grind
  rw [← hsq, ← port_iff_square _ h2]
  constructor
  · rintro ⟨u, v, hp, hL⟩
    refine ⟨u, v, hp, ?_⟩
    have := (lagrangian_iff_isotropic A B C u v h2 hnd hp).mp hL
    simp only [T.fixPoly, q] at this ⊢; grind
  · rintro ⟨u, v, hp, hz⟩
    refine ⟨u, v, hp, (lagrangian_iff_isotropic A B C u v h2 hnd hp).mpr ?_⟩
    simp only [T.fixPoly, q] at hz ⊢; grind

end General

/-! ## Finite fields, by evaluation -/

/-- Number of nonzero `(u, v) ∈ 𝔽_p²` with `q(u, v) = 0`. -/
def isoCount (p : Nat) (qf : Fin p → Fin p → Fin p) : Nat :=
  ((List.finRange p).flatMap fun u => (List.finRange p).map fun v => (u, v)).countP
    fun uv => (uv.1.val != 0 || uv.2.val != 0) && (qf uv.1 uv.2).val == 0

/-- **The toric-code form `uv` over `𝔽₅`: two Lagrangian lines (`8 = 2·4` isotropic vectors).** -/
theorem toric5 : isoCount 5 (fun u v => u * v) = 8 := by decide +kernel

/-- **`u² + v²` over `𝔽₃`: anisotropic, no gapped boundary** (`−1` is not a square mod `3`). -/
theorem aniso3 : isoCount 3 (fun u v => u * u + v * v) = 0 := by decide +kernel

/-- **`u² + v²` over `𝔽₅`: two Lagrangian lines** (`−1 = 2²` mod `5`). -/
theorem iso5 : isoCount 5 (fun u v => u * u + v * v) = 8 := by decide +kernel

/-- **`u² − 2v²` over `𝔽₅`: anisotropic** (`2` is not a square mod `5`). -/
theorem aniso5 : isoCount 5 (fun u v => u * u + 3 * (v * v)) = 0 := by decide +kernel

end ObeliskV6.Forms.LagrangianPorts
