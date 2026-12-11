import ObeliskV6.Analysis.Substrate.CliffordCarrier
import ObeliskV6.Forms.AdaptiveProtocol

/-!
# Sharp measurement branch transport on the balanced Clifford carrier

Mathlib + `ObeliskV6.Forms.AdaptiveProtocol`.

For a unit contrast direction `v` (`dot v v = 1`), defines the Hermitian idempotent projector
`proj v = (1/2) • (1 + γ v)`, the Lüders selective update `luders v A = proj v * A * proj v`,
and the boundary update `T v (t, x) = (w, w • v)` with `w = (t + dot x v) / 2`.

Proves both intertwining laws:
* `q_luders`: `q (luders v A) = T v (q A)` on **every** complex matrix `A : Mat ι`, showing that
  extra carrier coordinates outside the image of `Phi` never alter future reduced predictions;
* `luders_Phi`: `luders v (Phi z) = Phi (T v z)` on embedded boundary states;

and instantiates `Forms.AdaptiveProtocol.Representation` (`representation`, `adaptive_record_law`,
`adaptive_embedded_law`) for arbitrary finite adaptive sequences of binary sharp tests.
-/

namespace Obelisk.Substrate.CliffordCarrier

open Matrix
open ObeliskV6.Forms.AdaptiveProtocol

noncomputable section

def UnitAxis (d : Nat) := { v : Contrast d // dot v v = 1 }

def signedAxis {d : Nat} (v : UnitAxis d) (a : Bool) : UnitAxis d :=
  if a then v else ⟨-v.val, by rw [dot_neg_neg]; exact v.property⟩

def weight {d : Nat} (v : Contrast d) (z : Boundary d) : ℝ :=
  (z.1 + dot z.2 v) / 2

def T {d : Nat} (v : Contrast d) (z : Boundary d) : Boundary d :=
  (weight v z, weight v z • v)

variable {d : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace BalancedData
variable (D : BalancedData d ι)

def proj (v : Contrast d) : Mat ι := (1 / 2 : ℝ) • (1 + D.gamma v)

def luders (v : Contrast d) (A : Mat ι) : Mat ι := D.proj v * A * D.proj v

theorem proj_hermitian (v : Contrast d) : (D.proj v)ᴴ = D.proj v := by
  simp [proj, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, D.hermitian]

theorem proj_idempotent (v : Contrast d) (hv : dot v v = 1) :
    D.proj v * D.proj v = D.proj v := by
  have hu : D.gamma v * D.gamma v = 1 := by rw [D.square, hv, one_smul]
  calc
    D.proj v * D.proj v =
        (1 / 4 : ℝ) • ((1 + D.gamma v) * (1 + D.gamma v)) := by
      unfold proj
      rw [smul_mul_smul_comm]
      norm_num
    _ = D.proj v := by
      rw [show (1 + D.gamma v) * (1 + D.gamma v) =
        1 + D.gamma v + D.gamma v + D.gamma v * D.gamma v by noncomm_ring, hu]
      unfold proj
      module

/-- Compression into either sharp sector, expressed using the signed unit direction. -/
theorem compress (v x : Contrast d) (hv : dot v v = 1) :
    D.proj v * D.gamma x * D.proj v = dot x v • D.proj v := by
  have hu : D.gamma v * D.gamma v = 1 := by rw [D.square, hv, one_smul]
  have hac : D.gamma v * D.gamma x + D.gamma x * D.gamma v =
      (2 * dot x v) • (1 : Mat ι) := by
    rw [D.anticomm, dot_comm v x]
  have huxu : D.gamma v * D.gamma x * D.gamma v =
      (2 * dot x v) • D.gamma v - D.gamma x := by
    calc
      _ = (D.gamma v * D.gamma x + D.gamma x * D.gamma v) * D.gamma v -
          D.gamma x := by rw [add_mul, mul_assoc (D.gamma x), hu, mul_one]; abel
      _ = _ := by rw [hac, smul_mul_assoc, one_mul]
  calc
    D.proj v * D.gamma x * D.proj v =
        (1 / 4 : ℝ) • ((1 + D.gamma v) * D.gamma x * (1 + D.gamma v)) := by
      unfold proj
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      norm_num
    _ = dot x v • D.proj v := by
      rw [show (1 + D.gamma v) * D.gamma x * (1 + D.gamma v) =
        D.gamma x + (D.gamma v * D.gamma x + D.gamma x * D.gamma v) +
          D.gamma v * D.gamma x * D.gamma v by noncomm_ring, hac, huxu]
      unfold proj
      module

theorem tr_A_proj (v : Contrast d) (A : Mat ι) :
    tr (A * D.proj v) = weight v (D.q A) := by
  unfold proj weight
  rw [mul_smul_comm, mul_add, mul_one, tr_smul, tr_add]
  change (1 / 2 : ℝ) * (tr A + D.moment A v) = _
  rw [D.moment_eq_dot]
  change _ = (tr A + dot (D.q A).2 v) / 2
  ring

theorem tr_luders (v : Contrast d) (hv : dot v v = 1) (A : Mat ι) :
    tr (D.luders v A) = weight v (D.q A) := by
  unfold luders
  rw [tr_mul_cycle, D.proj_idempotent v hv, tr_mul_comm, D.tr_A_proj]

theorem moment_luders (v x : Contrast d) (hv : dot v v = 1) (A : Mat ι) :
    D.moment (D.luders v A) x = weight v (D.q A) * dot x v := by
  unfold moment luders
  have hc : tr (D.proj v * A * D.proj v * D.gamma x) =
      tr (A * (D.proj v * D.gamma x * D.proj v)) := by
    rw [show D.proj v * A * D.proj v * D.gamma x =
      D.proj v * (A * D.proj v * D.gamma x) by noncomm_ring, tr_mul_comm]
    congr 1
    noncomm_ring
  rw [hc, D.compress v x hv, mul_smul_comm, tr_smul, D.tr_A_proj]
  ring

/-- Full-carrier closure: the prediction depends only on the reduced state. -/
theorem q_luders (v : Contrast d) (hv : dot v v = 1) (A : Mat ι) :
    D.q (D.luders v A) = T v (D.q A) := by
  apply Prod.ext
  · exact D.tr_luders v hv A
  · funext i
    change D.moment (D.luders v A) (axis i) = weight v (D.q A) * v i
    rw [D.moment_luders v (axis i) hv A, dot_axis_left]

variable [Nonempty ι]

/-- Canonical representatives also intertwine the actual selective measurement. -/
theorem luders_Phi (v : Contrast d) (hv : dot v v = 1) (z : Boundary d) :
    D.luders v (D.Phi z) = D.Phi (T v z) := by
  calc
    D.luders v (D.Phi z) =
        (Fintype.card ι : ℝ)⁻¹ •
          (z.1 • D.proj v + dot z.2 v • D.proj v) := by
      unfold luders Phi
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
        mul_smul_comm, smul_mul_assoc, mul_one, D.proj_idempotent v hv,
        D.compress v z.2 hv]
    _ = D.Phi (T v z) := by
      unfold Phi T
      change _ = (Fintype.card ι : ℝ)⁻¹ •
        (weight v z • (1 : Mat ι) + D.gamma (weight v z • v))
      rw [map_smul]
      unfold proj weight
      module

/-- Concrete instance of the already-landed finite adaptive history theorem. -/
def representation :
    Representation (Boundary d) (Mat ι) (UnitAxis d) Bool (Boundary d) ℝ where
  boundaryStep := fun v a z => T (signedAxis v a).val z
  carrierStep := fun v a A => D.luders (signedAxis v a).val A
  boundaryObserve := boundaryObserve
  carrierObserve := D.carrierObserve
  embed := D.Phi
  retract := D.q
  retract_embed := D.q_Phi
  embed_step := fun v a z => D.luders_Phi (signedAxis v a).val (signedAxis v a).property z
  retract_step := fun v a A => D.q_luders (signedAxis v a).val (signedAxis v a).property A
  observe_retract := D.observe_q

theorem adaptive_record_law {k : Nat}
    (p : Protocol (UnitAxis d) Bool (Boundary d) k)
    (record : List Bool) (A : Mat ι) :
    D.representation.carrierLaw p record A =
      D.representation.boundaryLaw p record (D.q A) :=
  D.representation.retract_law p record A

theorem adaptive_embedded_law {k : Nat}
    (p : Protocol (UnitAxis d) Bool (Boundary d) k)
    (record : List Bool) (z : Boundary d) :
    D.representation.carrierLaw p record (D.Phi z) =
      D.representation.boundaryLaw p record z :=
  D.representation.embed_law p record z

end BalancedData
end
end Obelisk.Substrate.CliffordCarrier
