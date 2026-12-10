import ObeliskV6.Analysis.Information.StabiliserReduction

/-! # Guard entries for `ObeliskV6.Analysis.Information.StabiliserReduction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.StabiliserReduction — `ObeliskV6/Analysis/Information/StabiliserReduction.lean` -/

/--
info: def ObeliskV6.Analysis.Information.StabiliserReduction.proj.{u_1, u_2, u_3} : {K : Type u_1} →
  [inst : Field K] →
    {ι : Type u_2} →
      [inst_1 : Fintype ι] →
        [inst_2 : DecidableEq ι] →
          {G : Type u_3} → [inst_3 : CommGroup G] → [Fintype G] → (G →* Matrix ι ι K) → Matrix ι ι K :=
fun {K : Type u_1} [Field K] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {G : Type u_3} [CommGroup G] [Fintype G]
    (ρ : G →* Matrix ι ι K) =>
  (↑(Fintype.card G) : K)⁻¹ • ∑ g : G, (ρ : G → Matrix ι ι K) g
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.StabiliserReduction.proj

/--
info: 'ObeliskV6.Analysis.Information.StabiliserReduction.sum_mul_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserReduction.sum_mul_sum

/--
info: ObeliskV6.Analysis.Information.StabiliserReduction.sum_mul_sum.{u_1, u_2, u_3} {K : Type u_1} [Field K] [CharZero K]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {G : Type u_3} [CommGroup G] [Fintype G] (ρ : G →* Matrix ι ι K) :
  (∑ g : G, (ρ : G → Matrix ι ι K) g) * ∑ h : G, (ρ : G → Matrix ι ι K) h =
    (↑(Fintype.card G) : K) • ∑ k : G, (ρ : G → Matrix ι ι K) k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserReduction.sum_mul_sum

/--
info: 'ObeliskV6.Analysis.Information.StabiliserReduction.proj_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserReduction.proj_idem

/--
info: ObeliskV6.Analysis.Information.StabiliserReduction.proj_idem.{u_1, u_2, u_3} {K : Type u_1} [Field K] [CharZero K]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {G : Type u_3} [CommGroup G] [Fintype G] (ρ : G →* Matrix ι ι K) :
  ObeliskV6.Analysis.Information.StabiliserReduction.proj ρ *
      ObeliskV6.Analysis.Information.StabiliserReduction.proj ρ =
    ObeliskV6.Analysis.Information.StabiliserReduction.proj ρ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserReduction.proj_idem

/--
info: 'ObeliskV6.Analysis.Information.StabiliserReduction.trace_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserReduction.trace_proj

/--
info: ObeliskV6.Analysis.Information.StabiliserReduction.trace_proj.{u_1, u_2, u_3} {K : Type u_1} [Field K] [CharZero K]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {G : Type u_3} [CommGroup G] [Fintype G] (ρ : G →* Matrix ι ι K)
  (htr : ∀ (g : G), g ≠ 1 → ((ρ : G → Matrix ι ι K) g).trace = 0) :
  (ObeliskV6.Analysis.Information.StabiliserReduction.proj ρ).trace = (↑(Fintype.card ι) : K) / (↑(Fintype.card G) : K)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserReduction.trace_proj

/--
info: 'ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj

/--
info: ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj.{u_1, u_2, u_3, u_4} {K : Type u_1} [Field K]
  [CharZero K] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {G : Type u_3} [CommGroup G] [Fintype G] {κ : Type u_4}
  [Fintype κ] [DecidableEq κ] (ρ : G →* Matrix ι ι K) (H : Subgroup G) [Fintype ↥H] (σ : ↥H →* Matrix κ κ K)
  (τ : Matrix ι ι K →ₗ[K] Matrix κ κ K) (c : K)
  (hin :
    ∀ (h : ↥H), (τ : Matrix ι ι K → Matrix κ κ K) ((ρ : G → Matrix ι ι K) (↑h : G)) = c • (σ : ↥H → Matrix κ κ K) h)
  (hout : ∀ g ∉ H, (τ : Matrix ι ι K → Matrix κ κ K) ((ρ : G → Matrix ι ι K) g) = 0) :
  (τ : Matrix ι ι K → Matrix κ κ K) (ObeliskV6.Analysis.Information.StabiliserReduction.proj ρ) =
    (c * (↑(Fintype.card ↥H) : K) / (↑(Fintype.card G) : K)) • ObeliskV6.Analysis.Information.StabiliserReduction.proj σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserReduction.reduce_proj
