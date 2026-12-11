import ObeliskV6.Analysis.Substrate.PairingClifford
import ObeliskV6.Bridges.PairingGram

/-!
# Join: the constant of the channel-sign law is read off by loop counting

Joins the core module `Bridges.PairingGram` (the two configurations of two cells, glued and
counted: `loops p₁ p₁ = loops p₂ p₂ = 2`, `loops p₁ p₂ = 1`) to `PairingClifford`
(`twoChanC d = 2/d² − 1`, `twoChan_anticomm`). No new structure on the invariants; the stated
choice is the cell encoding of `PairingGram`.

**Proved.**
* `gramCReal`: the constant `2 · ⟨p₁,p₂⟩² / (⟨p₁,p₁⟩⟨p₂,p₂⟩) − 1` with `⟨p,q⟩ = d^loops p q`, for
  real `d`. `gramCReal_eq_twoChanC`: it is `twoChanC d` for every `d ≠ 0`.
* `gramC_cast`: for rational `d ≠ 0` the core constant `PairingGram.gramC d` is `twoChanC d`.
* `twoChan_anticomm_loops`: the two channel signs of a line with quantum dimension `d` obey
  `XZ + ZX = 2c` with `c` the loop-counting constant: the cited input "the pairing space has
  dimension 2" enters as the two configurations of two cells, and the law's constant as the
  Temperley–Lieb evaluation of their overlap.
* `gramCReal_four`: at the Ising line `d² = 2` the constant is `0`, where the two configurations
  are at angle `π/4` as vectors (`cos² θ = 1/2`).

Proved at the Ising value `d = √2` in `PairingIsingRealJoin` (and over `ℚ[δ]` with `δ² = 2` in
`Bridges.PairingIsingGram` / `Bridges.PairingIsingPositivity`); general `d` is cited to Jones in
`Cited.JonesIndex`.
-/

namespace Obelisk.Substrate

open ObeliskV6.Bridges.PairingGram

/-- The constant of the two configurations as vectors, for real `d`. -/
noncomputable def gramCReal (d : ℝ) : ℝ :=
  2 * ((d ^ loops p₁ p₂) ^ 2 / (d ^ loops p₁ p₁ * d ^ loops p₂ p₂)) - 1

/-- **Loop counting gives `twoChanC`.** -/
theorem gramCReal_eq_twoChanC (d : ℝ) (hd : d ≠ 0) : gramCReal d = twoChanC d := by
  rw [gramCReal, twoChanC, loops_p₁_p₁, loops_p₁_p₂, loops_p₂_p₂]
  field_simp

theorem gramC_cast (d : ℚ) (hd : d ≠ 0) : ((gramC d : ℚ) : ℝ) = twoChanC (d : ℝ) := by
  rw [gramC_eq d hd, twoChanC]
  push_cast
  ring

/-- **The law of the two channel signs, with its constant from loop counting.** -/
theorem twoChan_anticomm_loops (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    (recouplingOf d s * axisOp 1 0 * recouplingOf d s) * axisOp 1 0 +
        axisOp 1 0 * (recouplingOf d s * axisOp 1 0 * recouplingOf d s) =
      (2 * gramCReal d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [gramCReal_eq_twoChanC d hd]
  exact twoChan_anticomm d s hd hs

theorem gramCReal_four (d : ℝ) (hd : d ^ 2 = 2) : gramCReal d = 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
  rw [gramCReal_eq_twoChanC d hd0]
  exact (twoChanC_zero_iff d hd0).mpr hd

end Obelisk.Substrate
