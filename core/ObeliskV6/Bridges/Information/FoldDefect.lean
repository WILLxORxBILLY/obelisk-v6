import ObeliskV6.Fusion.KramersWannier
import ObeliskV6.Cited.OkadaTachikawa

/-!
# The fold as one object: the condensation defect `1 + η`, the Kramers–Wannier channel, and what
# it erases

Lean core only. Integer matrices on the periodic Ising chain of `N = 3, 4` sites, as in
`ObeliskV6.Fusion.KramersWannier` (`D` is the defect with the factor `2^{−N/2}` removed, `η` flips
every spin).

Proved, for `N = 3` and `N = 4`:
* `cond_sq_three`, `cond_sq_four`: **`C = 1 + η` is twice a projector**, `C · C = 2 C`. So
  `C / 2` is the conditional expectation onto the `η`-even part: the fold. With
  `Fusion.KramersWannier.square_three/four` (`D · D = 2^N C T`), the fold is the square of the
  duality defect up to translation: the condensation defect, not a duality defect itself.
* `local_action_three`, `local_action_four`: **the Okada–Tachikawa local action**, checked:
  `D · X_j = Z_{j−1} Z_j · D` and `D · Z_j Z_{j+1} = X_j · D` for every site (so
  `Cited.OkadaTachikawa.LocalAction 3` and `… 4` hold). The local action is checked at these two
  sizes; no theorem takes `Cited.OkadaTachikawa.LocalAction N` as a hypothesis for general `N`, and
  the fold itself is the conditional expectation onto the commutant of an involution
  (`Analysis.Information.FoldChannel.cond_sq`, general), which needs no citation.
* `erases_Z_three`, `erases_Z_four`: `D · Z_j · Dᵀ = 0` for every site: the channel `O ↦ D O Dᵀ`
  erases every single-site `Z_j` (the `η`-odd operators), and `D · η · Dᵀ = D · Dᵀ`
  (`eta_same_three/four`): it cannot tell `η` from the identity. So the channel is not
  invertible, and what it loses is exactly what the fold `C/2` loses.

The information cost of the fold is in `Analysis.Information.Shannon` (`fold_loss_two`:
`log 2 − H(p)` on a two-point law) and `Analysis.FoldBit` (the qubit chart); the general statement
that the channel factors through the fold (`D (η O η) Dᵀ = D O Dᵀ` for every `O`, from `D η = D`)
is `Analysis.Information.FoldChannel.defect_factors_through_fold`.
-/
namespace ObeliskV6.Bridges.Information.FoldDefect

open ObeliskV6.Fusion.KramersWannier ObeliskV6.Cited.OkadaTachikawa

/-- `C = 1 + η`. -/
def C (N s' s : Nat) : Int := one s' s + eta N s' s

theorem cond_sq_three : allEq 8 (mul 8 (C 3) (C 3)) (fun i k => 2 * C 3 i k) = true := by
  decide +kernel

theorem cond_sq_four : allEq 16 (mul 16 (C 4) (C 4)) (fun i k => 2 * C 4 i k) = true := by
  decide +kernel

theorem local_action_three : LocalAction 3 := by
  intro j hj
  have h : ∀ j, j < 3 →
      allEq (2 ^ 3) (mul (2 ^ 3) (D 3) (Xop j)) (mul (2 ^ 3) (ZZ ((j + 3 - 1) % 3) j) (D 3)) = true ∧
      allEq (2 ^ 3) (mul (2 ^ 3) (D 3) (ZZ j ((j + 1) % 3))) (mul (2 ^ 3) (Xop j) (D 3)) = true := by
    decide +kernel
  exact h j hj

theorem local_action_four : LocalAction 4 := by
  intro j hj
  have h : ∀ j, j < 4 →
      allEq (2 ^ 4) (mul (2 ^ 4) (D 4) (Xop j)) (mul (2 ^ 4) (ZZ ((j + 4 - 1) % 4) j) (D 4)) = true ∧
      allEq (2 ^ 4) (mul (2 ^ 4) (D 4) (ZZ j ((j + 1) % 4))) (mul (2 ^ 4) (Xop j) (D 4)) = true := by
    decide +kernel
  exact h j hj

theorem erases_Z_three : ∀ j, j < 3 →
    allEq 8 (mul 8 (mul 8 (D 3) (Zop j)) (tr (D 3))) (fun _ _ => 0) = true := by
  decide +kernel

theorem erases_Z_four : ∀ j, j < 4 →
    allEq 16 (mul 16 (mul 16 (D 4) (Zop j)) (tr (D 4))) (fun _ _ => 0) = true := by
  decide +kernel

theorem eta_same_three :
    allEq 8 (mul 8 (mul 8 (D 3) (eta 3)) (tr (D 3))) (mul 8 (D 3) (tr (D 3))) = true := by
  decide +kernel

theorem eta_same_four :
    allEq 16 (mul 16 (mul 16 (D 4) (eta 4)) (tr (D 4))) (mul 16 (D 4) (tr (D 4))) = true := by
  decide +kernel

end ObeliskV6.Bridges.Information.FoldDefect
