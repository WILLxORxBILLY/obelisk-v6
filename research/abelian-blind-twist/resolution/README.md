# A free resolution of ℤ over ℤ[Q₈ × ℤ/2], and the integral cohomology

`q8res.py` (uses `res.py`'s integer Smith form) builds
P = (periodic Q₈ resolution) ⊗ (ℤ/2 resolution), ranks over ℤG: 1, 3, 5, 6, 7, 9, 11, 12.

* Q₈ = ⟨x, y⟩ (x = i, y = j): d1 = (x−1, y−1); d2 from the Fox derivatives of xyxy⁻¹, yxyx⁻¹:
  [[1+xy, y−1], [x−1, 1+yx]]; d3 = (y−1, x−1)ᵀ; d4 = N (norm); then periodic of period 4.
* ℤ/2 = ⟨t⟩: t−1, t+1 alternating. Total differential d(a⊗b) = da⊗b + (−1)^i a⊗db.
* Checked numerically: d² = 0 through degree 7; augmentation exact at P₀ (rank d1 = 15); for every
  n ≤ 6, ker d_n = im d_{n+1} with all Smith divisors of d_{n+1} equal to ±1 (saturated images).

Integral cohomology of G = Q₈ × ℤ/2, from Hom_G(P, ℤ):

| n | Hⁿ(G; ℤ) |
|---|---|
| 1 | 0 |
| 2 | (ℤ/2)³ |
| 3 | (ℤ/2)² |
| 4 | ℤ/8 ⊕ (ℤ/2)³ |
| 5 | (ℤ/2)³ |
| 6 | (ℤ/2)⁶ |

Consequences:
* H⁴(G; ℚ/ℤ) = H⁵(G; ℤ) = (ℤ/2)³ — confirms the Künneth count cited as `Cited.PointedMorita.SpannedBy3`;
  with the proved independence of ω, x a³, y a³ (`QuaternionFourClass.pairing_matrix`) they span.
* H³(G; ℚ/ℤ) = H⁴(G; ℤ) = ℤ/8 ⊕ (ℤ/2)³ (order 64). The ℤ/8 (the Q₈ Euler class) restricts
  nontrivially to ⟨i⟩, so Ш³ (classes no abelian subgroup sees) is a proper subgroup; it contains
  (ℤ/2)³ (`QuaternionShaThree`). Its exact value needs the restrictions to the three maximal abelian
  subgroups (not computed).

Not in Lean. See OPEN.md (fusion lane) for the route to a checked certificate.
