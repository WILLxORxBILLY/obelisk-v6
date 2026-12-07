txt = open("cone_boundary_deficit.md", encoding="utf-8").read()
txt = txt.replace("2. κ(α) / α^(1/4) ≤ κ₄₅, with equality only when tan(half-angle) = √α is a positive integer. So 45° is the narrowest cone that reaches the maximum. It is also the only self-dual circular cone.",
 "2. κ(α) / α^(1/4) ≤ κ₄₅, with equality only when tan(half-angle) = √α is a positive integer. So, for the cubic lattice Z³, 45° is the narrowest cone that reaches the maximum. It is also the only self-dual circular cone. This peak is a property of the lattice (see \"Lattice dependence\").")
section = f"""
## Lattice dependence (decisive for Obelisk)

The peak at 45° is a property of the square (cubic) lattice, not of the cone. Replace each square layer by a hexagonal layer (points a(1, 0) + b(1/2, √3/2), layers at integer z). The same resonance argument, with the hexagonal dual lattice, predicts new peaks where tan(half-angle) = (√3/2)·k: 40.9°, 60°, 69.0°, and so on. Exact counts to T = 20,000 confirm it (kappa_hex_lattice.csv):

- 40.9° and 60°: normalized deficit 1.0002 and 1.0001 (predicted 1, the hexagonal maximum).
- 45°: 0.4385 of the maximum (predicted 0.4387 = 2^(−3/2) / (3/4)^(3/4)).
- 30°: 0.1926 (predicted 0.1925). On the square lattice, 30° has no deficit at all.
- Irrational slope (π/3): −0.005, which is zero within the fit noise.

![Normalized deficit for square and hexagonal layers](lattice_dependence.png)

Normalized T^(3/2) deficit against cone half-angle, for square layers (top) and hexagonal layers (bottom). Each panel is scaled so that its lattice's maximum is 1. Dots: predicted, rational slopes with nonzero deficit. Open circles: measured from exact counts. The dotted line marks 45°.

**Consequence for Obelisk.** "45° is special" is true only together with a choice of discrete structure: the cubic lattice. A hexagonal structure makes 40.9° and 60° special instead. A continuous Obelisk (no lattice) has no such effect. So, if Obelisk keeps this invariant, it must state its lattice. This is an owner decision.

General rule (both lattices, same derivation): the deficit is maximal exactly when the shortest dual-lattice vectors resonate, that is, when |w_min|² · α is a perfect square.

## Related known phenomenon

In two dimensions, the error terms for lattice points in dilated polygons are known to depend on the Diophantine properties of the side slopes (Skriganov, "On integer points in polygons", Annales de l'Institut Fourier, 1993). The cone result is a three-dimensional relative of this rational-versus-irrational-slope effect. No source found so far states the cone result itself.
"""
txt = txt.replace("\n## Mechanism", section + "\n## Mechanism", 1)
txt = txt.replace("- The literature check is incomplete.", "- The literature check is incomplete (one web search and one OpenAlex search).\n- The hexagonal formula was checked at 4 rational slopes and 1 irrational slope only.")
with open("cone_boundary_deficit.md", "w", encoding="utf-8") as fh: fh.write(txt)
print("report updated:", len(txt), "chars;", "Lattice dependence" in txt)
