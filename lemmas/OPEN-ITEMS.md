# Words only Will can define

Date: 6 Dec 2026. Source of the candidate meanings: `DEFINITIONS.md` in this folder (entry numbers in brackets). None is chosen here. Until Will picks one, no v6 lemma uses the word except as a labelled *reading*.

## 1. "Two fields" [63] — DEFINED (primitive 3)
- **Correction (6 Dec):** this entry wrongly called the two fields undefined. They are Will's
  primitive since v1 (14 Nov) and are defined in `Obelisk/Primitives.lean`: the interior domain
  `InInterior` and the exterior sites `IsExteriorSite`, meeting along the cone `Γ`. The interior is
  topological; the exterior may have emergent dynamics. What lives on the interior is deliberately
  left undefined (Will).
- **Open:** the lemmas in this folder do not yet use these definitions. Which literature structure
  (domain wall, SymTFT sandwich, ...) they correspond to is a *reading*, not a choice to be made here.

## 2. "Field boundary" [64] — DEFINED (primitive 2)
- **Correction (6 Dec):** the boundary is the 45° conical interface `Γ`, `r = 1 − h`
  (`OnLateralInterface` in `Obelisk/Primitives.lean`), where the two fields meet. The outer cylinder
  `r ≤ 1` is derived (`isCell_iff_inCellDomain`, `Obelisk/Geometry.lean`).
- Literature terms (boundary condition [39], domain wall [41, 46], sandwich boundaries [48]) are
  *readings* of it, not definitions.

## 3. "Interior" and "exterior" [65, 66] — DEFINED as domains (primitive 3)
- The interior domain and the exterior sites are defined in `Obelisk/Primitives.lean`.
- **Will's decision (recorded):** the interior *field* (what lives on the interior) is deliberately
  left undefined.
- "Exterior" in this repo is a project label: a claim that needs a ratio, Hamiltonian, port, reading or overlap. "CORE" means counting only. Both are local conventions, not literature terms.
- "Bulk" [50], the nearest standard word for interior, is itself used everywhere and defined in no source opened.

## 4. "Fermions" [55, 67]
- **Will's decision (recorded):** fermions are about the boundary, not the interior.
- **Three sourced meanings:**
  - (a) an object with twist θ = −1 in a braided category (DGNO §2.11.5; used in Lemmas 2 and 5);
  - (b) local fermionic degrees of freedom that need a spin structure (Gaiotto–Kapustin);
  - (c) a fermionic fusion 2-category: Z₂(ΩC) super-Tannakian (DHJF Def. 1.3).
- **Sources that put fermions at the boundary:**
  - Bhardwaj–Inamura–Tiwari: "symmetry TFTs for fermionic symmetries remain bosonic, while their symmetry boundaries are taken to be fermionic";
  - Gaiotto–Kulp: B_f is the Dirichlet boundary;
  - Zhao et al.: the "fermionic f charge" sits at a string end on the boundary.
- **Question:** which of (a)–(c) is meant at the boundary?

## 5. "Asymptotic"
Will (6 Dec): used figuratively, not as a technical term. Nothing to define; no lemma uses it.

## 6. "Swap" [standing instruction]
- **Will's v5 meaning:** two different writes on the same four depths, Pairing I (13,24) vs II (14,23), with equal endpoint totals. Not an exchange between cells and not a time step. Lemma 1 proves the difference is one 2×2 square; the identification is labelled an interpretation.
- **Separate, sourced meaning in v6:** the exchange (a,b) ↦ (b,a), an element of the orthogonal group O(ℤ/2 ⊕ ℤ/2, q) (Lemma 3), and BDSY's "permuting the two fields". This is not Will's v5 swap.
- **Question:** should "swap" be reserved for the v5 meaning, with the group element called "exchange"? That is v6's current wording.
