# Words only Will can define

Date: 6 Dec 2026. Source of the candidate meanings: `DEFINITIONS.md` in this folder (entry numbers in brackets). None is chosen here. Until Will picks one, no v6 lemma uses the word except as a labelled *reading*.

## 1. "Two fields" [63]
- **Used in v6:** nowhere in the Lean. Lemma titles that said "the fields meet" were rewritten to "Lagrangian subgroups".
- **Candidate meanings in the literature:**
  - (a) the two topological phases on either side of a domain wall (Kitaev–Kong [41]);
  - (b) the bulk symmetry TFT and the physical theory in the SymTFT sandwich (ZSM, FMT [48]);
  - (c) the two gauge fields b, c of the BF-type action (1/n)∫ b δc (BDSY §2, as quoted in the takeaways; not re-opened by me).
- **Question for Will:** which pair, if any, is "the two fields"?

## 2. "Field boundary" [64]
- **Candidate meanings:**
  - (a) a boundary condition of a TQFT [39]. No source gives a one-line definition; Kapustin–Saulina *argue* boundaries ↔ Lagrangian subgroups, Kitaev–Kong use module categories;
  - (b) a domain wall or interface between two phases [41, 46];
  - (c) the symmetry boundary or the physical boundary of the sandwich [48].
- **Question:** boundary of one field (a), or the place where two meet (b, c)?

## 3. "Interior" and "exterior" [65, 66]
- **Will's decision (recorded):** the interior field is deliberately left undefined.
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

## 5. "Asymptotic" [68]
**Candidate meanings:** five standard ones, four of them sourced.
- (a) **conformal boundary:** a boundary attached by conformal rescaling (Witten, AdS §2);
- (b) **boundary at infinity:** one point added at infinity, giving a sphere (Witten §2);
- (c) **null infinity I±:** light-like infinity of flat spacetime (Strominger §1);
- (d) **asymptotic symmetry group:** allowed gauge symmetries modulo trivial ones, acting at infinity (Strominger §2.10);
- (e) **asymptotic limit:** a limit as a parameter, such as system size, goes to infinity (unsourced).

**Caution:**
- (a)–(c) need a spacetime with a metric or conformal structure, so they would be EXTERIOR under the CORE rule.
- (d) and (e) can be stated without a metric, but (e) needs a parameter to send to infinity.

**Question:** asymptotic in what? A boundary at infinity, a symmetry at infinity, or a limit over size?

## 6. "Swap" [standing instruction]
- **Will's v5 meaning:** two different writes on the same four depths, Pairing I (13,24) vs II (14,23), with equal endpoint totals. Not an exchange between cells and not a time step. Lemma 1 proves the difference is one 2×2 square; the identification is labelled an interpretation.
- **Separate, sourced meaning in v6:** the exchange (a,b) ↦ (b,a), an element of the orthogonal group O(ℤ/2 ⊕ ℤ/2, q) (Lemma 3), and BDSY's "permuting the two fields". This is not Will's v5 swap.
- **Question:** should "swap" be reserved for the v5 meaning, with the group element called "exchange"? That is v6's current wording.
