# Why only constants are safe on every equal-half grid

**Proved in Lean for rational pair patterns.** On the native sealed equal-half cone with n≥2 depth bins, a lifted pair pattern has zero first hidden derivative exactly when it is constant. Its hidden rank is n(n+1)/2−1. The proof below specializes the survey’s square-face argument to the native weights. The [Lean theorem](../../Obelisk/Bridges/EqualHalfGrid.lean) proves constancy from the native heat-row equalities by canceling the mixed differences. The real-valued square-face proof below gives the same kernel and, by rank-nullity, the stated rank. [Survey derivation at 48e62f5](https://github.com/WILLxORxBILLY/obelisk-v5/blob/48e62f5/reviews/research-frontiers/folding-dual-proof.md) · [Exact native-row checks](face_check.py)

**From heat to a signed graph.** Label the unordered addresses (i,j) with 0≤i≤j<n, qᵢ=1/(2i+1), and σᵢⱼ=(−1)ⁱ⁺ʲ. Equality of the two heat derivatives on each pair characterizes a safe drive. Multiply their difference (exterior minus mirrored interior) by σᵢⱼ/(qᵢqⱼ), with an extra factor 1/2 on the split diagonal. The resulting matrix is L=EWEᵀ, where E is the incidence matrix and W gives the following signed edge weights from each lower-index endpoint.

| Present edge from (i,j) | Weight |
|---|---:|
| To (i,j+1) | −σᵢⱼ/qᵢ |
| To (i+1,j) | σᵢⱼ/qⱼ |

Indeed the forward native off-diagonal coefficients are +qⱼ and −qᵢ, respectively. The Laplacian puts the negative of the listed weight in each neighbor column. Parity reverses on a backward step. A missing step contributes zero flux, and the diagonal coefficient makes every row sum zero. At (k,k) the two possible neighbor coefficients in the physical difference are +2qₖ each. Division by 2qₖ² gives +1/qₖ for each present neighbor, including the single one at the tip and at the rim. Every row multiplier is nonzero.

**From vertex potentials to square currents.** The triangular staircase graph is connected. Its bounded faces are the whole squares based at (i,j), 0≤i<j≤n−2. Give them consistent boundary orientations and collect their incidence vectors as columns of Z. They form a basis of the divergence-free currents: each is divergence-free, a combination with zero edge current has equal coefficients across shared edges and zero at the exterior, and there are |edges|−|vertices|+1=(n−1)(n−2)/2 faces. Thus if Lf=0 the current WEᵀf equals Zc for a unique face vector c. Potential gradients have zero circulation, giving ZᵀW⁻¹Zc=0. Edges bounding no face carry zero current here as well.

**The sign which fixes the kernel.** Multiply each face row of ZᵀW⁻¹Z by its checkerboard sign σᵢⱼ to form K. Put tᵢ=qᵢ₊₁−qᵢ. The four reciprocal edge weights sum, after that multiplication, to tᵢ−tⱼ. The original matrix is symmetric and neighboring faces have opposite parity, so the off-diagonal entries of K cancel in the real quadratic form:

    cᵀKc = Σ_{i<j≤n−2} (tᵢ−tⱼ)cᵢⱼ².

Here tᵢ=−2/[(2i+1)(2i+3)] strictly increases. Every displayed coefficient is strictly negative. Hence Kc=0 forces c=0. Since W is invertible, the potential has zero edge differences and is constant. Conversely a constant has zero heat derivative. At n=2 the graph is a three-vertex path and divergence-free current already vanishes; at n=3 the sole face coefficient is −8/15. The gate reconstructs the vertex rows from the actual host and the reciprocal matrix from oriented cycles, in exact rationals at every size 2 through 12. A fresh reviewer derived the identity independently from the heat rows and examined the reflecting ends and both small cases.

The integrated-area diagonal has different partner volumes and the row rescaling used here does not cover it. In the smooth limit on the stated sealed Neumann domain, every admissible profile of distance from A has zero initial hidden motion, with the outer wall fixing its values for squared distances 1 through 2. A sampled profile can therefore have nonzero hidden motion at every finite size while its hidden energy tends to zero. [Smooth limit](continuum.md)
