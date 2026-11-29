# Pole denominators on projective and toric complements

How many powers of $p$ clear the denominators when we reduce a differential form of high pole order? For smooth projective hypersurfaces, this repository proves in Lean a uniform bound $p^{e_N(m)}$ for every pole order $m$. The paper proves the same bound on the torus complement of a nondegenerate Laurent polynomial; that part is only partly formalized.

- Paper: [`text/main.tex`](text/main.tex). The PDF is built by CI and published at <https://edgarcosta.org/controlled-reduction-lean/>.
- Lean: the library `PoleReduction`, pinned to Lean and mathlib 4.34.1.

## Status

- **Smooth projective hypersurfaces** (Theorem 4.3): proved in Lean for every $m\ge1$, with no restriction on $p$.
- **Toric, pole order $m\le N$**: proved in Lean. The cutoff $m\le N$ is a hypothesis of the theorem, and the primitive is zero.
- **Toric example $f=1-x$, $g=1$** (Example 8.2): proved in Lean for every $m\ge1$ over a field of characteristic zero, with primitive $\sum_{1\le j<m} 1/(j(1-x)^j)$.
- **Toric, all pole orders** (Theorem 6.3): proved on paper, not formalized. Section 9 of the paper lists the missing formal statements.
- **Common residue theorem** (Theorem 2.3): proved in Lean for any adapted cover on which its two local lemmas hold. The lemmas are proved for ordinary forms on the standard cover of projective space, so the theorem holds there with empty boundary. For forms logarithmic along a boundary, both lemmas are proved on a chart that is a principal open of affine space with the boundary equations among its coordinates. The theorem then holds on any adapted cover identified with such charts on the intersections meeting $D$. No such cover is constructed in Lean yet. A general smooth proper pair has no such charts; the toric application needs a principal-open refinement of the toric charts.

## The projective theorem

Let $W=W(k)$ for a perfect field $k$ of characteristic $p$, and let $F$ be its fraction field. Let $D$ be a smooth hypersurface in $\mathbf P^N_W$, with $N\ge1$, defined by a nonzero homogeneous polynomial of positive degree $d$. Put $U=\mathbf P^N_W\setminus D$. For $m\ge1$, set

$$
e_N(m)=\sum_{j\ge1}\min\left(N-1,\left\lfloor\frac{m-1}{p^j}\right\rfloor\right).
$$

For every integral top form $\omega$ of pole order at most $m$, there are an integral top form $\eta$ of pole order at most $N$ and a regular $(N-1)$-form $\xi$ on $U_F$ such that

$$
p^{e_N(m)}\omega_F=\eta_F+d\xi.
$$

The equality is between actual forms over $F$. The representative $\eta$ is integral. The theorem imposes no restriction on $p$ relative to $N$ or $d$. The Lean files write `n + 1` for $N$.

If $d\ge2$, $p\nmid d$ and $p>N$, multiplying by this same power clears all coordinates in the selected Griffiths basis, for every $m$. Thus the least clearing exponent $\varphi(m)$ is at most $e_N(m)$. The geometric and homogeneous-numerator versions appear in [GeometricPoleBounds](PoleReduction/Projective/GeometricPoleBounds.lean) and [InitialNumeratorPoleBound](PoleReduction/Projective/InitialNumeratorPoleBound.lean). The identification with coordinates is in [GriffithsCohomologyBasis](PoleReduction/Projective/GriffithsCohomologyBasis.lean).

For a quartic surface with $N=3$, $p=5$ and $m=16$, the bound gives $e_3(16)=2$ while $v_5(15!)=3$. The coordinate theorem gives two powers of 5 as a sufficient denominator allowance for that pole order. It does not assert that every quartic requires both.

## Theorem map

Numbers refer to [`text/main.tex`](text/main.tex). Each Lean declaration below is checked by `test/Endpoints.lean`.

| Statement | Paper | Lean declaration | Status |
|---|---|---|---|
| Valuation of at most $N-1$ distinct pole indices | proof of Theorem 2.3 | `Projective.padicValNat_prod_le_poleExponent` | Proved |
| Common local reduction | Lemma 2.1 | `Projective.ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue` | Proved for ordinary forms along one divisor |
| Common residue theorem, from its local lemmas | Theorem 2.3 | `Projective.CommonResidue.AdaptedCover.commonResidue` | Proved for an adapted cover, assuming Lemmas 2.1 and 2.2 on it |
| Common residue theorem with empty boundary | Theorem 2.3 | `Projective.CommonResidue.standardCover_commonResidue` | Proved on the standard cover of projective space |
| Logarithmic forms: injection into forms with poles along the boundary, and finite jets along $D$ | proof of Lemma 2.1 | `Projective.CommonResidue.logFormsEmbedding_injective`, `Projective.CommonResidue.LogFiniteJet.equiv_naturality` | Proved |
| Common local reduction and terminal function, logarithmic forms | Lemmas 2.1 and 2.2 | `Projective.CommonResidue.log_mixed_reduction`, `Projective.CommonResidue.log_terminal_regularity` | Proved on a principal open of affine space with the boundary equations among its coordinates |
| Common residue theorem from logarithmic charts | Theorem 2.3 | `Projective.CommonResidue.AdaptedCover.commonResidue_of_logChartModels` | Proved for an adapted cover identified with such charts on every intersection meeting $D$; no such cover is constructed yet |
| Projective all-pole representative | Theorem 4.3 | `Projective.Hypersurface.wittAllPoleBoundedRepresentative` | Proved |
| Projective inclusions and least clearing exponent | Theorem 4.3 | `Projective.DifferentialForms.wittAllPoleGeometricClearing`, `complementGeometricPoleSubmodule_all_poleExponent_clears`, `complementNumeratorPoleSubmodule_all_poleExponent_clears`, `complementGeometric_leastClearingExponent_le_all_poleExponent`, `complementNumerator_leastClearingExponent_le_all_poleExponent` | Proved |
| Projective Griffiths coordinates | Corollary 7.1 | `Projective.DifferentialForms.wittGriffithsCohomologyBasis`, `mem_wittGriffithsNumeratorLattice_iff_coordinates` | Proved, assuming $p>N$ and $p\nmid d$ |
| Local logarithmic differential and fixed-point evaluation | Lemma 6.1 | `Projective.DifferentialForms.exteriorDerivative_sum_logarithmicSlotPrimitive`, `Projective.ToricFixedPoint.atOrigin_eq_of_logarithmic_boundary` | Proved |
| Integral ambient coefficient, local step | Proposition 6.2 | `Projective.ToricFixedPoint.ambientCoefficient_integral_of_logarithmic_boundary` | Local step proved; the global ambient correction is open |
| Newton support | Section 8 | `Projective.Toric.supportedIn_raisePole` | Proved |
| Toric theorem for $m\le N$ | Section 8 | `Projective.Toric.smallPole_poleExponent_boundedRepresentative` | Proved |
| General toric all-pole theorem | Theorem 6.3 | none | Paper only |
| Toric coordinates | Corollary 7.2 | none | Paper only |
| Factorial comparison | Proposition 8.1 | `Projective.poleExponent_eq_factorial_iff`, `Projective.poleExponent_first_improvement` | Proved |
| Example $f=1-x$, $g=1$ | Example 8.2 | `Projective.DifferentialForms.toricLine_allPole_identity` | Proved |
| One controlled reduction step of [CHK] | Section 9 | `Projective.DifferentialForms.torus_dividedNumerator_reduction` | Proved |

[CHK] E. Costa, D. Harvey, and K. S. Kedlaya, *Zeta functions of nondegenerate hypersurfaces in toric varieties via controlled reduction in p-adic cohomology*, The Open Book Series 2 (2019), 221-238, <https://doi.org/10.2140/obs.2019.2.221>. The modules under `CHK/` formalize parts of its controlled reduction.

## How the projective proof fits together

| Step in the paper | What Lean constructs or proves |
|---|---|
| 1. Reduce locally | A logarithmic cocycle representing the input form, with a record of the strictly decreasing pole indices introduced during integration. [Čech descent](PoleReduction/Projective/WittStandardCechGlobalDescent.lean) |
| 2. Clear residues | At most $N-1$ distinct indices contribute to each residue, so $p^{e_N(m)}$ clears it. [Valuation bound](PoleReduction/Arithmetic/PoleDenominators.lean) and [integral residues](PoleReduction/Projective/WittStandardCechGlobalDescent.lean) |
| 3. Lift each residue | Integral logarithmic forms lift the scaled residues on the actual chart intersections. [Local lifts](PoleReduction/Projective/WittStandardIntersectionIntegralLift.lean) |
| 4. Correct the lifts | The ambient obstruction has an integral primitive. The remaining generic ambient class restricts to a boundary on the complement. [Integral exactness](PoleReduction/Projective/AmbientStandardCechIntegralExactness.lean), [closed lift](PoleReduction/Projective/WittStandardCechClosedIntegralLift.lean), [restriction](PoleReduction/Projective/AmbientStandardCechGenericRestrictionBoundary.lean) |
| 5. Recover global forms | Bounded descent produces $\eta$; the affine comparison gives one global $\xi$. [Bounded representative](PoleReduction/Projective/StandardCechBoundedRepresentative.lean), [primitive](PoleReduction/Projective/ComplementGenericActualPrimitive.lean), [theorem](PoleReduction/Projective/WittAllPolePrecision.lean) |

```mermaid
flowchart TD
    A["Local reduction and overlap descent"] --> R["Integral scaled residues"]
    V["Valuations of distinct pole indices"] --> R
    R --> L["Integral logarithmic lifts"]
    L --> C["Closed integral cocycle"]
    H["Ambient exactness and restriction"] --> C
    C --> G["Global integral form and generic primitive"]
    B["Bounded descent and affine comparison"] --> G
    G --> P["All-pole coordinate bound"]
    J["Griffiths basis and integral lattice"] --> P
```

## Scope

This is an upper bound. Optimality for each hypersurface and pole order is a different assertion. Proposition 8.1 compares $e_N(m)$ with $v_p((m-1)!)$: they agree exactly when $m\le Np$, and if $p>N$ they differ first at $m=Np+1$. The end-to-end Frobenius algorithm, its complexity, the precision of characteristic-polynomial recovery, and cyclic covers are outside this library.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean test/Endpoints.lean
lake env lean test/BoundaryCases.lean
```

`lake exe cache get` downloads mathlib's compiled files. The first `lake build` then compiles this library's 400 or so modules; on GitHub's standard runners that takes about 1 h 40 min. `test/Endpoints.lean` fails if any declaration in the theorem map depends on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`. `test/BoundaryCases.lean` checks the cases $N=1$ and $m=1$ and the quartic example above.

To compile the paper, run `latexmk -pdf main.tex` in `text/`.

## Library layout

`import PoleReduction` imports everything. Each part can also be imported on its own:

- `PoleReduction.Arithmetic`: the exponent $e_N(m)$ and the factorial comparison. It imports only mathlib.
- `PoleReduction.Projective`: the projective theorem and its inclusions.
- `PoleReduction.Griffiths`: the Griffiths coordinate corollary.
- `PoleReduction.Toric`: the toric results proved so far.
- `PoleReduction.CommonResidue`: the common residue theorem from its local lemmas, its empty-boundary case, and its logarithmic case on charts that are principal opens of affine space.

The proofs live in `Projective/` and `CHK/`. The Lean files write `n + 1` for $N$. The Lake configuration enables mathlib's standard linters; for new code, follow the [mathlib style guide](https://mathlib.org/contribute/style.html) and [naming conventions](https://mathlib.org/contribute/naming.html).
