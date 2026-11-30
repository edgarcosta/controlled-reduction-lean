# Pole denominators on projective and toric complements

How many powers of $p$ clear the denominators when we reduce a differential form of high pole order? For smooth projective hypersurfaces, this repository proves in Lean a uniform bound $p^{e_N(m)}$ for every pole order $m$. The paper proves the same bound on the torus complement of a nondegenerate Laurent polynomial; that part is only partly formalized.

- Paper: [`text/main.tex`](text/main.tex). The PDF is built by CI and published at <https://edgarcosta.org/controlled-reduction-lean/>.
- Lean: the library `PoleReduction`, pinned to Lean and mathlib 4.34.1.

## Status

- **Smooth projective hypersurfaces** (Theorem 4.3): proved in Lean for every $m\ge1$, with no restriction on $p$.
- **Toric, pole order $m\le N$**: proved in Lean. The cutoff $m\le N$ is a hypothesis of the theorem, and the primitive is zero.
- **Toric example $f=1-x$, $g=1$** (Example 8.2): proved in Lean for every $m\ge1$ over a field of characteristic zero, with primitive $\sum_{1\le j<m} 1/(j(1-x)^j)$.
- **Toric, all pole orders** (Theorem 6.3): proved on paper, not formalized. Section 10 of the paper lists the missing formal statements.
- **Common residue theorem** (Theorem 2.3): proved in Lean for any adapted cover on which its two local lemmas hold. The lemmas are proved for ordinary forms on the standard cover of projective space, so the theorem holds there with empty boundary. For forms logarithmic along a boundary, both lemmas are proved on a chart that is a principal open of affine space with the boundary equations among its coordinates. The theorem then holds on any adapted cover identified with such charts on the intersections meeting $D$. No such cover is constructed in Lean yet. A general smooth proper pair has no such charts; the toric application needs a principal-open refinement of the toric charts.
- **Precision of the Frobenius matrix** (Section 9): for a prime $p>N$, the projective bound says how many $p$-adic digits suffice for each column of the Frobenius matrix in the algorithm of [Costa's thesis](https://math.mit.edu/~edgarc/files/EdgarCosta-PhDthesis.pdf), Chapter 1. The precision is then carried through the product of Frobenius conjugates to the zeta function. Proved in Lean with the Frobenius expansion and its regrouping, the integral reduction maps, the identification of $Q(t)$ with the characteristic polynomial of the Frobenius product, the Weil bounds, the functional equation, and the descent of divisibility from $W(\mathbf F_q)$ to $\mathbf Z$ as hypotheses. Every row of the thesis's Tables 1.1-1.3 with $p>N$ is checked. The recovery of the zeta function in the thesis's Section 1.6 is also proved. Newton identities and the Weil bounds on power sums fix the low coefficients from their residues. The relative precisions of every row of Tables 1.1-1.5 satisfy the recovery certificate. The $p=3$ rows of Tables 1.3-1.5 are checked arithmetically only; the Frobenius-column theorem requires $p>N$. Mazur's inequality is neither proved nor used.
- **Ring-operation counts for supplied reduction paths**: proved over a commutative ring for dense matrix evaluation and application. One-step counts identify the existing controlled and recursive reduction maps in supplied bases. The recursive batch theorem bounds compositions of those maps when $d,K\ge1$ and $m\le N$. Here $N=n+1$ is the ambient dimension, and $K$ is the truncation length. Choosing valid Dwork reduction paths and preparing their coefficients remain outside the count.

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

If $p\nmid d$ and $p\ge N$, multiplying by this same power clears all coordinates in the selected Griffiths basis, for every $m$. Thus the least clearing exponent $\varphi(m)$ is at most $e_N(m)$. The geometric and homogeneous-numerator versions appear in [GeometricPoleBounds](PoleReduction/Projective/GeometricPoleBounds.lean) and [InitialNumeratorPoleBound](PoleReduction/Projective/InitialNumeratorPoleBound.lean). The identification with coordinates is in [GriffithsCohomologyBasis](PoleReduction/Projective/GriffithsCohomologyBasis.lean), and the bound on $\varphi$ in [GriffithsPrecision](PoleReduction/Projective/GriffithsPrecision.lean).

For a quartic surface with $N=3$, $p=5$ and $m=16$, the bound gives $e_3(16)=2$ while $v_5(15!)=3$. The coordinate theorem gives two powers of 5 as a sufficient denominator allowance for that pole order. It does not assert that every quartic requires both.

## Theorem map

Numbers refer to [`text/main.tex`](text/main.tex). Each Lean declaration below is checked by `test/Endpoints.lean`.

| Statement | Paper | Lean declaration | Status |
|---|---|---|---|
| Valuation of at most $N-1$ distinct pole indices | proof of Theorem 2.3 | [`Projective.padicValNat_prod_le_poleExponent`](PoleReduction/Arithmetic/PoleDenominators.lean) | Proved |
| Common local reduction | Lemma 2.1 | [`Projective.ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue`](PoleReduction/Projective/ActualMixedDenominatorResidue.lean) | Proved for ordinary forms along one divisor |
| Common residue theorem, from its local lemmas | Theorem 2.3 | [`Projective.CommonResidue.AdaptedCover.commonResidue`](PoleReduction/DifferentialForms/CommonResidue/Theorem.lean) | Proved for an adapted cover, assuming Lemmas 2.1 and 2.2 on it |
| Common residue theorem with empty boundary | Theorem 2.3 | [`Projective.CommonResidue.standardCover_commonResidue`](PoleReduction/Projective/StandardCommonResidue.lean) | Proved on the standard cover of projective space |
| Logarithmic forms: injection into forms with poles along the boundary, and finite jets along $D$ | proof of Lemma 2.1 | [`Projective.CommonResidue.logFormsEmbedding_injective`](PoleReduction/DifferentialForms/CommonResidue/LogEmbedding.lean), [`Projective.CommonResidue.LogFiniteJet.equiv_naturality`](PoleReduction/DifferentialForms/CommonResidue/LogFiniteJet.lean) | Proved |
| Common local reduction and terminal function, logarithmic forms | Lemmas 2.1 and 2.2 | [`Projective.CommonResidue.log_mixed_reduction`](PoleReduction/DifferentialForms/CommonResidue/LogMixedReduction.lean), [`Projective.CommonResidue.log_terminal_regularity`](PoleReduction/DifferentialForms/CommonResidue/LogTerminalRegularity.lean) | Proved on a principal open of affine space with the boundary equations among its coordinates |
| Common residue theorem from logarithmic charts | Theorem 2.3 | [`Projective.CommonResidue.AdaptedCover.commonResidue_of_logChartModels`](PoleReduction/DifferentialForms/CommonResidue/TheoremLogCharts.lean) | Proved for an adapted cover identified with such charts on every intersection meeting $D$; no such cover is constructed yet |
| Projective all-pole representative | Theorem 4.3 | [`Projective.Hypersurface.wittAllPoleBoundedRepresentative`](PoleReduction/Projective/WittAllPolePrecision.lean) | Proved |
| Projective inclusions and least clearing exponent | Theorem 4.3 | [`Projective.DifferentialForms.wittAllPoleGeometricClearing`](PoleReduction/Projective/WittAllPolePrecision.lean), [`complementGeometricPoleSubmodule_all_poleExponent_clears`](PoleReduction/Projective/GeometricPoleBounds.lean), [`complementNumeratorPoleSubmodule_all_poleExponent_clears`](PoleReduction/Projective/InitialNumeratorPoleBound.lean), [`complementGeometric_leastClearingExponent_le_all_poleExponent`](PoleReduction/Projective/GeometricPoleBounds.lean), [`complementNumerator_leastClearingExponent_le_all_poleExponent`](PoleReduction/Projective/InitialNumeratorPoleBound.lean) | Proved |
| Projective Griffiths coordinates | Corollary 7.1 | [`Projective.DifferentialForms.wittGriffithsCohomologyBasis`](PoleReduction/Projective/GriffithsCohomologyBasis.lean), [`mem_wittGriffithsNumeratorLattice_iff_coordinates`](PoleReduction/Projective/GriffithsCohomologyBasis.lean) | Proved, assuming $p>N$ and $p\nmid d$ |
| Local logarithmic differential and fixed-point evaluation | Lemma 6.1 | [`Projective.DifferentialForms.exteriorDerivative_sum_logarithmicSlotPrimitive`](PoleReduction/Toric/ToricLogarithmicDifferential.lean), [`Projective.ToricFixedPoint.atOrigin_eq_of_logarithmic_boundary`](PoleReduction/Toric/ToricLogarithmicDifferential.lean) | Proved |
| Integral ambient coefficient, local step | Proposition 6.2 | [`Projective.ToricFixedPoint.ambientCoefficient_integral_of_logarithmic_boundary`](PoleReduction/Toric/ToricAmbientCoefficient.lean) | Local step proved; the global ambient correction is open |
| Newton support | Section 8 | [`Projective.Toric.supportedIn_raisePole`](PoleReduction/Toric/ToricSupport.lean) | Proved |
| Toric theorem for $m\le N$ | Section 8 | [`Projective.Toric.smallPole_poleExponent_boundedRepresentative`](PoleReduction/Toric/ToricSmallPole.lean) | Proved |
| General toric all-pole theorem | Theorem 6.3 | none | Paper only |
| Toric coordinates | Corollary 7.2 | none | Paper only |
| Factorial comparison | Proposition 8.1 | [`Projective.poleExponent_eq_factorial_iff`](PoleReduction/Arithmetic/PoleExponentFactorial.lean), [`Projective.poleExponent_first_improvement`](PoleReduction/Arithmetic/PoleExponentFactorial.lean) | Proved |
| Example $f=1-x$, $g=1$ | Example 8.2 | [`Projective.DifferentialForms.toricLine_allPole_identity`](PoleReduction/Toric/ToricLineExample.lean) | Proved |
| Precision function $\varphi(m)\le e_N(m)$ | Proposition 9.1 | [`Projective.DifferentialForms.griffithsPhi_le_poleExponent`](PoleReduction/Projective/GriffithsPrecision.lean), [`griffithsPhi_eq_zero_of_le`](PoleReduction/Projective/GriffithsPrecision.lean), [`griffithsPhi_le_log`](PoleReduction/Projective/GriffithsPrecision.lean), [`griffithsPhi_le_log_sum`](PoleReduction/Projective/GriffithsPrecision.lean) | Proved for $p\ge N$, assuming $p\nmid d$ |
| Frobenius pole orders | Lemma 9.2 | [`Projective.poleExponent_prime_mul`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`poleExponent_prime_mul_le`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_succ`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_monotone`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_ge_of_pow_le`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean) | Proved; all but the first need $p>N$ |
| One Frobenius column | Theorem 9.3 | [`Projective.FrobeniusColumn.normalizedColumn_divisible`](PoleReduction/DifferentialForms/FrobeniusColumnPrecision.lean), [`truncation`](PoleReduction/DifferentialForms/FrobeniusColumnPrecision.lean), [`coefficient_truncation`](PoleReduction/DifferentialForms/FrobeniusColumnPrecision.lean), [`working_precision_of_reduction`](PoleReduction/DifferentialForms/FrobeniusColumnPrecision.lean), [`column_precision`](PoleReduction/DifferentialForms/FrobeniusColumnPrecision.lean), [`Projective.DifferentialForms.witt_column_precision`](PoleReduction/Projective/FrobeniusColumnWitt.lean) | Proved for $p>N$, assuming the Frobenius expansion, the integral reduction maps, and the regrouping identity |
| From columns to the zeta function | Theorem 9.4 | [`Projective.FrobeniusSummary.end_to_end_precision`](PoleReduction/DifferentialForms/FrobeniusPrecisionSummary.lean), [`Projective.FrobeniusPrecision.frobeniusProduct_column_precision`](PoleReduction/Arithmetic/FrobeniusProductPrecision.lean), [`charpolyRev_coeff_congr_weighted`](PoleReduction/Arithmetic/FrobeniusProductPrecision.lean) | Proved, assuming $Q=\det(1-tF')$ in $\mathbf Z[t]$, the Weil bounds, the functional equation with its sign, and the descent of divisibility from $W(\mathbf F_q)$ to $\mathbf Z$ |
| Thesis Tables 1.1-1.3 | Proposition 9.5 | [`Projective.ThesisPrecisionTables`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean) | Proved for every row with $p>N$; the row $p=3$ of Table 1.3 is checked arithmetically only |
| Recovering the zeta function from the precisions of Tables 1.1-1.5 | Costa's thesis, Section 1.6 | [`Projective.FrobeniusPrecision.low_coeff_eq_of_powerSum_sq_le`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`powerSum_sq_le_of_roots`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`hodgeBudget_le`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`Projective.DifferentialForms.witt_end_to_end_precision_newton`](PoleReduction/Projective/FrobeniusSummaryWitt.lean), [`Projective.ThesisPrecisionTables.table13_recovery_large`](PoleReduction/Arithmetic/ThesisRecoveryTables.lean) and the other `*_recovery_*` theorems | Proved, assuming $Q=\det(1-tF')$ in $\mathbf Z[t]$, the Weil bounds on power sums, and the functional equation with its sign; every row of Tables 1.1-1.5 satisfies the recovery certificate. The $p=3$ rows of Tables 1.3-1.5 are arithmetic checks only, since the Frobenius-column theorem requires $p>N$ |
| Dense matrix-vector multiplication | Costa's thesis, Section 1.5 | [`Projective.OperationCount.matVec_cost`](PoleReduction/Arithmetic/CountedRing.lean) | Proved over a commutative ring; exactly $2rc$ ring operations for a supplied $r$ by $c$ matrix |
| Polynomial-matrix evaluation and application | Costa's thesis, Section 1.5 | [`Projective.OperationCount.polynomialStep_cost`](PoleReduction/Arithmetic/CountedRing.lean) | Proved over a commutative ring; exactly $2(t+1)s^2$ operations for $t$ supplied coefficient matrices of size $s$ |
| Affine-matrix evaluation and application | Costa's thesis, Section 1.5 | [`Projective.OperationCount.affineStep_cost`](PoleReduction/Arithmetic/CountedRing.lean) | Proved over a commutative ring; exactly $4s^2$ operations for two supplied matrices of size $s$ |
| Controlled reduction in coordinates | Costa's thesis, Section 1.5 | [`Projective.OperationCount.counted_controlled_step`](PoleReduction/DifferentialForms/ControlledReductionCost.lean) | Proved for a supplied splitting, basis, and shift satisfying the degree conditions; the counted value is the controlled map in that basis |
| Controlled-step count from the basis dimension | Costa's thesis, Section 1.5 | [`Projective.OperationCount.counted_controlled_step_cost`](PoleReduction/DifferentialForms/ControlledReductionCost.lean) | Proved over a nontrivial commutative ring for $d>0$, with a supplied splitting, basis, and shift satisfying the degree conditions; exactly $4\binom{Nd}{N}^2$ operations, where $N=n+1$ |
| Recursive reduction in coordinates | Costa's thesis, Section 1.5 | [`Projective.OperationCount.counted_recursive_step`](PoleReduction/DifferentialForms/RecursiveReductionCost.lean) | Proved for supplied recursive splittings, a basis of size $s$, and a shift of degree $d$; one coefficient array works for every line parameter and input, at cost $2(L+3)s^2$ |
| Counted recursive reduction over Witt vectors | Costa's thesis, Section 1.5 | [`Projective.OperationCount.witt_counted_recursive_model`](PoleReduction/DifferentialForms/RecursiveReductionCost.lean) | Proved for homogeneous $f$ of degree $d>0$, residue degree $r<d$, and coordinate powers in the residue logarithmic-Jacobian ideal; constructs splittings and a basis of size $d^{n+1}$, with their construction uncounted |
| Factorial normalization along a supplied path | Costa's thesis, Section 1.5 | [`Projective.OperationCount.run_factorial_class`](PoleReduction/DifferentialForms/ReductionPathCost.lean) | Proved conditionally on a supplied one-step class equation and a path shorter than the supplied initial index; no de Rham class identification is supplied |
| Polynomial-matrix batch bound | Costa's thesis, Section 1.5 | [`Projective.OperationCount.nondegenerate_reduction_phase_bound`](PoleReduction/DifferentialForms/ReductionPathCost.lean) | Proved for $d,K\ge1$ and $m\le n+1$, with supplied matrices of size $d^{n+1}$; identification with reduction maps is not asserted |
| Affine-matrix batch bound | Costa's thesis, Section 1.5 | [`Projective.OperationCount.controlled_reduction_phase_bound`](PoleReduction/DifferentialForms/ReductionPathCost.lean) | Proved for $d,K\ge1$ and $m\le n+1$, with supplied matrices of size $\binom{(n+1)d}{n+1}$; their identification with controlled maps is not proved for these batches |
| Counted compositions of recursive reduction maps | Costa's thesis, Section 1.5 | [`Projective.OperationCount.nondegenerate_batch_model`](PoleReduction/DifferentialForms/ReductionPathCost.lean) | Proved for $d,K\ge1$ and $m\le n+1$, with supplied splittings, a basis of size $d^{n+1}$, degree-$d$ shifts, and affine parameters; validity as Dwork reduction paths is not proved |
| One controlled reduction step of [CHK] | Section 10 | [`Projective.DifferentialForms.torus_dividedNumerator_reduction`](PoleReduction/Toric/TorusControlledPrecision.lean) | Proved |

[CHK] E. Costa, D. Harvey, and K. S. Kedlaya, *Zeta functions of nondegenerate hypersurfaces in toric varieties via controlled reduction in p-adic cohomology*, The Open Book Series 2 (2019), 221-238, <https://doi.org/10.2140/obs.2019.2.221>. The row above and [ControlledRow](PoleReduction/DifferentialForms/ControlledRow.lean) formalize parts of its controlled reduction.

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

This is an upper bound. Optimality for each hypersurface and pole order is a different assertion. Proposition 8.1 compares $e_N(m)$ with $v_p((m-1)!)$: they agree exactly when $m\le Np$, and if $p>N$ they differ first at $m=Np+1$. Section 9 proves precision statements for the Frobenius matrix, with the Frobenius expansion and the geometric inputs as hypotheses. Constructing Frobenius, the cost of preparing reduction data, bit complexity, Mazur's inequality, and cyclic covers are outside this library.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean test/Endpoints.lean
lake env lean test/BoundaryCases.lean
```

`lake exe cache get` downloads mathlib's compiled files. The first `lake build` then compiles this library's 475 or so modules; on GitHub's standard runners that takes about 1 h 40 min. `test/Endpoints.lean` fails if any declaration in the theorem map depends on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`. `test/BoundaryCases.lean` checks the cases $N=1$ and $m=1$ and the quartic example above.

To compile the paper, run `latexmk -pdf main.tex` in `text/`.

## Library layout

`import PoleReduction` imports everything. Each part can also be imported on its own:

- `PoleReduction.Arithmetic`: the exponent $e_N(m)$, the factorial comparison, the precision arithmetic for the Frobenius matrix, and the thesis table checks. It imports only mathlib.
- `PoleReduction.Projective`: the projective theorem and its inclusions.
- `PoleReduction.Griffiths`: the Griffiths coordinate corollary and the precision of the Frobenius matrix.
- `PoleReduction.Toric`: the toric results proved so far.
- `PoleReduction.CommonResidue`: the common residue theorem from its local lemmas, its empty-boundary case, and its logarithmic case on charts that are principal opens of affine space.

The proofs live in four directories under `PoleReduction/`:

- `Arithmetic/`: the exponent and its valuation bounds.
- `DifferentialForms/`: forms, residues, Čech complexes, and reduction lemmas used by more than one of the results above. `DifferentialForms/CommonResidue/` holds the common residue theorem, adapted covers, and logarithmic forms.
- `Projective/`: the projective theorem, the Griffiths coordinates, and the standard cover of projective space as an adapted cover.
- `Toric/`: the toric constructions and special cases, with their hypotheses.

The Lean files write `n + 1` for $N$. The Lake configuration enables mathlib's standard linters; for new code, follow the [mathlib style guide](https://mathlib.org/contribute/style.html) and [naming conventions](https://mathlib.org/contribute/naming.html).
