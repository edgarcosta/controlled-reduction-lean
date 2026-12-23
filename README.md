# Pole denominators on projective and toric complements

How many powers of $p$ clear the denominators when we reduce a differential form of high pole order? For smooth projective hypersurfaces, this repository proves in Lean a uniform bound $p^{e_N(m)}$ for every pole order $m$. Lean also proves the bound on the torus complement of a face-nondegenerate Laurent polynomial, constructing the required smooth fan from its support.

- Paper: [`text/main.tex`](text/main.tex). The PDF is built by CI and published at <https://edgarcosta.org/controlled-reduction-lean/>.
- Lean: the library `PoleReduction`, pinned to Lean and mathlib 4.34.1.
- The [blueprint](https://edgarcosta.org/controlled-reduction-lean/blueprint/) gives the paper's statements, their Lean declarations, and the dependency graph.
  CI builds it from [the blueprint source](blueprint/src) and checks the declarations linked there.

## Status

- **Smooth projective hypersurfaces** (Theorem 4.3): proved in Lean for every $m\ge1$, with no restriction on $p$.
- **Toric, all pole orders** (Theorem 6.3): proved in Lean without a supplied fan. The coordinate corollary retains the paper's assumed rational basis and integral splittings.
- Lean proves the **common residue theorem** (Theorem 2.3) for relative strict simple normal crossings pairs using a finite adapted affine cover.
- For **Chapter 1 of the thesis**, Lean proves descent of divisibility and Lemma 1.7, along with the Dwork expansion, exact regrouping, and monomial-count bound of Lemma 1.10.
  It also proves Proposition 1.15 on the polynomial domain and Proposition 1.18 with its Hilbert count.
  The thesis column and polynomial theorems prove correctness conditional on supplied computation data and cited inputs.
  Newton identities with the Weil bounds on power sums recover the coefficients in Section 1.6.
  For $q=p$ and the supplied Hodge multiplicities, the relative precisions of every row of Tables 1.1-1.5 satisfy the recovery certificate.
  The $p=3$ rows of Tables 1.3-1.5 and the $p=5$ rows of Tables 1.4 and 1.5 are checked arithmetically only, since the Frobenius-column theorem requires $p>N$ and $p\nmid d$.
  Mazur's inequality is neither proved nor used.

- **Controlled reduction with missing coordinates** (Costa's thesis, Proposition 1.15 and Remark 1.16): proved on the polynomial domain, assuming `MacaulayCutoff k` and controlled smoothness of the residue equation. Every missing coordinate of the exponent `u` must vanish. The endpoints take a supplied polynomial numerator satisfying the coordinate-product identity. The reduction maps are chosen before `u` and the pole order.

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

Numbers refer to [the manuscript](text/main.tex).
`test/Endpoints.lean` checks a list of public results and their dependencies, and `test/BlueprintDecls.lean` checks every declaration linked in the blueprint.
Thesis numbers refer to Chapter 1 of [Costa's thesis](https://math.mit.edu/~edgarc/files/EdgarCosta-PhDthesis.pdf).

| Statement | Paper | Lean declaration | Status |
|---|---|---|---|
| Valuation of at most $N-1$ distinct pole indices | proof of Theorem 2.3 | [`Projective.padicValNat_prod_le_poleExponent`](PoleReduction/Arithmetic/PoleDenominators.lean) | Proved |
| Common local reduction | Lemma 2.1 | [`Projective.ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue`](PoleReduction/Projective/ActualMixedDenominatorResidue.lean) | Proved for ordinary forms along one divisor |
| Mixed denominators and terminal regularity | Lemmas 2.1 and 2.2 | [`Projective.CommonResidue.GeometricSNC.geometric_mixed_residue`](PoleReduction/DifferentialForms/CommonResidue/GeometricAdaptedCover.lean), [`Projective.CommonResidue.GeometricSNC.geometric_terminal`](PoleReduction/DifferentialForms/CommonResidue/GeometricAdaptedCover.lean) | Proved on the intersections of the finite adapted cover |
| Common residue theorem, from its local lemmas | Theorem 2.3 | [`Projective.CommonResidue.AdaptedCover.commonResidue`](PoleReduction/DifferentialForms/CommonResidue/Theorem.lean) | Proved for an adapted cover, assuming Lemmas 2.1 and 2.2 on it |
| Common residue theorem for relative strict simple normal crossings pairs | Theorem 2.3 | [`Projective.CommonResidue.GeometricSNC.geometric_common_integral_residue`](PoleReduction/DifferentialForms/CommonResidue/GeometricCommonResidue.lean) | Proved using a finite adapted affine cover |
| Common residue theorem with empty boundary | Theorem 2.3 | [`Projective.CommonResidue.standardCover_commonResidue`](PoleReduction/Projective/StandardCommonResidue.lean) | Proved on the standard cover of projective space |
| Logarithmic forms: injection into forms with poles along the boundary, and finite jets along $D$ | proof of Lemma 2.1 | [`Projective.CommonResidue.logFormsEmbedding_injective`](PoleReduction/DifferentialForms/CommonResidue/LogEmbedding.lean), [`Projective.CommonResidue.LogFiniteJet.equiv_naturality`](PoleReduction/DifferentialForms/CommonResidue/LogFiniteJet.lean) | Proved |
| Common local reduction and terminal function, logarithmic forms | Lemmas 2.1 and 2.2 | [`Projective.CommonResidue.log_mixed_reduction`](PoleReduction/DifferentialForms/CommonResidue/LogMixedReduction.lean), [`Projective.CommonResidue.log_terminal_regularity`](PoleReduction/DifferentialForms/CommonResidue/LogTerminalRegularity.lean) | Proved on a principal open of affine space with the boundary equations among its coordinates |
| Common residue theorem from logarithmic charts | Theorem 2.3 | [`Projective.CommonResidue.AdaptedCover.commonResidue_of_logChartModels`](PoleReduction/DifferentialForms/CommonResidue/TheoremLogCharts.lean) | Proved for an adapted cover identified with such charts on every intersection meeting $D$; the toric refinement supplies these models |
| Closed integral lift of the residues | Lemma 3.1 | [`Projective.CommonResidue.GeometricSNC.geometric_closed_integral_lift`](PoleReduction/DifferentialForms/CommonResidue/GeometricClosedIntegralLift.lean) | Assuming injectivity of ambient cohomology in degree $N+1$ under passage to the fraction field |
| Bounded gluing and a global primitive | Lemma 3.2 | [`Projective.CommonResidue.GeometricSNC.bounded_gluing`](PoleReduction/DifferentialForms/CommonResidue/GeometricBoundedGluing.lean) | For an affine generic complement, vanishing higher cohomology of the bounded rows on the ambient scheme, and an integral logarithmic cocycle representing the scaled class |
| Projective ambient cohomology and restriction | Lemma 4.1 | [`Projective.GeometricCohomology.paper_projective_ambient`](PoleReduction/DifferentialForms/PaperSheafEndpoints.lean) | Hyperplane powers generate the even groups over the Witt ring, the odd groups vanish, and middle-degree restriction to the generic complement vanishes for a smooth divisor of degree at least two |
| Projective bounded-row vanishing | Lemma 4.2 | [`Projective.GeometricCohomology.projective_bounded_row_vanishing`](PoleReduction/Projective/ProjectiveBoundedRowVanishing.lean) | Higher cohomology vanishes for the bounded rows, including the row of regular functions |
| Projective all-pole representative | Theorem 4.3 | [`Projective.Hypersurface.wittAllPoleBoundedRepresentative`](PoleReduction/Projective/WittAllPolePrecision.lean) | Proved |
| Projective inclusions and least clearing exponent | Theorem 4.3 | [`Projective.DifferentialForms.wittAllPoleGeometricClearing`](PoleReduction/Projective/WittAllPolePrecision.lean), [`complementGeometricPoleSubmodule_all_poleExponent_clears`](PoleReduction/Projective/GeometricPoleBounds.lean), [`complementNumeratorPoleSubmodule_all_poleExponent_clears`](PoleReduction/Projective/InitialNumeratorPoleBound.lean), [`complementGeometric_leastClearingExponent_le_all_poleExponent`](PoleReduction/Projective/GeometricPoleBounds.lean), [`complementNumerator_leastClearingExponent_le_all_poleExponent`](PoleReduction/Projective/InitialNumeratorPoleBound.lean) | Proved |
| Projective Griffiths coordinates | Corollary 7.1 | [`GriffithsLiftingFamily.cohomologyBasis`](PoleReduction/Projective/GriffithsCohomologyBasis.lean), [`GriffithsLiftingFamily.geometric_coordinates`](PoleReduction/Projective/GriffithsPrecision.lean) | Any monomials lifting graded residue bases give a basis for $p\nmid d$ and integral scaled coordinates for $p\ge N$ and $p\nmid d$ |
| Toric model and fixed section | Lemma 5.1 | [`Projective.GeometricCohomology.paper_toric_model`](PoleReduction/DifferentialForms/PaperSheafEndpoints.lean) | For unit vertex coefficients and face nondegeneracy over both geometric fibers, the closure is smooth and transverse to the boundary, and the fixed section avoids it |
| Integral toric sections and vanishing | Lemma 5.2 | [`Projective.GeometricCohomology.paper_toric_vanishing`](PoleReduction/DifferentialForms/PaperSheafEndpoints.lean) | For a polytope compatible with the fan, its lattice monomials give the global sections and higher cohomology vanishes |
| Toric pole twists and logarithmic forms | Corollary 5.3 | [`Projective.ToricChart.SmoothFan.paper_toric_sections`](PoleReduction/DifferentialForms/PaperSheafEndpoints.lean) | Multiplication by $f^i$ identifies the pole twist with the polytope line bundle, character differentials generate the log forms, and the bounded rows have vanishing higher cohomology |
| Local logarithmic differential and fixed-point evaluation | Lemma 6.1 | [`Projective.DifferentialForms.exteriorDerivative_sum_logarithmicSlotPrimitive`](PoleReduction/Toric/ToricLogarithmicDifferential.lean), [`Projective.ToricFixedPoint.atOrigin_eq_of_logarithmic_boundary`](PoleReduction/Toric/ToricLogarithmicDifferential.lean) | Proved |
| Integral ambient coefficient, local step | Proposition 6.2 | [`Projective.ToricFixedPoint.ambientCoefficient_integral_of_logarithmic_boundary`](PoleReduction/Toric/ToricAmbientCoefficient.lean) | Proved; used in the global toric ambient correction |
| Closed integral logarithmic representative | Proposition 6.2 | [`Projective.ToricChart.SmoothFan.effective_integral_log_representative`](PoleReduction/Toric/ToricLogRepresentative.lean) | Proved for the scaled class on the adapted toric cover |
| Newton support | Section 8 | [`Projective.Toric.supportedIn_raisePole`](PoleReduction/Toric/ToricSupport.lean) | Proved |
| Toric theorem for $m\le N$ | Section 8 | [`Projective.Toric.smallPole_poleExponent_boundedRepresentative`](PoleReduction/Toric/ToricSmallPole.lean) | Proved |
| Smooth fan existence | proof of Theorem 6.3 | [`Projective.ToricChart.FanConstruction.smoothFan_exists`](PoleReduction/Toric/SmoothFanExistence.lean), [construction](PoleReduction/Toric/FanConstruction/) | Proved for every nonzero Laurent polynomial |
| General toric all-pole theorem | Theorem 6.3 | [`Projective.Toric.toric_boundedRepresentative`](PoleReduction/Toric/ToricTheorem.lean) | Proved without a supplied fan |
| Toric coordinates | Corollary 7.2 | [`Projective.Toric.toric_coordinates`](PoleReduction/Toric/ToricTheorem.lean) | Proved for $p\ge N$, with the assumed rational basis and integral splittings |
| Factorial comparison | Proposition 8.1 | [`Projective.poleExponent_eq_factorial_iff`](PoleReduction/Arithmetic/PoleExponentFactorial.lean), [`Projective.poleExponent_first_improvement`](PoleReduction/Arithmetic/PoleExponentFactorial.lean) | Proved |
| Example $f=1-x$, $g=1$ | Example 8.2 | [`Projective.DifferentialForms.toricLine_allPole_identity`](PoleReduction/Toric/ToricLineExample.lean) | Proved |
| Precision function $\varphi(m)\le e_N(m)$ | Proposition 9.1 | [`GriffithsLiftingFamily.phi_le_poleExponent`](PoleReduction/Projective/GriffithsPrecision.lean), [`phi_eq_zero_of_le`](PoleReduction/Projective/GriffithsPrecision.lean), [`phi_le_log`](PoleReduction/Projective/GriffithsPrecision.lean), [`phi_le_log_sum`](PoleReduction/Projective/GriffithsPrecision.lean) | For each lifting family, $\varphi$ exists for $p\nmid d$ and satisfies the bounds for $p\ge N$ and $p\nmid d$ |
| Frobenius pole orders | Lemma 9.2 | [`Projective.poleExponent_prime_mul`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`poleExponent_prime_mul_le`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_succ`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_monotone`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean), [`frobeniusGap_ge_of_pow_le`](PoleReduction/Arithmetic/PoleExponentFrobenius.lean) | Proved; all but the first need $p>N$ |
| Descent of divisibility to the integers | thesis Chapter 1 | [`Projective.FrobeniusPrecision.int_pow_dvd_of_cast_dvd`](PoleReduction/Arithmetic/DivisibilityDescent.lean), [`Projective.DifferentialForms.witt_int_pow_dvd_of_cast_dvd`](PoleReduction/Projective/FrobeniusSummaryWitt.lean) | Proved, including the Witt-vector specialization |
| Dwork expansion and Lemma 1.10 | thesis Lemma 1.10 | [`Projective.DifferentialForms.expansion_dworkSeries`](PoleReduction/Projective/DworkFrobeniusSeries.lean), [`lemma110_regroup`](PoleReduction/Projective/DworkFrobeniusSeries.lean), [`dworkSeries_coefficient_truncation_phi`](PoleReduction/Projective/DworkFrobeniusSeries.lean), [`witt_dwork_column_precision_phi`](PoleReduction/Projective/DworkFrobeniusSeries.lean), [`lemma110_exponent_count_le`](PoleReduction/Projective/DworkFrobeniusCount.lean), [`lemma110_pow_support_count_le`](PoleReduction/Projective/DworkFrobeniusCount.lean), [`lemma110Numerator_support_count_le`](PoleReduction/Projective/DworkFrobeniusCount.lean) | Expansion and exact regrouping proved; precision uses the thesis cutoff with $\varphi$ for $p>N$ and $p\nmid d$; monomial count proved for separate pole-order numerators (see scope) |
| Controlled reduction | thesis Proposition 1.15 | [`Projective.DifferentialForms.witt_controlled_reduction_of_pos`](PoleReduction/DifferentialForms/ControlledProjectiveReduction.lean), [`controlledMatrix_affine`](PoleReduction/DifferentialForms/ControlledProjectiveReduction.lean) | Proved for reducing monomials with $v_i\ge1$ on $T$, assuming $d\ge1$ and `MacaulayCutoff` |
| Controlled reduction with zero coordinates allowed | Costa's thesis, Proposition 1.15 | [`Projective.DifferentialForms.Remark116.witt_controlled_polynomial_reduction`](PoleReduction/DifferentialForms/ControlledRemark116.lean) | Proved for positive degree on the polynomial domain, assuming `MacaulayCutoff k`, controlled smoothness of the residue equation, vanishing of all missing coordinates of `u`, and a supplied polynomial numerator |
| Recursive nondegenerate reduction | thesis Proposition 1.18 | [`Projective.DifferentialForms.recursiveReduction_class`](PoleReduction/DifferentialForms/RecursiveNondegenerateReduction.lean), [`recursiveReduction_matrix`](PoleReduction/DifferentialForms/RecursiveNondegenerateReduction.lean), [`witt_recursiveSplittings`](PoleReduction/DifferentialForms/RecursiveNondegenerateReduction.lean) | Proved, with integral quotient complements |
| Hilbert count for recursive reduction | thesis Proposition 1.18 | [`Projective.Koszul.witt_stride_quotient_free_finrank`](PoleReduction/Projective/IntegralQuotientComplements.lean), [`finrank_stride_quotientPieces`](PoleReduction/DifferentialForms/KoszulResidueDimensions.lean) | Proved |
| Factorial clearing and precision bound | thesis Lemma 1.7 | [`Projective.DifferentialForms.thesis_lemma_1_7`](PoleReduction/Projective/ThesisFactorialPrecision.lean) | Proved for smooth hypersurfaces with $p\nmid d$ |
| One Frobenius column | Theorem 9.3 and thesis Chapter 1 | [`Projective.DifferentialForms.controlled_dwork_carried`](PoleReduction/Projective/ThesisPublicEndpoints.lean), [`thesis_frobenius_column_phi`](PoleReduction/Projective/ThesisPublicEndpoints.lean) | Conditional correctness for supplied paths and coefficient and rounding certificates, with Dwork comparison, the thesis cutoff, $p>N$, and $p\nmid d$ |
| From columns to the zeta function | Theorem 9.4 and thesis Chapter 1 | [`Projective.DifferentialForms.thesis_frobenius_polynomial_phi`](PoleReduction/Projective/ThesisPublicEndpoints.lean) | Conditional correctness with the thesis cutoff, basis identification, polynomial comparison, bounds, functional equation, and a precision budget |
| Functional-equation sign from the columns | Section 9, remark after Theorem 9.4 | [`Section9.Sign.determinant_norm_and_sign`](PoleReduction/Algorithm/IntegerResidueDecoding.lean) | Proved, assuming the integral column factorization, the polynomial comparison, the signed leading coefficient, and the Hodge weight sum; one normalized digit per column recovers the sign for odd $p$, two for $p=2$ |
| Normalized recovery budgets | Section 9, after Theorem 9.4 | [`Section9.Budget.normalized_product_precision`](PoleReduction/Arithmetic/NormalizedRecoveryBudget.lean), [`normalized_budget_comparison`](PoleReduction/Arithmetic/NormalizedRecoveryBudget.lean) | Coefficient precision proved for integral columns with sorted weights and a common normalized precision; budget comparison proved for sorted Hodge-symmetric weights in rank at least two |
| Truncation indices and working precision in thesis Tables 1.1-1.3 | Proposition 9.5 | [`Projective.ThesisPrecisionTables.table11`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table12_p3`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table12_middle`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table12_large`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table13_p3_arithmetic`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table13_p5`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table13_middle`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table13_23_to_41`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean), [`table13_large`](PoleReduction/Arithmetic/ThesisPrecisionTables.lean) | The printed cutoffs satisfy the gap equalities and the factorial budget gives the working precision. The $p=3$ surface row is arithmetic only |
| Recovering the zeta polynomial from the thesis precisions | Thesis Section 1.6 and Tables 1.1-1.5 | [`Projective.FrobeniusPrecision.low_coeff_eq_of_powerSum_sq_le`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`powerSum_sq_le_of_roots`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`hodgeBudget_le`](PoleReduction/Arithmetic/FrobeniusNewtonPrecision.lean), [`Projective.DifferentialForms.witt_end_to_end_precision_newton`](PoleReduction/Projective/FrobeniusSummaryWitt.lean), [table recovery certificates](PoleReduction/Arithmetic/ThesisRecoveryTables.lean) | Given $Q=\det(1-tF')$ in $\mathbf Z[t]$, the Weil bounds on power sums, the signed functional equation, and the column precisions, the listed $r_m$ suffice for $q=p$ with the supplied Hodge multiplicities. Table 1.5 concerns the rank-four factor for smooth fibers of the quintic Dwork pencil. The $p=3$ rows of Tables 1.3-1.5 and the $p=5$ rows of Tables 1.4 and 1.5 are arithmetic only |
| Polynomial divisibility by the missing coordinate product | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.polynomial_domain_iff`](PoleReduction/DifferentialForms/ControlledPolynomialDomain.lean) | Proved over any commutative ring |
| A missing coordinate below the size of the coordinate set | Costa's thesis, Remark 1.16 | [`Projective.DifferentialForms.Remark116.missing_nonempty`](PoleReduction/DifferentialForms/ControlledPolynomialDomain.lean) | Proved when the degree of `v` is less than the size of `T` |
| The polynomial quotient as a linear map of the required degree | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.polynomial_seed`](PoleReduction/DifferentialForms/ControlledPolynomialDomain.lean) | Proved on the polynomial domain with the exact degree balance |
| The degree-one polynomial domain is zero | Costa's thesis, Remark 1.16 | [`Projective.DifferentialForms.Remark116.linear_degree_domain_zero`](PoleReduction/DifferentialForms/ControlledPolynomialDomain.lean) | Proved when `T` has more than one coordinate |
| The exact degree after subtracting the coordinate-product degree | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.exact_degree_balance`](PoleReduction/DifferentialForms/ControlledExactCutoff.lean) | Proved for degree at least two |
| An integral splitting at the exact quotient degree | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.witt_exact_controlledSplitting`](PoleReduction/DifferentialForms/ControlledExactCutoff.lean) | Proved for degree at least two, assuming `MacaulayCutoff k` and controlled smoothness of the residue equation |
| Affine reduction maps preserving the polynomial domain | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.affine_domain_maps`](PoleReduction/DifferentialForms/ControlledMissingCoordinates.lean) | Proved from a supplied splitting and linear seed map with the exact degree balance; missing coefficients vanish |
| Controlled reduction of numerator classes over a commutative ring | Costa's thesis, Proposition 1.15 and Remark 1.16 | [`Projective.DifferentialForms.Remark116.controlled_polynomial_reduction`](PoleReduction/DifferentialForms/ControlledRemark116.lean) | Proved for positive degree from a supplied splitting, exact seed map, and polynomial numerator, with the degree balance |
| Controlled reduction below the size of the coordinate set | Costa's thesis, Remark 1.16 | [`Projective.DifferentialForms.Remark116.witt_remark116`](PoleReduction/DifferentialForms/ControlledRemark116.lean) | Proved for positive degree less than the size of `T`, under the same polynomial-domain and residue hypotheses as `witt_controlled_polynomial_reduction` |
| One controlled reduction step of [CHK] | Section 10 | [`Projective.DifferentialForms.torus_dividedNumerator_reduction`](PoleReduction/Toric/TorusControlledPrecision.lean) | Proved |
| Projective algorithm returns a polynomial | thesis Chapter 1 | [`Projective.VerifiedAlgorithm.projectiveAlgorithm_complete`](PoleReduction/Algorithm/VerifiedProjectiveAlgorithm.lean) | Proved from `MacaulayCutoff` and `ProjectiveAlgorithmScope` |
| Projective algorithm recovers the determinant | thesis Chapter 1 | [`Projective.VerifiedAlgorithm.projectiveAlgorithm_correct`](PoleReduction/Algorithm/VerifiedProjectiveAlgorithm.lean) | Proved for a returned polynomial, with `ProjectiveFrobeniusComparison` and `ProjectiveIntegralWeilBound` |
| Projective algorithm gives the zeta function | thesis Chapter 1 | [`Projective.VerifiedAlgorithm.projectiveAlgorithm_zeta`](PoleReduction/Algorithm/VerifiedProjectiveAlgorithm.lean) | Proved with the determinant comparison, integral Weil bound, and cited zeta identification |
| Checked toric algorithm returns a polynomial | Sections 7, 9, and 10 | [`Projective.VerifiedAlgorithm.checkedToricAlgorithm_complete`](PoleReduction/Algorithm/VerifiedToricPolynomial.lean) | Proved with the Laurent and interior comparisons, Koszul exactness, and Macaulay vanishing |
| Checked toric algorithm recovers the interior determinant | Sections 7, 9, and 10 | [`Projective.VerifiedAlgorithm.checkedToricAlgorithm_correct`](PoleReduction/Algorithm/VerifiedToricPolynomial.lean) | Proved for a returned polynomial, with the Laurent and interior comparisons, integrality, coefficient bounds, and Frobenius iteration |
| Checked toric algorithm gives the compact zeta function | Section 10 | [`Projective.VerifiedAlgorithm.checkedToricAlgorithm_zeta`](PoleReduction/Algorithm/VerifiedToricAlgorithm.lean) | Proved for a returned polynomial, with the compact comparisons, Frobenius iteration, and smooth fan cohomology |
| Interior toric polynomial recovers the determinant | Sections 7 and 9 | [`Projective.VerifiedAlgorithm.interiorToricPolynomial_correct`](PoleReduction/Algorithm/VerifiedToricPolynomial.lean) | Proved with the rank check, Laurent and interior comparisons, integrality, coefficient bounds, and Frobenius iteration |
| Compact toric algorithm recovers the determinant | Sections 9 and 10 | [`Projective.VerifiedAlgorithm.toricAlgorithm_correct`](PoleReduction/Algorithm/VerifiedToricPolynomial.lean) | Proved with the rank check, filtered and compact comparisons, output contract, and Frobenius iteration |
| Compact toric algorithm gives the zeta function | Section 10 | [`Projective.VerifiedAlgorithm.toricAlgorithm_zeta`](PoleReduction/Algorithm/VerifiedToricAlgorithm.lean) | Proved with the rank check, compact comparisons, Frobenius iteration, and smooth fan cohomology |
| Compact toric input gives the polynomial and zeta function | Section 10 | [`Projective.VerifiedAlgorithm.toricAlgorithm_endToEnd`](PoleReduction/Algorithm/VerifiedToricAlgorithm.lean) | Proved with the compact comparisons, Frobenius iteration, smooth fan cohomology, Koszul exactness, and Macaulay vanishing |
| The smooth fan gives the inherited zeta factors | Section 10 | [`Projective.VerifiedAlgorithm.toricRemainingFactors_spec`](PoleReduction/Algorithm/ToricZetaFactors.lean) | Proved with `ToricOutputContract` and `ToricFanCohomology` |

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

The denominator exponent is an upper bound. Optimality for each hypersurface and pole order is a different assertion. Proposition 8.1 compares $e_N(m)$ with $v_p((m-1)!)$: they agree exactly when $m\le Np$, and if $p>N$ they differ first at $m=Np+1$.

For a homogeneous equation of positive degree with $T$-smooth reduction, thesis Proposition 1.15 uses Macaulay's cutoff and the projective degree constraint.
For a reducing monomial $x^v$ with $v_i\geq1$ on $T$, the reduction acts on the whole homogeneous piece of degree $N(d-1)$.
If $v_i=0$ for some $i\in T$, the polynomial domain consists of the $g$ divisible by the product of those $x_i$.
The corresponding $u_i$ must vanish, and the caller supplies a numerator $b$ satisfying $b\prod_{i\in T}x_i=x^{u+v}g$.

Lemma 1.10's exact regrouping identity and precision statement are proved. Assume the smooth projective hypersurface above, $p>N$, $p\nmid d$, and $m\ge1$. The precision endpoint accepts the thesis condition $r+\varphi(p(m+i))\le m-1+i$ for every $i\ge C$, where $C$ is the cutoff. Here $\varphi$ is the coordinate-clearing exponent of thesis Definition 1.6, formalized as `griffithsPhi`. Lemma 1.10's monomial-count bound is proved for monomial basis numerators at separate pole orders, before taking a common denominator. The index bound also covers coefficient reduction modulo $p^{C+m-1}$ mathematically; Lean does not construct the expression with reduced coefficients.

The final column and polynomial statements in [ThesisPublicEndpoints](PoleReduction/Projective/ThesisPublicEndpoints.lean) prove correctness for supplied computation data. These include carried paths, coefficient certificates, rounding certificates, basis identification, and computed polynomial congruences. The theorems do not construct that computation. Dwork's comparison theorem and the identification of the zeta polynomial remain cited inputs, as do Deligne's Weil bounds and functional equation. The thesis chooses its precisions by Newton identities and Mazur's inequality. Lean proves the Newton-identity recovery with the Weil bounds on power sums, in `witt_end_to_end_precision_newton`, and checks every row of Tables 1.1-1.5. Mazur's inequality is neither proved nor used. Complexity and cyclic covers are also outside this library.

The toric theorem assumes face nondegeneracy, unit vertex coefficients, and that integers prime to $p$ are units in $R$. It allows any domain $R$ with a characteristic-zero fraction field and assumes $f\ne0$, without requiring a full-dimensional Newton polytope. It constructs the smooth fan. The coordinate corollary also assumes $p\ge N$ and `IntegralToricBasis`, which supplies the paper's rational cohomology basis and integral splittings.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean test/Endpoints.lean
lake env lean test/BoundaryCases.lean
lake env lean test/BlueprintDecls.lean
```

`lake exe cache get` downloads mathlib's compiled files.
The first `lake build` then compiles this library's 475 or so modules; on GitHub's standard runners that takes about 1 h 40 min.
`test/Endpoints.lean` checks its own list of declarations for unexpected axioms and tests applications to a supplied Griffiths lifting family.
`test/BlueprintDecls.lean` reads the blueprint's `\lean{...}` links and checks that each declaration exists and depends only on `propext`, `Classical.choice`, and `Quot.sound`.
`test/BoundaryCases.lean` checks the cases $N=1$ and $m=1$ and the quartic example above.

To compile the paper, run `latexmk -pdf main.tex` in `text/`.

## Library layout

`import PoleReduction` imports everything. Each part can also be imported on its own:

- `PoleReduction.Arithmetic`: the exponent $e_N(m)$, the factorial comparison, the precision arithmetic for the Frobenius matrix, and divisibility descent. It imports only mathlib.
- `PoleReduction.Projective`: the projective theorem and its inclusions.
- `PoleReduction.Griffiths`: the Griffiths coordinate corollary and the precision of the Frobenius matrix.
- `PoleReduction.Toric`: the toric pole theorem, fan construction, and coordinate corollary.
- `PoleReduction.CommonResidue`: the common residue theorem for relative strict simple normal crossings pairs with the closed integral lift and bounded gluing (Lemmas 3.1 and 3.2), the theorem from its local lemmas on an adapted cover, its empty-boundary case, and its logarithmic case on charts that are principal opens of affine space.

The proofs live in four directories under `PoleReduction/`:

- `Arithmetic/`: the exponent and its valuation bounds.
- `DifferentialForms/`: forms, residues, Čech complexes, and reduction lemmas used by more than one of the results above. `DifferentialForms/CommonResidue/` holds the common residue theorem, adapted covers, and logarithmic forms.
- `Projective/`: the projective theorem, the Griffiths coordinates, and the standard cover of projective space as an adapted cover.
- `Toric/`: the toric theorem, its smooth fan construction, and the integral chart and descent arguments.

The Lean files write `n + 1` for $N$. The Lake configuration enables mathlib's standard linters; for new code, follow the [mathlib style guide](https://mathlib.org/contribute/style.html) and [naming conventions](https://mathlib.org/contribute/naming.html).
