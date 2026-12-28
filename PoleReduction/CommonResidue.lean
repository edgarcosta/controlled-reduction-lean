import PoleReduction.DifferentialForms.CommonResidue.ClosedIntegralLift
import PoleReduction.DifferentialForms.CommonResidue.GeometricClosedIntegralLift
import PoleReduction.DifferentialForms.CommonResidue.Theorem
import PoleReduction.DifferentialForms.CommonResidue.BoundedCechComparison
import PoleReduction.DifferentialForms.CommonResidue.GeometricBoundedGluing
import PoleReduction.Projective.StandardCommonResidue
import PoleReduction.DifferentialForms.CommonResidue.TheoremLogCharts
import PoleReduction.DifferentialForms.CommonResidue.LogEmbedding
import PoleReduction.DifferentialForms.CommonResidue.LogFiniteJet
import PoleReduction.DifferentialForms.CommonResidue.LogResidueOne
import PoleReduction.DifferentialForms.CommonResidue.DivisorFlat
import PoleReduction.DifferentialForms.CommonResidue.LogChartDivisor
import PoleReduction.DifferentialForms.CommonResidue.LogChartHom
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas

/-!
# The common residue theorem: what is proved so far

Theorem 2.3 of `text/main.tex` is proved for relative strict simple normal crossings pairs, on a
finite adapted affine cover, together with Lemma 3.1 (the closed integral lift) and Lemma 3.2
(bounded gluing). The theorem is also proved for an abstract adapted cover, from its two local
lemmas. Those lemmas are proved for ordinary forms on the standard cover of projective space. For
forms logarithmic along a boundary, they are proved on any chart that is a principal open of affine
space over `R` with the boundary equations among its coordinates.

The theorem, adapted covers, and logarithmic forms are in
`PoleReduction/DifferentialForms/CommonResidue`, with the proofs for strict simple normal crossings
pairs in its `Geometric*` files. The standard projective cover is in
`PoleReduction/Projective/StandardAdaptedCover.lean` and
`PoleReduction/Projective/StandardCommonResidue.lean`.

* `Projective.CommonResidue.GeometricSNC.geometric_common_integral_residue`: Theorem 2.3 for a
  relative strict simple normal crossings pair, on a finite adapted atlas whose existence it proves.
* `Projective.CommonResidue.GeometricSNC.geometric_closed_integral_lift`: Lemma 3.1 on a finite
  adapted atlas of such a pair, assuming ambient cohomology injects in the next degree.
* `Projective.CommonResidue.GeometricSNC.bounded_gluing`: Lemma 3.2 for such a pair, assuming
  bounded-row vanishing and an affine generic complement.
* `Projective.CommonResidue.AdaptedCover.commonResidue`: Theorem 2.3 for an adapted cover, assuming
  Lemma 2.1 (`AdaptedCover.MixedDenominatorReduction`) and Lemma 2.2
  (`AdaptedCover.TerminalRegularity`). The denominator records are kept for the representative
  whose residues are cleared, and on a chart missing the divisor the primitive is zero.
* `Projective.CommonResidue.standardCover_commonResidue`: the theorem with empty boundary on the
  standard cover of the complement of a smooth hypersurface in projective space.
* `Projective.CommonResidue.log_mixed_reduction` and
  `Projective.CommonResidue.log_terminal_regularity`: Lemmas 2.1 and 2.2 for logarithmic forms on
  one such chart.
* `Projective.CommonResidue.AdaptedCover.commonResidue_of_logChartModels`: Theorem 2.3 for an
  adapted cover given a `LogChartModel` on every intersection meeting the divisor, that is, an
  identification of the cover's forms, pole filtration, logarithmic forms, and residue there with
  those of such a chart. The toric construction is in
  `PoleReduction/Toric/ToricAdaptedCover.lean`.
* `Projective.CommonResidue.LogChartData.resK_dK` and
  `Projective.CommonResidue.LogChartHom.resK_genMap`: the chart differential anticommutes
  with residue. Restrictions commute with residue when the divisor equation changes
  by a unit and boundary equations become units or unit multiples of boundary equations.
* `Projective.CommonResidue.LogCotangent`: logarithmic differentials presented from Kaehler
  differentials, with `logFormsEmbedding_injective` (the comparison with forms with poles along
  the boundary, in every degree), `LogFiniteJet.equiv` and `LogFiniteJet.equiv_naturality` (finite
  jets along the divisor, compatible with restriction), and the degree-one residue sequence in
  `LogResidueOne`.
-/
