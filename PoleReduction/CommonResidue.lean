import Projective.CommonResidue.Theorem
import Projective.CommonResidue.StandardTheorem
import Projective.CommonResidue.LogEmbedding
import Projective.CommonResidue.LogFiniteJet
import Projective.CommonResidue.LogResidueOne

/-!
# The common residue theorem: what is proved so far

Theorem 2.3 of `text/main.tex` is proved for an abstract adapted cover, from its two local
lemmas, and those lemmas are proved for ordinary forms on the standard cover of projective space.
For forms logarithmic along a boundary, only the local algebra below is formalized; Lemma 2.1 for
such forms is open.

* `Projective.CommonResidue.AdaptedCover.commonResidue`: Theorem 2.3 for an adapted cover, assuming
  Lemma 2.1 (`AdaptedCover.MixedDenominatorReduction`) and Lemma 2.2
  (`AdaptedCover.TerminalRegularity`). The denominator records are kept for the representative
  whose residues are cleared, and on a chart missing the divisor the primitive is zero.
* `Projective.CommonResidue.standardCover_commonResidue`: the theorem with empty boundary on the
  standard cover of the complement of a smooth hypersurface in projective space.
* `Projective.CommonResidue.LogCotangent`: logarithmic differentials presented from Kaehler
  differentials, with `logFormsEmbedding_injective` (the comparison with forms with poles along
  the boundary, in every degree), `LogFiniteJet.equiv` and `LogFiniteJet.equiv_naturality` (finite
  jets along the divisor, compatible with restriction), and the degree-one residue sequence in
  `LogResidueOne`.
-/
