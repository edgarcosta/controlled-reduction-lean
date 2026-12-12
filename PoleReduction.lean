import PoleReduction.Arithmetic
import PoleReduction.Arithmetic.IntegerReconstruction
import PoleReduction.Projective
import PoleReduction.Projective.ProjectiveHodgeRows
import PoleReduction.Projective.ProjectiveTotalCohomology
import PoleReduction.Projective.HyperplaneGenerator
import PoleReduction.Projective.ProjectiveBoundedRowVanishing
import PoleReduction.Projective.ProjectiveSheafComparisonComplementCongruence
import PoleReduction.Projective.ProjectiveSheafComparisonProofArguments
import PoleReduction.Griffiths
import PoleReduction.Toric
import PoleReduction.Toric.ToricSheafVanishing
import PoleReduction.CommonResidue
import PoleReduction.DifferentialForms.ModularRounding
import PoleReduction.DifferentialForms.FiniteAffineAtlas
import PoleReduction.DifferentialForms.SheafBaseLinear
import PoleReduction.DifferentialForms.SheafFormsAffine
import PoleReduction.DifferentialForms.PaperSheafEndpoints
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicLogDifferential
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidue
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicLocalReduction
import PoleReduction.DifferentialForms.CommonResidue.TerminalTransport
import PoleReduction.DifferentialForms.CommonResidue.SNCAdaptedAtlas

import PoleReduction.Algorithm.VerifiedProjectiveAlgorithm
import PoleReduction.Algorithm.VerifiedToricAlgorithm

/-!
# Pole reduction

Public import root of this library. Each import below can also be used on its own.

* `PoleReduction.Arithmetic`: the exponent `e_N(m)` and its comparison with `v_p((m - 1)!)`.
* `PoleReduction.Projective`: the all-pole bound for smooth projective hypersurfaces.
* `PoleReduction.Griffiths`: the corollary for coordinates in a Griffiths basis.
* `PoleReduction.Toric`: the toric results proved so far.
* `PoleReduction.CommonResidue`: the common residue theorem from its local lemmas, and the
  local algebra of logarithmic forms proved so far.

The modules live under `PoleReduction/Arithmetic`, `PoleReduction/DifferentialForms`,
`PoleReduction/Projective`, and `PoleReduction/Toric`.
-/
