import PoleReduction.DifferentialForms.ReductionPathCost
import PoleReduction.DifferentialForms.RecursiveReductionCost
import PoleReduction.DifferentialForms.ControlledReductionCost
import PoleReduction.Arithmetic.CountedRing
import PoleReduction.Arithmetic
import PoleReduction.Projective
import PoleReduction.Griffiths
import PoleReduction.Toric
import PoleReduction.CommonResidue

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
