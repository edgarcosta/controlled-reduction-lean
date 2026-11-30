import PoleReduction.Projective.GriffithsCohomologyBasis

/-!
# Coordinates in a Griffiths basis

If `d ≥ 2`, `p ∤ d` and `p > N`, multiplying by `p ^ poleExponent p N m` clears every
coordinate of a pole-order-`m` class in the selected Griffiths basis.

* `Projective.DifferentialForms.wittGriffithsCohomologyBasis`: the basis.
* `Projective.DifferentialForms.mem_wittGriffithsNumeratorLattice_iff_coordinates`: membership
  in the numerator lattice is integrality of the coordinates.
-/
