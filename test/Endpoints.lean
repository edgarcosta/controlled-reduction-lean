import Projective
import Lean.Util.CollectAxioms

/-! # Trust check for the public precision theorems -/

open Lean Elab Command

run_cmd do
  let endpoints := #[
    ``Projective.ToricFixedPoint.atOrigin_sum_coordinate_mul,
    ``Projective.DifferentialForms.torus_dividedNumerator_reduction,
    ``Projective.Hypersurface.wittAllPoleBoundedRepresentative,
    ``Projective.DifferentialForms.wittAllPoleGeometricClearing,
    ``Projective.DifferentialForms.complementGeometricPoleSubmodule_all_poleExponent_clears,
    ``Projective.DifferentialForms.complementNumeratorPoleSubmodule_all_poleExponent_clears,
    ``Projective.DifferentialForms.complementGeometric_leastClearingExponent_le_all_poleExponent,
    ``Projective.DifferentialForms.complementNumerator_leastClearingExponent_le_all_poleExponent,
    ``Projective.DifferentialForms.wittGriffithsCohomologyBasis,
    ``Projective.DifferentialForms.mem_wittGriffithsNumeratorLattice_iff_coordinates]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in endpoints do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name}: {axioms}"
