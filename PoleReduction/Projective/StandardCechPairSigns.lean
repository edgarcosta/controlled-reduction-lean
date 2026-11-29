import PoleReduction.Projective.StandardCechComplex

/-!
# The first actual Cech defect has the original pair sign

For an increasing pair, alternating restriction is right minus left.
Subtracting the initial total boundary therefore gives the negative of that
defect. The computation uses the actual singleton and pair form restrictions.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] standardCechIntersectionFormsGroups standardCechIntersectionFormsModules

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1000000 in
-- The generic formula compares the actual singleton and pair tensor-module instances.
/-- On an increasing pair, the alternating difference is right minus left. -/
theorem standardCechDelta_zero_pair (b : Nat) (x : StandardCechForms R K n f hf 0 b)
    (i j : Fin (n + 1)) (hij : i < j) :
    standardCechDelta R K n f hf 0 b x (StandardCechIndex.pair i j hij) =
      standardCechRestriction R K n f hf b
          (StandardCechIndex.singleton_subset_pair_right i j hij)
          (x (StandardCechIndex.singleton j)) -
        standardCechRestriction R K n f hf b
          (StandardCechIndex.singleton_subset_pair_left i j hij)
          (x (StandardCechIndex.singleton i)) :=
  FiniteOrderedCech.delta_zero_pair K
    (fun I : StandardIntersectionIndex n =>
      Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b)
    (fun hIJ => standardCechRestriction R K n f hf b hIJ) x i j hij

set_option maxHeartbeats 1000000 in
-- Retain the same actual pair module while negating the established difference.
/-- Subtracting a total boundary gives the negative of the first overlap defect. -/
theorem standardCech_initial_defect_sign (b : Nat) (x : StandardCechForms R K n f hf 0 b)
    (i j : Fin (n + 1)) (hij : i < j) :
    (-standardCechDelta R K n f hf 0 b x) (StandardCechIndex.pair i j hij) =
      -(standardCechRestriction R K n f hf b
          (StandardCechIndex.singleton_subset_pair_right i j hij)
          (x (StandardCechIndex.singleton j)) -
        standardCechRestriction R K n f hf b
          (StandardCechIndex.singleton_subset_pair_left i j hij)
          (x (StandardCechIndex.singleton i))) :=
  congrArg (fun z => -z) (standardCechDelta_zero_pair R K n f hf b x i j hij)

end Projective.Hypersurface
