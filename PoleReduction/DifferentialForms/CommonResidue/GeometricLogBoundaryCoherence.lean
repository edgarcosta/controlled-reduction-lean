import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves

/-! Coherence of the shared labelled boundary under flat pullback and adjoining a divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

theorem nativeFlatBoundary_adjoin {X Y : Scheme} (B : LabelledCartierBoundary X)
    (D : EffectiveCartierData X) (g : Y ⟶ X) [Flat g] :
    flatPullbackBoundary (adjoinBoundary B D) g =
      adjoinBoundary (flatPullbackBoundary B g) (effectiveCartierData_flatPullback D g) := by
  unfold flatPullbackBoundary adjoinBoundary
  congr 1
  funext j
  cases j <;> rfl

theorem genericAugmentedBoundary_eq {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n) (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] :
    pairAugmentedBoundary (genericPair G K) =
      flatPullbackBoundary (pairAugmentedBoundary G) (genericProjection G K) := by
  exact (nativeFlatBoundary_adjoin (pairLogBoundary G) (pairTwistData G)
    (genericProjection G K)).symm

end Projective.CommonResidue.GeometricSNC
