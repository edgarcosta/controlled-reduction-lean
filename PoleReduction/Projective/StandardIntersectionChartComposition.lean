import PoleReduction.Projective.StandardIntersectionPairRestriction

/-! # Actual chart restrictions commute with intersection inclusions -/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Chart restriction followed by intersection restriction is the direct
restriction from that same original chart. -/
theorem standardComplementIntersectionMap_chartTo
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    (standardComplementIntersectionMap R n f hf hIJ).comp
        (complementChartToStandardIntersection R n f hf I i hi) =
      complementChartToStandardIntersection R n f hf J i (hIJ hi) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartEquation R n f hf i))
  apply AlgHom.ext
  intro a
  change standardComplementIntersectionMap R n f hf hIJ
      (complementChartToStandardIntersection R n f hf I i hi
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a)) =
    complementChartToStandardIntersection R n f hf J i (hIJ hi)
      (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a)
  rw [complementChartToStandardIntersection_map,
    standardComplementIntersectionMap_map, complementChartToStandardIntersection_map]
  exact congrArg (algebraMap (StandardIntersectionRing R n J.val)
    (StandardComplementIntersectionRing R n f hf J))
      (AlgHom.congr_fun (standardIntersectionMap_chartTo R n hIJ i hi) a)

end Projective.Hypersurface
