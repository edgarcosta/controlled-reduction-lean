import PoleReduction.Projective.IntegralStandardCechBoundedExactness
import PoleReduction.Projective.IntegralStandardCechScalarExtension
import PoleReduction.Projective.StandardCechGlobalAugmentation

/-!
# Actual bounded representatives from integral logarithmic cocycles

The proved integral bounded descent constructs the compatible family and
the global bounded form. The explicit total primitive below combines the
original reduction primitive, the integral descent primitive, and the
generic difference primitive with their actual signs.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

omit [IsDomain R] in
/-- The actual integral global restriction becomes the original generic augmentation. -/
theorem integralStandardCechToGeneric_global (q : Nat)
    (omega : Forms R (ComplementRing R (n + 1) f) q) :
    integralStandardCechToGeneric R K (n + 1) f hf 0 q
        (fun I => standardGlobalFormRestriction R (n + 1) f hf I.val q omega) =
      standardCechGlobalAugmentation R K (n + 1) f hf q omega := rfl

/-- A specified integral logarithmic representative yields one actual global bounded
form and the actual total primitive of its scaled difference. -/
theorem standardCechLogarithmicRepresentative_has_boundedRepresentative
    (hf0 : f ≠ 0) (hd : 0 < d) (q : Nat) (c : K)
    (omega : Forms R (ComplementRing R (n + 1) f) (q + 1))
    (rho : StandardCechTotalForms R K (n + 1) f hf 0 (q + 1))
    (tau : StandardCechTotalForms R K (n + 1) f hf 0 q)
    (hclass : rho = standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
        (standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) omega) -
      standardCechTotalDifferential R K (n + 1) f hf 0 q tau)
    (lambda : IntegralStandardCechTotalForms R (n + 1) f hf 0 (q + 1))
    (hlog : IntegralStandardCechTotalLogarithmic R (n + 1) f hf 0 (q + 1) lambda)
    (hclosed : integralStandardCechTotalDifferential R (n + 1) f hf 0 (q + 1) lambda = 0)
    (chi : StandardCechTotalForms R K (n + 1) f hf 0 q)
    (hchi : standardCechTotalDifferential R K (n + 1) f hf 0 q chi =
      integralStandardCechTotalToGeneric R K (n + 1) f hf 0 (q + 1) lambda - c • rho) :
    ∃ eta : Forms R (ComplementRing R (n + 1) f) (q + 1),
      ∃ theta : StandardCechTotalForms R K (n + 1) f hf 0 q,
        eta ∈ complementGeometricPoleForms R f hf (q + 1) (q + 1) ∧
        standardCechTotalDifferential R K (n + 1) f hf 0 q theta =
          standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
            (c • standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) omega -
              standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) eta) := by
  obtain ⟨eta, nu, heta, _, hnu⟩ :=
    integralStandardCechLogarithmicTotal_glues R n f hf hf0 hd (q + 1) lambda hlog hclosed
  let nuF := integralStandardCechTotalToGeneric R K (n + 1) f hf 0 q nu
  have hnuF : integralStandardCechTotalToGeneric R K (n + 1) f hf 0 (q + 1) lambda =
      standardCechTotalHead R K (n + 1) f hf 0 (q + 1)
        (standardCechGlobalAugmentation R K (n + 1) f hf (q + 1) eta) +
      standardCechTotalDifferential R K (n + 1) f hf 0 q nuF := by
    have h := congrArg (integralStandardCechTotalToGeneric R K (n + 1) f hf 0 (q + 1)) hnu
    change integralStandardCechTotalToGeneric R K (n + 1) f hf 0 (q + 1) lambda =
      integralStandardCechTotalToGeneric R K (n + 1) f hf 0 (q + 1)
        (integralStandardCechTotalHead R (n + 1) f hf 0 (q + 1)
          (fun I => standardGlobalFormRestriction R (n + 1) f hf I.val (q + 1) eta) +
        integralStandardCechTotalDifferential R (n + 1) f hf 0 q nu) at h
    rw [map_add, integralStandardCechTotalToGeneric_head,
      integralStandardCechToGeneric_global, integralStandardCechTotalToGeneric_differential] at h
    exact h
  refine ⟨eta, nuF + c • tau - chi, heta, ?_⟩
  rw [map_sub, map_add, map_smul, hchi, hnuF, hclass, smul_sub,
    map_sub, map_smul]
  abel

end Projective.Hypersurface
