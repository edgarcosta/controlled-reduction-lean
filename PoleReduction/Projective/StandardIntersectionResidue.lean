import PoleReduction.Projective.StandardIntersectionRestriction
import PoleReduction.Projective.IntrinsicResidueDifferential
import PoleReduction.Projective.CoefficientDeRhamNaturality

/-!
# Intrinsic residue on actual ordered standard intersections

All local geometric hypotheses are consequences of the original smooth
projective divisor and its nonzero equation. Residue commutes with the actual
intersection maps, and its differential has the normal-first minus sign.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts IntrinsicLogarithmicResidue

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] jetFormsScalarTower principalPartsIntermediateTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

/-- The intrinsic residue equivalence on every actual nonempty intersection. -/
def standardIntersectionIntrinsicResidue (I : StandardIntersectionIndex n) (q : Nat) :
    logarithmicPrincipalParts R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) (q + 1) ≃ₗ[R]
    Forms R (StandardDivisorIntersectionRing R n f hf I) q := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact residueEquiv R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (standardIntersectionEquation R n f hf I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)
    (standardIntersectionRegularFormMap_injective R n f hf hf0 I) q

/-- Residue of the actual logarithmic generator is actual restriction to the divisor. -/
theorem standardIntersectionIntrinsicResidue_generator (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionIntrinsicResidue R n f hf hf0 I q
        (logarithmicGenerator R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I) q w) =
      formMap R (StandardIntersectionRing R n I.val)
        (StandardDivisorIntersectionRing R n f hf I) q w := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact residueEquiv_generator R _ _ _ _ _ q w

/-- The actual divisor differential on the selected intersection presentation. -/
def standardDivisorIntersectionDifferential (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardDivisorIntersectionRing R n f hf I) q →ₗ[R]
    Forms R (StandardDivisorIntersectionRing R n f hf I) (q + 1) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact CoefficientDeRham.differential R (StandardIntersectionRing R n I.val)
    (standardIntersectionPolynomial R n I) (standardIntersectionEquation R n f hf I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I) q

end Projective.Hypersurface
