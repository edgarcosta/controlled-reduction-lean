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
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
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

/-- Intrinsic residue commutes with every actual coface restriction. -/
theorem standardIntersectionIntrinsicResidue_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : logarithmicPrincipalParts R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) (q + 1)) :
    standardIntersectionIntrinsicResidue R n f hf hf0 J q
        (standardIntersectionLogarithmicRestriction R n f hf hIJ q x) =
      formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
        (StandardDivisorIntersectionRing R n f hf J)
        (standardDivisorIntersectionMap R n f hf hIJ) q
        (standardIntersectionIntrinsicResidue R n f hf hf0 I q x) := by
  have hmaps :
      (standardIntersectionIntrinsicResidue R n f hf hf0 J q).toLinearMap.comp
          (standardIntersectionLogarithmicRestriction R n f hf hIJ q) =
        (formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
          (StandardDivisorIntersectionRing R n f hf J)
          (standardDivisorIntersectionMap R n f hf hIJ) q).comp
            (standardIntersectionIntrinsicResidue R n f hf hf0 I q).toLinearMap := by
    apply logarithmicGenerator_ext R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q
    intro w
    change standardIntersectionIntrinsicResidue R n f hf hf0 J q
        (standardIntersectionLogarithmicRestriction R n f hf hIJ q
          (logarithmicGenerator R (StandardIntersectionRing R n I.val)
            (StandardComplementIntersectionRing R n f hf I)
            (standardIntersectionEquation R n f hf I) q w)) =
      formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
        (StandardDivisorIntersectionRing R n f hf J)
        (standardDivisorIntersectionMap R n f hf hIJ) q
        (standardIntersectionIntrinsicResidue R n f hf hf0 I q
          (logarithmicGenerator R (StandardIntersectionRing R n I.val)
            (StandardComplementIntersectionRing R n f hf I)
            (standardIntersectionEquation R n f hf I) q w))
    refine (congrArg (standardIntersectionIntrinsicResidue R n f hf hf0 J q)
      (standardIntersectionLogarithmicRestriction_generator R n f hf hIJ q w)).trans ?_
    refine (standardIntersectionIntrinsicResidue_generator R n f hf hf0 J q
      (formMapOfHom R (StandardIntersectionRing R n I.val)
        (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w)).trans ?_
    refine (standardDivisorIntersectionMap_formMap R n f hf hIJ q w).symm.trans ?_
    exact congrArg (formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
      (StandardDivisorIntersectionRing R n f hf J)
      (standardDivisorIntersectionMap R n f hf hIJ) q)
      (standardIntersectionIntrinsicResidue_generator R n f hf hf0 I q w).symm
  exact LinearMap.congr_fun hmaps x

/-- The actual divisor differential on the selected intersection presentation. -/
def standardDivisorIntersectionDifferential (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardDivisorIntersectionRing R n f hf I) q →ₗ[R]
    Forms R (StandardDivisorIntersectionRing R n f hf I) (q + 1) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact CoefficientDeRham.differential R (StandardIntersectionRing R n I.val)
    (standardIntersectionPolynomial R n I) (standardIntersectionEquation R n f hf I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I) q

/-- Actual divisor restrictions commute with the intrinsic divisor differential. -/
theorem standardDivisorIntersectionMap_differential
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardDivisorIntersectionRing R n f hf I) q) :
    formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
        (StandardDivisorIntersectionRing R n f hf J)
        (standardDivisorIntersectionMap R n f hf hIJ) (q + 1)
        (standardDivisorIntersectionDifferential R n f hf hf0 I q w) =
      standardDivisorIntersectionDifferential R n f hf hf0 J q
        (formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
          (StandardDivisorIntersectionRing R n f hf J)
          (standardDivisorIntersectionMap R n f hf hIJ) q w) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  have := standardDivisorIntersection_formallySmooth R n f hf J
  exact CoefficientDeRham.formMapOfHom_differential R
    (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
    (standardIntersectionPolynomial R n I) (standardIntersectionPolynomial R n J)
    (standardIntersectionEquation R n f hf I) (standardIntersectionEquation R n f hf J)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 J)
    (standardDivisorIntersectionMap R n f hf hIJ) q w

/-- Residue anticommutes with the existing de Rham differential on each intersection. -/
theorem standardIntersectionIntrinsicResidue_differential
    (I : StandardIntersectionIndex n) (q : Nat)
    (x : logarithmicPrincipalParts R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) (q + 1)) :
    standardIntersectionIntrinsicResidue R n f hf hf0 I (q + 1)
        (logarithmicDifferential R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I)
          (standardIntersectionPolynomial R n I)
          (standardComplementIntersectionPolynomial R n f hf I) (q + 1) x) =
      -standardDivisorIntersectionDifferential R n f hf hf0 I q
        (standardIntersectionIntrinsicResidue R n f hf hf0 I q x) := by
  have := standardDivisorIntersection_formallySmooth R n f hf I
  exact residue_logarithmicDifferential R
    (StandardIntersectionRing R n I.val) (StandardComplementIntersectionRing R n f hf I)
    (standardIntersectionEquation R n f hf I)
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)
    (standardIntersectionRegularFormMap_injective R n f hf hf0 I)
    (standardIntersectionPolynomial R n I)
    (standardComplementIntersectionPolynomial R n f hf I) q x

include hf0 in
/-- The actual logarithmic restrictions commute with the existing quotient differential. -/
theorem standardIntersectionLogarithmicRestriction_differential
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : logarithmicPrincipalParts R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) (q + 1)) :
    standardIntersectionLogarithmicRestriction R n f hf hIJ (q + 1)
        (logarithmicDifferential R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I)
          (standardIntersectionPolynomial R n I)
          (standardComplementIntersectionPolynomial R n f hf I) (q + 1) x) =
      logarithmicDifferential R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J)
        (standardIntersectionPolynomial R n J)
        (standardComplementIntersectionPolynomial R n f hf J) (q + 1)
        (standardIntersectionLogarithmicRestriction R n f hf hIJ q x) := by
  apply (standardIntersectionIntrinsicResidue R n f hf hf0 J (q + 1)).injective
  have hi := standardIntersectionIntrinsicResidue_differential R n f hf hf0 I q x
  have hj := standardIntersectionIntrinsicResidue_differential R n f hf hf0 J q
    (standardIntersectionLogarithmicRestriction R n f hf hIJ q x)
  have hr := standardIntersectionIntrinsicResidue_restriction R n f hf hf0 hIJ q x
  have hd := standardDivisorIntersectionMap_differential R n f hf hf0 hIJ q
    (standardIntersectionIntrinsicResidue R n f hf hf0 I q x)
  have ht := standardIntersectionIntrinsicResidue_restriction R n f hf hf0 hIJ (q + 1)
    (logarithmicDifferential R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I)
      (standardIntersectionPolynomial R n I)
      (standardComplementIntersectionPolynomial R n f hf I) (q + 1) x)
  refine ht.trans ((congrArg
    (formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
      (StandardDivisorIntersectionRing R n f hf J)
      (standardDivisorIntersectionMap R n f hf hIJ) (q + 1)) hi).trans ?_)
  refine ((formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
    (StandardDivisorIntersectionRing R n f hf J)
    (standardDivisorIntersectionMap R n f hf hIJ) (q + 1)).map_neg _).trans ?_
  refine (congrArg Neg.neg hd).trans ?_
  exact (congrArg (fun v : Forms R (StandardDivisorIntersectionRing R n f hf J) q =>
    -standardDivisorIntersectionDifferential R n f hf hf0 J q v) hr.symm).trans hj.symm

end Projective.Hypersurface
