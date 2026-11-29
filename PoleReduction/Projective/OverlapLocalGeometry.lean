import PoleReduction.Projective.ChartPrincipalPartDeRham
import PoleReduction.DifferentialForms.ComplementOverlapAlgebra
import PoleReduction.Projective.LocalParameterLocalization
import PoleReduction.Projective.RegularLocalizedForms

/-!
# Local divisor geometry on the original projective overlaps

The ambient overlap is the original chart localized at its coordinate ratio.
Its divisor quotient is formally smooth over the original base, and the
image of a nonzero homogeneous equation remains regular. The original
ordered polynomial coordinates give injective regular-form restriction in
every exterior degree. These are the local hypotheses for a second actual
mixed-denominator reduction, before scalar extension.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The original homogeneous chart and overlap rings retain their coefficient actions.
set_option maxRecDepth 2048

open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

local instance (priority := 2100) deRhamOverlapCoefficientSMul (i j : Fin (n + 1)) :
    SMul R (OverlapRing R n i j) := (overlapAlgebra R n i j).toSMul

/-- Ordered polynomial coordinates of the original ambient overlap come from its left chart. -/
local instance overlapOrderedPolynomialAlgebra (i j : Fin (n + 1)) :
    Algebra (MvPolynomial (Fin n) R) (OverlapRing R n i j) :=
  ((overlapLeftAlgHom R n i j).comp (chartAlgEquivFin R n i).symm.toAlgHom).toAlgebra

local instance overlapOrderedPolynomialTower (i j : Fin (n + 1)) :
    IsScalarTower R (MvPolynomial (Fin n) R) (OverlapRing R n i j) :=
  IsScalarTower.of_algHom
    ((overlapLeftAlgHom R n i j).comp (chartAlgEquivFin R n i).symm.toAlgHom)

/-- The ambient overlap inverts only the coordinate ratio in the ordered left chart. -/
def overlapPolynomial (i j : Fin (n + 1)) : MvPolynomial (Fin n) R :=
  chartAlgEquivFin R n i (chartCoordinate R n i j)

/-- This polynomial presentation retains the original ambient localization. -/
local instance overlapOrderedPolynomialAway (i j : Fin (n + 1)) :
    IsLocalization.Away (overlapPolynomial R n i j) (OverlapRing R n i j) := by
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n i).symm.toRingEquiv
    (M₁ := Submonoid.powers (chartCoordinate R n i j))
    (M₂ := Submonoid.powers (overlapPolynomial R n i j))
  · rw [Submonoid.map_powers]
    congr 1
    exact (chartAlgEquivFin R n i).symm_apply_apply _
  · intro a
    rfl

/-- The ordered presentation agrees with the actual original chart restriction. -/
@[simp]
theorem overlapOrderedPolynomial_map (i j : Fin (n + 1)) (a : ChartRing R n i) :
    algebraMap (MvPolynomial (Fin n) R) (OverlapRing R n i j)
        (chartAlgEquivFin R n i a) = overlapLeft R n i j a := by
  change overlapLeft R n i j ((chartAlgEquivFin R n i).symm
    (chartAlgEquivFin R n i a)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The chosen overlap equation is the image of the original left chart equation. -/
abbrev overlapEquation {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) : OverlapRing R n i j :=
  overlapLeft R n i j (chartEquation R n f hf i)

/-- The actual divisor coordinate algebra inside the original overlap. -/
abbrev OverlapDivisorRing {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :=
  OverlapRing R n i j ⧸ Ideal.span ({overlapEquation R n f hf i j} : Set _)

/-- Actual projective-divisor smoothness supplies formal smoothness on each overlap. -/
theorem overlapDivisor_formallySmooth {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (i j : Fin (n + 1)) : Algebra.FormallySmooth R (OverlapDivisorRing R n f hf i j) := by
  have := divisorChart_formallySmooth R n f hf i
  exact LocalParameterLocalization.divisor_formallySmooth R
    (ChartRing R n i) (OverlapRing R n i j)
    (chartCoordinate R n i j) (chartEquation R n f hf i)

variable [IsDomain R]

/-- The original nonzero homogeneous equation stays regular on the ambient overlap. -/
theorem overlapEquation_mul_injective {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i j : Fin (n + 1)) :
    Function.Injective (fun x : OverlapRing R n i j =>
      overlapEquation R n f hf i j * x) :=
  LocalParameterLocalization.parameter_mul_injective (ChartRing R n i)
    (OverlapRing R n i j) (chartCoordinate R n i j) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i)

/-- Actual ambient-overlap forms inject into complement-overlap forms in every degree. -/
theorem overlapRegularFormMap_injective {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i j : Fin (n + 1)) (q : ℕ) :
    Function.Injective (formMapAlgebraLinear R (OverlapRing R n i j)
      (ComplementOverlapRing R n f hf i j) q) :=
  localizedPresentation_formMap_injective R (OverlapRing R n i j)
    (ComplementOverlapRing R n f hf i j) (overlapPolynomial R n i j)
    (overlapEquation R n f hf i j) q (overlapEquation_mul_injective R n f hf hf0 i j)

end Projective.Hypersurface
