import PoleReduction.Projective.ConstantExteriorRealization
import PoleReduction.Projective.StandardLaurentZeroWeightForms

/-!
# Constant exterior coefficients of actual Laurent forms

The coefficient-zero projection has an explicit free exterior target over
the original base ring. Its inverse on constant wedges is proved from the
actual logarithmic basis. In particular wedges of logarithmic differences
retain their literal free-vector differences.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- The actual constant Laurent coefficient, as a base-linear map. -/
def standardLaurentConstantCoefficient : L →ₗ[R] R :=
  (Finsupp.lapply 0).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Constant coefficients of all actual logarithmic exterior coordinates. -/
def standardLaurentConstantExterior (q : Nat) :
    Forms R L q →ₗ[R] ⋀[R]^q (Fin (n + 1) → R) :=
  ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).repr.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (standardLaurentConstantCoefficient R n)).comp
      ((standardLaurentExteriorBasis R n q).repr.toLinearMap.restrictScalars R))

/-- The free exterior coefficient is the literal original constant coefficient. -/
theorem standardLaurentConstantExterior_repr (q : Nat) (w : Forms R L q)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).repr
      (standardLaurentConstantExterior R n q w) s =
        ((standardLaurentExteriorBasis R n q).repr w s).coeff 0 := by
  change ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).repr
    (((Pi.basisFun R (Fin (n + 1))).exteriorPower q).repr.symm
      ((Finsupp.mapRange.linearMap (standardLaurentConstantCoefficient R n))
        ((standardLaurentExteriorBasis R n q).repr w))) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Every actual logarithmic basis wedge has its corresponding free constant wedge. -/
theorem standardLaurentConstantExterior_basis (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    standardLaurentConstantExterior R n q (standardLaurentExteriorBasis R n q s) =
      (Pi.basisFun R (Fin (n + 1))).exteriorPower q s := by
  classical
  apply ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).repr.injective
  apply Finsupp.ext
  intro t
  rw [standardLaurentConstantExterior_repr, Module.Basis.repr_self, Module.Basis.repr_self]
  by_cases h : s = t
  · subst t
    simp [AddMonoidAlgebra.one_def]
  · simp [h]

/-- Realize free constant exterior forms in the actual Laurent logarithmic basis. -/
def standardLaurentConstantRealization (q : Nat) :
    (⋀[R]^q (Fin (n + 1) → R)) →ₗ[R] Forms R L q :=
  constantExteriorRealization R L (KaehlerDifferential R L)
    (standardLaurentLogarithmicBasis R n) q

/-- The realization of each free exterior basis vector is the actual Laurent basis vector. -/
theorem standardLaurentConstantRealization_basis (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    standardLaurentConstantRealization R n q
        ((Pi.basisFun R (Fin (n + 1))).exteriorPower q s) =
      standardLaurentExteriorBasis R n q s := by
  rw [standardLaurentConstantRealization, constantExteriorRealization_basis,
    standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rfl

/-- Extracting constants after literal realization recovers every free exterior form. -/
theorem standardLaurentConstantExterior_realization (q : Nat)
    (w : ⋀[R]^q (Fin (n + 1) → R)) :
    standardLaurentConstantExterior R n q (standardLaurentConstantRealization R n q w) = w := by
  have h : (standardLaurentConstantExterior R n q).comp
      (standardLaurentConstantRealization R n q) = LinearMap.id := by
    apply ((Pi.basisFun R (Fin (n + 1))).exteriorPower q).ext
    intro s
    rw [LinearMap.comp_apply, standardLaurentConstantRealization_basis,
      standardLaurentConstantExterior_basis, LinearMap.id_apply]
  exact LinearMap.congr_fun h w

/-- Actual logarithmic ratio wedges have the literal free exterior difference coefficients. -/
theorem standardLaurentConstantExterior_sub_anchor (q : Nat)
    (i : Fin (n + 1)) (v : Fin q → Fin (n + 1)) :
    standardLaurentConstantExterior R n q
      (exteriorPower.ιMulti L q (fun k =>
        standardLaurentLogarithmicBasis R n (v k) - standardLaurentLogarithmicBasis R n i)) =
      exteriorPower.ιMulti R q (fun k =>
        Pi.basisFun R (Fin (n + 1)) (v k) - Pi.basisFun R (Fin (n + 1)) i) := by
  rw [← constantExteriorRealization_sub_anchor R L (KaehlerDifferential R L)
    (standardLaurentLogarithmicBasis R n)]
  exact standardLaurentConstantExterior_realization R n q _

end Projective.Hypersurface
