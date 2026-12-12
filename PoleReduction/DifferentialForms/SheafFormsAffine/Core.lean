import PoleReduction.DifferentialForms.SheafExteriorOperations.Core
import PoleReduction.DifferentialForms.GeneralFormMaps
import Mathlib.AlgebraicGeometry.Modules.Tilde
/-! Base-linear top sections of affine tilde sheaves and degree-zero forms. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite KaehlerDifferential
set_option backward.isDefEq.respectTransparency false
namespace Projective.GeometricCohomology
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

theorem baseScalarMap_affine :
    baseScalarMap (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp (algebraMap R A) := by
  unfold baseScalarMap
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

def tildeTopSectionsLinearEquiv (M : ModuleCat A) :
    SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (tilde (R := CommRingCat.of A) M) ⊤ ≃ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R A)).obj M where
  toFun := (tilde.isoTop (R := CommRingCat.of A) M).inv
  invFun := (tilde.isoTop (R := CommRingCat.of A) M).hom
  left_inv := (tilde.isoTop (R := CommRingCat.of A) M).toLinearEquiv.apply_symm_apply
  right_inv := (tilde.isoTop (R := CommRingCat.of A) M).toLinearEquiv.symm_apply_apply
  map_add' := (tilde.isoTop (R := CommRingCat.of A) M).inv.hom.map_add
  map_smul' r x := by
    change (tilde.isoTop (R := CommRingCat.of A) M).inv
      ((baseScalarMap (Spec.map (CommRingCat.ofHom (algebraMap R A))) r) •
        (show (tilde (R := CommRingCat.of A) M).val.obj (op ⊤) from x)) = _
    rw [baseScalarMap_affine]
    exact (tilde.isoTop (R := CommRingCat.of A) M).inv.hom.map_smul (algebraMap R A r) x
theorem tildeTopSectionsLinearEquiv_toOpen (M : ModuleCat A) (m : M) :
    tildeTopSectionsLinearEquiv R A M (tilde.toOpen (R := CommRingCat.of A) M ⊤ m) = m :=
  (tilde.isoTop (R := CommRingCat.of A) M).toLinearEquiv.symm_apply_apply m

set_option backward.isDefEq.respectTransparency true in
def omega_affine_zero_iso :
    omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) 0 ≅
      tilde (R := CommRingCat.of A) (ModuleCat.of A (Projective.DifferentialForms.Forms R A 0)) :=
  omegaZeroIso _ ≪≫ (tildeSelf (R := CommRingCat.of A)).symm ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      (exteriorPower.zeroEquiv A Ω[A⁄R]).symm.toModuleIso

end Projective.GeometricCohomology
