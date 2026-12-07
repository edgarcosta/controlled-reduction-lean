import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import PoleReduction.DifferentialForms.SheafInterfaces
import PoleReduction.DifferentialForms.SheafTensor

/-! Relative derivations represented by an actual sheaf of structure-sheaf modules. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))

/-- The base ring acts on every open subset through the structural morphism. -/
def baseScalars : (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of R) ⟶ X.presheaf where
  app U := CommRingCat.ofHom ((X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom.comp
    (baseScalarMap pX))
  naturality {U V} i := by
    ext r
    change _ = X.presheaf.map i (X.presheaf.map _ (baseScalarMap pX r))
    rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
    rfl

/-- Sheafification of sectionwise relative Kaehler differentials. -/
def cotangentSheaf : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
      (baseScalars pX))

open PresheafOfModulesOfCommRing

/-- Maps out of the cotangent sheaf correspond to relative derivations. -/
def cotangentHomEquiv (M : X.Modules) :
    (cotangentSheaf pX ⟶ M) ≃
      PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).trans
    { toFun := fun f => (DifferentialsConstruction.derivation' (baseScalars pX)).postcomp f
      invFun := fun d => (DifferentialsConstruction.isUniversal' (baseScalars pX)).desc d
      left_inv := fun _f =>
        (DifferentialsConstruction.isUniversal' (baseScalars pX)).postcomp_injective _ _
          ((DifferentialsConstruction.isUniversal' (baseScalars pX)).fac _)
      right_inv := fun d => (DifferentialsConstruction.isUniversal' (baseScalars pX)).fac d }

/-- The relative derivation corresponding to the identity of the cotangent sheaf. -/
def cotangentDerivation : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
    (cotangentSheaf pX).val (baseScalars pX) :=
  cotangentHomEquiv pX _ (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
theorem cotangentHomEquiv_apply (M : X.Modules) (f : cotangentSheaf pX ⟶ M)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (cotangentHomEquiv pX M f).d a =
      f.val.app U ((cotangentDerivation pX).d a) := rfl

/-- Relative forms are the exterior powers of the universal cotangent sheaf. -/
def omega (q : Nat) : X.Modules := sheafExterior (cotangentSheaf pX) q

/-- Degree one represents relative derivations through the exterior-power identification. -/
def omegaOneIso : omega pX 1 ≅ cotangentSheaf pX :=
  sheafExteriorOneIso (cotangentSheaf pX)

/-- The universal relative derivation with values in degree one. -/
def omegaDerivation : PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
    (omega pX 1).val (baseScalars pX) :=
  (cotangentDerivation pX).postcomp (omegaOneIso pX).inv.val

/-- The universal property of the first relative differential sheaf. -/
def omegaHomEquiv (M : X.Modules) :
    (omega pX 1 ⟶ M) ≃
      PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val (baseScalars pX) :=
  (omegaOneIso pX).homFromEquiv.trans (cotangentHomEquiv pX M)

set_option backward.isDefEq.respectTransparency false in
theorem omegaHomEquiv_apply (M : X.Modules) (f : omega pX 1 ⟶ M)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (omegaHomEquiv pX M f).d a = f.val.app U ((omegaDerivation pX).d a) := rfl

theorem omegaDerivation_restrict {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (a : X.presheaf.obj U) :
    (omegaDerivation pX).d (X.presheaf.map i a) =
      (omega pX 1).val.map i ((omegaDerivation pX).d a) :=
  (omegaDerivation pX).d_map i a

theorem omegaDerivation_mul (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U) :
    (omegaDerivation pX).d (a * b) =
      a • (omegaDerivation pX).d b + b • (omegaDerivation pX).d a :=
  (omegaDerivation pX).d_mul a b

theorem omegaDerivation_base (U : X.Opensᵒᵖ) (r : R) :
    (omegaDerivation pX).d ((baseScalars pX).app U r) = 0 :=
  (omegaDerivation pX).d_app r

set_option backward.isDefEq.respectTransparency false in
/-- The universal differential is linear over the base ring on the actual sheaves. -/
def omegaUniversalDifferential :
    (baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (baseLinear pX).obj (omega pX 1) where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (X := ((baseLinear pX).obj (SheafOfModules.unit X.ringCatSheaf)).obj.obj U)
        (Y := ((baseLinear pX).obj (omega pX 1)).obj.obj U)
        { toFun := fun a => (omegaDerivation pX).d a
          map_add' := (omegaDerivation pX).d.map_add
          map_smul' := fun r a => by
            change (omegaDerivation pX).d
                ((baseScalars pX).app U r * (show X.presheaf.obj U from a)) =
              (baseScalars pX).app U r • (omegaDerivation pX).d a
            rw [omegaDerivation_mul, omegaDerivation_base, smul_zero, add_zero] }
      naturality := fun U V i => by
        ext a
        exact omegaDerivation_restrict pX i a }

set_option backward.isDefEq.respectTransparency false in
theorem omegaUniversalDifferential_apply (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    ((omegaUniversalDifferential pX).hom.app U) a = (omegaDerivation pX).d a := rfl

end Projective.GeometricCohomology
