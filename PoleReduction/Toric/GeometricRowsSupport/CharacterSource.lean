import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import PoleReduction.DifferentialForms.SheafInterfaces

/-!
# Geometric character coefficient source

This module constructs the pullback of the tilde character coefficient module
and its finite basis. It does not identify it with intrinsic logarithmic forms.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Projective.GeometricCohomology.ToricRowsSupport

variable {R : Type} [CommRing R] {X : Scheme}

attribute [local instance] Abelian.hasFiniteBiproducts

def coefficientSheaf (pX : X ⟶ Spec (CommRingCat.of R)) (V : ModuleCat R) : X.Modules :=
  (Scheme.Modules.pullback pX).obj (tilde (R := CommRingCat.of R) V)

def coefficientSectionsFunctor (pX : X ⟶ Spec (CommRingCat.of R)) :
    X.Modules ⥤ ModuleCat R :=
  Scheme.Modules.pushforward pX ⋙ moduleSpecΓFunctor (R := CommRingCat.of R)

def coefficientSheafHomEquiv (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) (N : X.Modules) :
    (coefficientSheaf pX V ⟶ N) ≃
      (V ⟶ (coefficientSectionsFunctor pX).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction pX).homEquiv _ _).trans
    ((tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _)

def coefficientSheafGenerator (pX : X ⟶ Spec (CommRingCat.of R)) (V : ModuleCat R) :
    V ⟶ (coefficientSectionsFunctor pX).obj (coefficientSheaf pX V) :=
  coefficientSheafHomEquiv pX V (coefficientSheaf pX V) (𝟙 _)

theorem coefficientSheafHomEquiv_generator (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) (N : X.Modules) (f : coefficientSheaf pX V ⟶ N) :
    coefficientSheafHomEquiv pX V N f =
      coefficientSheafGenerator pX V ≫ (coefficientSectionsFunctor pX).map f := rfl

theorem coefficientSheaf_generator_bijective (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) (N : X.Modules) :
    Function.Bijective (fun f : coefficientSheaf pX V ⟶ N =>
      coefficientSheafGenerator pX V ≫ (coefficientSectionsFunctor pX).map f) := by
  simpa only [← coefficientSheafHomEquiv_generator] using
    (coefficientSheafHomEquiv pX V N).bijective

theorem coefficientSheafHomEquiv_natural (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) {N P : X.Modules} (f : coefficientSheaf pX V ⟶ N) (g : N ⟶ P) :
    coefficientSheafHomEquiv pX V P (f ≫ g) =
      coefficientSheafHomEquiv pX V N f ≫ (coefficientSectionsFunctor pX).map g := by
  simp only [coefficientSheafHomEquiv_generator, Functor.map_comp, Category.assoc]

def characterCoefficientModule (R s : Type) [CommRing R] (j : Nat) : ModuleCat R :=
  ModuleCat.of R (R ⊗[ℤ] (⋀[ℤ]^j (s → ℤ)))

def characterExteriorSource (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) (j : Nat) :
    X.Modules :=
  coefficientSheaf pX (characterCoefficientModule R s j)

/-- Global sections of the pushforward have the base-ring action used by `SecR`. -/
private def coefficientSectionsToSecR
    (pX : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    (coefficientSectionsFunctor pX).obj N →ₗ[R] SecR pX N Top.top where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' r v := by
    let : Module (X.presheaf.obj (Opposite.op Top.top))
        (N.val.obj (Opposite.op Top.top)) :=
      (N.val.obj (Opposite.op Top.top)).isModule
    change pX.appTop
        ((Spec (CommRingCat.of R)).presheaf.map (𝟙 _)
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) •
            (show N.val.obj (Opposite.op Top.top) from v) =
      X.presheaf.map (𝟙 _)
        (pX.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) •
          (show N.val.obj (Opposite.op Top.top) from v)
    have hs := ConcreteCategory.congr_hom
      ((Spec (CommRingCat.of R)).presheaf.map_id (Opposite.op Top.top))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
    have hx := ConcreteCategory.congr_hom
      (X.presheaf.map_id (Opposite.op Top.top))
      (pX.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
    exact (congrArg (fun a => pX.appTop a •
      (show N.val.obj (Opposite.op Top.top) from v)) hs).trans
        (congrArg (fun a => a •
          (show N.val.obj (Opposite.op Top.top) from v)) hx).symm

/-- The canonical section `1 tensor v` of the pulled-back tilde character source. -/
def characterSourceGlobalSection
    (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (s : Type) [Fintype s] (j : Nat) :
    LinearMap (RingHom.id R) (characterCoefficientModule R s j)
      (SecR pX (characterExteriorSource pX s j) Top.top) :=
  (coefficientSectionsToSecR pX (characterExteriorSource pX s j)).comp
    (coefficientSheafGenerator pX (characterCoefficientModule R s j)).hom

theorem characterSourceGlobalSection_apply
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s] (j : Nat)
    (v : characterCoefficientModule R s j) :
    characterSourceGlobalSection pX s j v =
      coefficientSheafGenerator pX (characterCoefficientModule R s j) v := rfl

def characterIntegralExteriorBasis (s : Type) [Fintype s] (j : Nat) :
    Module.Basis (Set.powersetCard s j) ℤ (⋀[ℤ]^j (s → ℤ)) := by
  classical
  letI : LinearOrder s :=
    LinearOrder.lift' (Fintype.equivFin s) (Fintype.equivFin s).injective
  exact (Pi.basisFun ℤ s).exteriorPower j

def characterExteriorIndices (s : Type) [Fintype s] (j : Nat)
    (S : Set.powersetCard s j) : Fin j → s := by
  classical
  letI : LinearOrder s :=
    LinearOrder.lift' (Fintype.equivFin s) (Fintype.equivFin s).injective
  exact fun a => Set.powersetCard.ofFinEmbEquiv.symm S a

theorem characterIntegralExteriorBasis_apply (s : Type) [Fintype s] (j : Nat)
    (S : Set.powersetCard s j) :
    characterIntegralExteriorBasis s j S = exteriorPower.ιMulti ℤ j
      (fun a => (Pi.basisFun ℤ s) (characterExteriorIndices s j S a)) := by
  classical
  unfold characterIntegralExteriorBasis characterExteriorIndices
  rw [exteriorPower.basis_apply]
  rfl

def characterCoefficientBasis (R s : Type) [CommRing R] [Fintype s] (j : Nat) :
    Module.Basis (Set.powersetCard s j) R (characterCoefficientModule R s j) :=
  (characterIntegralExteriorBasis s j).baseChange R

theorem characterCoefficientBasis_apply (s : Type) [Fintype s] (j : Nat)
    (S : Set.powersetCard s j) :
    characterCoefficientBasis R s j S =
      (1 : R) ⊗ₜ[ℤ] characterIntegralExteriorBasis s j S :=
  Module.Basis.baseChange_apply R (characterIntegralExteriorBasis s j) S

def coefficientSheafBasisIso (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) {I : Type} (b : Module.Basis I R V) :
    coefficientSheaf pX V ≅ SheafOfModules.free I := by
  letI : (SheafOfModules.pushforward pX.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction pX).isRightAdjoint
  exact (Scheme.Modules.pullback pX).mapIso
    ((tilde.functor (CommRingCat.of R)).mapIso b.repr.toModuleIso ≪≫
      tildeFinsupp I) ≪≫
    SheafOfModules.pullbackObjFreeIso pX.toRingCatSheafHom I

def characterExteriorSourceBasisIso (pX : X ⟶ Spec (CommRingCat.of R))
    (s : Type) [Fintype s] (j : Nat) :
    characterExteriorSource pX s j ≅ SheafOfModules.free (Set.powersetCard s j) :=
  coefficientSheafBasisIso pX (characterCoefficientModule R s j)
    (characterCoefficientBasis R s j)

def characterExteriorSourceBiproductIso (pX : X ⟶ Spec (CommRingCat.of R))
    (s : Type) [Fintype s] (j : Nat) :
    characterExteriorSource pX s j ≅
      biproduct (fun _ : Set.powersetCard s j =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  classical
  exact characterExteriorSourceBasisIso pX s j ≪≫
    (biproduct.isoCoproduct
      (fun _ : Set.powersetCard s j => (SheafOfModules.unit X.ringCatSheaf : X.Modules))).symm

theorem characterIndex_isEmpty (s : Type) [Fintype s] (j : Nat)
    (h : Fintype.card s < j) : IsEmpty (Set.powersetCard s j) := by
  rw [Set.powersetCard.eq_empty_iff.mpr (by simpa only [Nat.card_eq_fintype_card] using h)]
  infer_instance

theorem characterExteriorSource_isZero (pX : X ⟶ Spec (CommRingCat.of R))
    (s : Type) [Fintype s] (j : Nat) (h : Fintype.card s < j) :
    IsZero (characterExteriorSource pX s j) := by
  classical
  let := characterIndex_isEmpty s j h
  have hz : IsZero
      (biproduct (fun _ : Set.powersetCard s j =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules))) := by
    rw [IsZero.iff_id_eq_zero, ← biproduct.total]
    simp
  exact hz.of_iso (characterExteriorSourceBiproductIso pX s j)

end Projective.GeometricCohomology.ToricRowsSupport
