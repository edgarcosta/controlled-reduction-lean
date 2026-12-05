import PoleReduction.DifferentialForms.SheafExteriorOperations.Tilde
import PoleReduction.DifferentialForms.SheafExteriorOperations.Pullback
import PoleReduction.DifferentialForms.SheafFormsAffine.Cotangent

/-! Affine form sections and open restriction from cotangent and exterior comparisons. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {X Y : Scheme}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

theorem omegaPullback_eq_exteriorPullback
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (h : g ≫ pY = pX) (q : Nat) :
    omegaPullback pY pX g h q =
      (sheafExteriorPullbackIso g (cotangentSheaf pY) q).hom ≫
        sheafExteriorMap (cotangentPullback pY pX g h) q := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (omegaPullback pY pX g h q) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (sheafExteriorPullbackHom g (cotangentSheaf pY) q ≫
          sheafExteriorMap (cotangentPullback pY pX g h) q)
  rw [homEquiv_sheafExteriorPullbackHom_comp, cotangentPullback, Equiv.apply_symm_apply]
  exact omegaPullback_adjoint pY pX g h q

def sheafExteriorMapIso {M N : X.Modules} (e : M ≅ N) (q : Nat) :
    sheafExterior M q ≅ sheafExterior N q where
  hom := sheafExteriorMap e.hom q
  inv := sheafExteriorMap e.inv q
  hom_inv_id := by rw [← sheafExteriorMap_comp, e.hom_inv_id, sheafExteriorMap_id]
  inv_hom_id := by rw [← sheafExteriorMap_comp, e.inv_hom_id, sheafExteriorMap_id]

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

set_option backward.isDefEq.respectTransparency true in
def omega_affine_iso (q : Nat) :
    omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q ≅
      tilde (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) :=
  sheafExteriorMapIso (cotangentAffineIso R A) q ≪≫
    sheafExteriorTildeIso (ModuleCat.of A (KaehlerDifferential R A)) q

set_option backward.isDefEq.respectTransparency true in
def omega_affine_sections (q : Nat) :
    SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤ ≃ₗ[R]
        Projective.DifferentialForms.Forms R A q :=
  (((TopCat.Sheaf.forget (ModuleCat R) (Spec (CommRingCat.of A)) ⋙
    (evaluation _ _).obj (op ⊤)).mapIso
      ((baseLinear _).mapIso (omega_affine_iso R A q))).toLinearEquiv).trans
    (tildeTopSectionsLinearEquiv R A
      (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)))

variable {R} (pX : X ⟶ Spec (CommRingCat.of R))
  (j : Y ⟶ X) [IsOpenImmersion j]

def omegaRestrictIso (q : Nat) : (omega pX q).restrict j ≅ omega (j ≫ pX) q :=
  sheafExteriorRestrictIso j (cotangentSheaf pX) q ≪≫
    sheafExteriorMapIso (cotangentRestrictIso pX j) q

theorem omegaRestrictIso_hom (q : Nat) :
    (omegaRestrictIso pX j q).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (omega pX q) ≫
        omegaPullback pX (j ≫ pX) j rfl q := by
  dsimp only [omegaRestrictIso, Iso.trans_hom, sheafExteriorMapIso]
  rw [sheafExteriorRestrictIso_hom_pullback, cotangentRestrictIso_hom,
    sheafExteriorMap_comp, omegaPullback_eq_exteriorPullback]
  simp only [← Category.assoc]
  rw [Category.assoc _ _ (sheafExteriorMap
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app (cotangentSheaf pX)) q),
    ← sheafExteriorMap_comp, Iso.inv_hom_id_app, sheafExteriorMap_id, Category.comp_id]
  rfl

section Generators

variable {A}
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

theorem omega_affine_iso_hom_section (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj U)
    (t : Fin q → (Spec (CommRingCat.of A)).presheaf.obj U) :
    (omega_affine_iso R A q).hom.val.app U
      (a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q U
          (fun i => (cotangentDerivation _).d (t i))) =
      a • (sheafExteriorTildeIso (ModuleCat.of A (KaehlerDifferential R A)) q).hom.val.app U
        (sheafExteriorSection _ q U (fun i => (cotangentAffineDerivation R A).d (t i))) := by
  rw [map_smul]
  change a • (sheafExteriorTildeIso _ q).hom.val.app U
    ((sheafExteriorMap (cotangentAffineIso R A).hom q).val.app U _) = _
  rw [sheafExteriorMap_section]
  simp only [cotangentAffineIso_hom_d]

theorem omega_affine_iso_inv_section (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj U)
    (t : Fin q → (Spec (CommRingCat.of A)).presheaf.obj U) :
    (omega_affine_iso R A q).inv.val.app U
      (a • (sheafExteriorTildeIso (ModuleCat.of A (KaehlerDifferential R A)) q).hom.val.app U
        (sheafExteriorSection _ q U (fun i => (cotangentAffineDerivation R A).d (t i)))) =
      a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q U
          (fun i => (cotangentDerivation _).d (t i)) := by
  rw [← omega_affine_iso_hom_section]
  exact congrArg (fun f : omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q ⟶
      omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q =>
    f.val.app U (a • sheafExteriorSection (cotangentSheaf _) q U
      (fun i => (cotangentDerivation _).d (t i)))) (omega_affine_iso R A q).hom_inv_id

set_option backward.isDefEq.respectTransparency true in
theorem omega_affine_iso_hom_generator (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (a : A) (t : Fin q → A) :
    (omega_affine_iso R A q).hom.val.app (op U)
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op U)
          (fun i => (cotangentDerivation _).d
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (t i)))) =
      tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) U
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) := by
  erw [omega_affine_iso_hom_section]
  have ht : (fun i => (cotangentAffineDerivation R A).d
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (t i))) =
      (fun i => tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (KaehlerDifferential R A)) U (KaehlerDifferential.D R A (t i))) := by
    funext i
    exact (cotangentAffineIso_hom_d R A (op U) _).symm.trans
      (cotangentAffineIso_hom_algebraMap R A U (t i))
  rw [ht]
  erw [sheafExteriorTildeIso_hom_section]
  exact (tilde.toOpen (R := CommRingCat.of A)
    (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) U).hom.map_smul a _ |>.symm

set_option backward.isDefEq.respectTransparency true in
theorem omega_affine_iso_inv_generator (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (a : A) (t : Fin q → A) :
    (omega_affine_iso R A q).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) U
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) =
      algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op U)
          (fun i => (cotangentDerivation _).d
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (t i))) := by
  erw [← omega_affine_iso_hom_generator]
  exact congrArg (fun f : omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q ⟶
      omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q =>
    f.val.app (op U) (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) a •
      sheafExteriorSection (cotangentSheaf _) q (op U)
        (fun i => (cotangentDerivation _).d
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (t i)))))
    (omega_affine_iso R A q).hom_inv_id

theorem omega_affine_sections_generator (q : Nat) (a : A) (t : Fin q → A) :
    omega_affine_sections R A q
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t i)))) =
        a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)) := by
  change tildeTopSectionsLinearEquiv R A _
    ((omega_affine_iso R A q).hom.val.app (op ⊤) _) = _
  rw [omega_affine_iso_hom_generator, tildeTopSectionsLinearEquiv_toOpen]

theorem omega_affine_sections_symm_generator (q : Nat) (a : A) (t : Fin q → A) :
    (omega_affine_sections R A q).symm
      (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a •
        sheafExteriorSection (cotangentSheaf
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) q (op ⊤)
          (fun i => (cotangentDerivation _).d
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t i))) := by
  apply (omega_affine_sections R A q).injective
  rw [LinearEquiv.apply_symm_apply, omega_affine_sections_generator]

end Generators

section Degrees
variable {A}

theorem sheafExteriorMap_zero {M N : X.Modules} (f : M ⟶ N) :
    sheafExteriorMap f 0 ≫ (sheafExteriorZeroIso N).hom =
      (sheafExteriorZeroIso M).hom := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorZeroIso N).hom.val.app U
    ((sheafExteriorMap f 0).val.app U _) = _
  rw [sheafExteriorMap_section, sheafExteriorZeroIso_section, sheafExteriorZeroIso_section]

theorem sheafExteriorMap_one {M N : X.Modules} (f : M ⟶ N) :
    sheafExteriorMap f 1 ≫ (sheafExteriorOneIso N).hom =
      (sheafExteriorOneIso M).hom ≫ f := by
  apply sheafExterior_hom_ext
  intro U v
  change (sheafExteriorOneIso N).hom.val.app U
    ((sheafExteriorMap f 1).val.app U _) =
      f.val.app U ((sheafExteriorOneIso M).hom.val.app U _)
  rw [sheafExteriorMap_section, sheafExteriorOneIso_section, sheafExteriorOneIso_section]

theorem omega_affine_iso_one :
    (omega_affine_iso R A 1).hom ≫ tilde.map (R := CommRingCat.of A)
      (exteriorPower.oneEquiv A (KaehlerDifferential R A)).toModuleIso.hom =
        (omegaOneIso (Spec.map (CommRingCat.ofHom (algebraMap R A)))).hom ≫
          (cotangentAffineIso R A).hom := by
  change (sheafExteriorMap (cotangentAffineIso R A).hom 1 ≫
    (sheafExteriorTildeIso _ 1).hom) ≫ _ = _
  rw [Category.assoc, sheafExteriorTildeIso_one, sheafExteriorMap_one]
  rfl

theorem omega_affine_iso_zero : omega_affine_iso R A 0 = omega_affine_zero_iso R A := by
  let e := (tilde.functor (CommRingCat.of A)).mapIso
    (exteriorPower.zeroEquiv A (KaehlerDifferential R A)).toModuleIso ≪≫
      tildeSelf (R := CommRingCat.of A)
  have he : (omega_affine_iso R A 0).hom ≫ e.hom =
      (omegaZeroIso (Spec.map (CommRingCat.ofHom (algebraMap R A)))).hom := by
    change (sheafExteriorMap (cotangentAffineIso R A).hom 0 ≫
      (sheafExteriorTildeIso _ 0).hom) ≫ e.hom = _
    rw [Category.assoc]
    change sheafExteriorMap (cotangentAffineIso R A).hom 0 ≫
      ((sheafExteriorTildeIso _ 0).hom ≫ tilde.map (R := CommRingCat.of A)
        (exteriorPower.zeroEquiv A (KaehlerDifferential R A)).toModuleIso.hom ≫
          (tildeSelf (R := CommRingCat.of A)).hom) = _
    rw [sheafExteriorTildeIso_zero, sheafExteriorMap_zero]
    rfl
  apply Iso.ext
  apply (cancel_mono e.hom).mp
  rw [he]
  change _ = ((omegaZeroIso _ ≪≫ (tildeSelf (R := CommRingCat.of A)).symm ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      (exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm.toModuleIso).hom) ≫ e.hom
  change _ = (omegaZeroIso _).hom ≫ e.inv ≫ e.hom
  rw [Iso.inv_hom_id, Category.comp_id]

end Degrees

section ChartSections

private theorem restrict_baseScalars (U : Y.Opens) (r : R) :
    (j.appIso U).inv ((baseScalars (j ≫ pX)).app (op U) r) =
      (baseScalars pX).app (op (j ''ᵁ U)) r := by
  have he : (j.appIso U).hom ((baseScalars pX).app (op (j ''ᵁ U)) r) =
      (baseScalars (j ≫ pX)).app (op U) r := by
    rw [Scheme.Hom.appIso_hom]
    change Y.presheaf.map _
      (j.app (j ''ᵁ U) ((baseScalars pX).app (op (j ''ᵁ U)) r)) = _
    rw [baseScalars_pushforward pX (j ≫ pX) j rfl]
    change (((baseScalars (j ≫ pX)).app (op (j ⁻¹ᵁ j ''ᵁ U)) ≫
      Y.presheaf.map (eqToHom (j.preimage_image_eq U).symm).op) r) = _
    rw [← NatTrans.naturality]
    rfl
  rw [← he, ← CommRingCat.comp_apply, Iso.hom_inv_id]
  rfl

def baseLinearRestrictSections (M : X.Modules) (U : Y.Opens) :
    SecR pX M (j ''ᵁ U) ≃ₗ[R] SecR (j ≫ pX) (M.restrict j) U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    change (baseScalars pX).app (op (j ''ᵁ U)) r • (show M.val.obj (op (j ''ᵁ U)) from s) =
      (j.appIso U).inv ((baseScalars (j ≫ pX)).app (op U) r) •
        (show M.val.obj (op (j ''ᵁ U)) from s)
    rw [restrict_baseScalars]

def omegaOpenSections (q : Nat) :
    SecR pX (omega pX q) j.opensRange ≃ₗ[R]
      SecR (j ≫ pX) (omega (j ≫ pX) q) ⊤ :=
  ((((baseLinear pX).obj (omega pX q)).obj.mapIso
    (eqToIso j.image_top_eq_opensRange).op).toLinearEquiv).trans
      ((baseLinearRestrictSections pX j (omega pX q) ⊤).trans
        (((TopCat.Sheaf.forget (ModuleCat R) Y ⋙
          (evaluation _ _).obj (op ⊤)).mapIso
            ((baseLinear (j ≫ pX)).mapIso (omegaRestrictIso pX j q))).toLinearEquiv))

def baseLinearRestrictSectionsOver
    (pY : Y ⟶ Spec (CommRingCat.of R)) (h : j ≫ pX = pY) (M : X.Modules) (U : Y.Opens) :
    SecR pX M (j ''ᵁ U) ≃ₗ[R] SecR pY (M.restrict j) U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    subst pY
    change (baseScalars pX).app (op (j ''ᵁ U)) r •
        (show M.val.obj (op (j ''ᵁ U)) from s) =
      (j.appIso U).inv ((baseScalars (j ≫ pX)).app (op U) r) •
        (show M.val.obj (op (j ''ᵁ U)) from s)
    rw [restrict_baseScalars]

def omegaOpenSectionsOver (pY : Y ⟶ Spec (CommRingCat.of R))
    (h : j ≫ pX = pY) (q : Nat) :
    SecR pX (omega pX q) j.opensRange ≃ₗ[R] SecR pY (omega pY q) ⊤ :=
  ((((baseLinear pX).obj (omega pX q)).obj.mapIso
    (eqToIso j.image_top_eq_opensRange).op).toLinearEquiv).trans
      ((baseLinearRestrictSectionsOver pX j pY h (omega pX q) ⊤).trans
        (((TopCat.Sheaf.forget (ModuleCat R) Y ⋙
          (evaluation _ _).obj (op ⊤)).mapIso ((baseLinear pY).mapIso
            (omegaRestrictIso pX j q ≪≫ eqToIso (congrArg (fun p => omega p q) h)))).toLinearEquiv))

variable {A}

set_option backward.isDefEq.respectTransparency true in
def omegaChartSections
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    SecR pX (omega pX q) i.opensRange ≃ₗ[R] Projective.DifferentialForms.Forms R A q :=
  (omegaOpenSectionsOver pX i _ hi q).trans (omega_affine_sections R A q)

end ChartSections

section AffineNaturality
open Projective.DifferentialForms

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "k" => Spec.map (CommRingCat.ofHom φ.toRingHom)

private theorem top_algebraMap (a : A) :
    algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
  change (Spec (CommRingCat.of A)).presheaf.map (𝟙 (op ⊤))
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem affine_appTop (a : A) :
    (k).appTop (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) =
      algebraMap B ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤)) (φ a) := by
  rw [top_algebraMap, top_algebraMap]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm a

theorem omega_affine_sections_natural (h : k ≫ pA = pB) (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R B q (omegaPullbackTopSections pA pB k h q s) =
      formMapOfHom R A B φ q (omega_affine_sections R A q s) := by
  let F := (omega_affine_sections R B q).toLinearMap.comp
    ((omegaPullbackTopSections pA pB k h q).comp (omega_affine_sections R A q).symm.toLinearMap)
  have hh : F = formMapOfHom R A B φ q := by
    apply forms_linearMap_ext_general R A q
    intro a t
    change omega_affine_sections R B q (omegaPullbackTopSections pA pB k h q
      ((omega_affine_sections R A q).symm _)) = _
    rw [omega_affine_sections_symm_generator, omegaPullbackTopSections_generator]
    simp only [affine_appTop]
    rw [omega_affine_sections_generator, formMapOfHom_smul, formMapOfHom_exact_wedge]
  simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using LinearMap.congr_fun hh (omega_affine_sections R A q s)

theorem omega_affine_sections_inv_natural (h : k ≫ pA = pB) (q : Nat)
    (w : Forms R A q) :
    omegaPullbackTopSections pA pB k h q ((omega_affine_sections R A q).symm w) =
      (omega_affine_sections R B q).symm (formMapOfHom R A B φ q w) := by
  apply (omega_affine_sections R B q).injective
  rw [omega_affine_sections_natural, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end AffineNaturality

section Localization
open Projective.DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap A B))

theorem omega_affine_structure : k ≫ pA = pB := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

private theorem formMapOfHom_algebraMap (q : Nat) :
    formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q = formMap R A B q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge, formMap_smul, formMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl

theorem omega_affine_localization (T : Submonoid A) [IsLocalization T B]
    (h : k ≫ pA = pB) (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R B q (omegaPullbackTopSections pA pB k h q s) =
      formMapAlgebraLinear R A B q (omega_affine_sections R A q s) := by
  have hn := omega_affine_sections_natural R A B (IsScalarTower.toAlgHom R A B) h q s
  rw [formMapOfHom_algebraMap] at hn
  exact hn

set_option backward.isDefEq.respectTransparency true in
theorem omega_affine_localizedModule (T : Submonoid A) [IsLocalization T B] (q : Nat) :
    IsLocalizedModule T (formMapAlgebraLinear R A B q) :=
  formMap_isLocalizedModule R A B T q

end Localization

section OpenLaws

variable {A}

theorem omegaRestrictIso_hom_section (q : Nat) (U : Y.Opens)
    (t : Fin q → X.presheaf.obj (op (j ''ᵁ U))) :
    (omegaRestrictIso pX j q).hom.val.app (op U)
      (sheafExteriorSection (cotangentSheaf pX) q (op (j ''ᵁ U))
        (fun i => (cotangentDerivation pX).d (t i))) =
      sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op U)
        (fun i => (cotangentDerivation (j ≫ pX)).d ((j.appIso U).hom (t i))) := by
  change (sheafExteriorMap (cotangentRestrictIso pX j).hom q).val.app (op U)
    ((sheafExteriorRestrictIso j (cotangentSheaf pX) q).hom.val.app (op U) _) = _
  erw [sheafExteriorRestrictIso_hom_section, sheafExteriorMap_section]
  congr 1
  funext i
  change (cotangentRestrictIso pX j).hom.val.app (op U)
    ((cotangentDerivation pX).d (t i)) = _
  exact cotangentRestrictIso_hom_d pX j (op U) (t i)

theorem omegaRestrictIso_inv_section (q : Nat) (U : Y.Opens)
    (t : Fin q → Y.presheaf.obj (op U)) :
    (omegaRestrictIso pX j q).inv.val.app (op U)
      (sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op U)
        (fun i => (cotangentDerivation (j ≫ pX)).d (t i))) =
      sheafExteriorSection (cotangentSheaf pX) q (op (j ''ᵁ U))
        (fun i => (cotangentDerivation pX).d ((j.appIso U).inv (t i))) := by
  change (sheafExteriorRestrictIso j (cotangentSheaf pX) q).inv.val.app (op U)
    ((sheafExteriorMap (cotangentRestrictIso pX j).inv q).val.app (op U) _) = _
  rw [sheafExteriorMap_section]
  simp only [cotangentRestrictIso_inv_d]
  exact sheafExteriorRestrictIso_inv_section j (cotangentSheaf pX) q U _

theorem omegaRestrictIso_hom_restrict (q : Nat) {U V : Y.Opensᵒᵖ} (f : U ⟶ V)
    (s : ((omega pX q).restrict j).val.obj U) :
    (omega (j ≫ pX) q).val.map f ((omegaRestrictIso pX j q).hom.val.app U s) =
      (omegaRestrictIso pX j q).hom.val.app V (((omega pX q).restrict j).val.map f s) :=
  (PresheafOfModules.naturality_apply (omegaRestrictIso pX j q).hom.val f s).symm

theorem omegaRestrictIso_inv_restrict (q : Nat) {U V : Y.Opensᵒᵖ} (f : U ⟶ V)
    (s : (omega (j ≫ pX) q).val.obj U) :
    ((omega pX q).restrict j).val.map f ((omegaRestrictIso pX j q).inv.val.app U s) =
      (omegaRestrictIso pX j q).inv.val.app V ((omega (j ≫ pX) q).val.map f s) :=
  (PresheafOfModules.naturality_apply (omegaRestrictIso pX j q).inv.val f s).symm

private theorem exterior_structure_eq {p p' : X ⟶ Spec (CommRingCat.of R)}
    (h : p = p') (q : Nat) :
    sheafExteriorMap (eqToHom (congrArg cotangentSheaf h)) q =
      eqToHom (congrArg (fun p => omega p q) h) := by
  subst p'
  exact sheafExteriorMap_id q

theorem omegaRestrictIso_id (q : Nat) :
    omegaRestrictIso pX (𝟙 X) q ≪≫
        eqToIso (congrArg (fun p => omega p q) (Category.id_comp pX)) =
      (Scheme.Modules.restrictFunctorId (X := X)).app (omega pX q) := by
  apply Iso.ext
  change ((sheafExteriorRestrictIso (𝟙 X) (cotangentSheaf pX) q).hom ≫
    sheafExteriorMap (cotangentRestrictIso pX (𝟙 X)).hom q) ≫ _ = _
  dsimp only [eqToIso.hom]
  rw [Category.assoc, ← exterior_structure_eq (Category.id_comp pX) q,
    ← sheafExteriorMap_comp]
  have hh := congrArg Iso.hom (cotangentRestrictIso_id pX)
  dsimp only [Iso.trans_hom, eqToIso.hom] at hh
  rw [hh]
  exact sheafExteriorRestrictIso_id (cotangentSheaf pX) q

theorem omegaRestrictIso_comp {Z : Scheme} (i : Z ⟶ Y) [IsOpenImmersion i] (q : Nat) :
    omegaRestrictIso pX (i ≫ j) q ≪≫
        eqToIso (congrArg (fun p => omega p q) (Category.assoc i j pX)) =
      (Scheme.Modules.restrictFunctorComp i j).app (omega pX q) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso (omegaRestrictIso pX j q) ≪≫
          omegaRestrictIso (j ≫ pX) i q := by
  apply Iso.ext
  change ((sheafExteriorRestrictIso (i ≫ j) (cotangentSheaf pX) q).hom ≫
    sheafExteriorMap (cotangentRestrictIso pX (i ≫ j)).hom q) ≫ _ = _
  dsimp only [eqToIso.hom]
  rw [Category.assoc, ← exterior_structure_eq (Category.assoc i j pX) q,
    ← sheafExteriorMap_comp]
  have hc := congrArg Iso.hom (cotangentRestrictIso_comp pX j i)
  dsimp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom] at hc
  rw [hc]
  change (sheafExteriorRestrictIso (i ≫ j) (cotangentSheaf pX) q).hom ≫
      sheafExteriorMap ((Scheme.Modules.restrictFunctorComp i j).hom.app (cotangentSheaf pX) ≫
        (Scheme.Modules.restrictFunctor i).map (cotangentRestrictIso pX j).hom ≫
          (cotangentRestrictIso (j ≫ pX) i).hom) q =
    (Scheme.Modules.restrictFunctorComp i j).hom.app (omega pX q) ≫
      (Scheme.Modules.restrictFunctor i).map
        ((sheafExteriorRestrictIso j (cotangentSheaf pX) q).hom ≫
          sheafExteriorMap (cotangentRestrictIso pX j).hom q) ≫
        (sheafExteriorRestrictIso i (cotangentSheaf (j ≫ pX)) q).hom ≫
          sheafExteriorMap (cotangentRestrictIso (j ≫ pX) i).hom q
  rw [Functor.map_comp]
  simp only [sheafExteriorMap_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor i).map
      (sheafExteriorMap (cotangentRestrictIso pX j).hom q)),
    sheafExteriorRestrictIso_natural]
  simp only [← Category.assoc]
  have he := sheafExteriorRestrictIso_comp i j (cotangentSheaf pX) q
  exact congrArg (fun f => (f ≫ sheafExteriorMap
    ((Scheme.Modules.restrictFunctor i).map (cotangentRestrictIso pX j).hom) q) ≫
      sheafExteriorMap (cotangentRestrictIso (j ≫ pX) i).hom q) he.symm

end OpenLaws

section ChartGenerators

theorem omegaRestrictIso_inv_generator (q : Nat) (U : Y.Opens) (a : Y.presheaf.obj (op U))
    (t : Fin q → Y.presheaf.obj (op U)) :
    (omegaRestrictIso pX j q).inv.val.app (op U)
      (a • sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op U)
        (fun i => (cotangentDerivation (j ≫ pX)).d (t i))) =
      (j.appIso U).inv a • sheafExteriorSection (cotangentSheaf pX) q (op (j ''ᵁ U))
        (fun i => (cotangentDerivation pX).d ((j.appIso U).inv (t i))) := by
  rw [map_smul, omegaRestrictIso_inv_section]
  rfl

theorem omegaOpenSections_symm_generator (q : Nat) (a : Y.presheaf.obj (op ⊤))
    (t : Fin q → Y.presheaf.obj (op ⊤)) :
    (omegaOpenSections pX j q).symm
      (a • sheafExteriorSection (cotangentSheaf (j ≫ pX)) q (op ⊤)
        (fun i => (cotangentDerivation (j ≫ pX)).d (t i))) =
      (IsOpenImmersion.ΓIsoTop j).hom a •
        sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
          (fun i => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop j).hom (t i))) := by
  change (omega pX q).val.map (eqToHom j.image_top_eq_opensRange.symm).op
    ((omegaRestrictIso pX j q).inv.val.app (op ⊤) _) = _
  rw [omegaRestrictIso_inv_generator]
  erw [map_smul, sheafExteriorSection_restrict]
  change _ = X.presheaf.map (eqToHom j.image_top_eq_opensRange.symm).op ((j.appIso ⊤).inv a) •
    sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
      (fun i => (cotangentDerivation pX).d
        (X.presheaf.map (eqToHom j.image_top_eq_opensRange.symm).op ((j.appIso ⊤).inv (t i))))
  congr 2
  funext i
  exact ((cotangentDerivation pX).d_map _ _).symm

theorem omegaOpenSectionsOver_symm_generator (pY : Y ⟶ Spec (CommRingCat.of R))
    (h : j ≫ pX = pY) (q : Nat) (a : Y.presheaf.obj (op ⊤))
    (t : Fin q → Y.presheaf.obj (op ⊤)) :
    (omegaOpenSectionsOver pX j pY h q).symm
      (a • sheafExteriorSection (cotangentSheaf pY) q (op ⊤)
        (fun l => (cotangentDerivation pY).d (t l))) =
      (IsOpenImmersion.ΓIsoTop j).hom a •
        sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
          (fun l => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop j).hom (t l))) := by
  subst pY
  exact omegaOpenSections_symm_generator pX j q a t

variable {A}
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

set_option backward.isDefEq.respectTransparency true in
theorem omegaChartSections_symm_generator
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (a : A) (t : Fin q → A) :
    (omegaChartSections pX i hi q).symm
      (a • exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l))) =
      (IsOpenImmersion.ΓIsoTop i).hom
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) •
        sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun l => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l)))) := by
  have ha := omega_affine_sections_symm_generator (R := R) (A := A) q a t
  have hb := omegaOpenSectionsOver_symm_generator pX i _ hi q
    (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a)
    (fun l => algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l))
  exact (congrArg (omegaOpenSectionsOver pX i _ hi q).symm ha).trans hb

set_option backward.isDefEq.respectTransparency true in
theorem omegaChartSections_generator
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (a : A) (t : Fin q → A) :
    omegaChartSections pX i hi q
      ((IsOpenImmersion.ΓIsoTop i).hom
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) •
        sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun l => (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l))))) =
      a • exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l)) := by
  exact (omegaChartSections pX i hi q).eq_symm_apply.mp
    (omegaChartSections_symm_generator pX i hi q a t).symm

end ChartGenerators

section ChartRings

variable {X Y Z : Scheme} (i : Y ⟶ X) [IsOpenImmersion i]
  (j : Z ⟶ X) [IsOpenImmersion j] (k : Z ⟶ Y) (h : k ≫ i = j)

private theorem chartRingIso_inv : (IsOpenImmersion.ΓIsoTop i).inv =
    i.appLE i.opensRange ⊤ (by rw [i.preimage_opensRange]) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

include h

theorem omegaChartRange_le : j.opensRange ≤ i.opensRange := by
  subst j
  rintro x ⟨z, rfl⟩
  exact ⟨k z, rfl⟩

private theorem chartRingIso_natural (a : Y.presheaf.obj (op ⊤)) :
    X.presheaf.map (homOfLE (omegaChartRange_le i j k h)).op ((IsOpenImmersion.ΓIsoTop i).hom a) =
      (IsOpenImmersion.ΓIsoTop j).hom (k.appTop a) := by
  have hs : X.presheaf.map (homOfLE (omegaChartRange_le i j k h)).op ≫
      (IsOpenImmersion.ΓIsoTop j).inv = (IsOpenImmersion.ΓIsoTop i).inv ≫ k.appTop := by
    rw [chartRingIso_inv, chartRingIso_inv, Scheme.Hom.map_appLE]
    change j.appLE i.opensRange ⊤ _ = i.appLE i.opensRange ⊤ _ ≫ k.app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    subst j
    rfl
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  change (IsOpenImmersion.ΓIsoTop j).inv _ = (IsOpenImmersion.ΓIsoTop j).inv _
  rw [← CommRingCat.comp_apply, hs]
  change k.appTop ((IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a)) = _
  rw [show (IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a) = a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id a]
  exact (ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _).symm

end ChartRings

section ChartNaturality
open Projective.DifferentialForms
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (φ : A →ₐ[R] B) (hf : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = j)
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

include hf

set_option backward.isDefEq.respectTransparency true in
private theorem chartCoordinateMap (q : Nat) :
    (((((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ hf)).op)).hom.comp
        (omegaChartSections pX i hi q).symm.toLinearMap) =
      (omegaChartSections pX j hj q).symm.toLinearMap.comp (formMapOfHom R A B φ q) := by
  let res := ((((baseLinear pX).obj (omega pX q)).obj.map
    (homOfLE (omegaChartRange_le i j _ hf)).op)).hom
  let F := res.comp (omegaChartSections pX i hi q).symm.toLinearMap
  have hh : F = (omegaChartSections pX j hj q).symm.toLinearMap.comp
      (formMapOfHom R A B φ q) := by
    apply forms_linearMap_ext_general R A q
    intro a t
    change res ((omegaChartSections pX i hi q).symm _) =
      (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q _)
    rw [omegaChartSections_symm_generator, formMapOfHom_smul, formMapOfHom_exact_wedge,
      omegaChartSections_symm_generator]
    change (omega pX q).val.map (homOfLE (omegaChartRange_le i j _ hf)).op _ = _
    erw [((omega pX q).val.map (homOfLE (omegaChartRange_le i j _ hf)).op).hom.map_smul,
      sheafExteriorSection_restrict]
    change X.presheaf.map (homOfLE (omegaChartRange_le i j _ hf)).op
        ((IsOpenImmersion.ΓIsoTop i).hom
          (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a)) •
        sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
          (fun l => (cotangentSheaf pX).val.map (homOfLE (omegaChartRange_le i j _ hf)).op
            ((cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
              (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l))))) = _
    have ht (l : Fin q) :
        (cotangentSheaf pX).val.map (homOfLE (omegaChartRange_le i j _ hf)).op
          ((cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop i).hom
            (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l)))) =
        (cotangentDerivation pX).d ((IsOpenImmersion.ΓIsoTop j).hom
          (algebraMap B ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤)) (φ (t l)))) := by
      calc
        _ = (cotangentDerivation pX).d
            (X.presheaf.map (homOfLE (omegaChartRange_le i j _ hf)).op
              ((IsOpenImmersion.ΓIsoTop i).hom
                (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (t l)))) :=
          ((cotangentDerivation pX).d_map _ _).symm
        _ = _ := by
          congr 1
          rw [chartRingIso_natural i j _ hf, affine_appTop]
    simp only [ht, chartRingIso_natural i j _ hf, affine_appTop]
  exact hh

set_option backward.isDefEq.respectTransparency true in
theorem omegaChartSections_natural (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX j hj q
      ((((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ hf)).op) s) =
      formMapOfHom R A B φ q (omegaChartSections pX i hi q s) := by
  obtain ⟨w, rfl⟩ := (omegaChartSections pX i hi q).symm.surjective s
  apply (omegaChartSections pX j hj q).eq_symm_apply.mp
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (chartCoordinateMap R A B pX i j hi hj φ hf q) w

end ChartNaturality

section AffineCoherence
open Projective.DifferentialForms
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

theorem omega_affine_sections_id (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R A q
      (omegaPullbackTopSections pA pA (𝟙 _) (by simp) q s) = omega_affine_sections R A q s := by
  rw [omegaPullbackTopSections_id]
  rfl

def omegaAffineBasicChartIso (f : A) (q : Nat) := by
  let L := Localization.Away f
  letI : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  let e := basicOpenIsoSpecAway (R := CommRingCat.of A) f
  let pL := Spec.map (CommRingCat.ofHom (algebraMap R L))
  have hs : Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ pA = pL := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have he : e.hom ≫ pL =
      (Scheme.Opens.ι (X := Spec (CommRingCat.of A)) (PrimeSpectrum.basicOpen f)) ≫ pA := by
    rw [← hs, ← Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  exact omegaRestrictIso pA (Scheme.Opens.ι (PrimeSpectrum.basicOpen f)) q ≪≫
    eqToIso (congrArg (fun p => omega p q) he.symm) ≪≫
    (omegaRestrictIso pL e.hom q).symm ≪≫
    (Scheme.Modules.restrictFunctor e.hom).mapIso (omega_affine_iso R L q)

variable (B C : Type) [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "pC" => Spec.map (CommRingCat.ofHom (algebraMap R C))
local notation "kAB" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "kBC" => Spec.map (CommRingCat.ofHom ψ.toRingHom)

theorem omega_affine_sections_comp (hφ : kAB ≫ pA = pB) (hψ : kBC ≫ pB = pC)
    (q : Nat) (s : SecR pA (omega pA q) ⊤) :
    omega_affine_sections R C q
      (omegaPullbackTopSections pB pC kBC hψ q
        (omegaPullbackTopSections pA pB kAB hφ q s)) =
      formMapOfHom R B C ψ q (formMapOfHom R A B φ q (omega_affine_sections R A q s)) :=
  (omega_affine_sections_natural R B C ψ hψ q _).trans
    (congrArg (formMapOfHom R B C ψ q) (omega_affine_sections_natural R A B φ hφ q s))

end AffineCoherence

section ChartOverlap
open Projective.DifferentialForms
variable (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (l : Spec (CommRingCat.of C) ⟶ X) [hlOpen : IsOpenImmersion l]
  (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (hl : l ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R C)))
  (φ : A →ₐ[R] C) (ψ : B →ₐ[R] C)
  (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = l)
  (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = l)

include hlOpen hl hφ hψ

set_option backward.isDefEq.respectTransparency true in
theorem omegaChartSections_overlap (q : Nat) (U : X.Opens)
    (hiU : i.opensRange ≤ U) (hjU : j.opensRange ≤ U) (s : SecR pX (omega pX q) U) :
    formMapOfHom R A C φ q
      (omegaChartSections pX i hi q
        ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hiU).op) s)) =
    formMapOfHom R B C ψ q
      (omegaChartSections pX j hj q
        ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hjU).op) s)) := by
  rw [← omegaChartSections_natural R A C pX i l hi hl φ hφ,
    ← omegaChartSections_natural R B C pX j l hj hl ψ hψ]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

end ChartOverlap
section AffineNormalization
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

set_option backward.isDefEq.respectTransparency true in
theorem omega_affine_iso_top_generator (q : Nat) (a : A) (t : Fin q → A) :
    (omega_affine_iso R A q).hom.val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf pA) q (op ⊤)
          (fun i => (cotangentDerivation pA).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      tilde.toOpen (R := CommRingCat.of A)
        (ModuleCat.of A (Projective.DifferentialForms.Forms R A q)) ⊤
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) := by
  simpa only [top_algebraMap] using
    omega_affine_iso_hom_generator (R := R) (A := A) q ⊤ a t

theorem omega_affine_sections_top_generator (q : Nat) (a : A) (t : Fin q → A) :
    omega_affine_sections R A q
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf pA) q (op ⊤)
          (fun i => (cotangentDerivation pA).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i)))) =
      a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)) := by
  simpa only [top_algebraMap] using
    omega_affine_sections_generator (R := R) (A := A) q a t

theorem omega_affine_sections_symm_top_generator (q : Nat) (a : A) (t : Fin q → A) :
    (omega_affine_sections R A q).symm
      (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
        sheafExteriorSection (cotangentSheaf pA) q (op ⊤)
          (fun i => (cotangentDerivation pA).d
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (t i))) := by
  simpa only [top_algebraMap] using
    omega_affine_sections_symm_generator (R := R) (A := A) q a t

end AffineNormalization
end Projective.GeometricCohomology
