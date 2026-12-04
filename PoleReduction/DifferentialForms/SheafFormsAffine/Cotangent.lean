import PoleReduction.DifferentialForms.SheafFormsAffine.Core
import PoleReduction.DifferentialForms.SheafFormsPullback.Core

/-! Cotangent pullback and open restriction through relative derivations. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

def cotangentPullback :
    (Scheme.Modules.pullback g).obj (cotangentSheaf pY) ⟶ cotangentSheaf pX :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (cotangentPushforward pY pX g h)

theorem cotangentPullback_adjoint :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (cotangentSheaf pY) ≫
        (Scheme.Modules.pushforward g).map (cotangentPullback pY pX g h) =
      cotangentPushforward pY pX g h := by
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (cotangentPullback pY pX g h) = _
  exact Equiv.apply_symm_apply _ _

theorem cotangentPullback_adjoint_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (cotangentSheaf pY) ≫
      (Scheme.Modules.pushforward g).map (cotangentPullback pY pX g h)).val.app U
        ((cotangentDerivation pY).d a) =
          (cotangentDerivation pX).d (g.app U.unop a) := by
  rw [cotangentPullback_adjoint]
  exact cotangentPushforward_d pY pX g h U a

variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
theorem cotangentPullback_id :
    cotangentPullback pX pX (𝟙 X) (by simp) =
      (Scheme.Modules.pullbackId X).hom.app (cotangentSheaf pX) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
      (cotangentPullback pX pX (𝟙 X) (by simp)) = _ from
    cotangentPullback_adjoint pX pX (𝟙 X) (by simp)]
  rw [cotangentPushforward_id]
  have h := congrArg (fun k => k.app (cotangentSheaf pX))
    (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
  exact h.symm

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pZ : Z ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of R)) (g : X ⟶ Y) (f : Y ⟶ Z)
  (hg : g ≫ pY = pX) (hf : f ≫ pZ = pY)
theorem cotangentPullback_comp :
    cotangentPullback pZ pX (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      (Scheme.Modules.pullbackComp g f).inv.app (cotangentSheaf pZ) ≫
        (Scheme.Modules.pullback g).map (cotangentPullback pZ pY f hf) ≫
          cotangentPullback pY pX g hg := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let m := (Scheme.Modules.pullback g).map (cotangentPullback pZ pY f hf) ≫
    cotangentPullback pY pX g hg
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp g f).inv (cotangentSheaf pZ)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hm : adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp g f).inv.app (cotangentSheaf pZ) ≫ m) =
      adj₁.homEquiv _ _ m ≫ (Scheme.Modules.pushforwardComp g f).hom.app (cotangentSheaf pX) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc]
    rfl
  apply (adj₂.homEquiv _ _).injective
  change adj₂.homEquiv _ _ (cotangentPullback pZ pX (g ≫ f) _) =
    adj₂.homEquiv _ _ ((Scheme.Modules.pullbackComp g f).inv.app (cotangentSheaf pZ) ≫ m)
  rw [hm]
  rw [show adj₂.homEquiv _ _ (cotangentPullback pZ pX (g ≫ f) _) =
    cotangentPushforward pZ pX (g ≫ f) _ from cotangentPullback_adjoint pZ pX (g ≫ f) _]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change cotangentPushforward pZ pX (g ≫ f) _ =
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ m) ≫ _
  dsimp [m]
  rw [Adjunction.homEquiv_naturality_left]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (cotangentPullback pY pX g hg) = cotangentPushforward pY pX g hg from
      cotangentPullback_adjoint pY pX g hg]
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    (cotangentPullback pZ pY f hf) = cotangentPushforward pZ pY f hf from
      cotangentPullback_adjoint pZ pY f hf]
  exact cotangentPushforward_comp pZ pY pX g f hg hf

section TopSections

variable {R : Type} [CommRing R] {X Y Z : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (h : g ≫ pY = pX)

def cotangentPullbackTopSections :
    SecR pY (cotangentSheaf pY) ⊤ →ₗ[R] SecR pX (cotangentSheaf pX) ⊤ :=
  (((baseLinear pY).map
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (cotangentSheaf pY) ≫
      (Scheme.Modules.pushforward g).map (cotangentPullback pY pX g h)) ≫
    (baseLinearPushforwardIso pY pX g h (cotangentSheaf pX)).hom).hom.app (op ⊤)).hom

theorem cotangentPullbackTopSections_apply (s : SecR pY (cotangentSheaf pY) ⊤) :
    cotangentPullbackTopSections pY pX g h s =
      (cotangentPushforward pY pX g h).val.app (op ⊤) s := by
  unfold cotangentPullbackTopSections
  rw [cotangentPullback_adjoint]
  rfl

theorem cotangentPullbackTopSections_d (a : Y.presheaf.obj (op ⊤)) :
    cotangentPullbackTopSections pY pX g h ((cotangentDerivation pY).d a) =
      (cotangentDerivation pX).d (g.appTop a) := by
  rw [cotangentPullbackTopSections_apply]
  exact cotangentPushforward_d pY pX g h (op ⊤) a

theorem cotangentPullbackTopSections_id :
    cotangentPullbackTopSections pX pX (𝟙 X) (by simp) = LinearMap.id := by
  ext s
  rw [cotangentPullbackTopSections_apply, cotangentPushforward_id]
  rfl

variable (pZ : Z ⟶ Spec (CommRingCat.of R)) (f : Y ⟶ Z) (hf : f ≫ pZ = pY)

theorem cotangentPullbackTopSections_comp :
    (cotangentPullbackTopSections pY pX g h).comp
        (cotangentPullbackTopSections pZ pY f hf) =
      cotangentPullbackTopSections pZ pX (g ≫ f) (by rw [Category.assoc, hf, h]) := by
  ext s
  rw [LinearMap.comp_apply, cotangentPullbackTopSections_apply,
    cotangentPullbackTopSections_apply, cotangentPullbackTopSections_apply]
  exact congrArg (fun k => k.val.app (op ⊤) s)
    (cotangentPushforward_comp pZ pY pX g f h hf).symm

end TopSections

section Open

variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X) [IsOpenImmersion j]

private def cotangentRestrictDerivation :
    PresheafOfModulesOfCommRing.Derivation'
      ((cotangentSheaf pX).restrict j).val (baseScalars (j ≫ pX)) where
  d {U} := (cotangentDerivation pX).d.comp (j.appIso U.unop).inv.hom.toAddMonoidHom
  d_mul {U} a b := by
    change (cotangentDerivation pX).d ((j.appIso U.unop).inv (a * b)) = _
    rw [map_mul, (cotangentDerivation pX).d_mul]
    rfl
  d_map {U V} i a := by
    change (cotangentDerivation pX).d ((j.appIso V.unop).inv (Y.presheaf.map i a)) = _
    rw [show (j.appIso V.unop).inv (Y.presheaf.map i a) =
        X.presheaf.map (j.opensFunctor.op.map i) ((j.appIso U.unop).inv a) from
      congrArg (fun k => k a) (j.appIso_inv_naturality i)]
    exact (cotangentDerivation pX).d_map _ _
  d_app {U} r := by
    change (cotangentDerivation pX).d
      ((j.appIso U.unop).inv ((baseScalars (j ≫ pX)).app U r)) = 0
    have he : (j.appIso U.unop).hom
        ((baseScalars pX).app (op (j ''ᵁ U.unop)) r) =
          (baseScalars (j ≫ pX)).app U r := by
      rw [Scheme.Hom.appIso_hom]
      change Y.presheaf.map _
        (j.app (j ''ᵁ U.unop) ((baseScalars pX).app (op (j ''ᵁ U.unop)) r)) = _
      rw [baseScalars_pushforward pX (j ≫ pX) j rfl]
      change (((baseScalars (j ≫ pX)).app (op (j ⁻¹ᵁ j ''ᵁ U.unop)) ≫
        Y.presheaf.map (eqToHom (j.preimage_image_eq U.unop).symm).op) r) = _
      rw [← NatTrans.naturality]
      rfl
    rw [← he, ← CommRingCat.comp_apply, Iso.hom_inv_id]
    change (cotangentDerivation pX).d ((baseScalars pX).app _ r) = 0
    exact (cotangentDerivation pX).d_app r

private def cotangentRestrictInv : cotangentSheaf (j ≫ pX) ⟶ (cotangentSheaf pX).restrict j :=
  (cotangentHomEquiv (j ≫ pX) _).symm (cotangentRestrictDerivation pX j)

private theorem cotangentRestrictInv_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (cotangentRestrictInv pX j).val.app U ((cotangentDerivation (j ≫ pX)).d a) =
      (cotangentDerivation pX).d ((j.appIso U.unop).inv a) := by
  rw [← cotangentHomEquiv_apply]
  unfold cotangentRestrictInv
  rw [Equiv.apply_symm_apply]
  rfl

private def cotangentRestrictHom : (cotangentSheaf pX).restrict j ⟶ cotangentSheaf (j ≫ pX) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (cotangentSheaf pX) ≫
    cotangentPullback pX (j ≫ pX) j rfl

private theorem cotangentRestrictHom_adjoint :
    (Scheme.Modules.restrictAdjunction j).homEquiv _ _ (cotangentRestrictHom pX j) =
      cotangentPushforward pX (j ≫ pX) j rfl := by
  rw [cotangentRestrictHom, Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.restrictAdjunction j).homEquiv _ _
      (((Scheme.Modules.restrictAdjunction j).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction j)).hom.app (cotangentSheaf pX)) ≫ _ = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact cotangentPullback_adjoint pX (j ≫ pX) j rfl

private theorem cotangentRestrictHom_d (U : Y.Opensᵒᵖ)
    (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentRestrictHom pX j).val.app U ((cotangentDerivation pX).d a) =
      (cotangentDerivation (j ≫ pX)).d ((j.appIso U.unop).hom a) := by
  have he := ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).symm_apply_apply
    (cotangentRestrictHom pX j)
  rw [cotangentRestrictHom_adjoint, Adjunction.homEquiv_counit] at he
  rw [← he]
  change (cotangentSheaf (j ≫ pX)).val.map (eqToHom (j.preimage_image_eq U.unop).symm).op
    ((cotangentPushforward pX (j ≫ pX) j rfl).val.app (op (j ''ᵁ U.unop))
      ((cotangentDerivation pX).d a)) = _
  erw [cotangentPushforward_d, ← (cotangentDerivation (j ≫ pX)).d_map]
  rw [Scheme.Hom.appIso_hom]
  rfl

private theorem cotangentRestrictInv_hom :
    cotangentRestrictInv pX j ≫ cotangentRestrictHom pX j = 𝟙 _ := by
  apply (cotangentHomEquiv (j ≫ pX) _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictHom pX j).val.app U
    ((cotangentRestrictInv pX j).val.app U ((cotangentDerivation (j ≫ pX)).d a)) = _
  rw [cotangentRestrictInv_d pX j U a]
  exact (cotangentRestrictHom_d pX j U ((j.appIso U.unop).inv a)).trans
    (congrArg (fun b => (cotangentDerivation (j ≫ pX)).d b)
      (ConcreteCategory.congr_hom ((j.appIso U.unop).inv_hom_id) a))

private theorem cotangentRestrictHom_inv :
    cotangentRestrictHom pX j ≫ cotangentRestrictInv pX j = 𝟙 _ := by
  apply ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, cotangentRestrictHom_adjoint,
    Adjunction.homEquiv_unit]
  apply (cotangentHomEquiv pX _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictInv pX j).val.app (op (j ⁻¹ᵁ U.unop))
      ((cotangentPushforward pX (j ≫ pX) j rfl).val.app U ((cotangentDerivation pX).d a)) =
    (cotangentSheaf pX).val.map (homOfLE (j.image_preimage_le U.unop)).op
      ((cotangentDerivation pX).d a)
  rw [cotangentPushforward_d pX (j ≫ pX) j rfl U a]
  rw [cotangentRestrictInv_d pX j (op (j ⁻¹ᵁ U.unop)) (j.app U.unop a)]
  exact (congrArg (fun b => (cotangentDerivation pX).d b)
    (ConcreteCategory.congr_hom (j.app_appIso_inv U.unop) a)).trans
      ((cotangentDerivation pX).d_map (homOfLE (j.image_preimage_le U.unop)).op a)

def cotangentRestrictIso : (cotangentSheaf pX).restrict j ≅ cotangentSheaf (j ≫ pX) where
  hom := cotangentRestrictHom pX j
  inv := cotangentRestrictInv pX j
  hom_inv_id := cotangentRestrictHom_inv pX j
  inv_hom_id := cotangentRestrictInv_hom pX j

theorem cotangentRestrictIso_hom :
    (cotangentRestrictIso pX j).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (cotangentSheaf pX) ≫
        cotangentPullback pX (j ≫ pX) j rfl := rfl

theorem cotangentRestrictIso_hom_d (U : Y.Opensᵒᵖ)
    (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentRestrictIso pX j).hom.val.app U ((cotangentDerivation pX).d a) =
      (cotangentDerivation (j ≫ pX)).d ((j.appIso U.unop).hom a) :=
  cotangentRestrictHom_d pX j U a

theorem cotangentRestrictIso_inv_d (U : Y.Opensᵒᵖ) (a : Y.presheaf.obj U) :
    (cotangentRestrictIso pX j).inv.val.app U ((cotangentDerivation (j ≫ pX)).d a) =
      (cotangentDerivation pX).d ((j.appIso U.unop).inv a) :=
  cotangentRestrictInv_d pX j U a

theorem cotangentRestrictIso_hom_restrict {U V : Y.Opensᵒᵖ} (i : U ⟶ V)
    (s : ((cotangentSheaf pX).restrict j).val.obj U) :
    (cotangentSheaf (j ≫ pX)).val.map i ((cotangentRestrictIso pX j).hom.val.app U s) =
      (cotangentRestrictIso pX j).hom.val.app V
        (((cotangentSheaf pX).restrict j).val.map i s) :=
  (PresheafOfModules.naturality_apply (cotangentRestrictIso pX j).hom.val i s).symm

theorem cotangentRestrictIso_inv_restrict {U V : Y.Opensᵒᵖ} (i : U ⟶ V)
    (s : (cotangentSheaf (j ≫ pX)).val.obj U) :
    ((cotangentSheaf pX).restrict j).val.map i ((cotangentRestrictIso pX j).inv.val.app U s) =
      (cotangentRestrictIso pX j).inv.val.app V ((cotangentSheaf (j ≫ pX)).val.map i s) :=
  (PresheafOfModules.naturality_apply (cotangentRestrictIso pX j).inv.val i s).symm

private theorem cotangent_eqToHom_d {p q : X ⟶ Spec (CommRingCat.of R)} (h : p = q)
    (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (eqToHom (congrArg cotangentSheaf h)).val.app U ((cotangentDerivation p).d a) =
      (cotangentDerivation q).d a := by
  subst h
  rfl

theorem cotangentRestrictIso_id_inv :
    eqToHom (congrArg cotangentSheaf (Category.id_comp pX)).symm ≫
        (cotangentRestrictIso pX (𝟙 X)).inv =
      (Scheme.Modules.restrictFunctorId (X := X)).inv.app (cotangentSheaf pX) := by
  apply (cotangentHomEquiv pX _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictIso pX (𝟙 X)).inv.val.app U
      ((eqToHom (congrArg cotangentSheaf (Category.id_comp pX)).symm).val.app U
        ((cotangentDerivation pX).d a)) = _
  rw [cotangent_eqToHom_d (Category.id_comp pX).symm U a,
    cotangentRestrictIso_inv_d, Scheme.Hom.id_appIso]
  exact (cotangentDerivation pX).d_map _ a

theorem cotangentRestrictIso_comp_inv {Z : Scheme} (i : Z ⟶ Y) [IsOpenImmersion i] :
    (cotangentRestrictIso pX (i ≫ j)).inv =
      eqToHom (congrArg cotangentSheaf (Category.assoc i j pX)) ≫
        (cotangentRestrictIso (j ≫ pX) i).inv ≫
        (Scheme.Modules.restrictFunctor i).map (cotangentRestrictIso pX j).inv ≫
        (Scheme.Modules.restrictFunctorComp i j).inv.app (cotangentSheaf pX) := by
  apply (cotangentHomEquiv ((i ≫ j) ≫ pX) _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (cotangentRestrictIso pX (i ≫ j)).inv.val.app U
      ((cotangentDerivation ((i ≫ j) ≫ pX)).d a) =
    ((Scheme.Modules.restrictFunctorComp i j).inv.app (cotangentSheaf pX)).val.app U
      ((cotangentRestrictIso pX j).inv.val.app (op (i ''ᵁ U.unop))
        ((cotangentRestrictIso (j ≫ pX) i).inv.val.app U
          ((eqToHom (congrArg cotangentSheaf (Category.assoc i j pX))).val.app U
            ((cotangentDerivation ((i ≫ j) ≫ pX)).d a))))
  rw [cotangent_eqToHom_d (Category.assoc i j pX) U a,
    cotangentRestrictIso_inv_d pX (i ≫ j) U a,
    cotangentRestrictIso_inv_d (j ≫ pX) i U a,
    cotangentRestrictIso_inv_d pX j (op (i ''ᵁ U.unop)) ((i.appIso U.unop).inv a)]
  rw [Scheme.Hom.comp_appIso]
  exact (cotangentDerivation pX).d_map _ _

theorem cotangentRestrictIso_id :
    cotangentRestrictIso pX (𝟙 X) ≪≫
        eqToIso (congrArg cotangentSheaf (Category.id_comp pX)) =
      (Scheme.Modules.restrictFunctorId (X := X)).app (cotangentSheaf pX) := by
  apply Iso.ext_inv
  exact cotangentRestrictIso_id_inv pX

theorem cotangentRestrictIso_comp {Z : Scheme} (i : Z ⟶ Y) [IsOpenImmersion i] :
    cotangentRestrictIso pX (i ≫ j) ≪≫
        eqToIso (congrArg cotangentSheaf (Category.assoc i j pX)) =
      (Scheme.Modules.restrictFunctorComp i j).app (cotangentSheaf pX) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso (cotangentRestrictIso pX j) ≪≫
          cotangentRestrictIso (j ≫ pX) i := by
  apply Iso.ext_inv
  dsimp only [Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv]
  rw [cotangentRestrictIso_comp_inv]
  simp

end Open

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section Affine
open PrimeSpectrum

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "SX" => Spec (CommRingCat.of A)
local notation "K" => KaehlerDifferential R A
local notation "T" => tilde (R := CommRingCat.of A) (ModuleCat.of A K)
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local instance (U : (SX).Opensᵒᵖ) : Algebra A ((SX).presheaf.obj U) :=
  inferInstanceAs (Algebra (CommRingCat.of A) ((Spec.structureSheaf (CommRingCat.of A)).obj.obj U))
local instance (f : A) : IsLocalization.Away f ((SX).presheaf.obj (op (basicOpen f))) :=
  inferInstanceAs (IsLocalization.Away f
    ((Spec.structureSheaf (CommRingCat.of A)).obj.obj (op (basicOpen f))))
local instance (U : (SX).Opensᵒᵖ) : Module ((SX).presheaf.obj U) ((T).val.obj U) :=
  ((T).val.obj U).isModule

local instance (U : (SX).Opensᵒᵖ) : Module ((SX).presheaf.obj U) ((T).val.presheaf.obj U) :=
  ((T).val.obj U).isModule

local instance (U : (SX).Opensᵒᵖ) :
    Module ((SX).presheaf.obj U) ((modulesSpecToSheaf.obj (T)).presheaf.obj U) :=
  ((T).val.obj U).isModule
local instance (U : (SX).Opensᵒᵖ) :
    IsScalarTower A ((SX).presheaf.obj U) ((modulesSpecToSheaf.obj (T)).presheaf.obj U) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/- Both modules on a principal open localize the same module of differentials. -/
def cotangentAffineBasicKaehlerEquiv (f : A) := by
  let B := (SX).presheaf.obj (op (basicOpen f))
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module B ((modulesSpecToSheaf.obj (T)).presheaf.obj (op (basicOpen f))) :=
    ((T).val.obj _).isModule
  let := tilde.instAwayCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecModuleCatPresheafModulesSheafModulesSpecToSheafOpBasicOpenHomToOpen
    (R := CommRingCat.of A) (ModuleCat.of A K) f
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers f)
    (KaehlerDifferential.map R R A B)
    (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen
      f)).hom).extendScalarsOfIsLocalization
      (Submonoid.powers f) B

def cotangentAffineBasicDerivation (f : A) : (SX).presheaf.obj (op (basicOpen f)) →+ (T).val.obj
  (op (basicOpen f)) := by
  let B := (SX).presheaf.obj (op (basicOpen f))
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  exact (cotangentAffineBasicKaehlerEquiv R A f).toLinearMap.toAddMonoidHom.comp
    (KaehlerDifferential.D R B).toLinearMap.toAddMonoidHom

private theorem localD_mul (f : A) (a b : (SX).presheaf.obj (op (basicOpen f))) :
    cotangentAffineBasicDerivation R A f (a * b) = a • cotangentAffineBasicDerivation R A f b + b
      • cotangentAffineBasicDerivation R A f a := by
  let B := (SX).presheaf.obj (op (basicOpen f))
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  change cotangentAffineBasicKaehlerEquiv R A f (KaehlerDifferential.D R B (a * b)) = _
  rw [Derivation.leibniz, map_add, map_smul, map_smul]
  rfl

private theorem localD_algebraMap (f a : A) :
    cotangentAffineBasicDerivation R A f (algebraMap A _ a) =
      tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
        (KaehlerDifferential.D R A a) := by
  let B := (SX).presheaf.obj (op (basicOpen f))
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let := tilde.instAwayCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecModuleCatPresheafModulesSheafModulesSpecToSheafOpBasicOpenHomToOpen
    (R := CommRingCat.of A) (ModuleCat.of A K) f
  change (IsLocalizedModule.linearEquiv (Submonoid.powers f)
    (KaehlerDifferential.map R R A B)
    (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)).hom)
      (KaehlerDifferential.D R B (algebraMap A B a)) = _
  rw [← KaehlerDifferential.map_D R R A B a]
  exact IsLocalizedModule.linearEquiv_apply _ _ _ _

private theorem localization_derivation_ext {A B C M : Type*}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [AddCommGroup M] [Module C M] (S : Submonoid A) [IsLocalization S B]
    (φ : B →+* C) (d e : B →+ M)
    (hd : ∀ a b, d (a * b) = φ a • d b + φ b • d a)
    (he : ∀ a b, e (a * b) = φ a • e b + φ b • e a)
    (h : ∀ a : A, d (algebraMap A B a) = e (algebraMap A B a)) : d = e := by
  ext b
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S b
  have hh := h a
  rw [← hs, hd, he, h s] at hh
  have hh' : φ (algebraMap A B s) • d b = φ (algebraMap A B s) • e b :=
    add_left_cancel hh
  exact ((IsLocalization.map_units B s).map φ).smul_left_cancel.mp hh'

private theorem localD_natural (f g : A) (h : basicOpen g ≤ basicOpen f)
    (a : (SX).presheaf.obj (op (basicOpen f))) :
    cotangentAffineBasicDerivation R A g ((SX).presheaf.map (homOfLE h).op a) =
      (T).val.map (homOfLE h).op (cotangentAffineBasicDerivation R A f a) := by
  let : IsLocalization.Away f ((SX).presheaf.obj (op (basicOpen f))) :=
    inferInstanceAs (IsLocalization.Away f
      ((Spec.structureSheaf (CommRingCat.of A)).obj.obj (op (basicOpen f))))
  let φ := ((SX).presheaf.map (homOfLE h).op).hom
  let d := (cotangentAffineBasicDerivation R A g).comp φ.toAddMonoidHom
  let e := ((T).val.map (homOfLE h).op).hom.toAddMonoidHom.comp (cotangentAffineBasicDerivation R
    A f)
  have heq : d = e := localization_derivation_ext (Submonoid.powers f) φ d e
    (fun a b => by
      change cotangentAffineBasicDerivation R A g (φ (a * b)) = _
      rw [map_mul, localD_mul]
      rfl)
    (fun a b => by
      change (T).val.map (homOfLE h).op (cotangentAffineBasicDerivation R A f (a * b)) = _
      rw [localD_mul, map_add, (T).val.map_smul, (T).val.map_smul]
      rfl)
    (fun a => by
      change cotangentAffineBasicDerivation R A g (φ (algebraMap A _ a)) =
        (T).val.map (homOfLE h).op (cotangentAffineBasicDerivation R A f (algebraMap A _ a))
      have hr : φ (algebraMap A _ a) = algebraMap A _ a := rfl
      rw [hr, localD_algebraMap, localD_algebraMap]
      rfl)
  exact DFunLike.congr_fun heq a

private def localNat :
    (inducedFunctor (fun f : A => basicOpen f)).op ⋙
        ((SX).presheaf ⋙ (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)) ⟶
      (inducedFunctor (fun f : A => basicOpen f)).op ⋙ (T).val.presheaf where
  app f := AddCommGrpCat.ofHom (cotangentAffineBasicDerivation R A f.unop)
  naturality {f g} i := by
    ext a
    exact localD_natural R A f.unop g.unop i.unop.hom.le a

/- Extend compatible local derivatives by the sheaf condition. -/
private def affineD : (SX).presheaf ⋙ (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat
  AddCommGrpCat) ⟶ (T).val.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ ⟨_, (T).isSheaf⟩ isBasis_basic_opens (localNat R A)

private theorem affineD_basic (f : A) :
    (affineD R A).app (op (basicOpen f)) = AddCommGrpCat.ofHom (cotangentAffineBasicDerivation R A
      f) := by
  dsimp only [affineD]
  exact TopCat.Sheaf.extend_hom_app (X := TopCat.of (SX))
    ((SX).presheaf ⋙ (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))
    (⟨(T).val.presheaf, (T).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (SX))
    (B := fun f : A => basicOpen f) isBasis_basic_opens (localNat R A) f

private theorem affineD_restrict {U : (SX).Opens} (f : A) (h : basicOpen f ≤ U)
    (a : (SX).presheaf.obj (op U)) :
    (T).val.map (homOfLE h).op ((affineD R A).app (op U) a) =
      cotangentAffineBasicDerivation R A f ((SX).presheaf.map (homOfLE h).op a) := by
  have hn := ConcreteCategory.congr_hom ((affineD R A).naturality (homOfLE h).op) a
  have hb := ConcreteCategory.congr_hom (affineD_basic R A f)
    ((SX).presheaf.map (homOfLE h).op a)
  exact hn.symm.trans hb

private theorem affineD_mul (U : (SX).Opensᵒᵖ) (a b : (SX).presheaf.obj U) :
    (affineD R A).app U (a * b) =
      a • (affineD R A).app U b + b • (affineD R A).app U a := by
  apply TopCat.Presheaf.IsSheaf.section_ext (T).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hx U.unop.2
  refine ⟨_, hf, hxf, ?_⟩
  change (T).val.map (homOfLE hf).op _ = (T).val.map (homOfLE hf).op _
  erw [affineD_restrict R A f hf, map_add, (T).val.map_smul, (T).val.map_smul,
    affineD_restrict R A f hf, affineD_restrict R A f hf, map_mul, localD_mul]
  rfl

private theorem baseScalars_affine (U : (SX).Opensᵒᵖ) (r : R) :
    (baseScalars pA).app U r = algebraMap A ((SX).presheaf.obj U) (algebraMap R A r) := by
  change (SX).presheaf.map (homOfLE le_top).op (baseScalarMap pA r) = _
  rw [baseScalarMap_affine]
  rfl

private theorem localD_base (f : A) (r : R) :
    cotangentAffineBasicDerivation R A f (algebraMap A _ (algebraMap R A r)) = 0 := by
  rw [localD_algebraMap, Derivation.map_algebraMap]
  exact map_zero _

def cotangentAffineDerivation :
    PresheafOfModulesOfCommRing.Derivation' (T).val (baseScalars pA) where
  d {U} := ((affineD R A).app U).hom
  d_mul := affineD_mul R A _
  d_map {U V} i a := ConcreteCategory.congr_hom ((affineD R A).naturality i) a
  d_app {U} r := by
    apply TopCat.Presheaf.IsSheaf.section_ext (T).isSheaf
    intro x hx
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
      isBasis_basic_opens.exists_subset_of_mem_open hx U.unop.2
    refine ⟨_, hf, hxf, ?_⟩
    change (T).val.map (homOfLE hf).op ((affineD R A).app U _) = _
    erw [affineD_restrict R A f hf]
    have hh := ConcreteCategory.congr_hom ((baseScalars pA).naturality (homOfLE hf).op) r
    change (SX).presheaf.map (homOfLE hf).op ((baseScalars pA).app U r) =
      (baseScalars pA).app (op (basicOpen f)) r at hh
    erw [hh, baseScalars_affine, localD_base]
    rfl

private def affineHom : cotangentSheaf pA ⟶ T :=
  (cotangentHomEquiv pA _).symm (cotangentAffineDerivation R A)

private theorem affineHom_d (U : (SX).Opensᵒᵖ) (a : (SX).presheaf.obj U) :
    (affineHom R A).val.app U ((cotangentDerivation pA).d a) = (affineD R A).app U a := by
  rw [← cotangentHomEquiv_apply]
  unfold affineHom
  rw [Equiv.apply_symm_apply]
  rfl

private theorem d_base (r : R) :
    (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap R A r)) = 0 := by
  have he := (cotangentDerivation
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d_app (X := op ⊤) r
  change (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
    ((Spec (CommRingCat.of A)).presheaf.map (𝟙 (op ⊤))
      (baseScalarMap (Spec.map (CommRingCat.ofHom (algebraMap R A))) r)) = 0 at he
  erw [CategoryTheory.Functor.map_id] at he
  rw [baseScalarMap_affine] at he
  exact he

private abbrev topM := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
  (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))))

local instance : Module R (topM R A) := Module.compHom (topM R A) (algebraMap R A)
local instance : IsScalarTower R A (topM R A) := IsScalarTower.of_compHom R A (topM R A)

private def topAdd : A →+ topM R A :=
  (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d.comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toAddMonoidHom

private theorem topAdd_mul (a b : A) :
    topAdd R A (a * b) = a • topAdd R A b + b • topAdd R A a := by
  change (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (a * b)) = _
  rw [map_mul, (cotangentDerivation _).d_mul]
  rfl

private theorem topAdd_smul (r : R) (a : A) : topAdd R A (r • a) = r • topAdd R A a := by
  rw [Algebra.smul_def, topAdd_mul]
  have hb : topAdd R A (algebraMap R A r) = 0 := d_base R A r
  rw [hb, smul_zero, add_zero]
  rfl

private def topD : _root_.Derivation R A (topM R A) := Derivation.mk'
  { __ := topAdd R A
    map_smul' := topAdd_smul R A }
  (topAdd_mul R A)

private def toTop : ModuleCat.of A (KaehlerDifferential R A) ⟶ topM R A :=
  ModuleCat.ofHom (Y := topM R A) (topD R A).liftKaehlerDifferential

private def invSheaf :
    tilde (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) ⟶
      cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  tilde.map (toTop R A) ≫ (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R
    A)))).fromTildeΓ

private theorem toTop_D (a : A) :
    toTop R A (KaehlerDifferential.D R A a) =
      (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) :=
  (topD R A).liftKaehlerDifferential_comp_D a

private theorem invSheaf_toOpen (U : (Spec (CommRingCat.of A)).Opens) (m : KaehlerDifferential R
  A) :
    (invSheaf R A).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) U m) =
      (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))).val.map
        (homOfLE le_top).op (toTop R A m) := by
  have hh := congrArg (fun k => k m)
    (tilde.toOpen_map_app (toTop R A) U)
  change (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))).fromTildeΓ.val.app (op U)
    ((tilde.map (toTop R A)).val.app (op U) _) = _
  change (tilde.map (toTop R A)).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) U m) =
    tilde.toOpen (R := CommRingCat.of A) (topM R A) U (toTop R A m) at hh
  rw [hh]
  exact ConcreteCategory.congr_hom
    (Scheme.Modules.toOpen_fromTildeΓ_app
      (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))) U) (toTop R A m)

private theorem invSheaf_toOpen_D (U : (Spec (CommRingCat.of A)).Opens) (a : A) :
    (invSheaf R A).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (KaehlerDifferential R A)) U
        (KaehlerDifferential.D R A a)) =
      (cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) a) := by
  exact (invSheaf_toOpen R A U (KaehlerDifferential.D R A a)).trans
    ((congrArg (fun m =>
      (cotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))).val.map
        (homOfLE (le_top : U ≤ ⊤)).op m) (toTop_D R A a)).trans
      ((cotangentDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A)))).d_map
        (homOfLE (le_top : U ≤ ⊤)).op ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)).symm)

private theorem affineD_algebraMap (U : (SX).Opens) (a : A) :
    (affineD R A).app (op U) (algebraMap A ((SX).presheaf.obj (op U)) a) =
      tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) U (KaehlerDifferential.D R A a) := by
  apply TopCat.Presheaf.IsSheaf.section_ext (T).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  refine ⟨_, hf, hxf, ?_⟩
  change (T).val.map (homOfLE hf).op ((affineD R A).app (op U) _) = _
  erw [affineD_restrict R A f hf]
  change cotangentAffineBasicDerivation R A f (algebraMap A _ a) = _
  exact localD_algebraMap R A f a

local instance (U : (SX).Opensᵒᵖ) :
    Module ((SX).presheaf.obj U) ((cotangentSheaf pA).val.obj U) :=
  ((cotangentSheaf pA).val.obj U).isModule

private theorem invSheaf_localD (f : A) (a : (SX).presheaf.obj (op (basicOpen f))) :
    (invSheaf R A).val.app (op (basicOpen f)) (cotangentAffineBasicDerivation R A f a) =
      (cotangentDerivation pA).d a := by
  let B := (SX).presheaf.obj (op (basicOpen f))
  let : IsLocalization.Away f B :=
    inferInstanceAs (IsLocalization.Away f
      ((Spec.structureSheaf (CommRingCat.of A)).obj.obj (op (basicOpen f))))
  let d := ((invSheaf R A).val.app (op (basicOpen f))).hom.toAddMonoidHom.comp
    (cotangentAffineBasicDerivation R A f)
  let e : B →+ (cotangentSheaf pA).val.obj (op (basicOpen f)) := (cotangentDerivation pA).d
  have hh : d = e := localization_derivation_ext (Submonoid.powers f) (RingHom.id B) d e
    (fun a b => by
      change (invSheaf R A).val.app (op (basicOpen f)) (cotangentAffineBasicDerivation R A f (a *
        b)) = _
      erw [localD_mul, map_add, map_smul, map_smul]
      rfl)
    (fun a b => (cotangentDerivation pA).d_mul a b)
    (fun a => by
      change (invSheaf R A).val.app (op (basicOpen f))
        (cotangentAffineBasicDerivation R A f (algebraMap A B a)) = _
      erw [localD_algebraMap R A f a]
      exact invSheaf_toOpen_D R A (basicOpen f) a)
  exact DFunLike.congr_fun hh a

private theorem affineHom_invSheaf : affineHom R A ≫ invSheaf R A = 𝟙 _ := by
  apply (cotangentHomEquiv pA _).injective
  ext U a
  rw [cotangentHomEquiv_apply, cotangentHomEquiv_apply]
  change (invSheaf R A).val.app U
    ((affineHom R A).val.app U ((cotangentDerivation pA).d a)) = _
  rw [affineHom_d]
  apply TopCat.Presheaf.IsSheaf.section_ext (cotangentSheaf pA).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hx U.unop.2
  refine ⟨_, hf, hxf, ?_⟩
  change (cotangentSheaf pA).val.map (homOfLE hf).op
    ((invSheaf R A).val.app U ((affineD R A).app U a)) = _
  erw [← PresheafOfModules.naturality_apply (invSheaf R A).val (homOfLE hf).op,
    affineD_restrict R A f hf, invSheaf_localD R A f]
  exact (cotangentDerivation pA).d_map _ a

private theorem invSheaf_affineHom : invSheaf R A ≫ affineHom R A = 𝟙 _ := by
  let N := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (T)
  let : Module R N := Module.compHom N (algebraMap R A)
  let : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  apply ((tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  change (affineHom R A).val.app (op ⊤)
    ((invSheaf R A).val.app (op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) ⊤ (KaehlerDifferential.D R A a))) = _
  erw [invSheaf_toOpen_D, affineHom_d]
  exact affineD_algebraMap R A ⊤ a

def cotangentAffineIso : cotangentSheaf pA ≅ T where
  hom := affineHom R A
  inv := invSheaf R A
  hom_inv_id := affineHom_invSheaf R A
  inv_hom_id := invSheaf_affineHom R A

def cotangentAffineBasicHom (f : A) :
    (cotangentSheaf pA).val.obj (op (basicOpen f)) →ₗ[(SX).presheaf.obj (op (basicOpen f))]
      (T).val.obj (op (basicOpen f)) :=
  ((cotangentAffineIso R A).hom.val.app (op (basicOpen f))).hom

def cotangentAffineBasicInv (f : A) :
    (T).val.obj (op (basicOpen f)) →ₗ[(SX).presheaf.obj (op (basicOpen f))]
      (cotangentSheaf pA).val.obj (op (basicOpen f)) :=
  ((cotangentAffineIso R A).inv.val.app (op (basicOpen f))).hom

theorem cotangentAffineBasicHom_inv (f : A) :
    (cotangentAffineBasicInv R A f).comp (cotangentAffineBasicHom R A f) = LinearMap.id := by
  ext s
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op (basicOpen f)))
    (cotangentAffineIso R A).hom_inv_id) s

theorem cotangentAffineBasicInv_hom (f : A) :
    (cotangentAffineBasicHom R A f).comp (cotangentAffineBasicInv R A f) = LinearMap.id := by
  ext s
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op (basicOpen f)))
    (cotangentAffineIso R A).inv_hom_id) s

theorem cotangentAffineBasicHom_restrict (f g : A) (h : basicOpen g ≤ basicOpen f)
    (s : (cotangentSheaf pA).val.obj (op (basicOpen f))) :
    (T).val.map (homOfLE h).op (cotangentAffineBasicHom R A f s) =
      cotangentAffineBasicHom R A g ((cotangentSheaf pA).val.map (homOfLE h).op s) :=
  (PresheafOfModules.naturality_apply (cotangentAffineIso R A).hom.val (homOfLE h).op s).symm

theorem cotangentAffineBasicInv_restrict (f g : A) (h : basicOpen g ≤ basicOpen f)
    (s : (T).val.obj (op (basicOpen f))) :
    (cotangentSheaf pA).val.map (homOfLE h).op (cotangentAffineBasicInv R A f s) =
      cotangentAffineBasicInv R A g ((T).val.map (homOfLE h).op s) :=
  (PresheafOfModules.naturality_apply (cotangentAffineIso R A).inv.val (homOfLE h).op s).symm

theorem cotangentAffineBasicHom_d (f : A) (a : (SX).presheaf.obj (op (basicOpen f))) :
    cotangentAffineBasicHom R A f ((cotangentDerivation pA).d a) = cotangentAffineBasicDerivation
      R A f a := by
  exact (affineHom_d R A (op (basicOpen f)) a).trans
    (ConcreteCategory.congr_hom (affineD_basic R A f) a)

theorem cotangentAffineBasicInv_d (f a : A) :
    cotangentAffineBasicInv R A f
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
        (KaehlerDifferential.D R A a)) =
      (cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op (basicOpen f))) a) :=
  invSheaf_toOpen_D R A (basicOpen f) a

private theorem derivation_unit_pow {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (d : B →+ M) (hd : ∀ a b, d (a * b) = a • d b + b • d a)
    (hd1 : d 1 = 0) (f u : B) (hu : u * f = 1) (n : ℕ) :
    d (u ^ n) = -(n : B) • u ^ (n + 1) • d f := by
  have hi : d u = -(u ^ 2) • d f := by
    have hh := congrArg (u • ·) (hd u f)
    rw [hu, hd1, smul_zero, smul_add, smul_smul, smul_smul, hu, one_smul] at hh
    simpa only [pow_two, neg_smul] using eq_neg_of_add_eq_zero_right hh.symm
  induction n with
  | zero => simp [hd1]
  | succ n ih =>
    rw [pow_succ, hd, ih, hi]
    simp only [Nat.cast_add, Nat.cast_one, neg_smul, smul_neg,
      smul_smul, pow_succ]
    module

private theorem derivation_fraction {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (d : B →+ M) (hd : ∀ a b, d (a * b) = a • d b + b • d a)
    (hd1 : d 1 = 0) (a f u : B) (hu : u * f = 1) (n : ℕ) :
    d (a * u ^ n) = u ^ n • d a - (n : B) • (a * u ^ (n + 1)) • d f := by
  rw [hd, derivation_unit_pow d hd hd1 f u hu]
  module

theorem cotangentAffineBasicHom_fraction (f a : A) (n : ℕ) :
    let B := (SX).presheaf.obj (op (basicOpen f))
    let u : B := IsLocalization.Away.invSelf f
    cotangentAffineBasicHom R A f
      ((cotangentDerivation pA).d (algebraMap A B a * u ^ n)) =
        u ^ n • tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
          (KaehlerDifferential.D R A a) -
        (n : B) • (algebraMap A B a * u ^ (n + 1)) •
          tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) (basicOpen f)
            (KaehlerDifferential.D R A f) := by
  dsimp only
  rw [cotangentAffineBasicHom_d]
  have h1 : cotangentAffineBasicDerivation R A f 1 = 0 := by simpa using localD_base R A f 1
  have hi : (IsLocalization.Away.invSelf f : (SX).presheaf.obj (op (basicOpen f))) *
      algebraMap A _ f = 1 := by rw [mul_comm, IsLocalization.Away.mul_invSelf]
  rw [derivation_fraction (cotangentAffineBasicDerivation R A f) (localD_mul R A f) h1 _ _ _ hi,
    localD_algebraMap, localD_algebraMap]

theorem cotangentAffineIso_hom_d (U : (SX).Opensᵒᵖ) (a : (SX).presheaf.obj U) :
    (cotangentAffineIso R A).hom.val.app U ((cotangentDerivation pA).d a) =
      (cotangentAffineDerivation R A).d a := affineHom_d R A U a

theorem cotangentAffineIso_hom_algebraMap (U : (SX).Opens) (a : A) :
    (cotangentAffineIso R A).hom.val.app (op U)
      ((cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op U)) a)) =
        tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) U (KaehlerDifferential.D R A a) :=
  (affineHom_d R A (op U) _).trans (affineD_algebraMap R A U a)

theorem cotangentAffineIso_inv_algebraMap (U : (SX).Opens) (a : A) :
    (cotangentAffineIso R A).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A K) U (KaehlerDifferential.D R A a)) =
        (cotangentDerivation pA).d (algebraMap A ((SX).presheaf.obj (op U)) a) :=
  invSheaf_toOpen_D R A U a

def cotangentAffineSections : SecR pA (cotangentSheaf pA) ⊤ ≃ₗ[R]
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A K) :=
  (((TopCat.Sheaf.forget (ModuleCat R) (SX) ⋙
    (evaluation _ _).obj (op ⊤)).mapIso ((baseLinear pA).mapIso (cotangentAffineIso R
      A))).toLinearEquiv).trans
      (tildeTopSectionsLinearEquiv R A (ModuleCat.of A K))

theorem cotangentAffineSections_d (a : A) :
    cotangentAffineSections R A
      ((cotangentDerivation pA).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
        KaehlerDifferential.D R A a := by
  have ha : algebraMap A ((SX).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
    change (SX).presheaf.map (𝟙 (op ⊤)) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  change tildeTopSectionsLinearEquiv R A (ModuleCat.of A K)
    ((cotangentAffineIso R A).hom.val.app (op ⊤) ((cotangentDerivation pA).d _)) = _
  erw [← ha, cotangentAffineIso_hom_algebraMap]
  exact tildeTopSectionsLinearEquiv_toOpen R A (ModuleCat.of A K) _

private theorem affineSections_smul (a : A)
    (s : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (cotangentSheaf pA)) :
    cotangentAffineSections R A (a • s) = a • cotangentAffineSections R A s := by
  change (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A K)).inv
    ((moduleSpecΓFunctor.map (cotangentAffineIso R A).hom) (a • s)) = _
  rw [map_smul, map_smul]
  rfl

private theorem affineSections_symm_smul (a : A) (w : K) :
    (cotangentAffineSections R A).symm (a • w) =
      a • (show (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (cotangentSheaf pA)
        from (cotangentAffineSections R A).symm w) := by
  apply (cotangentAffineSections R A).injective
  rw [LinearEquiv.apply_symm_apply, affineSections_smul, LinearEquiv.apply_symm_apply]

section Naturality
variable (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "kAB" => Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem affine_structure : kAB ≫ pA = pB := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

private theorem affine_appTop (a : A) :
    (kAB).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap A B a) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B))).symm a

private theorem affinePullback_smul (a : A)
    (s : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj (cotangentSheaf pA)) :
    cotangentPullbackTopSections pA pB kAB (affine_structure R A B) (a • s) =
      algebraMap A B a •
        (show (moduleSpecΓFunctor (R := CommRingCat.of B)).obj (cotangentSheaf pB) from
          cotangentPullbackTopSections pA pB kAB (affine_structure R A B) s) := by
  rw [cotangentPullbackTopSections_apply, cotangentPullbackTopSections_apply]
  change (cotangentPushforward pA pB kAB _).val.app (op ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a •
      (show (cotangentSheaf pA).val.obj (op ⊤) from s)) = _
  erw [map_smul]
  let : Module ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤))
      ((cotangentSheaf pB).val.obj (op ⊤)) := ((cotangentSheaf pB).val.obj (op ⊤)).isModule
  change (kAB).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) •
    (show (cotangentSheaf pB).val.obj (op ⊤) from
      (cotangentPushforward pA pB kAB (affine_structure R A B)).val.app (op ⊤) s) = _
  rw [affine_appTop A B]
  rfl

theorem cotangentAffineSections_natural (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R B
      (cotangentPullbackTopSections pA pB kAB (affine_structure R A B) s) =
        KaehlerDifferential.map R R A B (cotangentAffineSections R A s) := by
  suffices hh : ∀ w : K, cotangentAffineSections R B
      (cotangentPullbackTopSections pA pB kAB (affine_structure R A B)
        ((cotangentAffineSections R A).symm w)) = KaehlerDifferential.map R R A B w by
    simpa only [LinearEquiv.symm_apply_apply] using hh (cotangentAffineSections R A s)
  intro w
  have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    have ha := (cotangentAffineSections R A).symm_apply_apply
      ((cotangentDerivation pA).d ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))
    rw [cotangentAffineSections_d] at ha
    rw [ha, cotangentPullbackTopSections_d, affine_appTop, cotangentAffineSections_d,
      KaehlerDifferential.map_D]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [affineSections_symm_smul, affinePullback_smul, affineSections_smul,
      LinearMap.map_smul_of_tower, hw]
    change algebraMap A B a • (show KaehlerDifferential R B from KaehlerDifferential.map R R A B
      w) =
      a • (show KaehlerDifferential R B from KaehlerDifferential.map R R A B w)
    exact IsScalarTower.algebraMap_smul B a _

end Naturality

def cotangentAffineBasicChartIso (f : A) := by
  let L := Localization.Away f
  letI : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  let e := basicOpenIsoSpecAway (R := CommRingCat.of A) f
  let pL := Spec.map (CommRingCat.ofHom (algebraMap R L))
  have hs : Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ pA = pL := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have he : e.hom ≫ pL = (Scheme.Opens.ι (X := SX) (basicOpen f)) ≫ pA := by
    rw [← hs, ← Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  exact cotangentRestrictIso pA (Scheme.Opens.ι (X := SX) (basicOpen f)) ≪≫
    eqToIso (congrArg (cotangentSheaf (R := R)) he.symm) ≪≫
    (cotangentRestrictIso pL e.hom).symm ≪≫
    (Scheme.Modules.restrictFunctor e.hom).mapIso (cotangentAffineIso R L)

theorem cotangentAffineIso_hom_ext (m : cotangentSheaf pA ⟶ T)
    (h : ∀ f : A, (m.val.app (op (basicOpen f))).hom = cotangentAffineBasicHom R A f) :
    m = (cotangentAffineIso R A).hom := by
  apply (SheafOfModules.toSheaf (SX).ringCatSheaf).map_injective
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext (cotangentSheaf pA).val.presheaf
    (⟨(T).val.presheaf, (T).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (SX)) isBasis_basic_opens
  intro f
  ext s
  exact LinearMap.congr_fun (h f) s

theorem cotangentAffineSections_id (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R A
      (cotangentPullbackTopSections pA pA (𝟙 _) (by simp) s) = cotangentAffineSections R A s := by
  rw [cotangentPullbackTopSections_id]
  rfl

theorem cotangentAffineSections_comp (B C : Type) [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra A B] [Algebra B C]
    [IsScalarTower R A B] [IsScalarTower R B C]
    (s : SecR pA (cotangentSheaf pA) ⊤) :
    cotangentAffineSections R C
      (cotangentPullbackTopSections pA (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (by rw [Category.assoc, affine_structure R A B, affine_structure R B C]) s) =
      KaehlerDifferential.map R R B C
        (KaehlerDifferential.map R R A B (cotangentAffineSections R A s)) := by
  have hc := LinearMap.congr_fun (cotangentPullbackTopSections_comp
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (Spec.map (CommRingCat.ofHom (algebraMap R C)))
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) (affine_structure R B C)
    pA (Spec.map (CommRingCat.ofHom (algebraMap A B))) (affine_structure R A B)) s
  exact (congrArg (fun t => cotangentAffineSections R C t) hc.symm).trans
    ((cotangentAffineSections_natural R B C
      (cotangentPullbackTopSections pA _ _ (affine_structure R A B) s)).trans
        (congrArg (fun w => KaehlerDifferential.map R R B C w)
          (cotangentAffineSections_natural R A B s)))

theorem cotangentAffineIso_inv_d (U : (SX).Opensᵒᵖ) (a : (SX).presheaf.obj U) :
    (cotangentAffineIso R A).inv.val.app U ((cotangentAffineDerivation R A).d a) =
      (cotangentDerivation pA).d a := by
  have hh := congrArg (fun s => (cotangentAffineIso R A).inv.val.app U s)
    (cotangentAffineIso_hom_d R A U a)
  exact hh.symm.trans (ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app U) (cotangentAffineIso R A).hom_inv_id) ((cotangentDerivation
      pA).d a))

end Affine

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X Y : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (pY : Y ⟶ Spec (CommRingCat.of R))
  (j : Y ⟶ X) [IsOpenImmersion j] (h : j ≫ pX = pY)
  {N : Y.Modules} (e : cotangentSheaf (R := R) pY ≅ N)
private def cotangentOpenComparison : (cotangentSheaf (R := R) pX).restrict j ≅ N :=
  cotangentRestrictIso (R := R) pX j ≪≫ eqToIso (congrArg (cotangentSheaf (R := R) (X := Y)) h) ≪≫ e
private theorem cotangentOpenComparison_d (U : Y.Opensᵒᵖ)
    (a : X.presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentOpenComparison pX pY j h e).hom.val.app U ((cotangentDerivation (R := R) pX).d a) =
      e.hom.val.app U ((cotangentDerivation (R := R) pY).d ((j.appIso U.unop).hom a)) := by
  subst pY
  change e.hom.val.app U
    ((cotangentRestrictIso (R := R) pX j).hom.val.app U ((cotangentDerivation (R := R) pX).d a)) = _
  exact congrArg (fun t => e.hom.val.app U t) (cotangentRestrictIso_hom_d (R := R) pX j U a)

private theorem cotangentOpenComparison_cancel :
    cotangentOpenComparison pX pY j h e ≪≫ e.symm =
      cotangentRestrictIso (R := R) pX j ≪≫
        eqToIso (congrArg (cotangentSheaf (R := R) (X := Y)) h) := by
  simp only [cotangentOpenComparison, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem cotangentOpenComparison_id {N : X.Modules} (e : cotangentSheaf (R := R) pX ≅ N) :
    cotangentOpenComparison pX pX (𝟙 X) (by simp) e =
      (Scheme.Modules.restrictFunctorId (X := X)).app (cotangentSheaf (R := R) pX) ≪≫ e := by
  have hh := congrArg (fun c => c ≪≫ e) (cotangentRestrictIso_id (R := R) pX)
  simpa only [cotangentOpenComparison, Iso.trans_assoc] using hh

private theorem cotangentOpenComparison_comp {Z : Scheme}
    (pZ : Z ⟶ Spec (CommRingCat.of R)) (i : Z ⟶ Y) [IsOpenImmersion i]
    (hi : i ≫ pY = pZ) {P : Z.Modules} (f : cotangentSheaf (R := R) pZ ≅ P) :
    cotangentOpenComparison pX pZ (i ≫ j) (by rw [Category.assoc, h, hi]) f =
      (Scheme.Modules.restrictFunctorComp i j).app (cotangentSheaf (R := R) pX) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso
          (cotangentRestrictIso (R := R) pX j ≪≫
            eqToIso (congrArg (cotangentSheaf (R := R) (X := Y)) h)) ≪≫
        cotangentOpenComparison pY pZ i hi f := by
  subst pY
  subst pZ
  have hh := congrArg (fun c => c ≪≫ f) (cotangentRestrictIso_comp (R := R) pX j i)
  simpa only [cotangentOpenComparison, eqToIso_refl, Iso.trans_refl,
    Iso.refl_trans, Iso.trans_assoc] using hh

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology
section AffineOpen
variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  (j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]
  (h : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
    Spec.map (CommRingCat.ofHom (algebraMap R B)))
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "TB" => tilde (R := CommRingCat.of B) (ModuleCat.of B (KaehlerDifferential R B))

def cotangentAffineOpenIso :
    (cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j ≅ TB :=
  cotangentOpenComparison (R := R) (X := Spec (CommRingCat.of A)) (Y := Spec (CommRingCat.of B))
    pA pB j h (cotangentAffineIso R B)

theorem cotangentAffineOpenIso_d (U : (Spec (CommRingCat.of B)).Opensᵒᵖ)
    (a : (Spec (CommRingCat.of A)).presheaf.obj (op (j ''ᵁ U.unop))) :
    (cotangentAffineOpenIso R A B j h).hom.val.app U
      ((cotangentDerivation (R := R) (X := Spec (CommRingCat.of A)) pA).d a) =
      (cotangentAffineDerivation R B).d ((j.appIso U.unop).hom a) :=
  (cotangentOpenComparison_d (R := R) (X := Spec (CommRingCat.of A)) (Y := Spec (CommRingCat.of B))
    pA pB j h (cotangentAffineIso R B) U a).trans
    (cotangentAffineIso_hom_d R B U ((j.appIso U.unop).hom a))

theorem cotangentAffineOpenIso_cotangent :
    cotangentAffineOpenIso R A B j h ≪≫ (cotangentAffineIso R B).symm =
      cotangentRestrictIso pA j ≪≫ eqToIso (congrArg (cotangentSheaf (R := R)) h) :=
  cotangentOpenComparison_cancel (R := R) (X := Spec (CommRingCat.of A))
    (Y := Spec (CommRingCat.of B))
    pA pB j h (cotangentAffineIso R B)

theorem cotangentAffineOpenIso_hom_restrict
    {U V : (Spec (CommRingCat.of B)).Opensᵒᵖ} (i : U ⟶ V)
    (s : ((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.obj U) :
    (TB).val.map i ((cotangentAffineOpenIso R A B j h).hom.val.app U s) =
      (cotangentAffineOpenIso R A B j h).hom.val.app V
        (((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.map i s) :=
  (PresheafOfModules.naturality_apply (cotangentAffineOpenIso R A B j h).hom.val i s).symm

theorem cotangentAffineOpenIso_inv_restrict
    {U V : (Spec (CommRingCat.of B)).Opensᵒᵖ} (i : U ⟶ V) (s : (TB).val.obj U) :
    ((cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA).restrict j).val.map i
        ((cotangentAffineOpenIso R A B j h).inv.val.app U s) =
      (cotangentAffineOpenIso R A B j h).inv.val.app V ((TB).val.map i s) :=
  (PresheafOfModules.naturality_apply (cotangentAffineOpenIso R A B j h).inv.val i s).symm
end AffineOpen

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))

theorem cotangentAffineOpenIso_id :
    cotangentAffineOpenIso R A A (𝟙 _) (Category.id_comp pA) =
      (Scheme.Modules.restrictFunctorId (X := Spec (CommRingCat.of A))).app
        (cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA) ≪≫ cotangentAffineIso R A :=
  cotangentOpenComparison_id (R := R) (X := Spec (CommRingCat.of A)) pA (cotangentAffineIso R A)

theorem cotangentAffineOpenIso_comp (B C : Type) [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C]
    (j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (i : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B))
    [IsOpenImmersion j] [IsOpenImmersion i]
    (hj : j ≫ pA = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hi : i ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    cotangentAffineOpenIso R A C (i ≫ j) (by rw [Category.assoc, hj, hi]) =
      (Scheme.Modules.restrictFunctorComp i j).app
        (cotangentSheaf (R := R) (X := Spec (CommRingCat.of A)) pA) ≪≫
        (Scheme.Modules.restrictFunctor i).mapIso
          (cotangentAffineOpenIso R A B j hj ≪≫ (cotangentAffineIso R B).symm) ≪≫
        cotangentAffineOpenIso R B C i hi := by
  have hc := cotangentOpenComparison_comp (R := R) (X := Spec (CommRingCat.of A))
    (Y := Spec (CommRingCat.of B)) (Z := Spec (CommRingCat.of C)) pA
    (Spec.map (CommRingCat.ofHom (algebraMap R B))) j hj
    (Spec.map (CommRingCat.ofHom (algebraMap R C))) i hi (cotangentAffineIso R C)
  have ha := cotangentAffineOpenIso_cotangent R A B j hj
  rw [ha]
  exact hc
end Projective.GeometricCohomology
