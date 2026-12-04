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
