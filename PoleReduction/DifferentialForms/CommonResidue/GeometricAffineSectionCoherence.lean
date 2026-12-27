import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffinePullbackCoherence

/-!
# Native affine section units and pullback coherence

The affine section equivalence is the public comparison supplied by
`GeometricLogSheaves`.  The restriction unit follows the same inclusions of
opens.  Consequently the native pullback comparison sends the restricted
pullback of a section to the pullback of its affine presentation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Opposite
namespace Projective.CommonResidue.GeometricSNC

private theorem affineFromSpec_preimage (X : Scheme.{0}) (U : X.affineOpens) :
    U.property.fromSpec ⁻¹ᵁ U.val = Top.top := by
  calc
    U.property.fromSpec ⁻¹ᵁ U.val =
        U.property.fromSpec ⁻¹ᵁ (U.property.fromSpec ''ᵁ Top.top) :=
      congrArg (fun W : X.Opens => U.property.fromSpec ⁻¹ᵁ W)
        (affineFromSpec_image_eq U).symm
    _ = Top.top := U.property.fromSpec.preimage_image_eq Top.top

private theorem affineFromSpec_top_le_preimage {X : Scheme.{0}} (U : X.affineOpens)
    {W : X.Opens} (h : U.val ≤ W) : Top.top ≤ U.property.fromSpec ⁻¹ᵁ W := by
  calc
    Top.top = U.property.fromSpec ⁻¹ᵁ U.val := (affineFromSpec_preimage X U).symm
    _ ≤ U.property.fromSpec ⁻¹ᵁ W := U.property.fromSpec.preimage_mono h

private theorem affineRestrictionTopEquiv_symm_as_unit_restrict {X : Scheme.{0}}
    (U : X.affineOpens) (F : X.Modules) {W : X.Opens} (h : U.val ≤ W)
    (a : F.val.obj (op W)) :
    (affineRestrictionTopEquiv U F).symm (F.presheaf.map (homOfLE h).op a) =
      (F.restrict U.property.fromSpec).presheaf.map
        (homOfLE (affineFromSpec_top_le_preimage U h)).op
        (((Scheme.Modules.restrictAdjunction U.property.fromSpec).unit.app F).app W a) := by
  apply (affineRestrictionTopEquiv U F).injective
  rw [LinearEquiv.apply_symm_apply, affineRestrictionTopEquiv_apply]
  change F.presheaf.map (homOfLE h).op a =
    F.presheaf.map (eqToHom (affineFromSpec_image_eq U).symm).op
    (F.presheaf.map (U.property.fromSpec.opensFunctor.map
      (homOfLE (affineFromSpec_top_le_preimage U h))).op
      (F.presheaf.map (homOfLE (U.property.fromSpec.image_preimage_le W)).op a))
  have hp : (homOfLE (U.property.fromSpec.image_preimage_le W)).op ≫
      (U.property.fromSpec.opensFunctor.map
        (homOfLE (affineFromSpec_top_le_preimage U h))).op ≫
      (eqToHom (affineFromSpec_image_eq U).symm).op = (homOfLE h).op :=
    Subsingleton.elim _ _
  have hm := congrArg F.presheaf.map hp
  simp only [F.presheaf.map_comp] at hm
  exact (ConcreteCategory.congr_hom hm a).symm

private theorem affineRestrictionTopEquiv_symm_as_unit {X : Scheme.{0}}
    (U : X.affineOpens) (F : X.Modules) (a : F.val.obj (op U.val)) :
    (affineRestrictionTopEquiv U F).symm a =
      (F.restrict U.property.fromSpec).presheaf.map
        (homOfLE (affineFromSpec_top_le_preimage U le_rfl)).op
        (((Scheme.Modules.restrictAdjunction U.property.fromSpec).unit.app F).app U.val a) := by
  have h := affineRestrictionTopEquiv_symm_as_unit_restrict U F le_rfl a
  have hid : (homOfLE (show U.val ≤ U.val from le_rfl)).op = 𝟙 (op U.val) :=
    Subsingleton.elim _ _
  rw [hid, F.presheaf.map_id] at h
  exact h

-- Identifying the native restricted section types requires several forgetful-functor reductions.
set_option maxHeartbeats 400000 in
-- Checking the unit equality reduces restriction and pullback maps on affine sections.
theorem affinePullbackRestrictionIso_unit_sections {X Y : Scheme.{0}}
    (g : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
    (hV : V.val ≤ g ⁻¹ᵁ U.val)
    (f : Spec (AffineSections Y V) ⟶ Spec (AffineSections X U))
    (h : f ≫ U.property.fromSpec = V.property.fromSpec ≫ g)
    (F : X.Modules) (a : F.val.obj (op U.val)) :
    (affinePullbackRestrictionIso g U.property.fromSpec V.property.fromSpec f h F).hom.app Top.top
        ((affineRestrictionTopEquiv V ((Scheme.Modules.pullback g).obj F)).symm
          (((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hV).op
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (F.restrict U.property.fromSpec)).app Top.top
          ((affineRestrictionTopEquiv U F).symm a) := by
  let i := U.property.fromSpec
  let j := V.property.fromSpec
  let FU := F.restrict i
  let E := ((Scheme.Modules.pullback g).obj F).restrict j
  let P := (Scheme.Modules.pullback f).obj FU
  let c := (affinePullbackRestrictionIso g i j f h F).hom
  let heq : (f ≫ i) ⁻¹ᵁ U.val = (j ≫ g) ⁻¹ᵁ U.val :=
    congrArg (fun k : Spec (AffineSections Y V) ⟶ X => k ⁻¹ᵁ U.val) h
  have hi : Top.top ≤ i ⁻¹ᵁ U.val := affineFromSpec_top_le_preimage U le_rfl
  have hj : Top.top ≤ j ⁻¹ᵁ (g ⁻¹ᵁ U.val) := affineFromSpec_top_le_preimage V hV
  have hf : Top.top ≤ (f ≫ i) ⁻¹ᵁ U.val := by
    change Top.top ≤ f ⁻¹ᵁ (i ⁻¹ᵁ U.val)
    have hi' := affineFromSpec_preimage X U
    change i ⁻¹ᵁ U.val = Top.top at hi'
    rw [hi', Scheme.Hom.preimage_top]
  have hc := congrArg
    (fun m : F ⟶ (Scheme.Modules.pushforward (f ≫ i)).obj P =>
      m.app U.val ≫ P.presheaf.map (homOfLE hf).op)
    (affinePullbackRestrictionIso_unit g i j f h F)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app,
    Category.assoc] at hc
  change ((Scheme.Modules.restrictAdjunction i).unit.app F).app U.val ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).app (i ⁻¹ᵁ U.val) ≫
      P.presheaf.map (homOfLE hf).op =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val ≫
      ((Scheme.Modules.restrictAdjunction j).unit.app ((Scheme.Modules.pullback g).obj F)).app
        (g ⁻¹ᵁ U.val) ≫
      E.presheaf.map (eqToHom heq).op ≫
      c.app ((f ≫ i) ⁻¹ᵁ U.val) ≫ P.presheaf.map (homOfLE hf).op at hc
  have hn := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).mapPresheaf.naturality
    (homOfLE hi).op
  change FU.presheaf.map (homOfLE hi).op ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).app Top.top =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).app (i ⁻¹ᵁ U.val) ≫
      P.presheaf.map (homOfLE hf).op at hn
  rw [← hn] at hc
  have hn' := c.mapPresheaf.naturality (homOfLE hf).op
  change E.presheaf.map (homOfLE hf).op ≫ c.app Top.top =
    c.app ((f ≫ i) ⁻¹ᵁ U.val) ≫ P.presheaf.map (homOfLE hf).op at hn'
  rw [← hn'] at hc
  have he : E.presheaf.map (eqToHom heq).op ≫
      E.presheaf.map (homOfLE hf).op = E.presheaf.map (homOfLE hj).op := by
    rw [← E.presheaf.map_comp]
    congr 1
  have hca := ConcreteCategory.congr_hom hc a
  change ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).app Top.top
      (FU.presheaf.map (homOfLE hi).op
        (((Scheme.Modules.restrictAdjunction i).unit.app F).app U.val a)) =
    c.app Top.top (E.presheaf.map (homOfLE hf).op
      (E.presheaf.map (eqToHom heq).op
        (((Scheme.Modules.restrictAdjunction j).unit.app
          ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ U.val)
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a)))) at hca
  have heapp := ConcreteCategory.congr_hom he
    (((Scheme.Modules.restrictAdjunction j).unit.app
      ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ U.val)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a))
  change E.presheaf.map (homOfLE hf).op
      (E.presheaf.map (eqToHom heq).op
        (((Scheme.Modules.restrictAdjunction j).unit.app
          ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ U.val)
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a))) =
    E.presheaf.map (homOfLE hj).op
      (((Scheme.Modules.restrictAdjunction j).unit.app
        ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ U.val)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a)) at heapp
  rw [heapp] at hca
  have hu := affineRestrictionTopEquiv_symm_as_unit (X := X) U F a
  have hv := affineRestrictionTopEquiv_symm_as_unit_restrict (X := Y) V
    ((Scheme.Modules.pullback g).obj F) (W := g ⁻¹ᵁ U.val) hV
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a)
  exact (congrArg (fun z => c.app Top.top z) hv).trans
    (hca.symm.trans
      (congrArg (fun z =>
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app FU).app Top.top z) hu.symm))

end Projective.CommonResidue.GeometricSNC
