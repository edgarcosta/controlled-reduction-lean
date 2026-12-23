import PoleReduction.DifferentialForms.SheafLogForms

/-!
Coherence for the canonical restriction of a pullback of sheaves of modules.
The comparison is the one supplied by the native restriction and pullback
adjunctions; its unit identity is used to normalize actual affine sections.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Opposite
namespace Projective.CommonResidue.GeometricSNC
private theorem adjointCongr {X Y : Scheme}
    {f k : X ⟶ Y} (h : f = k) (M : Y.Modules) (N : X.Modules)
    (m : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _
        ((Scheme.Modules.pullbackCongr h.symm).hom.app M ≫ m) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m ≫
        (Scheme.Modules.pushforwardCongr h).hom.app N := by
  subst k
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  ext U x
  change _ = N.val.map (𝟙 _) _
  simp
  rfl

private theorem restrictAdjointInv {X Y : Scheme} (i : X ⟶ Y) [IsOpenImmersion i]
    (F : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app F) =
        (Scheme.Modules.restrictAdjunction i).unit.app F := by
  change (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    ((Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction i)
      (Scheme.Modules.pullbackPushforwardAdjunction i)).inv.app F) = _
  rw [Adjunction.leftAdjointUniq_inv_app]
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction i) (Scheme.Modules.restrictAdjunction i) F

private theorem pullbackCongrSymm {X Y : Scheme} {f k : X ⟶ Y} (h : f = k) :
    (Scheme.Modules.pullbackCongr h.symm).hom = (Scheme.Modules.pullbackCongr h).inv := by
  subst k
  rfl

variable {X Y U V : Scheme} (g : Y ⟶ X) (i : U ⟶ X) (j : V ⟶ Y) (f : V ⟶ U)
  [IsOpenImmersion i] [IsOpenImmersion j] (h : f ≫ i = j ≫ g)

def affinePullbackRestrictionIso (F : X.Modules) :
    ((Scheme.Modules.pullback g).obj F).restrict j ≅
      (Scheme.Modules.pullback f).obj (F.restrict i) :=
  ((Scheme.Modules.restrictFunctorIsoPullback j).app _) ≪≫
    ((Scheme.Modules.pullbackComp j g).app F) ≪≫
      ((Scheme.Modules.pullbackCongr h.symm).app F) ≪≫
        ((Scheme.Modules.pullbackComp f i).app F).symm ≪≫
          (Scheme.Modules.pullback f).mapIso
            ((Scheme.Modules.restrictFunctorIsoPullback i).app F).symm

theorem affinePullbackRestrictionIso_unit (F : X.Modules) :
    (Scheme.Modules.restrictAdjunction i).unit.app F ≫
      (Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (F.restrict i)) ≫
      (Scheme.Modules.pushforwardComp f i).hom.app
        ((Scheme.Modules.pullback f).obj (F.restrict i)) =
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F ≫
      (Scheme.Modules.pushforward g).map
        ((Scheme.Modules.restrictAdjunction j).unit.app ((Scheme.Modules.pullback g).obj F)) ≫
      (Scheme.Modules.pushforwardComp j g).hom.app
        (((Scheme.Modules.pullback g).obj F).restrict j) ≫
      (Scheme.Modules.pushforwardCongr h.symm).hom.app
        (((Scheme.Modules.pullback g).obj F).restrict j) ≫
      (Scheme.Modules.pushforward (f ≫ i)).map (affinePullbackRestrictionIso g i j f h F).hom := by
  let E := ((Scheme.Modules.pullback g).obj F).restrict j
  let m : (Scheme.Modules.pullback (j ≫ g)).obj F ⟶ E :=
    (Scheme.Modules.pullbackComp j g).inv.app F ≫
      (Scheme.Modules.restrictFunctorIsoPullback j).inv.app ((Scheme.Modules.pullback g).obj F)
  have hm : (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)).homEquiv _ _ m =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.restrictAdjunction j).unit.app ((Scheme.Modules.pullback g).obj F)) ≫
        (Scheme.Modules.pushforwardComp j g).hom.app E := by
    simpa only [E, m, (Scheme.Modules.pullback j).map_id, Category.comp_id,
      Category.id_comp ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
        ((Scheme.Modules.pullback g).obj F)),
      Adjunction.homEquiv_id, restrictAdjointInv j ((Scheme.Modules.pullback g).obj F)] using
      Projective.GeometricCohomology.logAdjoint_pullbackComp j g F
        ((Scheme.Modules.pullback g).obj F) E (𝟙 _)
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app ((Scheme.Modules.pullback g).obj F))
  have he : (Scheme.Modules.pullbackComp f i).inv.app F ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app F) =
      (Scheme.Modules.pullbackCongr h).hom.app F ≫ m ≫
      (affinePullbackRestrictionIso g i j f h F).hom := by
    simp only [m, affinePullbackRestrictionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.app_inv, pullbackCongrSymm h, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  calc
    _ = (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ i)).homEquiv _ _
      ((Scheme.Modules.pullbackComp f i).inv.app F ≫
        (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app F)) := by
      symm
      simpa only [Category.comp_id, Adjunction.homEquiv_id, restrictAdjointInv] using
        Projective.GeometricCohomology.logAdjoint_pullbackComp f i F (F.restrict i)
          ((Scheme.Modules.pullback f).obj (F.restrict i))
          ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app F) (𝟙 _)
    _ = (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ i)).homEquiv _ _
      (((Scheme.Modules.pullbackCongr h).hom.app F ≫ m) ≫
        (affinePullbackRestrictionIso g i j f h F).hom) := by
      apply congrArg ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ i)).homEquiv _ _)
      exact he.trans (Category.assoc _ _ _).symm
    _ = _ := by
      rw [Adjunction.homEquiv_naturality_right, adjointCongr h.symm, hm]
      simp only [E, Category.assoc] <;> rfl

end Projective.CommonResidue.GeometricSNC
