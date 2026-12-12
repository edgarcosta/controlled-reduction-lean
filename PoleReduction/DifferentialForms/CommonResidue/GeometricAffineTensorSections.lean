import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineSectionCoherence
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineTildePullback

/-!
# Tensor sections of a geometric affine pullback

The native restriction comparison and the quasicoherent tilde comparison
identify the pulled-back module on an affine open. Their unit formulas give
the pure tensor with one, including restriction to a contained affine open.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

private theorem affineSectionsFunctor_map_apply (A : CommRingCat.{0})
    {M N : (Spec A).Modules} (f : M ⟶ N)
    (a : (moduleSpecΓFunctor (R := A)).obj M) :
    ((moduleSpecΓFunctor (R := A)).map f) a = f.app Top.top a := rfl

variable {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
  [Algebra (AffineSections X U) (AffineSections Y V)]
  (h : Spec.map (CommRingCat.ofHom
      (algebraMap (AffineSections X U) (AffineSections Y V))) ≫ U.property.fromSpec =
    V.property.fromSpec ≫ g)
  (F : X.Modules) [F.IsQuasicoherent]

/-- The actual affine pullback has its canonical tensor-product tilde presentation. -/
def affineTensorPullbackModelIso :
    Iso (((Scheme.Modules.pullback g).obj F).restrict V.property.fromSpec)
      (tilde (R := CommRingCat.of (AffineSections Y V))
        (ModuleCat.of (AffineSections Y V)
          (TensorProduct (AffineSections X U) (AffineSections Y V)
            ((moduleSpecΓFunctor (R := CommRingCat.of (AffineSections X U))).obj
              (F.restrict U.property.fromSpec))))) :=
  Iso.trans
    (affinePullbackRestrictionIso g U.property.fromSpec V.property.fromSpec
      (Spec.map (CommRingCat.ofHom
        (algebraMap (AffineSections X U) (AffineSections Y V)))) h F)
    (affineQuasicoherentPullbackIso (AffineSections X U) (AffineSections Y V)
      (F.restrict U.property.fromSpec))

/-- The tensor-product module identifies with the top sections of the affine pullback. -/
def affineTensorPullbackTopIso :
    Iso
      (ModuleCat.of (AffineSections Y V)
        (TensorProduct (AffineSections X U) (AffineSections Y V)
          ((moduleSpecΓFunctor (R := CommRingCat.of (AffineSections X U))).obj
            (F.restrict U.property.fromSpec))))
      ((moduleSpecΓFunctor (R := CommRingCat.of (AffineSections Y V))).obj
        (((Scheme.Modules.pullback g).obj F).restrict V.property.fromSpec)) :=
  Iso.trans (tilde.isoTop _)
    ((moduleSpecΓFunctor (R := CommRingCat.of (AffineSections Y V))).mapIso
      (affineTensorPullbackModelIso g U V h F).symm)

set_option maxHeartbeats 400000 in
-- The native restriction and tilde comparisons carry several module forgetful functors.
set_option maxRecDepth 3000 in
/-- The tensor `1 ⊗ a` is the restricted geometric pullback of the original section. -/
theorem affineTensorPullbackTopIso_unit
    (hV : V.val ≤ g ⁻¹ᵁ U.val) (a : F.val.obj (op U.val)) :
    affineRestrictionTopEquiv V ((Scheme.Modules.pullback g).obj F)
      ((affineTensorPullbackTopIso g U V h F).hom
        (TensorProduct.tmul (AffineSections X U) (1 : AffineSections Y V)
          ((affineRestrictionTopEquiv U F).symm a))) =
      ((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hV).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a) := by
  let phi := Spec.map (CommRingCat.ofHom
    (algebraMap (AffineSections X U) (AffineSections Y V)))
  let FU := F.restrict U.property.fromSpec
  let F0 := (moduleSpecΓFunctor (R := CommRingCat.of (AffineSections X U))).obj FU
  let P := (Scheme.Modules.pullback g).obj F
  let b : F0 := (affineRestrictionTopEquiv U F).symm a
  let raw : P.val.obj (op V.val) := P.presheaf.map (homOfLE hV).op
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U.val a)
  let z := (affineRestrictionTopEquiv V P).symm raw
  let c := affinePullbackRestrictionIso g U.property.fromSpec V.property.fromSpec phi h F
  let m := affineQuasicoherentPullbackIso (AffineSections X U) (AffineSections Y V) FU
  have hAff : c.hom.app Top.top z =
      ((Scheme.Modules.pullbackPushforwardAdjunction phi).unit.app FU).app Top.top b :=
    affinePullbackRestrictionIso_unit_sections g U V hV phi h F a
  have hm : m.hom.app Top.top
      (((Scheme.Modules.pullbackPushforwardAdjunction phi).unit.app FU).app Top.top b) =
      (tilde.isoTop (ModuleCat.of (AffineSections Y V)
        (TensorProduct (AffineSections X U) (AffineSections Y V) F0))).hom
          (TensorProduct.tmul (AffineSections X U) (1 : AffineSections Y V) b) := by
    have hm := affineQuasicoherentPullbackIso_unit
      (AffineSections X U) (AffineSections Y V) FU b
    rw [Adjunction.homEquiv_unit] at hm
    exact hm
  let e := (moduleSpecΓFunctor (R := CommRingCat.of (AffineSections Y V))).mapIso
    (affineTensorPullbackModelIso g U V h F)
  have hcomp := (congrArg (fun t => m.hom.app Top.top t) hAff).trans hm
  dsimp only [m, c, phi, FU] at hcomp
  have hh : e.hom z =
      (tilde.isoTop (ModuleCat.of (AffineSections Y V)
        (TensorProduct (AffineSections X U) (AffineSections Y V) F0))).hom
          (TensorProduct.tmul (AffineSections X U) (1 : AffineSections Y V) b) := by
    dsimp only [e, Functor.mapIso_hom]
    rw [affineTensorPullbackModelIso, Iso.trans_hom, Functor.map_comp,
      ModuleCat.comp_apply, affineSectionsFunctor_map_apply,
      affineSectionsFunctor_map_apply]
    exact hcomp
  have hi := (congrArg (fun t => e.inv t) hh).symm.trans (Iso.hom_inv_id_apply e z)
  have result := (congrArg (fun t => affineRestrictionTopEquiv V P t) hi).trans
    ((affineRestrictionTopEquiv V P).apply_symm_apply raw)
  have htop : (affineTensorPullbackTopIso g U V h F).hom =
      (tilde.isoTop (ModuleCat.of (AffineSections Y V)
        (TensorProduct (AffineSections X U) (AffineSections Y V) F0))).hom ≫ e.inv := rfl
  have htopa := ConcreteCategory.congr_hom htop
    (TensorProduct.tmul (AffineSections X U) (1 : AffineSections Y V) b)
  exact (congrArg (fun t => affineRestrictionTopEquiv V P t) htopa).trans result

end Projective.CommonResidue.GeometricSNC
