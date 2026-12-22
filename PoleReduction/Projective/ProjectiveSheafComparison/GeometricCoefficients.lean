import PoleReduction.Projective.ProjectiveSheafComparison.TensorCharts

set_option Elab.async false

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial KaehlerDifferential
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject

namespace Projective.GeometricCohomology

section ProjectiveCoefficientStructuralCharts

open Projective.Hypersurface

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra



@[reassoc]
theorem projectiveAffineInclusion_coefficient (I : StandardIntersectionIndex n) :
    projectiveAffineInclusion S n I ≫
      projectiveCoefficientMap R n (algebraMap R S) =
    Spec.map (CommRingCat.ofHom
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) ≫
      projectiveAffineInclusion R n I := by
  simpa only [projectiveAffineInclusion, projectiveIntersectionIso_inv_ι] using
    projectiveIntersectionCoefficientMap_awayι R n (algebraMap R S) I




theorem projectiveCoefficientMap_toBase_onIntersection
    (I : StandardIntersectionIndex n) :
    projectiveAffineInclusion S n I ≫
        (projectiveCoefficientMap R n (algebraMap R S) ≫ toBase R n) =
      projectiveAffineInclusion S n I ≫
        (toBase S n ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have hc :
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I).comp
          (algebraMap R (StandardIntersectionRing R n I.val)) =
        (algebraMap S (StandardIntersectionRing S n I.val)).comp (algebraMap R S) := by
    apply RingHom.ext
    intro r
    exact projectiveIntersectionCoefficientMap_algebraMap R S n I r
  calc
    projectiveAffineInclusion S n I ≫
        (projectiveCoefficientMap R n (algebraMap R S) ≫ toBase R n) =
        Spec.map (CommRingCat.ofHom
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap R (StandardIntersectionRing R n I.val))) := by
      rw [← Category.assoc, projectiveAffineInclusion_coefficient, Category.assoc,
        projectiveAffineInclusion_toBase]
    _ = Spec.map (CommRingCat.ofHom
          ((projectiveIntersectionCoefficientMap R n (algebraMap R S) I).comp
            (algebraMap R (StandardIntersectionRing R n I.val)))) := by
      exact (Spec.map_comp
        (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val)))
        (CommRingCat.ofHom
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I))).symm
    _ = Spec.map (CommRingCat.ofHom
          ((algebraMap S (StandardIntersectionRing S n I.val)).comp
            (algebraMap R S))) := congrArg (fun k => Spec.map (CommRingCat.ofHom k)) hc
    _ = projectiveAffineInclusion S n I ≫
        (toBase S n ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
      rw [← Category.assoc, projectiveAffineInclusion_toBase]
      exact Spec.map_comp (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val)))

private theorem projectiveIntersections_cover :
    (⨆ I : StandardIntersectionIndex n, projectiveIntersection S n I) = ⊤ := by
  classical
  apply top_unique
  rw [← projectiveCover_iSup S n]
  apply iSup_le
  intro i
  let I : StandardIntersectionIndex n := ⟨{i}, Finset.singleton_nonempty i⟩
  calc
    projectiveCover S n i = projectiveIntersection S n I := by
      simp only [projectiveIntersection, I, Finset.mem_singleton, iInf_iInf_eq_left]
    _ ≤ ⨆ J : StandardIntersectionIndex n, projectiveIntersection S n J :=
      le_iSup (projectiveIntersection S n) I

theorem projectiveCoefficientMap_toBase :
    projectiveCoefficientMap R n (algebraMap R S) ≫ toBase R n =
      toBase S n ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  let U := (space S n).openCoverOfIsOpenCover
    (projectiveIntersection S n) (projectiveIntersections_cover S n)
  apply U.hom_ext
  intro I
  change (projectiveIntersection S n I).ι ≫
      (projectiveCoefficientMap R n (algebraMap R S) ≫ toBase R n) =
    (projectiveIntersection S n I).ι ≫
      (toBase S n ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  apply (cancel_epi (projectiveIntersectionIso S n I).inv).mp
  simpa only [projectiveAffineInclusion, Category.assoc] using
    projectiveCoefficientMap_toBase_onIntersection R S n I

end ProjectiveCoefficientStructuralCharts

-- Replace from `section GeometricCoefficientComplex` to the final namespace end
-- by this section and the unchanged concentrated/Hodge sections below.
section GeometricBaseRestriction

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X : Scheme}
  (pR : X ⟶ Spec (CommRingCat.of R))
  (pS : X ⟶ Spec (CommRingCat.of S))
  (h : pR = pS ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))

private def geometricBaseRestrictionComponent (q : Nat) :
    (baseLinear pR).obj (omega pR q) ⟶
      (CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).obj
        ((baseLinear pS).obj (omega pS q)) :=
  (baseLinear pR).map (omegaRestrictBase pR pS h q) ≫
    (baseLinearRestrictScalarsIso pR pS h (omega pS q)).hom

private theorem geometricBaseRestrictionComponent_generator
    (q : Nat) (U : X.Opens) (a : X.ringCatSheaf.obj.obj (op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (op U)) :
    ((geometricBaseRestrictionComponent pR pS h q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pR) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pR) q (op U)
          (fun k => (cotangentDerivation pR).d (t k))) =
    (show (sheafExterior (cotangentSheaf pS) q).val.obj (op U) from
      a • sheafExteriorSection (cotangentSheaf pS) q (op U)
        (fun k => (cotangentDerivation pS).d (t k))) := by
  change (omegaRestrictBase pR pS h q).val.app (op U) _ = _
  exact omegaRestrictBase_generator pR pS h q (op U) a t

private theorem geometricBaseRestrictionComponent_chain (q : Nat) :
    omegaDifferential pR q ≫ geometricBaseRestrictionComponent pR pS h (q + 1) =
      geometricBaseRestrictionComponent pR pS h q ≫
        (CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).map
          (omegaDifferential pS q) := by
  apply omegaRLinear_hom_ext pR q
  intro U a t
  change ((geometricBaseRestrictionComponent pR pS h (q + 1)).hom.app (op U)).hom
      (((omegaDifferential pR q).hom.app (op U)).hom _) =
    ((omegaDifferential pS q).hom.app (op U)).hom
      (((geometricBaseRestrictionComponent pR pS h q).hom.app (op U)).hom _)
  have hr := omegaDifferential_generator pR q U a t
  have h1 := congrArg
    ((geometricBaseRestrictionComponent pR pS h (q + 1)).hom.app (op U)).hom hr
  have hp := geometricBaseRestrictionComponent_generator pR pS h
    (q + 1) U 1 (Fin.cons a t)
  simp only [one_smul] at hp
  have hs := omegaDifferential_generator pS q U a t
  have hq := geometricBaseRestrictionComponent_generator pR pS h q U a t
  have h2 := congrArg ((omegaDifferential pS q).hom.app (op U)).hom hq
  exact h1.trans (hp.trans (hs.symm.trans h2.symm))

private def geometricBaseRestrictionComplex :
    deRham pR ⟶
      (CechCoefficients.forgetComplex (algebraMap R S) (TopCat.of X)).obj (deRham pS) :=
  CochainComplex.ofHom (geometricBaseRestrictionComponent pR pS h) (fun q => by
    change geometricBaseRestrictionComponent pR pS h q ≫
        (CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).map
          ((deRham pS).d q (q + 1)) =
      (deRham pR).d q (q + 1) ≫ geometricBaseRestrictionComponent pR pS h (q + 1)
    rw [deRham_d, deRham_d]
    exact (geometricBaseRestrictionComponent_chain pR pS h q).symm)

end GeometricBaseRestriction

section GeometricCoefficientComplex

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y)
  (h : g ≫ pY = pX ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))


def geometricCoefficientLift :
    X ⟶ pullback pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift g pX h

@[reassoc]
theorem geometricCoefficientLift_fst :
    geometricCoefficientLift pY pX g h ≫
      pullback.fst pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) = g :=
  pullback.lift_fst g pX h

@[reassoc]
theorem geometricCoefficientLift_snd :
    geometricCoefficientLift pY pX g h ≫
      pullback.snd pY (Spec.map (CommRingCat.ofHom (algebraMap R S))) = pX :=
  pullback.lift_snd g pX h







def geometricDeRhamCoefficientComplex :
    deRham pY ⟶ (rSheafComplexPushforward R g.base).obj
      ((CechCoefficients.forgetComplex (algebraMap R S) (TopCat.of X)).obj
        (deRham pX)) :=
  deRhamPullbackComplex (pY := pY) (pX := g ≫ pY) g rfl ≫
    (rSheafComplexPushforward R g.base).map
      (geometricBaseRestrictionComplex (g ≫ pY) pX h)


def geometricOmegaCoefficient (q : Nat) :
    (baseLinear pY).obj (omega pY q) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).obj
        ((CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).obj
          ((baseLinear pX).obj (omega pX q))) :=
  (geometricDeRhamCoefficientComplex pY pX g h).f q


private theorem geometricCoefficientMappedDifferential
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀]
    (rho : R₀ →+* S₀) {T U : TopCat.{0}} (g : T ⟶ U)
    (L : RSheafComplex S₀ T) (i j : Nat) :
    ((rSheafComplexPushforward R₀ g).obj
      ((CechCoefficients.forgetComplex rho T).obj L)).d i j =
      (TopCat.Sheaf.pushforward (ModuleCat R₀) g).map
        ((CechCoefficients.forgetSheaf rho T).map (L.d i j)) := rfl

theorem geometricOmegaCoefficient_differential (q : Nat) :
    omegaDifferential pY q ≫ geometricOmegaCoefficient pY pX g h (q + 1) =
      geometricOmegaCoefficient pY pX g h q ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
          ((CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).map
            (omegaDifferential pX q)) := by
  have hc := (geometricDeRhamCoefficientComplex pY pX g h).comm q (q + 1)
  change geometricOmegaCoefficient pY pX g h q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g.base).map
        ((CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).map
          ((deRham pX).d q (q + 1))) =
    (deRham pY).d q (q + 1) ≫ geometricOmegaCoefficient pY pX g h (q + 1) at hc
  rw [deRham_d, deRham_d] at hc
  exact hc.symm


def geometricDeRhamCoefficientHom (m : Nat) :
    HdR pY m ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj (HdR pX m) :=
  HomologicalComplex.homologyMap
      (Godement.rGammaPullback g.base
        (geometricDeRhamCoefficientComplex pY pX g h)) m ≫
    (CechCoefficients.hyperHRestrictionIso (algebraMap R S) (TopCat.of X)
      (deRham pX) m).hom


def geometricDeRhamCoefficientTensor (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR pY m) ⟶ HdR pX m :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv _ _).symm
    (geometricDeRhamCoefficientHom pY pX g h m)



theorem geometricDeRhamCoefficientTensor_adjunction (m : Nat) :
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv _ _)
        (geometricDeRhamCoefficientTensor pY pX g h m) =
      geometricDeRhamCoefficientHom pY pX g h m :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv _ _).apply_symm_apply _

end GeometricCoefficientComplex

section ConcentratedCoefficientComplex

variable {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)
  {T U : TopCat.{0}} (g : U ⟶ T)
  {M : RSheaf R T} {N : RSheaf S U}
  (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
    ((CechCoefficients.forgetSheaf rho U).obj N))


def coefficientDegreeZeroComplex :
    degreeZero M ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho U).obj (degreeZero N)) :=
  CochainComplex.ofHom
    (fun i => by
      cases i with
      | zero => exact alpha
      | succ i => exact 0)
    (fun i => by
      change _ ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((CechCoefficients.forgetSheaf rho U).map
            ((degreeZero N).d i (i + 1))) =
        (degreeZero M).d i (i + 1) ≫ _
      simp only [degreeZero, HomologicalComplex.single_obj_d,
        Functor.map_zero, comp_zero, zero_comp]
      exact comp_zero.trans zero_comp.symm)

@[simp]
theorem coefficientDegreeZeroComplex_f_zero :
    (coefficientDegreeZeroComplex rho g alpha).f 0 = alpha := rfl

@[simp]
theorem coefficientDegreeZeroComplex_f_succ (i : Nat) :
    (coefficientDegreeZeroComplex rho g alpha).f (i + 1) = 0 := rfl



def coefficientSheafHHom (a : Nat) :
    SheafH M a ⟶ (ModuleCat.restrictScalars rho).obj (SheafH N a) :=
  HomologicalComplex.homologyMap
      (Godement.rGammaPullback g (coefficientDegreeZeroComplex rho g alpha)) a ≫
    (CechCoefficients.hyperHRestrictionIso rho U (degreeZero N) a).hom



def coefficientSheafHTensor (a : Nat) :
    (ModuleCat.extendScalars rho).obj (SheafH M a) ⟶ SheafH N a :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (coefficientSheafHHom rho g alpha a)

theorem coefficientSheafHTensor_adjunction (a : Nat) :
    ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _)
        (coefficientSheafHTensor rho g alpha a) =
      coefficientSheafHHom rho g alpha a :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).apply_symm_apply _

end ConcentratedCoefficientComplex

section GeometricHodgeCoefficient

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y)
  (h : g ≫ pY = pX ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))



def geometricHodgeCoefficientHom (q a : Nat) :
    HodgeH pY q a ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj (HodgeH pX q a) :=
  coefficientSheafHHom (algebraMap R S) g.base
    (geometricOmegaCoefficient pY pX g h q) a


def geometricHodgeCoefficientTensor (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH pY q a) ⟶
      HodgeH pX q a :=
  coefficientSheafHTensor (algebraMap R S) g.base
    (geometricOmegaCoefficient pY pX g h q) a

theorem geometricHodgeCoefficientTensor_adjunction (q a : Nat) :
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv _ _)
        (geometricHodgeCoefficientTensor pY pX g h q a) =
      geometricHodgeCoefficientHom pY pX g h q a :=
  coefficientSheafHTensor_adjunction (algebraMap R S) g.base
    (geometricOmegaCoefficient pY pX g h q) a

end GeometricHodgeCoefficient

end Projective.GeometricCohomology
