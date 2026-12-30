import PoleReduction.Projective.ProjectiveSheafComparison.ProjectiveForms
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private affineChartInverseRestriction affineChartInverseDifferential
  projectiveSectionTransportInverseMap projectiveCechInjectDifferential
  from PoleReduction.Projective.ProjectiveSheafComparison.ProjectiveForms

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open scoped ZeroObject
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

attribute [local instance] projectiveSectionModule

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
attribute [local instance] deRhamSectionModule

section Complement

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

def complementOrderedCover : FinOpenCover (TopCat.of (complementOpen R n f)) (Fin (n + 1)) :=
  (projectiveOrderedCover R n).restrict (complementOpen R n f)

def complementAffineInclusion (I : StandardIntersectionIndex n) :
    Spec (.of (StandardComplementIntersectionRing R n f hf I)) ⟶
      (complementOpen R n f).toScheme :=
  (projectiveComplementIntersectionIso R n f hf hd I).inv ≫
    (space R n).homOfLE (show projectiveComplementIntersection R n f I ≤
      complementOpen R n f from inf_le_right)

instance complementAffineInclusion_isOpenImmersion (I : StandardIntersectionIndex n) :
    IsOpenImmersion (complementAffineInclusion R n f hf hd I) := by
  unfold complementAffineInclusion
  infer_instance

@[reassoc]
theorem complementAffineInclusion_ι (I : StandardIntersectionIndex n) :
    complementAffineInclusion R n f hf hd I ≫ (complementOpen R n f).ι =
      projectiveComplementIntersectionι R n f hf I := by
  dsimp only [complementAffineInclusion]
  rw [Category.assoc, Scheme.homOfLE_ι]
  rw [← projectiveComplementIntersectionIso_hom_ι R n f hf hd I]
  simp only [Iso.inv_hom_id_assoc]

theorem complementAffineInclusion_toBase (I : StandardIntersectionIndex n) :
    complementAffineInclusion R n f hf hd I ≫ complementToBase R n f =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (StandardComplementIntersectionRing R n f hf I))) := by
  rw [complementToBase, ← Category.assoc, complementAffineInclusion_ι]
  exact projectiveComplementIntersectionι_toBase R n f hf I

theorem complementAffineInclusion_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) :
    Spec.map (CommRingCat.ofHom (standardComplementIntersectionMap R n f hf h).toRingHom) ≫
      complementAffineInclusion R n f hf hd I = complementAffineInclusion R n f hf hd J := by
  rw [← cancel_mono (complementOpen R n f).ι]
  simp only [Category.assoc, complementAffineInclusion_ι]
  exact standardComplementIntersectionMap_ι R n f hf h

theorem complementAffineInclusion_range (I : StandardIntersectionIndex n) :
    (complementAffineInclusion R n f hf hd I).opensRange =
      I.val.inf (complementOrderedCover R n f).opens := by
  dsimp only [complementAffineInclusion]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.opensRange_homOfLE]
  have he : I.val.inf (complementOrderedCover R n f).opens =
      (complementOpen R n f).ι ⁻¹ᵁ projectiveIntersection R n I := by
    exact (map_finset_inf (CechOpenResolution.inclusion (complementOpen R n f)).frameHom
      I.val (projectiveCover R n)).symm.trans
        (congrArg (fun U => (TopologicalSpace.Opens.map
          (CechOpenResolution.inclusion (complementOpen R n f))).obj U)
            (Finset.inf_eq_iInf I.val (projectiveCover R n)))
  rw [he]
  ext x
  exact and_iff_left x.property

abbrev complementChartSections (I : StandardIntersectionIndex n) (q : Nat) :=
  omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd I)
    (complementAffineInclusion_toBase R n f hf hd I) q


abbrev complementIntersection (I : StandardIntersectionIndex n) :
    (complementOpen R n f).toScheme.Opens :=
  I.val.inf (complementOrderedCover R n f).opens

def complementIntersectionIso (I : StandardIntersectionIndex n) :
    (complementIntersection R n f I).toScheme ≅
      Spec (.of (StandardComplementIntersectionRing R n f hf I)) :=
  IsOpenImmersion.isoOfRangeEq (complementIntersection R n f I).ι
    (complementAffineInclusion R n f hf hd I) (by
      simpa only [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange,
        Scheme.Opens.opensRange_ι] using
        congrArg (fun U : (complementOpen R n f).toScheme.Opens =>
          (U : Set (complementOpen R n f).toScheme))
          (complementAffineInclusion_range R n f hf hd I).symm)

private theorem complementIntersectionIso_inv_ι (I : StandardIntersectionIndex n) :
    (complementIntersectionIso R n f hf hd I).inv ≫
      (complementIntersection R n f I).ι = complementAffineInclusion R n f hf hd I :=
  IsOpenImmersion.isoOfRangeEq_inv_fac ..

def complementIntersectionTildeIso (I : StandardIntersectionIndex n) (q : Nat) :=
  omegaRestrictIso (complementToBase R n f) (complementAffineInclusion R n f hf hd I) q ≪≫
    eqToIso (congrArg (fun p => omega p q) (complementAffineInclusion_toBase R n f hf hd I)) ≪≫
      omega_affine_iso R (StandardComplementIntersectionRing R n f hf I) q

set_option backward.isDefEq.respectTransparency true in
include hf hd in
theorem complementIntersection_ext_acyclic (I : StandardIntersectionIndex n)
    (q r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian (complementIntersection R n f I).toScheme).obj
        ((omega (complementToBase R n f) q).restrict (complementIntersection R n f I).ι)) r) := by
  let U := complementIntersection R n f I
  let A := CommRingCat.of (StandardComplementIntersectionRing R n f hf I)
  let M := omega (complementToBase R n f) q
  let e := complementIntersectionIso R n f hf hd I
  let F := (moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)
  let G :=
    (moduleSheafToAbelian (Spec A)).obj (M.restrict (complementAffineInclusion R n f hf hd I))
  let e0 : G ≅ (TopCat.Sheaf.pushforward AddCommGrpCat e.hom.base).obj F :=
    (moduleSheafToAbelian (Spec A)).mapIso
      ((Scheme.Modules.restrictFunctorCongr
        (complementIntersectionIso_inv_ι R n f hf hd I).symm).app M ≪≫
          (Scheme.Modules.restrictFunctorComp e.inv U.ι).app M) ≪≫
        moduleSheafIsoRestrictPushforward e (M.restrict U.ι)
  have hv :=
    affine_tilde_acyclic.{0,0} A (Forms R (StandardComplementIntersectionRing R n f hf I) q) r hr
  let e3 := sheafHCongr.{0,0} (T := TopCat.of (Spec A))
    ((moduleSheafToAbelian (Spec A)).mapIso (complementIntersectionTildeIso R n f hf hd I q)) r
  rcases e3 with ⟨e3, _⟩
  let e2 := sheafHCongr.{0,0} (T := TopCat.of (Spec A)) e0.symm r
  rcases e2 with ⟨e2, _⟩
  obtain ⟨e1, _⟩ := sheafHCohomologyIso.{0,0} (Scheme.forgetToTop.mapIso e) F r
  constructor
  intro x y
  apply e1.injective
  apply e2.injective
  apply e3.injective
  exact hv.allEq _ _

include hf hd in
theorem complementIntersection_acyclic (I : StandardIntersectionIndex n)
    (q r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (complementIntersection R n f I))
      (((complementIntersection R n f I).sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q))) r) := by
  let U := complementIntersection R n f I
  let M := omega (complementToBase R n f) q
  let e := (godementSheafHComparison (R := R) (T := TopCat.of U)
    ((U.sheafRestrict (C := ModuleCat R)).obj
      ((baseLinear (complementToBase R n f)).obj M)) r).trans
      (sheafHCongr (moduleSheafOpenRestrictIso U M).symm r)
  have hv := complementIntersection_ext_acyclic R n f hf hd I q r hr
  rcases e with ⟨e, _⟩
  exact ⟨fun x y => e.injective (hv.allEq _ _)⟩



set_option backward.isDefEq.respectTransparency true in
theorem complementChartSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)).obj.map
        (homOfLE (omegaChartRange_le (complementAffineInclusion R n f hf hd I)
          (complementAffineInclusion R n f hf hd J) _
          (complementAffineInclusion_restrict R n f hf hd h))).op)
        ((omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd I)
          (complementAffineInclusion_toBase R n f hf hd I) q).symm w) =
      (omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd J)
        (complementAffineInclusion_toBase R n f hf hd J) q).symm
        (formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
          (StandardComplementIntersectionRing R n f hf J)
          (standardComplementIntersectionMap R n f hf h) q w) := by
  have result :=
    affineChartInverseRestriction R _ _ (complementToBase R n f)
      (complementAffineInclusion R n f hf hd I) (complementAffineInclusion R n f hf hd J)
      (complementAffineInclusion_toBase R n f hf hd I)
      (complementAffineInclusion_toBase R n f hf hd J)
      (standardComplementIntersectionMap R n f hf h)
      (complementAffineInclusion_restrict R n f hf hd h) q w
  exact result

theorem complementChartSections_inv_generalDifferential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (omegaDifferential (complementToBase R n f) q).hom.app
        (op (complementAffineInclusion R n f hf hd I).opensRange)
        ((omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd I)
          (complementAffineInclusion_toBase R n f hf hd I) q).toModuleIso.inv w) =
      (omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd I)
        (complementAffineInclusion_toBase R n f hf hd I) (q + 1)).toModuleIso.inv
        (ModuleCat.ofHom
          (generalExteriorDerivative R (StandardComplementIntersectionRing R n f hf I) q) w) := by
  have result :=
    affineChartInverseDifferential R _ (complementToBase R n f)
      (complementAffineInclusion R n f hf hd I)
      (complementAffineInclusion_toBase R n f hf hd I) q w
  exact result

theorem complementChartSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (omegaDifferential (complementToBase R n f) q).hom.app
        (op (complementAffineInclusion R n f hf hd I).opensRange)
        ((complementChartSections R n f hf hd I q).symm w) =
      (complementChartSections R n f hf hd I (q + 1)).symm
        (exteriorDerivative R (StandardComplementIntersectionRing R n f hf I)
          (standardComplementIntersectionPolynomial R n f hf I) q w) := by
  simpa only [complementChartSections, LinearEquiv.toModuleIso_inv, ModuleCat.ofHom,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_coe,
    generalExteriorDerivative_eq_exteriorDerivative R
      (StandardComplementIntersectionRing R n f hf I)
      (standardComplementIntersectionPolynomial R n f hf I) q] using
    complementChartSections_inv_generalDifferential R n f hf hd I q w

def complementOrderedTransport (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) I ≃ₗ[R]
        SecR (complementToBase R n f) (omega (complementToBase R n f) q)
          (complementAffineInclusion R n f hf hd I).opensRange :=
  ((((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)).obj.mapIso
    (eqToIso (complementAffineInclusion_range R n f hf hd I)).op).toLinearEquiv)

def complementOrderedSections (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) I ≃ₗ[R]
        Forms R (StandardComplementIntersectionRing R n f hf I) q :=
  (complementOrderedTransport R n f hf hd I q).trans (complementChartSections R n f hf hd I q)

theorem complementOrderedSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (ConcreteCategory.hom
          (((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f)
            q)).obj.map
            (homOfLE (OrderedSections.inter_le (complementOrderedCover R n f) h)).op))
        ((((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f)
          q)).obj.mapIso
                (eqToIso (complementAffineInclusion_range R n f hf hd
                  I)).op).toLinearEquiv.symm
          ((complementChartSections R n f hf hd I q).symm w)) =
      (complementOrderedTransport R n f hf hd J q).symm
        ((omegaChartSections (complementToBase R n f) (complementAffineInclusion R n f hf hd
          J)
              (complementAffineInclusion_toBase R n f hf hd J) q).symm
          ((formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
            (StandardComplementIntersectionRing R n f hf J)
              (standardComplementIntersectionMap R n f hf h) q)
            w)) :=
  let F := ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)).obj
  (projectiveSectionTransportInverseRestriction R F
    (complementAffineInclusion_range R n f hf hd I)
    (complementAffineInclusion_range R n f hf hd J)
    (omegaChartRange_le (complementAffineInclusion R n f hf hd I)
      (complementAffineInclusion R n f hf hd J) _
        (complementAffineInclusion_restrict R n f hf hd h))
    (OrderedSections.inter_le (complementOrderedCover R n f) h)
    ((complementChartSections R n f hf hd I q).symm w)).trans
      (congrArg (complementOrderedTransport R n f hf hd J q).symm
        (complementChartSections_inv_restrict R n f hf hd h q w))

set_option backward.isDefEq.respectTransparency true in
def complementRowComponents (q a : Nat) :=
  (LinearEquiv.piCongrRight (R := R)
    (fun J : FiniteOrderedCech.Index (Fin (n + 1)) a =>
      complementOrderedSections R n f hf hd J.val q)).symm

set_option backward.isDefEq.respectTransparency false in
theorem complementRowComponents_delta (q a : Nat) (x : IntegralStandardCechForms R n f hf a q) :
    OrderedSections.delta (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) a
        (complementRowComponents R n f hf hd q a x) =
      complementRowComponents R n f hf hd q (a + 1) (integralStandardCechDelta R n f hf a q x) := by
  exact LinearMap.congr_fun
    (FiniteOrderedCech.delta_map R
      (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
      (fun h => integralStandardCechRestriction R n f hf q h)
      (OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)))
      (OrderedSections.restrict (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)))
      (fun I => (complementOrderedTransport R n f hf hd I q).symm.toLinearMap.comp
        (complementChartSections R n f hf hd I q).symm.toLinearMap)
      (fun h w => by
        simpa only [complementOrderedTransport, complementChartSections,
          integralStandardCechRestriction, OrderedSections.restrict, LinearMap.comp_apply,
          LinearEquiv.coe_coe, OrderedSections.coefficients, sections,
          complementOrderedCover, ModuleCat.Hom.hom] using
            complementOrderedSections_inv_restrict R n f hf hd h q w) a) x


include hf hd in
theorem complementDeRham_acyclic :
    AcyclicOn (complementOrderedCover R n f) (deRham (complementToBase R n f)) := by
  intro q a J r hr
  exact complementIntersection_acyclic R n f hf hd J.val q r hr

def complementCechDeRhamComparison (m : Nat) :
    (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).homology m ≅
      HdR (complementToBase R n f) m :=
  cechComparison (complementOrderedCover R n f) (deRham (complementToBase R n f))
    (complementDeRham_acyclic R n f hf hd) m

private def complementTotalTermMap (a q m : Nat) (h : a + q = m) :
    ModuleCat.of R (IntegralStandardCechForms R n f hf a q) ⟶
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
  (complementRowComponents R n f hf hd q a).toModuleIso.hom ≫
    cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h

private def complementTotalForward (a q m : Nat) (h : a + q = m) :
    IntegralStandardCechTotalForms R n f hf a q →ₗ[R]
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
  (Nat.rec
    (motive := fun q => (a m : Nat) → a + q = m →
      IntegralStandardCechTotalForms R n f hf a q →ₗ[R]
        (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m)
    (fun (a m : Nat) (h : a + 0 = m) => (complementTotalTermMap R n f hf hd a 0 m h).hom)
    (fun q ih (a m : Nat) (h : a + (q + 1) = m) =>
      (complementTotalTermMap R n f hf hd a (q + 1) m h).hom.comp (LinearMap.fst R _ _) +
        (ih (a + 1) m (by omega)).comp (LinearMap.snd R _ _))
    q) a m h

private def complementAlgebraicInject (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a) :
    IntegralStandardCechForms R n f hf a q →ₗ[R] IntegralStandardCechTotalForms R n f hf s t :=
  (Nat.rec
    (motive := fun t => (s a q : Nat) → a + q = s + t → s ≤ a →
      IntegralStandardCechForms R n f hf a q →ₗ[R] IntegralStandardCechTotalForms R n f hf s t)
    (fun (s a q : Nat) (h : a + q = s + 0) (ha : s ≤ a) => by
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      exact LinearMap.id)
    (fun t ih (s a q : Nat) (h : a + q = s + (t + 1)) (ha : s ≤ a) => by
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        exact integralStandardCechTotalHead R n f hf s (t + 1)
      · exact LinearMap.prod 0 (ih (s + 1) a q (by omega) (by omega)))
    t) s a q h ha

private def complementTotalBackwardAt (s t m : Nat) (h : s + t = m) :
    (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m ⟶
      ModuleCat.of R (IntegralStandardCechTotalForms R n f hf s t) :=
  (cechBicomplex (complementOrderedCover R n f) (deRham (complementToBase R n f))).totalDesc
    (fun a q h' => if ha : s ≤ a then
      (complementRowComponents R n f hf hd q a).toModuleIso.inv ≫
        ModuleCat.ofHom (complementAlgebraicInject R n f hf s t a q (by
          have hp : a + q = m := by simpa using h'
          omega) ha)
    else 0)

private theorem complementAlgebraicInject_head (s t : Nat)
    (x : IntegralStandardCechForms R n f hf s t) :
    complementAlgebraicInject R n f hf s t s t rfl le_rfl x =
      integralStandardCechTotalHead R n f hf s t x := by
  cases t <;> simp [complementAlgebraicInject, integralStandardCechTotalHead]

private theorem complementAlgebraicInject_tail (s t a q : Nat)
    (h : a + q = s + (t + 1)) (ha : s ≤ a) (hs : s < a)
    (x : IntegralStandardCechForms R n f hf a q) :
    complementAlgebraicInject R n f hf s (t + 1) a q h ha x =
      (0, complementAlgebraicInject R n f hf (s + 1) t a q (by omega) (by omega) x) := by
  simp [complementAlgebraicInject, show a ≠ s by omega]; rfl

private theorem complementTotalForward_head (a q m : Nat) (h : a + q = m)
    (x : IntegralStandardCechForms R n f hf a q) :
    complementTotalForward R n f hf hd a q m h (integralStandardCechTotalHead R n f hf a q x) =
      complementTotalTermMap R n f hf hd a q m h x := by
  cases q with
  | zero => rfl
  | succ q =>
      change complementTotalTermMap R n f hf hd a (q + 1) m h x +
        complementTotalForward R n f hf hd (a + 1) q m (by omega) 0 = _
      rw [map_zero, add_zero]

private theorem complementTotalForward_tail (a q m : Nat) (h : a + (q + 1) = m)
    (x : IntegralStandardCechTotalForms R n f hf (a + 1) q) :
    complementTotalForward R n f hf hd a (q + 1) m h (0, x) =
      complementTotalForward R n f hf hd (a + 1) q m (by omega) x := by
  change complementTotalTermMap R n f hf hd a (q + 1) m h 0 +
    complementTotalForward R n f hf hd (a + 1) q m (by omega) x = _
  rw [map_zero, zero_add]

set_option backward.isDefEq.respectTransparency true in
private theorem complementTotalTermMap_backward (s t m : Nat) (h : s + t = m)
    (a q : Nat) (hq : a + q = m) (ha : s ≤ a) :
    complementTotalTermMap R n f hf hd a q m hq ≫ complementTotalBackwardAt R n f hf hd s t m h =
      ModuleCat.ofHom (complementAlgebraicInject R n f hf s t a q (by omega) ha) := by
  dsimp only [complementTotalTermMap, complementTotalBackwardAt, cechInject]
  erw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  simp only [dite_eq_left ha]
  exact (complementRowComponents R n f hf hd q a).toModuleIso.hom_inv_id_assoc _

private theorem complementTotalTermMap_backward_apply (s t m : Nat) (h : s + t = m)
    (a q : Nat) (hq : a + q = m) (ha : s ≤ a)
    (x : IntegralStandardCechForms R n f hf a q) :
    complementTotalBackwardAt R n f hf hd s t m h (complementTotalTermMap R n f hf hd a q m hq x) =
      complementAlgebraicInject R n f hf s t a q (by omega) ha x := by
  have hh := congrArg
    (fun k : ModuleCat.of R (IntegralStandardCechForms R n f hf a q) ⟶
        ModuleCat.of R (IntegralStandardCechTotalForms R n f hf s t) => k.hom x)
    (complementTotalTermMap_backward R n f hf hd s t m h a q hq ha)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] using hh


private theorem complementTotalForward_inject (s t a q m : Nat)
    (h : a + q = s + t) (ha : s ≤ a) (hm : s + t = m)
    (x : IntegralStandardCechForms R n f hf a q) :
    complementTotalForward R n f hf hd s t m hm
      (complementAlgebraicInject R n f hf s t a q h ha x) =
      complementTotalTermMap R n f hf hd a q m (by omega) x := by
  induction t generalizing s a q with
  | zero =>
      have h₁ : a = s := by omega
      have h₂ : q = 0 := by omega
      subst a q
      rfl
  | succ t ih =>
      by_cases hs : a = s
      · subst a
        have hq : q = t + 1 := by omega
        subst q
        rw [complementAlgebraicInject_head, complementTotalForward_head]
      · have hsa : s < a := by omega
        rw [complementAlgebraicInject_tail R n f hf s t a q h ha hsa,
          complementTotalForward_tail]
        exact ih (s + 1) a q (by omega) (by omega) (by omega) x

private theorem complementTotalForward_zero (a m : Nat) (h : a + 0 = m)
    (x : IntegralStandardCechForms R n f hf a 0) :
    complementTotalForward R n f hf hd a 0 m h x =
      complementTotalTermMap R n f hf hd a 0 m h x := rfl

private theorem complementTotalForward_succ (a q m : Nat) (h : a + (q + 1) = m)
    (x : IntegralStandardCechTotalForms R n f hf a (q + 1)) :
    complementTotalForward R n f hf hd a (q + 1) m h x =
      complementTotalTermMap R n f hf hd a (q + 1) m h x.1 +
        complementTotalForward R n f hf hd (a + 1) q m (by omega) x.2 := rfl

private theorem complementTotalBackwardAt_forward_tail (s t m : Nat)
    (h : s + (t + 1) = m) (a q : Nat) (hq : a + q = m) (hs : s < a)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    complementTotalBackwardAt R n f hf hd s (t + 1) m h
        (complementTotalForward R n f hf hd a q m hq x) =
      (0, complementTotalBackwardAt R n f hf hd (s + 1) t m (by omega)
        (complementTotalForward R n f hf hd a q m hq x)) := by
  induction q generalizing a with
  | zero =>
      change IntegralStandardCechForms R n f hf a 0 at x
      rw [complementTotalForward_zero,
        complementTotalTermMap_backward_apply R n f hf hd s (t + 1) m h a 0 hq (by omega),
        complementTotalTermMap_backward_apply R n f hf hd (s + 1) t m (by omega) a 0 hq (by omega),
        complementAlgebraicInject_tail R n f hf s t a 0 (by omega) (by omega) hs]
  | succ q ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [complementTotalForward_succ, map_add, map_add,
        complementTotalTermMap_backward_apply R n f hf hd s (t + 1) m h a (q + 1) hq (by omega),
        complementTotalTermMap_backward_apply R n f hf hd (s + 1) t m (by omega) a (q + 1)
          hq (by omega),
        complementAlgebraicInject_tail R n f hf s t a (q + 1) (by omega) (by omega) hs,
        ih (a + 1) (by omega) (by omega) x₂]
      apply Prod.ext
      · exact zero_add _
      · rfl

private theorem complementTotalBackwardAt_forward (s t m : Nat) (h : s + t = m)
    (x : IntegralStandardCechTotalForms R n f hf s t) :
    complementTotalBackwardAt R n f hf hd s t m h
      (complementTotalForward R n f hf hd s t m h x) = x := by
  induction t generalizing s m with
  | zero =>
      change IntegralStandardCechForms R n f hf s 0 at x
      rw [complementTotalForward_zero,
        complementTotalTermMap_backward_apply R n f hf hd s 0 m h s 0 h le_rfl]
      exact complementAlgebraicInject_head R n f hf s 0 x
  | succ t ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [complementTotalForward_succ, map_add,
        complementTotalTermMap_backward_apply R n f hf hd s (t + 1) m h s (t + 1) h le_rfl,
        complementAlgebraicInject_head,
        complementTotalBackwardAt_forward_tail R n f hf hd s t m h (s + 1) t (by omega)
          (by omega) x₂,
        ih (s + 1) m (by omega) x₂, integralStandardCechTotalHead_succ]
      apply Prod.ext
      · exact add_zero _
      · exact zero_add _

set_option backward.isDefEq.respectTransparency true in
private theorem complementTotalTermMap_inverse_apply (a q m : Nat) (h : a + q = m)
    (w : OrderedSections.cochains (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) a) :
    complementTotalTermMap R n f hf hd a q m h
        ((complementRowComponents R n f hf hd q a).toModuleIso.inv w) =
      cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h w :=
  congrArg (cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h)
    (ModuleCat.hom_inv_apply (complementRowComponents R n f hf hd q a).toModuleIso w)

set_option backward.isDefEq.respectTransparency true in
private theorem complementTotalForward_backward_term (a q m : Nat) (h : a + q = m)
    (w : OrderedSections.cochains (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) a) :
    complementTotalForward R n f hf hd 0 m m (by omega)
      (complementTotalBackwardAt R n f hf hd 0 m m (by omega)
        (cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h w)) =
      cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h w := by
  let x := (complementRowComponents R n f hf hd q a).toModuleIso.inv w
  have hw := complementTotalTermMap_inverse_apply R n f hf hd a q m h w
  exact (congrArg (fun z : (cech (complementOrderedCover R n f)
      (deRham (complementToBase R n f))).X m =>
        complementTotalForward R n f hf hd 0 m m (by omega)
          (complementTotalBackwardAt R n f hf hd 0 m m (by omega) z)) hw.symm).trans
    ((congrArg (complementTotalForward R n f hf hd 0 m m (by omega))
      (complementTotalTermMap_backward_apply R n f hf hd 0 m m (by omega) a q h (by omega) x)).trans
        ((complementTotalForward_inject R n f hf hd 0 m a q m
          (by omega) (by omega) (by omega) x).trans hw))

private theorem complementTotalForward_backward (m : Nat) :
    complementTotalBackwardAt R n f hf hd 0 m m (by omega) ≫
        ModuleCat.ofHom (complementTotalForward R n f hf hd 0 m m (by omega)) = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact complementTotalForward_backward_term R n f hf hd a q m (by simpa using h) w

private theorem complementTotalForward_backward_apply (m : Nat)
    (y : (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m) :
    complementTotalForward R n f hf hd 0 m m (by omega)
      (complementTotalBackwardAt R n f hf hd 0 m m (by omega) y) = y := by
  have hh := congrArg
    (fun k : (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m ⟶
        (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m => k.hom y)
    (complementTotalForward_backward R n f hf hd m)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_id, LinearMap.id_apply] using hh

private def complementTotalComponents (m : Nat) :
    IntegralStandardCechTotalForms R n f hf 0 m ≃ₗ[R]
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m where
  toFun := complementTotalForward R n f hf hd 0 m m (by omega)
  invFun := complementTotalBackwardAt R n f hf hd 0 m m (by omega)
  left_inv := complementTotalBackwardAt_forward R n f hf hd 0 m m (by omega)
  right_inv := complementTotalForward_backward_apply R n f hf hd m
  map_add' := (complementTotalForward R n f hf hd 0 m m (by omega)).map_add
  map_smul' := (complementTotalForward R n f hf hd 0 m m (by omega)).map_smul

private theorem complementOrderedSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (ConcreteCategory.hom
          ((omegaDifferential (complementToBase R n f) q).hom.app (op ((I.val).inf
            (complementOrderedCover R n f).opens))))
        ((((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f)
          q)).obj.mapIso
                (eqToIso (complementAffineInclusion_range R n f hf hd
                  I)).op).toLinearEquiv.symm
          ((complementChartSections R n f hf hd I q).symm w)) =
      (complementOrderedTransport R n f hf hd I (q + 1)).symm
        ((complementChartSections R n f hf hd I (q + 1)).symm
          ((exteriorDerivative R (StandardComplementIntersectionRing R n f hf I)
              (standardComplementIntersectionPolynomial R n f hf I) q)
            w)) :=
  let F := ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)).obj
  let G := ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) (q + 1))).obj
  let hI := complementAffineInclusion_range R n f hf hd I
  (projectiveSectionTransportInverseMap R F G (omegaDifferential (complementToBase R n f) q).hom hI
    ((complementChartSections R n f hf hd I q).symm w)).trans
      (congrArg (complementOrderedTransport R n f hf hd I (q + 1)).symm
        (complementChartSections_inv_differential R n f hf hd I q w))

private theorem complementOrderedSections_inv_apply (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (complementOrderedSections R n f hf hd I q).symm w =
      (complementOrderedTransport R n f hf hd I q).symm
      ((complementChartSections R n f hf hd I q).symm w) := rfl

private theorem complementRowComponents_apply (q a : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (J : FiniteOrderedCech.Index (Fin (n + 1)) a) :
    complementRowComponents R n f hf hd q a x J =
      (complementOrderedSections R n f hf hd J.val q).symm (x J) := rfl

private theorem complementRowComponents_differential (q a : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    OrderedSections.map (R := R) (complementOrderedCover R n f)
        (omegaDifferential (complementToBase R n f) q) a
        (complementRowComponents R n f hf hd q a x) =
      complementRowComponents R n f hf hd (q + 1) a
        (integralStandardCechExteriorDerivative R n f hf a q x) := by
  funext J
  let d := (omegaDifferential (complementToBase R n f) q).hom.app
    (op (inter (complementOrderedCover R n f) J))
  exact (OrderedSections.map_apply (complementOrderedCover R n f)
      (omegaDifferential (complementToBase R n f) q) a
      (complementRowComponents R n f hf hd q a x) J).trans
    ((congrArg d (complementRowComponents_apply R n f hf hd q a x J)).trans
      ((congrArg d (complementOrderedSections_inv_apply R n f hf hd J.val q (x J))).trans
        ((complementOrderedSections_inv_differential R n f hf hd J.val q (x J)).trans
          ((complementOrderedSections_inv_apply R n f hf hd J.val (q + 1)
              (exteriorDerivative R (StandardComplementIntersectionRing R n f hf J.val)
                (standardComplementIntersectionPolynomial R n f hf J.val) q (x J))).symm.trans
            ((congrArg (complementOrderedSections R n f hf hd J.val (q + 1)).symm
                (integralStandardCechExteriorDerivative_apply R n f hf a q x J)).symm.trans
              (complementRowComponents_apply R n f hf hd (q + 1) a
                (integralStandardCechExteriorDerivative R n f hf a q x) J).symm)))))

private theorem complementTotalTermMap_apply (a q m : Nat) (h : a + q = m)
    (x : IntegralStandardCechForms R n f hf a q) :
    complementTotalTermMap R n f hf hd a q m h x =
      cechInject (complementOrderedCover R n f) (deRham (complementToBase R n f)) a q m h
        (complementRowComponents R n f hf hd q a x) := rfl

private theorem complementRowComponents_deRhamDifferential (q a : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    OrderedSections.map (R := R) (complementOrderedCover R n f)
        ((deRham (complementToBase R n f)).d q (q + 1)) a
        (complementRowComponents R n f hf hd q a x) =
      complementRowComponents R n f hf hd (q + 1) a
        (integralStandardCechExteriorDerivative R n f hf a q x) := by
  have hdiff := congrArg
    (fun k : (baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q) ⟶
        (baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) (q + 1)) =>
      OrderedSections.map (R := R) (complementOrderedCover R n f) k a)
    (deRham_d (complementToBase R n f) q)
  have hh := congrArg
    (fun k : ModuleCat.of R (OrderedSections.cochains (R := R) (complementOrderedCover R n f)
          ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q)) a) ⟶
        ModuleCat.of R (OrderedSections.cochains (R := R) (complementOrderedCover R n f)
          ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) (q + 1))) a) =>
      k.hom (complementRowComponents R n f hf hd q a x)) hdiff
  exact hh.trans (complementRowComponents_differential R n f hf hd q a x)

private theorem complementTotalTermMap_differential (a q m : Nat) (h : a + q = m)
    (x : IntegralStandardCechForms R n f hf a q) :
    (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).d m (m + 1)
        (complementTotalTermMap R n f hf hd a q m h x) =
      complementTotalTermMap R n f hf hd (a + 1) q (m + 1) (by omega)
          (integralStandardCechDelta R n f hf a q x) +
        (-1 : R) ^ a • complementTotalTermMap R n f hf hd a (q + 1) (m + 1) (by omega)
          (integralStandardCechExteriorDerivative R n f hf a q x) := by
  let U := complementOrderedCover R n f
  let K := deRham (complementToBase R n f)
  exact (congrArg ((cech U K).d m (m + 1))
      (complementTotalTermMap_apply R n f hf hd a q m h x)).trans
    ((projectiveCechInjectDifferential R U K a q m h
      (complementRowComponents R n f hf hd q a x)).trans
      (congrArg₂ (fun u v : (cech U K).X (m + 1) => u + v)
        ((congrArg (cechInject U K (a + 1) q (m + 1) (by omega))
            (complementRowComponents_delta R n f hf hd q a x)).trans
          (complementTotalTermMap_apply R n f hf hd (a + 1) q (m + 1) (by omega)
            (integralStandardCechDelta R n f hf a q x)).symm)
        (congrArg (fun z : (cech U K).X (m + 1) => (-1 : R) ^ a • z)
          ((congrArg (cechInject U K a (q + 1) (m + 1) (by omega))
              (complementRowComponents_deRhamDifferential R n f hf hd q a x)).trans
            (complementTotalTermMap_apply R n f hf hd a (q + 1) (m + 1) (by omega)
              (integralStandardCechExteriorDerivative R n f hf a q x)).symm))))

private theorem complementTotalForward_differential (a q m : Nat) (h : a + q = m)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    complementTotalForward R n f hf hd a (q + 1) (m + 1) (by omega)
        (integralStandardCechTotalDifferential R n f hf a q x) =
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).d m (m + 1)
        (complementTotalForward R n f hf hd a q m h x) := by
  induction q generalizing a m with
  | zero =>
      change IntegralStandardCechForms R n f hf a 0 at x
      rw [integralStandardCechTotalDifferential_zero, complementTotalForward_succ,
        complementTotalForward_zero R n f hf hd (a + 1) (m + 1) (by omega),
        complementTotalForward_zero R n f hf hd a m h, map_smul,
        complementTotalTermMap_differential R n f hf hd a 0 m h x]
      exact add_comm _ _
  | succ q ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [integralStandardCechTotalDifferential_succ,
        complementTotalForward_succ R n f hf hd a (q + 1) (m + 1) (by omega), map_add,
        complementTotalForward_head R n f hf hd (a + 1) (q + 1) (m + 1) (by omega),
        ih (a + 1) m (by omega) x₂,
        complementTotalForward_succ R n f hf hd a q m h, map_add,
        complementTotalTermMap_differential R n f hf hd a (q + 1) m h x₁, map_smul]
      abel

/-- The recursive algebraic diagonal maps to the actual Cech total through its bidegrees.
The inverse uses the Cech coproduct property.
The differential is alternating restriction plus `(-1)^a d` in Cech degree `a`. -/
def complementDeRhamCechIso :
    integralStandardCechTotalComplex R n f hf 0 ≅
      cech (complementOrderedCover R n f) (deRham (complementToBase R n f)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (complementTotalComponents R n f hf hd m).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [integralStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      ext x
      change IntegralStandardCechTotalForms R n f hf 0 a at x
      change (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).d a (a + 1)
          (complementTotalForward R n f hf hd 0 a a (by omega) x) =
        complementTotalForward R n f hf hd 0 (a + 1) (a + 1) (by omega)
          (integralStandardCechTotalDifferential R n f hf 0 a x)
      exact (complementTotalForward_differential R n f hf hd 0 a a (by omega) x).symm)


def complementDeRhamComparison (m : Nat) :
    (integralStandardCechTotalComplex R n f hf 0).homology m ≅
      HdR (complementToBase R n f) m :=
  HomologicalComplex.homologyMapIso (complementDeRhamCechIso R n f hf hd) m ≪≫
    complementCechDeRhamComparison R n f hf hd m

end Complement

end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
variable {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens)
private def openBaseLinearIso (M : X.Modules) :
    (V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pX).obj M) ≅
      (baseLinear (V.ι ≫ pX)).obj (M.restrict V.ι) := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U =>
    (baseLinearRestrictSections pX V.ι M U.unop).toModuleIso) ?_)
  intros
  rfl
private def openFormsIso (q : Nat) :
    (V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pX).obj (omega pX q)) ≅
      (baseLinear (V.ι ≫ pX)).obj (omega (V.ι ≫ pX) q) :=
  openBaseLinearIso pX V (omega pX q) ≪≫
    (baseLinear (V.ι ≫ pX)).mapIso (omegaRestrictIso pX V.ι q)

private theorem moduleOpenAdjoint {Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (phi : M.restrict j ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ phi) =
    (Scheme.Modules.restrictAdjunction j).homEquiv _ _ phi := by
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
  rw [← Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction j) (Scheme.Modules.pullbackPushforwardAdjunction j) M]
  simp only [Functor.map_comp, ← Category.assoc]
  rw [Category.assoc, ← Functor.map_comp]
  simp only [Scheme.Modules.restrictFunctorIsoPullback]
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]

private theorem openForms_factor (q : Nat) :
    (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q =
      CechOpenResolution.restrictionUnit V ((baseLinear pX).obj (omega pX q)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) V.ι.base).map (openFormsIso pX V q).hom := by
  rw [deRhamPullbackComplex_open_f]
  simp only [eqToHom_refl, Category.comp_id]
  rw [moduleOpenAdjoint]
  apply Sheaf.hom_ext
  ext U z
  rfl


private theorem openRestricted_hom_ext (M : RSheaf R (TopCat.of X))
    {N : RSheaf R (TopCat.of V)}
    {f g : (V.sheafRestrict (C := ModuleCat R)).obj M ⟶ N}
    (h : CechOpenResolution.restrictionUnit V M ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) V.ι.base).map f =
      CechOpenResolution.restrictionUnit V M ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) V.ι.base).map g) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  cases U using Opposite.rec with | op U => ?_
  let A := V.isOpenEmbedding.functor.obj U
  have hA : A ≤ V := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have := CechOpenResolution.restrictionUnit_isIso V M A hA
  have hh := congrArg (fun k : M ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) V.ι.base).obj N => k.hom.app (op A)) h
  change (CechOpenResolution.restrictionUnit V M).hom.app (op A) ≫
      f.hom.app (op ((TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj A)) =
    (CechOpenResolution.restrictionUnit V M).hom.app (op A) ≫
      g.hom.app (op ((TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj A)) at hh
  have hi := (cancel_epi ((CechOpenResolution.restrictionUnit V M).hom.app (op A))).mp hh
  have he : (TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj A = U := by
    exact TopologicalSpace.Opens.map_functor_eq U
  exact he ▸ hi

set_option backward.isDefEq.respectTransparency true in
private theorem openForms_chain (q : Nat) :
    (openFormsIso pX V q).hom ≫ (deRham (V.ι ≫ pX)).d q (q + 1) =
      (V.sheafRestrict (C := ModuleCat R)).map ((deRham pX).d q (q + 1)) ≫
        (openFormsIso pX V (q + 1)).hom := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) V.ι.base
  let F := (V.sheafRestrict (C := ModuleCat R))
  have hq := openForms_factor pX V q
  have hs := openForms_factor pX V (q + 1)
  have hn := CechOpenResolution.restrictionUnit_naturality V ((deRham pX).d q (q+1))
  have hc : (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q ≫
      P.map ((deRham (V.ι ≫ pX)).d q (q+1)) =
      (deRham pX).d q (q+1) ≫
        (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f (q+1) :=
    (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).comm q (q+1)
  apply openRestricted_hom_ext V ((deRham pX).X q)
  change CechOpenResolution.restrictionUnit V ((deRham pX).X q) ≫
      P.map ((openFormsIso pX V q).hom ≫ (deRham (V.ι ≫ pX)).d q (q+1)) =
    CechOpenResolution.restrictionUnit V ((deRham pX).X q) ≫
      P.map (F.map ((deRham pX).d q (q+1)) ≫ (openFormsIso pX V (q+1)).hom)
  have e1 := congrArg
    (fun z => CechOpenResolution.restrictionUnit V ((deRham pX).X q) ≫ z)
    (P.map_comp (openFormsIso pX V q).hom ((deRham (V.ι ≫ pX)).d q (q+1)))
  have e2 := congrArg
    (fun z => z ≫ P.map ((deRham (V.ι ≫ pX)).d q (q+1))) hq.symm
  have e3 := congrArg (fun z => (deRham pX).d q (q+1) ≫ z) hs
  have e4 := congrArg (fun z => z ≫ P.map (openFormsIso pX V (q+1)).hom) hn
  have e5 := congrArg
    (fun z => CechOpenResolution.restrictionUnit V ((deRham pX).X q) ≫ z)
    (P.map_comp (F.map ((deRham pX).d q (q+1))) (openFormsIso pX V (q+1)).hom).symm
  exact e1.trans ((Category.assoc _ _ _).symm.trans
    (e2.trans (hc.trans (e3.trans ((Category.assoc _ _ _).symm.trans
      (e4.trans ((Category.assoc _ _ _).trans e5)))))))

def openDeRhamIso : restrictComplex V (deRham pX) ≅ deRham (V.ι ≫ pX) :=
  HomologicalComplex.Hom.isoOfComponents (fun q => openFormsIso pX V q)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      exact openForms_chain pX V a)

private theorem openDeRham_factor :
    deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX) =
      restrictionUnitComplex V (deRham pX) ≫
        (rSheafComplexPushforward R V.ι.base).map (openDeRhamIso pX V).hom := by
  apply HomologicalComplex.hom_ext
  intro q
  exact openForms_factor pX V q


private def intrinsicSheafHIso {T : TopCat.{0}} {M N : RSheaf R T}
    (e : M ≅ N) (r : Nat) : SheafH M r ≅ SheafH N r :=
  HomologicalComplex.homologyMapIso ((RGammaFunctor R T).mapIso
    ((CochainComplex.single₀ _).mapIso e)) r

variable {I : Type} [Fintype I] [LinearOrder I]

set_option backward.isDefEq.respectTransparency true in
private theorem openDeRham_acyclic (U : FinOpenCover (TopCat.of X) I)
    (hV : AcyclicOn (U.restrict V) (deRham (V.ι ≫ pX))) :
    AcyclicOn (U.restrict V) (restrictComplex V (deRham pX)) := by
  intro q a J r hr
  let W := inter (U.restrict V) J
  let e := (W.sheafRestrict (C := ModuleCat R)).mapIso (openFormsIso pX V q)
  let h := intrinsicSheafHIso e r
  have hv := hV q a J r hr
  exact ⟨fun x y => h.toLinearEquiv.injective (hv.allEq _ _)⟩

def openCechDeRhamMap (U : FinOpenCover (TopCat.of X) I) :
    cech U (deRham pX) ⟶ cech (U.restrict V) (deRham (V.ι ≫ pX)) :=
  cechRestrict U V (deRham pX) ≫ cechMap (U.restrict V) (openDeRhamIso pX V).hom


private theorem openHyperHPullback (m : Nat) :
    hyperHPullback V.ι.base (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)) m =
      (HomologicalComplex.homologyMap ((RGammaFunctor R (TopCat.of V)).map
        (openDeRhamIso pX V).hom) m).hom.comp
          (hyperHPullback V.ι.base (restrictionUnitComplex V (deRham pX)) m) := by
  have hf := congrArg (fun z => hyperHPullback V.ι.base z m) (openDeRham_factor pX V)
  exact hf.trans (hyperHPullback_postcomp V.ι.base
    (restrictionUnitComplex V (deRham pX)) (openDeRhamIso pX V).hom m)

private theorem cechComparison_restrict_postcomp
    {T : TopCat.{0}} (U : FinOpenCover T I) (V : TopologicalSpace.Opens T)
    (K : RSheafComplex R T) (L : RSheafComplex R (TopCat.of V))
    (e : restrictComplex V K ⟶ L) (hK : AcyclicOn U K)
    (hR : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hL : AcyclicOn (U.restrict V) L) (m : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K ≫ cechMap (U.restrict V) e) m ≫
        (cechComparison (U.restrict V) L hL m).hom =
      (cechComparison U K hK m).hom ≫ ModuleCat.ofHom
        (hyperHPullback (CechOpenResolution.inclusion V)
          (restrictionUnitComplex V K ≫ (rSheafComplexPushforward R _).map e) m) := by
  have hn := cechComparison_naturality (U.restrict V) e hR hL m
  have hr := cechComparison_restrict U V K hK hR m
  have hp := hyperHPullback_postcomp (CechOpenResolution.inclusion V)
    (restrictionUnitComplex V K) e m
  rw [HomologicalComplex.homologyMap_comp, Category.assoc, hn, ← Category.assoc, hr, Category.assoc]
  congr 1
  exact (congrArg ModuleCat.ofHom hp).symm

theorem openCechDeRhamComparison (U : FinOpenCover (TopCat.of X) I)
    (hK : AcyclicOn U (deRham pX))
    (hV : AcyclicOn (U.restrict V) (deRham (V.ι ≫ pX))) (m : Nat) :
    HomologicalComplex.homologyMap (openCechDeRhamMap pX V U) m ≫
        (cechComparison (U.restrict V) (deRham (V.ι ≫ pX)) hV m).hom =
      (cechComparison U (deRham pX) hK m).hom ≫ ModuleCat.ofHom
        (hyperHPullback V.ι.base
          (deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)) m) := by
  have h := cechComparison_restrict_postcomp U V (deRham pX) (deRham (V.ι ≫ pX))
    (openDeRhamIso pX V).hom hK (openDeRham_acyclic pX V U hV) hV m
  exact h.trans (congrArg (fun z => (cechComparison U (deRham pX) hK m).hom ≫
    ModuleCat.ofHom (hyperHPullback V.ι.base z m)) (openDeRham_factor pX V).symm)

end Projective.GeometricCohomology

open scoped TensorProduct
open MvPolynomial
namespace Projective.GeometricCohomology
variable (R K : Type) [CommRing R] [CommRing K] [Algebra R K] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
    LocalizedPresentationBaseChange.isLocalization
private theorem intersectionPolynomial_coefficient (I : StandardIntersectionIndex n) :
    MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I) =
      standardIntersectionPolynomial K n I := by
  simp only [standardIntersectionPolynomial, intersectionChartDenominator, map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ I.anchor := (Finset.mem_erase.mp hj).1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
  rw [← hk, chartAlgEquivFin_coordinate, chartAlgEquivFin_coordinate, MvPolynomial.map_X]
private instance intersectionCoefficientAway (I : StandardIntersectionIndex n) :
    IsLocalization.Away
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
      (StandardIntersectionRing K n I.val) := by
  rw [intersectionPolynomial_coefficient R K n I]
  infer_instance
def projectiveIntersectionTensorIso (I : StandardIntersectionIndex n) :
    (K ⊗[R] StandardIntersectionRing R n I.val) ≃ₐ[K] StandardIntersectionRing K n I.val :=
  (IsLocalization.algEquiv
    (Submonoid.powers (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)))
      ((K ⊗[R] StandardIntersectionRing R n I.val))
      (StandardIntersectionRing K n I.val)).restrictScalars K

theorem projectiveIntersectionTensorIso_polynomial (I : StandardIntersectionIndex n)
    (p : MvPolynomial (Fin n) K) :
    projectiveIntersectionTensorIso R K n I
        (algebraMap (MvPolynomial (Fin n) K) (K ⊗[R] StandardIntersectionRing R n I.val) p) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val) p := by
  exact (IsLocalization.algEquiv
    (Submonoid.powers (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)))
      (K ⊗[R] StandardIntersectionRing R n I.val) (StandardIntersectionRing K n I.val)).commutes p

theorem projectiveIntersectionTensorIso_coefficientPolynomial
    (I : StandardIntersectionIndex n) (p : MvPolynomial (Fin n) R) :
    projectiveIntersectionTensorIso R K n I
        ((1 : K) ⊗ₜ[R] algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) p) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val)
        (MvPolynomial.map (algebraMap R K) p) := by
  rw [← LocalizedPresentationBaseChange.algebraMap_map R K (StandardIntersectionRing R n I.val)
    (Fin n) p]
  exact projectiveIntersectionTensorIso_polynomial R K n I _

private theorem intersectionEquation_coordinate (I : StandardIntersectionIndex n) (k : Fin n) :
    standardIntersectionEquation R n (MvPolynomial.X (I.anchor.succAbove k))
        (isHomogeneous_X R _) I =
      algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)
        (MvPolynomial.X k) := by
  change (chartToStandardIntersection R n I.val I.anchor I.anchor_mem)
      (chartEquation R n (MvPolynomial.X (I.anchor.succAbove k)) (isHomogeneous_X R _) I.anchor) =
    (chartToStandardIntersection R n I.val I.anchor I.anchor_mem)
      ((chartAlgEquivFin R n I.anchor).symm (MvPolynomial.X k))
  rw [chartAlgEquivFin_symm_X]
  rfl

private theorem intersectionEquation_constant (I : StandardIntersectionIndex n) (r : R) :
    standardIntersectionEquation R n (MvPolynomial.C r)
        (MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) (R := R) r) I =
      algebraMap R (StandardIntersectionRing R n I.val) r := by
  change (chartToStandardIntersection R n I.val I.anchor I.anchor_mem)
      (chartEquation R n (MvPolynomial.C r)
        (MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) (R := R) r) I.anchor) = _
  change (chartToStandardIntersection R n I.val I.anchor I.anchor_mem)
      (algebraMap R (ChartRing R n I.anchor) r) = _
  exact (chartToStandardIntersection R n I.val I.anchor I.anchor_mem).commutes r


private theorem coefficientMap_polynomial (I : StandardIntersectionIndex n)
    (p : MvPolynomial (Fin n) R) :
    projectiveIntersectionCoefficientMap R n (algebraMap R K) I
        (algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) p) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val)
        (MvPolynomial.map (algebraMap R K) p) := by
  have hx (k : Fin n) : projectiveIntersectionCoefficientMap R n (algebraMap R K) I
      (algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)
        (MvPolynomial.X k)) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val)
        (MvPolynomial.X k) := by
    rw [← intersectionEquation_coordinate R n I k, projectiveIntersectionCoefficientMap_equation]
    simpa only [MvPolynomial.map_X] using intersectionEquation_coordinate K n I k
  have hc (r : R) : projectiveIntersectionCoefficientMap R n (algebraMap R K) I
      (algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)
        (MvPolynomial.C r)) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val)
        (MvPolynomial.C (algebraMap R K r)) := by
    rw [show algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val)
      (MvPolynomial.C r) =
      algebraMap R (StandardIntersectionRing R n I.val) r by
        exact (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
          (StandardIntersectionRing R n I.val) r).symm]
    rw [← intersectionEquation_constant R n I r, projectiveIntersectionCoefficientMap_equation]
    simpa only [MvPolynomial.map_C, MvPolynomial.algebraMap_eq] using
      (intersectionEquation_constant K n I (algebraMap R K r)).trans
      (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (StandardIntersectionRing K n I.val) (algebraMap R K r))
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.map_C] using hc r
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, MvPolynomial.map_X, hp, hx]

theorem projectiveIntersectionTensorIso_right (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionTensorIso R K n I ((1 : K) ⊗ₜ[R] a) =
      projectiveIntersectionCoefficientMap R n (algebraMap R K) I a := by
  let f : StandardIntersectionRing R n I.val →+* StandardIntersectionRing K n I.val :=
    (projectiveIntersectionTensorIso R K n I).toRingHom.comp
      (Algebra.TensorProduct.includeRight : StandardIntersectionRing R n I.val →ₐ[R]
        K ⊗[R] StandardIntersectionRing R n I.val).toRingHom
  have hh : f = projectiveIntersectionCoefficientMap R n (algebraMap R K) I := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (standardIntersectionPolynomial R n I))
    apply RingHom.ext
    intro p
    exact (projectiveIntersectionTensorIso_coefficientPolynomial R K n I p).trans
      (coefficientMap_polynomial R K n I p).symm
  exact RingHom.congr_fun hh a

end Projective.GeometricCohomology


namespace Projective.GeometricCohomology
variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
def ambientComplementMap : ambientStandardCechTotalComplex R n 0 ⟶
    integralStandardCechTotalComplex R n f hf 0 :=
  CochainComplex.ofHom
    (fun m => ModuleCat.ofHom (ambientStandardCechTotalToComplement R n f hf 0 m))
    (fun m => by
      rw [ambientStandardCechTotalComplex_d, integralStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      ext x
      exact (ambientStandardCechTotalToComplement_differential R n f hf 0 m x).symm)
theorem ambientComplementMap_f (m : Nat) :
    (ambientComplementMap R n f hf).f m =
      ModuleCat.ofHom (ambientStandardCechTotalToComplement R n f hf 0 m) := rfl
end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true
