import PoleReduction.Projective.ProjectiveCoefficientTransitivity
import PoleReduction.Projective.ProjectiveIntegralHomologyBaseChange
import PoleReduction.Projective.ProjectiveIntegralCechTorsionFree
import PoleReduction.Projective.ProjectiveSheafComparisonEquivalenceLaws
import PoleReduction.Projective.ProjectiveSheafComparisonProofArguments
import PoleReduction.Projective.ProjectiveUniversalCoefficientHomology
import PoleReduction.Projective.TensorAmbientStandardCechInclusion
import PoleReduction.Projective.AmbientStandardCechInclusion
import PoleReduction.Projective.ProjectiveIntersectionSchemes
import PoleReduction.Projective.ProjectiveHodgeRows
import PoleReduction.Projective.ProjectiveTotalCohomology
import PoleReduction.Projective.IntegralStandardCechTotalComplex
import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafCechComparison
import PoleReduction.Projective.ProjectiveSheafComparisonScalarLaws
import PoleReduction.DifferentialForms.SheafDeRhamPullback

/-!
# Projective forms and geometric Cech sections

Universal differentials identify forms on each standard intersection with sections
of the relative differential sheaf. Restriction commutes with these identifications.
-/

set_option Elab.async false

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open scoped ZeroObject
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

local instance projectiveSectionModule {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

section AffineNaturality
open Projective.DifferentialForms

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction
local notation "pA" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "pB" => Spec.map (CommRingCat.ofHom (algebraMap R B))
local notation "k" => Spec.map (CommRingCat.ofHom φ.toRingHom)

private theorem projectiveTopAlgebraMap (a : A) :
    algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
  change (Spec (CommRingCat.of A)).presheaf.map (𝟙 (op ⊤))
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem projectiveAffineAppTop (a : A) :
    (k).appTop (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a) =
      algebraMap B ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤)) (φ a) := by
  rw [projectiveTopAlgebraMap, projectiveTopAlgebraMap]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm a

end AffineNaturality

section ChartRings

variable {X Y Z : Scheme} (i : Y ⟶ X) [IsOpenImmersion i]
  (j : Z ⟶ X) [IsOpenImmersion j] (k : Z ⟶ Y) (h : k ≫ i = j)

private theorem projectiveChartRingIsoInv : (IsOpenImmersion.ΓIsoTop i).inv =
    i.appLE i.opensRange ⊤ (by rw [i.preimage_opensRange]) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

include h

private theorem projectiveChartRingIsoNatural (a : Y.presheaf.obj (op ⊤)) :
    X.presheaf.map (homOfLE (omegaChartRange_le i j k h)).op ((IsOpenImmersion.ΓIsoTop i).hom a) =
      (IsOpenImmersion.ΓIsoTop j).hom (k.appTop a) := by
  have hs : X.presheaf.map (homOfLE (omegaChartRange_le i j k h)).op ≫
      (IsOpenImmersion.ΓIsoTop j).inv = (IsOpenImmersion.ΓIsoTop i).inv ≫ k.appTop := by
    rw [projectiveChartRingIsoInv, projectiveChartRingIsoInv, Scheme.Hom.map_appLE]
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
private theorem projectiveChartCoordinateMap (q : Nat) :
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
          rw [projectiveChartRingIsoNatural i j _ hf, projectiveAffineAppTop]
    simp only [ht, projectiveChartRingIsoNatural i j _ hf, projectiveAffineAppTop]
  exact hh

end ChartNaturality

variable (R : Type) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

def projectiveAffineInclusion (I : StandardIntersectionIndex n) :
    Spec (.of (StandardIntersectionRing R n I.val)) ⟶ space R n :=
  (projectiveIntersectionIso R n I).inv ≫ (projectiveIntersection R n I).ι

instance projectiveAffineInclusion_isOpenImmersion (I : StandardIntersectionIndex n) :
    IsOpenImmersion (projectiveAffineInclusion R n I) := by
  unfold projectiveAffineInclusion
  infer_instance

theorem projectiveAffineInclusion_range (I : StandardIntersectionIndex n) :
    (projectiveAffineInclusion R n I).opensRange = projectiveIntersection R n I := by
  dsimp only [projectiveAffineInclusion]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

theorem projectiveAffineInclusion_toBase (I : StandardIntersectionIndex n) :
    projectiveAffineInclusion R n I ≫ toBase R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))) :=
  projectiveIntersectionIso_toBase R n I

theorem projectiveAffineInclusion_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) :
    Spec.map (CommRingCat.ofHom (standardIntersectionMap R n h).toRingHom) ≫
      projectiveAffineInclusion R n I = projectiveAffineInclusion R n J := by
  simp only [projectiveAffineInclusion, projectiveIntersectionIso_inv_ι]
  exact standardIntersectionMap_awayι R n h

abbrev projectiveChartSections (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange ≃ₗ[R]
        Forms R (StandardIntersectionRing R n I.val) q :=
  omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q

set_option backward.isDefEq.respectTransparency true in
def projectiveChartSections_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :=
  omegaChartSections_natural R _ _ (toBase R n)
    (projectiveAffineInclusion R n I) (projectiveAffineInclusion R n J)
    (projectiveAffineInclusion_toBase R n I) (projectiveAffineInclusion_toBase R n J)
    (standardIntersectionMap R n h) (projectiveAffineInclusion_restrict R n h) q s

set_option backward.isDefEq.respectTransparency true in
private theorem affineChartInverseRestriction
    (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (φ : A →ₐ[R] B) (hf : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = j)
    (q : Nat) (w : Forms R A q) :
    (((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ hf)).op)
      ((omegaChartSections pX i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q w) := by
  exact LinearMap.congr_fun (projectiveChartCoordinateMap R A B pX i j hi hj φ hf q) w

set_option backward.isDefEq.respectTransparency true in
def projectiveChartSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :=
  affineChartInverseRestriction R _ _ (toBase R n)
    (projectiveAffineInclusion R n I) (projectiveAffineInclusion R n J)
    (projectiveAffineInclusion_toBase R n I) (projectiveAffineInclusion_toBase R n J)
    (standardIntersectionMap R n h) (projectiveAffineInclusion_restrict R n h) q w

theorem projectiveChartSections_zero_above_dimension (I : StandardIntersectionIndex n)
    (q : Nat) (hq : n < q)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) : s = 0 := by
  apply (projectiveChartSections R n I q).injective
  rw [map_zero]
  exact standardIntersectionForm_eq_zero_of_dim_lt R n I q hq _

def projectiveIntersectionTildeIso (I : StandardIntersectionIndex n) (q : Nat) :=
  omegaRestrictIso (toBase R n) (projectiveAffineInclusion R n I) q ≪≫
    eqToIso (congrArg (fun p => omega p q) (projectiveAffineInclusion_toBase R n I)) ≪≫
      omega_affine_iso R (StandardIntersectionRing R n I.val) q

set_option backward.isDefEq.respectTransparency true in
theorem projectiveIntersection_ext_acyclic (I : StandardIntersectionIndex n)
    (q r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian (projectiveIntersection R n I).toScheme).obj
        ((omega (toBase R n) q).restrict (projectiveIntersection R n I).ι)) r) := by
  let U := projectiveIntersection R n I
  let A := CommRingCat.of (StandardIntersectionRing R n I.val)
  let M := omega (toBase R n) q
  let e := projectiveIntersectionIso R n I
  let F := (moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)
  let G := (moduleSheafToAbelian (Spec A)).obj (M.restrict (projectiveAffineInclusion R n I))
  let e0 : G ≅ (TopCat.Sheaf.pushforward AddCommGrpCat e.hom.base).obj F :=
    (moduleSheafToAbelian (Spec A)).mapIso
      ((Scheme.Modules.restrictFunctorComp e.inv U.ι).app M) ≪≫
        moduleSheafIsoRestrictPushforward e (M.restrict U.ι)
  have hv := affine_tilde_acyclic.{0,0} A (Forms R (StandardIntersectionRing R n I.val) q) r hr
  let e3 := sheafHCongr.{0,0} (T := TopCat.of (Spec A))
    ((moduleSheafToAbelian (Spec A)).mapIso (projectiveIntersectionTildeIso R n I q)) r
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

theorem projectiveIntersection_isAffineOpen (I : StandardIntersectionIndex n) :
    IsAffineOpen (projectiveIntersection R n I) := by
  have h := (isAffineOpen_top
    (X := Spec (.of (StandardIntersectionRing R n I.val)))).image_of_isOpenImmersion
      (projectiveAffineInclusion R n I)
  rwa [Scheme.Hom.image_top_eq_opensRange, projectiveAffineInclusion_range] at h

theorem projectiveIntersection_acyclic (I : StandardIntersectionIndex n)
    (q r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (projectiveIntersection R n I))
      (((projectiveIntersection R n I).sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) r) := by
  let U := projectiveIntersection R n I
  let M := omega (toBase R n) q
  let e := (godementSheafHComparison (R := R) (T := TopCat.of U)
    ((U.sheafRestrict (C := ModuleCat R)).obj ((baseLinear (toBase R n)).obj M)) r).trans
      (sheafHCongr (moduleSheafOpenRestrictIso U M).symm r)
  have hv := projectiveIntersection_ext_acyclic R n I q r hr
  rcases e with ⟨e, _⟩
  exact ⟨fun x y => e.injective (hv.allEq _ _)⟩


private theorem projectiveSectionTransportRestriction {T : TopCat.{0}}
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ ModuleCat R)
    {U V U' V' : TopologicalSpace.Opens T} (hU : U = U') (hV : V = V')
    (h : V ≤ U) (h' : V' ≤ U') (x : F.obj (op U')) :
    (F.mapIso (eqToIso hV).op).toLinearEquiv (F.map (homOfLE h').op x) =
      F.map (homOfLE h).op ((F.mapIso (eqToIso hU).op).toLinearEquiv x) := by
  subst U'
  subst V'
  change F.map (𝟙 (op V)) (F.map (homOfLE h').op x) =
    F.map (homOfLE h).op (F.map (𝟙 (op U)) x)
  rw [F.map_id, F.map_id]
  rfl

section RowConcentration
open CategoryTheory.Limits CategoryTheory.Preadditive

variable {R} {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

private theorem projectiveRowTermZero (U : FinOpenCover T I) (M : RSheaf R T)
    (a q : Nat) (hq : q ≠ 0) :
    IsZero (ModuleCat.of R (doubleTerm U (degreeZero M) a q)) := by
  change IsZero ((OrderedSections.functor U a).obj ((degreeZero M).X q))
  exact (OrderedSections.functor U a).map_isZero
    (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

private def projectiveRowOrdinaryInclusion (U : FinOpenCover T I) (M : RSheaf R T) :
    OrderedSections.complex U M ⟶ cech U (degreeZero M) where
  f a := cechInject U (degreeZero M) a 0 a (by simp)
  comm' a b h := by
    obtain rfl : a + 1 = b := h
    erw [cechInject_d]
    have hz : OrderedSections.map U ((degreeZero M).d 0 1) a = 0 := by
      rw [show (degreeZero M).d 0 1 = 0 from HomologicalComplex.single_obj_d _ _ _ _ _,
        show OrderedSections.map U (0 : (degreeZero M).X 0 ⟶ (degreeZero M).X 1) a = 0
          from (OrderedSections.functor U a).map_zero _ _]
    dsimp only [cechKPart]
    rw [hz, zero_comp, smul_zero, add_zero]
    change OrderedSections.delta U M a ≫ _ =
      (OrderedSections.complex U M).d a (a + 1) ≫ _
    dsimp only [OrderedSections.complex, CochainComplex.of]
    erw [CochainComplex.of_d]

private def projectiveRowOrdinaryProjection (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    (cech U (degreeZero M)).X n ⟶ (OrderedSections.complex U M).X n :=
  (cechBicomplex U (degreeZero M)).totalDesc (fun a q h =>
    if hq : q = 0 then by
      subst q
      exact (HomologicalComplex.XIsoOfEq (OrderedSections.complex U M)
        (show a = n by simpa using h)).hom
    else 0)

private theorem projectiveRowOrdinaryInclusion_projection (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    (projectiveRowOrdinaryInclusion U M).f n ≫ projectiveRowOrdinaryProjection U M n = 𝟙 _ := by
  change (cechBicomplex U (degreeZero M)).ιTotal _ n 0 n _ ≫
    (cechBicomplex U (degreeZero M)).totalDesc _ = _
  erw [HomologicalComplex₂.ι_totalDesc]
  simp

private theorem projectiveRowOrdinaryProjection_inclusion (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    projectiveRowOrdinaryProjection U M n ≫ (projectiveRowOrdinaryInclusion U M).f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a q h
  change _ ≫ projectiveRowOrdinaryProjection U M n ≫ _ = _ ≫ _
  dsimp only [projectiveRowOrdinaryProjection]
  erw [HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases hq : q = 0
  · subst q
    have ha : a = n := by simpa using h
    subst a
    erw [dite_eq_left rfl]
    erw [Category.id_comp]
  · exact (projectiveRowTermZero U M a q hq).eq_of_src _ _

private theorem projectiveRowOrdinaryInclusion_isIso (U : FinOpenCover T I) (M : RSheaf R T) : IsIso (projectiveRowOrdinaryInclusion U M) := by
  have (n : Nat) : IsIso ((projectiveRowOrdinaryInclusion U M).f n) :=
    ⟨⟨projectiveRowOrdinaryProjection U M n, projectiveRowOrdinaryInclusion_projection U M n, projectiveRowOrdinaryProjection_inclusion U M n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

private def projectiveRowOrdinaryTotalIso (U : FinOpenCover T I) (M : RSheaf R T) :
    OrderedSections.complex U M ≅ cech U (degreeZero M) := by
  letI := projectiveRowOrdinaryInclusion_isIso U M
  exact asIso (projectiveRowOrdinaryInclusion U M)

end RowConcentration

def projectiveOrderedCover :
    FinOpenCover (TopCat.of (space R n)) (Fin (n + 1)) :=
  ⟨projectiveCover R n, projectiveCover_iSup R n⟩

theorem projectiveOrderedCover_inter (a : Nat)
    (J : FiniteOrderedCech.Index (Fin (n + 1)) a) :
    inter (projectiveOrderedCover R n) J = projectiveIntersection R n J.val :=
  Finset.inf_eq_iInf J.val.val (projectiveCover R n)

def projectiveOrderedTransport (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I ≃ₗ[R]
        SecR (toBase R n) (omega (toBase R n) q)
          (projectiveAffineInclusion R n I).opensRange :=
  ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.mapIso
    (eqToIso ((projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm)).op).toLinearEquiv)

def projectiveOrderedSections (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I ≃ₗ[R]
        Forms R (StandardIntersectionRing R n I.val) q :=
  (projectiveOrderedTransport R n I q).trans (projectiveChartSections R n I q)

def projectiveOrderedTransport_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (s : OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :=
  projectiveSectionTransportRestriction R
    (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj)
    ((projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm)
    ((projectiveAffineInclusion_range R n J).trans
      (Finset.inf_eq_iInf J.val (projectiveCover R n)).symm)
    (omegaChartRange_le (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))
    (OrderedSections.inter_le (projectiveOrderedCover R n) h) s

private theorem projectiveSectionTransportInverseRestriction {T : TopCat.{0}}
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ ModuleCat R)
    {U V U' V' : TopologicalSpace.Opens T} (hU : U = U') (hV : V = V')
    (h : V ≤ U) (h' : V' ≤ U') (x : F.obj (op U)) :
    F.map (homOfLE h').op ((F.mapIso (eqToIso hU).op).toLinearEquiv.symm x) =
      (F.mapIso (eqToIso hV).op).toLinearEquiv.symm (F.map (homOfLE h).op x) := by
  subst U'
  subst V'
  change F.map (homOfLE h').op (F.map (𝟙 (op U)) x) =
    F.map (𝟙 (op V)) (F.map (homOfLE h).op x)
  rw [F.map_id, F.map_id]
  rfl

def projectiveOrderedSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :=
  let F := ((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj
  let hI := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  let hJ := (projectiveAffineInclusion_range R n J).trans
    (Finset.inf_eq_iInf J.val (projectiveCover R n)).symm
  (projectiveSectionTransportInverseRestriction R F hI hJ
    (omegaChartRange_le (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))
    (OrderedSections.inter_le (projectiveOrderedCover R n) h)
    ((projectiveChartSections R n I q).symm w)).trans
      (congrArg (projectiveOrderedTransport R n J q).symm
        (projectiveChartSections_inv_restrict R n h q w))

set_option backward.isDefEq.respectTransparency true in
def projectiveRowComponents (q a : Nat) :=
  (LinearEquiv.piCongrRight (R := R)
    (fun J : FiniteOrderedCech.Index (Fin (n + 1)) a =>
      projectiveOrderedSections R n J.val q)).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectiveRowComponents_delta (q a : Nat) (x : AmbientStandardCechForms R n a q) :
    OrderedSections.delta (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a
        (projectiveRowComponents R n q a x) =
      projectiveRowComponents R n q (a + 1) (ambientStandardCechDelta R n a q x) := by
  exact LinearMap.congr_fun
    (FiniteOrderedCech.delta_map R
      (fun I => Forms R (StandardIntersectionRing R n I.val) q)
      (fun h => ambientStandardCechRestriction R n q h)
      (OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      (OrderedSections.restrict (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      (fun I => (projectiveOrderedTransport R n I q).symm.toLinearMap.comp
        (projectiveChartSections R n I q).symm.toLinearMap)
      (fun h w => by
        simpa only [projectiveOrderedTransport, projectiveChartSections,
          ambientStandardCechRestriction, OrderedSections.restrict, LinearMap.comp_apply,
          LinearEquiv.coe_coe, OrderedSections.coefficients, sections,
          projectiveOrderedCover, ModuleCat.Hom.hom] using projectiveOrderedSections_inv_restrict R n h q w) a) x

def projectiveRowOrderedIso (q : Nat) :
    ambientStandardCechComplex R n q ≅
      OrderedSections.complex (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (projectiveRowComponents R n q a).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [ambientStandardCechComplex_d]
      dsimp only [OrderedSections.complex]
      erw [CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x
      exact projectiveRowComponents_delta R n q a x)



def projectiveRowCechIso (q : Nat) :
    ambientStandardCechComplex R n q ≅
      cech (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) :=
  projectiveRowOrderedIso R n q ≪≫
    projectiveRowOrdinaryTotalIso (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q))

variable {R} {X Y : Scheme}

def HdR (pX : X ⟶ Spec (CommRingCat.of R)) (m : Nat) : ModuleCat R :=
  HyperH (deRham pX) m

def HodgeH (pX : X ⟶ Spec (CommRingCat.of R)) (b a : Nat) : ModuleCat R :=
  SheafH ((baseLinear pX).obj (omega pX b)) a

def deRhamPullback {pY : Y ⟶ Spec (CommRingCat.of R)}
    {pX : X ⟶ Spec (CommRingCat.of R)} (g : X ⟶ Y) (h : g ≫ pY = pX) (m : Nat) :
    HdR pY m →ₗ[R] HdR pX m :=
  hyperHPullback g.base (deRhamPullbackComplex g h) m


local instance deRhamSectionModule (pX : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules) (V : X.Opens) :
    Module (X.presheaf.obj (op V)) (SecR pX M V) := (M.val.obj (op V)).isModule

private def deRhamWedgeSection (pX : X ⟶ Spec (CommRingCat.of R))
    (q t : Nat) (V : X.Opens) :
    SecR pX (omega pX q) V →ₗ[R] SecR pX (omega pX t) V →ₗ[R]
      SecR pX (omega pX (q + t)) V where
  toFun x :=
    { toFun := fun y => sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x y
      map_add' y z :=
        (sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x).map_add y z
      map_smul' r y := by
        change sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x
          ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (baseScalarMap pX r)) • y) =
          (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (baseScalarMap pX r)) •
            sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x y
        exact (sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x).map_smul _ y }
  map_add' x y := by
    ext z
    exact LinearMap.congr_fun
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) |>.map_add x y) z
  map_smul' r x := by
    ext y
    change sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V)
      ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (baseScalarMap pX r)) • x) y =
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (baseScalarMap pX r)) •
        sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x y
    exact LinearMap.congr_fun
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) |>.map_smul _ x) y

private theorem deRhamWedgeSection_apply (pX : X ⟶ Spec (CommRingCat.of R))
    (q t : Nat) (V : X.Opens) (x : SecR pX (omega pX q) V)
    (y : SecR pX (omega pX t) V) :
    deRhamWedgeSection pX q t V x y =
      sheafExteriorWedgeBilinear (cotangentSheaf pX) q t (op V) x y := rfl

private theorem deRhamDegreeTransport (pX : X ⟶ Spec (CommRingCat.of R))
    {a b : Nat} (h : a = b) (V : X.Opens) (x : SecR pX (omega pX a) V) :
    sectionDegreeTransport (deRham pX) h V x =
      (eqToHom (congrArg (omega pX) h)).val.app (op V) x := by
  subst b
  rfl

private theorem deRhamDegreeTransport_ndrec (pX : X ⟶ Spec (CommRingCat.of R))
    {a b : Nat} (h : a = b) (V : X.Opens) (x : SecR pX (omega pX a) V) :
    sectionDegreeTransport (deRham pX) h V x =
      Eq.ndrec (motive := fun q => SecR pX (omega pX q) V) x h := by
  subst b
  rfl

private theorem deRhamWedgeSection_eq_omegaWedge
    (pX : X ⟶ Spec (CommRingCat.of R)) (q t : Nat) (V : X.Opens)
    (x : SecR pX (omega pX q) V) (y : SecR pX (omega pX t) V) :
    deRhamWedgeSection pX q t V x y =
      (omegaWedge pX q t).val.app (op V)
        (sheafTensorSection (omega pX q) (omega pX t) (op V) x y) :=
  (sheafExteriorWedge_tmul (cotangentSheaf pX) q t (op V) x y).symm

private theorem deRhamSectionDifferential (pX : X ⟶ Spec (CommRingCat.of R))
    (q : Nat) (V : X.Opens) (x : SecR pX (omega pX q) V) :
    ((deRham pX).d q (q + 1)).hom.app (op V) x =
      ((omegaDifferential pX q).hom.app (op V)).hom x :=
  congrArg (fun d => (d.hom.app (op V)).hom x) (deRham_d pX q)

set_option backward.isDefEq.respectTransparency false in
private theorem deRhamSectionLeibniz (pX : X ⟶ Spec (CommRingCat.of R))
    (q t : Nat) (V : X.Opens) (x : SecR pX (omega pX q) V)
    (y : SecR pX (omega pX t) V) :
    ((deRham pX).d (q + t) (q + t + 1)).hom.app (op V)
      (deRhamWedgeSection pX q t V x y) =
      sectionDegreeTransport (deRham pX) (Nat.add_right_comm q 1 t) V
        (deRhamWedgeSection pX (q + 1) t V
          (((deRham pX).d q (q + 1)).hom.app (op V) x) y) +
      (-1 : R) ^ q • sectionDegreeTransport (deRham pX) (Nat.add_assoc q t 1).symm V
        (deRhamWedgeSection pX q (t + 1) V x
          (((deRham pX).d t (t + 1)).hom.app (op V) y)) := by
  let h₁ := Nat.add_right_comm q 1 t
  let h₂ := (Nat.add_assoc q t 1).symm
  have hL := (congrArg (fun z => deRhamWedgeSection pX (q + 1) t V z y)
      (deRhamSectionDifferential pX q V x)).trans
    (deRhamWedgeSection_eq_omegaWedge pX (q + 1) t V
      (((omegaDifferential pX q).hom.app (op V)).hom x) y)
  have hR := (congrArg (fun z => deRhamWedgeSection pX q (t + 1) V x z)
      (deRhamSectionDifferential pX t V y)).trans
    (deRhamWedgeSection_eq_omegaWedge pX q (t + 1) V x
      (((omegaDifferential pX t).hom.app (op V)).hom y))
  have eL := (deRhamDegreeTransport_ndrec pX h₁ V
      (deRhamWedgeSection pX (q + 1) t V
        (((deRham pX).d q (q + 1)).hom.app (op V) x) y)).trans
    (congrArg (fun z : SecR pX (omega pX (q + 1 + t)) V =>
      Eq.ndrec (motive := fun k => SecR pX (omega pX k) V) z h₁) hL)
  have eR := (deRhamDegreeTransport_ndrec pX h₂ V
      (deRhamWedgeSection pX q (t + 1) V x
        (((deRham pX).d t (t + 1)).hom.app (op V) y))).trans
    (congrArg (fun z : SecR pX (omega pX (q + (t + 1))) V =>
      Eq.ndrec (motive := fun k => SecR pX (omega pX k) V) z h₂) hR)
  exact (deRhamSectionDifferential pX (q + t) V
      (deRhamWedgeSection pX q t V x y)).trans
    ((congrArg (fun z : SecR pX (omega pX (q + t)) V =>
        ((omegaDifferential pX (q + t)).hom.app (op V)).hom z)
      (deRhamWedgeSection_eq_omegaWedge pX q t V x y)).trans
      ((omegaDifferential_leibniz pX q t V x y).trans
        (congrArg₂ (fun u v : SecR pX (omega pX (q + t + 1)) V => u + v)
          eL.symm (congrArg (fun z : SecR pX (omega pX (q + t + 1)) V =>
            (-1 : R) ^ q • z) eR.symm))))


def deRhamSectionDGA (pX : X ⟶ Spec (CommRingCat.of R)) :
    SectionDGA (deRham pX) where
  pairing q t :=
    { app := deRhamWedgeSection pX q t
      naturality i x y := sheafExteriorWedge_restrict (cotangentSheaf pX) q t i.op x y }
  leibniz q t V x y := deRhamSectionLeibniz pX q t V x y
  unit V := sheafExteriorUnit (cotangentSheaf pX) (op V)
  unit_naturality i := sheafExteriorUnit_restrict (cotangentSheaf pX) i.op
  unit_closed V := by
    rw [deRham_d]
    exact omegaDifferential_unit pX V
  unit_left q V x := by
    rw [deRhamDegreeTransport]
    exact sheafExteriorWedge_unit_left (cotangentSheaf pX) q (op V) x
  unit_right q V x := by
    rw [deRhamDegreeTransport]
    exact sheafExteriorWedge_unit_right (cotangentSheaf pX) q (op V) x
  assoc q t u V x y z := by
    rw [deRhamDegreeTransport]
    exact sheafExteriorWedge_assoc (cotangentSheaf pX) q t u (op V) x y z

variable (R)



theorem projectiveDeRham_acyclic :
    AcyclicOn (projectiveOrderedCover R n) (deRham (toBase R n)) := by
  intro q a J r hr
  rw [projectiveOrderedCover_inter]
  exact projectiveIntersection_acyclic R n J.val q r hr



private theorem projectiveIntrinsicHZero {T : TopCat.{0}} (M : RSheaf R T)
    (hM : CategoryTheory.Limits.IsZero M) (r : Nat) :
    Subsingleton (SheafH (R := R) (T := T) M r) := by
  have hv := Sheaf.subsingleton_H_of_isZero ((rSheafToAbelian R T).map_isZero hM) r
  obtain ⟨e, _⟩ := godementSheafHComparison (R := R) (T := T) M r
  exact ⟨fun x y => e.injective (hv.allEq _ _)⟩

theorem projectiveRow_acyclic (b : Nat) :
    AcyclicOn (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) b))) := by
  intro q a J r hr
  by_cases hq : q = 0
  · subst q
    change Subsingleton (SheafH (R := R) (T := TopCat.of (inter (projectiveOrderedCover R n) J))
      (((inter (projectiveOrderedCover R n) J).sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear (toBase R n)).obj (omega (toBase R n) b))) r)
    rw [projectiveOrderedCover_inter]
    exact projectiveIntersection_acyclic R n J.val b r hr
  · apply projectiveIntrinsicHZero
    exact ((inter (projectiveOrderedCover R n) J).sheafRestrict (C := ModuleCat R)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

def projectiveHodgeComparison (b a : Nat) :
    (ambientStandardCechComplex R n b).homology a ≅ HodgeH (toBase R n) b a :=
  HomologicalComplex.homologyMapIso (projectiveRowCechIso R n b) a ≪≫
    cechComparison (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) b)))
      (projectiveRow_acyclic R n b) a

private def projectiveHodgeModelIso (b a : Nat) :
    (ambientStandardCechComplex R n b).homology a ≅
      (if a = b ∧ b ≤ n then ModuleCat.of R R else 0 : ModuleCat R) := by
  classical
  let B := Classical.choice (exists_basis_ambientStandardCech_homology R n a b)
  split_ifs with h
  · let B' : Module.Basis (Fin 1) R ((ambientStandardCechComplex R n b).homology a) := by
      simpa only [if_pos h] using B
    exact (B'.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)).toModuleIso
  · let B' : Module.Basis (Fin 0) R ((ambientStandardCechComplex R n b).homology a) := by
      simpa only [if_neg h] using B
    letI : Subsingleton ((ambientStandardCechComplex R n b).homology a) :=
      B'.equivFun.injective.subsingleton
    letI : Subsingleton ((0 : ModuleCat R) : Type) :=
      ModuleCat.subsingleton_of_isZero (CategoryTheory.Limits.isZero_zero (ModuleCat R))
    exact (LinearEquiv.ofSubsingleton (R := R)
      ((ambientStandardCechComplex R n b).homology a) ((0 : ModuleCat R) : Type)).toModuleIso

def projectiveHodgeEquiv (b a : Nat) :
    HodgeH (toBase R n) b a ≃ₗ[R]
      ((if a = b ∧ b ≤ n then ModuleCat.of R R else 0 : ModuleCat R) : Type) :=
  ((projectiveHodgeComparison R n b a).symm ≪≫ projectiveHodgeModelIso R n b a).toLinearEquiv

private theorem projectiveInverseConjugate {A B C D : ModuleCat R}
    (e : A ≅ B) (f : C ≅ D) (d : A ⟶ C) (d' : B ⟶ D)
    (h : d ≫ f.hom = e.hom ≫ d') (w : B) :
    d (e.inv w) = f.inv (d' w) := by
  apply f.toLinearEquiv.injective
  change (e.inv ≫ d ≫ f.hom) w = (f.inv ≫ f.hom) (d' w)
  rw [h, ← Category.assoc, e.inv_hom_id, Category.id_comp, f.inv_hom_id]
  rfl

set_option backward.isDefEq.respectTransparency true in
private def affineChartInverseDifferential (A : Type) [CommRing A] [Algebra R A]
    {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (w : Forms R A q) :=
  projectiveInverseConjugate R (omegaChartSections pX i hi q).toModuleIso
    (omegaChartSections pX i hi (q + 1)).toModuleIso
    ((omegaDifferential pX q).hom.app (op i.opensRange))
    (ModuleCat.ofHom (generalExteriorDerivative R A q))
    (omegaDifferential_affine_map pX i hi q) w

def projectiveChartSections_inv_generalDifferential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :=
  affineChartInverseDifferential R _ (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q w

theorem projectiveChartSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (omegaDifferential (toBase R n) q).hom.app
        (op (projectiveAffineInclusion R n I).opensRange)
        ((projectiveChartSections R n I q).symm w) =
      (projectiveChartSections R n I (q + 1)).symm
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) := by
  simpa only [projectiveChartSections, LinearEquiv.toModuleIso_inv, ModuleCat.ofHom,
    ConcreteCategory.hom_ofHom, LinearEquiv.coe_coe,
    generalExteriorDerivative_eq_exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q] using
    projectiveChartSections_inv_generalDifferential R n I q w

def projectiveChartSections_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange)
    (y : SecR (toBase R n) (omega (toBase R n) t)
      (projectiveAffineInclusion R n I).opensRange) :=
  omegaChartSections_wedge (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q t x y

def projectiveChartSections_inv_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :=
  omegaChartSections_symm_wedge (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q t x y

def projectiveCechDeRhamComparison (m : Nat) :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology m ≅
      HdR (toBase R n) m :=
  cechComparison (projectiveOrderedCover R n) (deRham (toBase R n))
    (projectiveDeRham_acyclic R n) m

theorem projectiveCechDeRhamComparison_cup (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology b) :
    (projectiveCechDeRhamComparison R n (a + b)).hom
        (cechCup (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)).toSectionPairing
          a b x y) =
      hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b
        ((projectiveCechDeRhamComparison R n a).hom x)
        ((projectiveCechDeRhamComparison R n b).hom y) :=
  cechComparison_cup (projectiveOrderedCover R n)
    (deRhamSectionDGA (toBase R n)).toSectionPairing
    (projectiveDeRham_acyclic R n) (projectiveDeRham_acyclic R n)
    (projectiveDeRham_acyclic R n) a b x y

theorem projectiveCechDeRhamComparison_unit :
    (projectiveCechDeRhamComparison R n 0).hom
        (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase R n)) :=
  cechComparison_unit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))
    (projectiveDeRham_acyclic R n)

private def projectiveTotalTermMap (a q m : Nat) (h : a + q = m) :
    ModuleCat.of R (AmbientStandardCechForms R n a q) ⟶
      (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m :=
  (projectiveRowComponents R n q a).toModuleIso.hom ≫
    cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h

private def projectiveTotalForward (a q m : Nat) (h : a + q = m) :
    AmbientStandardCechTotalForms R n a q →ₗ[R]
      (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m :=
  (Nat.rec
    (motive := fun q => (a m : Nat) → a + q = m →
      AmbientStandardCechTotalForms R n a q →ₗ[R]
        (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m)
    (fun (a m : Nat) (h : a + 0 = m) => (projectiveTotalTermMap R n a 0 m h).hom)
    (fun q ih (a m : Nat) (h : a + (q + 1) = m) =>
      (projectiveTotalTermMap R n a (q + 1) m h).hom.comp (LinearMap.fst R _ _) +
        (ih (a + 1) m (by omega)).comp (LinearMap.snd R _ _))
    q) a m h

private def projectiveAlgebraicInject (s t a q : Nat)
    (h : a + q = s + t) (ha : s ≤ a) :
    AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechTotalForms R n s t :=
  (Nat.rec
    (motive := fun t => (s a q : Nat) → a + q = s + t → s ≤ a →
      AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechTotalForms R n s t)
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
        exact ambientStandardCechTotalHead R n s (t + 1)
      · exact LinearMap.prod 0 (ih (s + 1) a q (by omega) (by omega)))
    t) s a q h ha

private def projectiveTotalBackwardAt (s t m : Nat) (h : s + t = m) :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m ⟶
      ModuleCat.of R (AmbientStandardCechTotalForms R n s t) :=
  (cechBicomplex (projectiveOrderedCover R n) (deRham (toBase R n))).totalDesc
    (fun a q h' => if ha : s ≤ a then
      (projectiveRowComponents R n q a).toModuleIso.inv ≫
        ModuleCat.ofHom (projectiveAlgebraicInject R n s t a q (by
          have hp : a + q = m := by simpa using h'
          omega) ha)
    else 0)

private theorem projectiveAlgebraicInject_head (s t : Nat)
    (x : AmbientStandardCechForms R n s t) :
    projectiveAlgebraicInject R n s t s t rfl le_rfl x =
      ambientStandardCechTotalHead R n s t x := by
  cases t <;> simp [projectiveAlgebraicInject, ambientStandardCechTotalHead]

private theorem projectiveAlgebraicInject_tail (s t a q : Nat)
    (h : a + q = s + (t + 1)) (ha : s ≤ a) (hs : s < a)
    (x : AmbientStandardCechForms R n a q) :
    projectiveAlgebraicInject R n s (t + 1) a q h ha x =
      (0, projectiveAlgebraicInject R n (s + 1) t a q (by omega) (by omega) x) := by
  simp [projectiveAlgebraicInject, show a ≠ s by omega] <;> rfl

private theorem projectiveTotalForward_head (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalForward R n a q m h (ambientStandardCechTotalHead R n a q x) =
      projectiveTotalTermMap R n a q m h x := by
  cases q with
  | zero => rfl
  | succ q =>
      change projectiveTotalTermMap R n a (q + 1) m h x +
        projectiveTotalForward R n (a + 1) q m (by omega) 0 = _
      rw [map_zero, add_zero]

private theorem projectiveTotalForward_tail (a q m : Nat) (h : a + (q + 1) = m)
    (x : AmbientStandardCechTotalForms R n (a + 1) q) :
    projectiveTotalForward R n a (q + 1) m h (0, x) =
      projectiveTotalForward R n (a + 1) q m (by omega) x := by
  change projectiveTotalTermMap R n a (q + 1) m h 0 +
    projectiveTotalForward R n (a + 1) q m (by omega) x = _
  rw [map_zero, zero_add]

private theorem projectiveTotalTermMap_backward (s t m : Nat) (h : s + t = m)
    (a q : Nat) (hq : a + q = m) (ha : s ≤ a) :
    projectiveTotalTermMap R n a q m hq ≫ projectiveTotalBackwardAt R n s t m h =
      ModuleCat.ofHom (projectiveAlgebraicInject R n s t a q (by omega) ha) := by
  dsimp only [projectiveTotalTermMap, projectiveTotalBackwardAt, cechInject]
  erw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  rw [dif_pos ha, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem projectiveTotalTermMap_backward_apply (s t m : Nat) (h : s + t = m)
    (a q : Nat) (hq : a + q = m) (ha : s ≤ a)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalBackwardAt R n s t m h (projectiveTotalTermMap R n a q m hq x) =
      projectiveAlgebraicInject R n s t a q (by omega) ha x := by
  have hh := congrArg
    (fun k : ModuleCat.of R (AmbientStandardCechForms R n a q) ⟶
        ModuleCat.of R (AmbientStandardCechTotalForms R n s t) => k.hom x)
    (projectiveTotalTermMap_backward R n s t m h a q hq ha)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] using hh


private theorem projectiveTotalForward_inject (s t a q m : Nat)
    (h : a + q = s + t) (ha : s ≤ a) (hm : s + t = m)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalForward R n s t m hm (projectiveAlgebraicInject R n s t a q h ha x) =
      projectiveTotalTermMap R n a q m (by omega) x := by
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
        rw [projectiveAlgebraicInject_head, projectiveTotalForward_head]
      · have hsa : s < a := by omega
        rw [projectiveAlgebraicInject_tail R n s t a q h ha hsa,
          projectiveTotalForward_tail]
        exact ih (s + 1) a q (by omega) (by omega) (by omega) x

private theorem projectiveTotalForward_zero (a m : Nat) (h : a + 0 = m)
    (x : AmbientStandardCechForms R n a 0) :
    projectiveTotalForward R n a 0 m h x = projectiveTotalTermMap R n a 0 m h x := rfl

private theorem projectiveTotalForward_succ (a q m : Nat) (h : a + (q + 1) = m)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    projectiveTotalForward R n a (q + 1) m h x =
      projectiveTotalTermMap R n a (q + 1) m h x.1 +
        projectiveTotalForward R n (a + 1) q m (by omega) x.2 := rfl

private theorem projectiveTotalBackwardAt_forward_tail (s t m : Nat)
    (h : s + (t + 1) = m) (a q : Nat) (hq : a + q = m) (hs : s < a)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalBackwardAt R n s (t + 1) m h
        (projectiveTotalForward R n a q m hq x) =
      (0, projectiveTotalBackwardAt R n (s + 1) t m (by omega)
        (projectiveTotalForward R n a q m hq x)) := by
  induction q generalizing a with
  | zero =>
      change AmbientStandardCechForms R n a 0 at x
      rw [projectiveTotalForward_zero,
        projectiveTotalTermMap_backward_apply R n s (t + 1) m h a 0 hq (by omega),
        projectiveTotalTermMap_backward_apply R n (s + 1) t m (by omega) a 0 hq (by omega),
        projectiveAlgebraicInject_tail R n s t a 0 (by omega) (by omega) hs]
  | succ q ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [projectiveTotalForward_succ, map_add, map_add,
        projectiveTotalTermMap_backward_apply R n s (t + 1) m h a (q + 1) hq (by omega),
        projectiveTotalTermMap_backward_apply R n (s + 1) t m (by omega) a (q + 1) hq (by omega),
        projectiveAlgebraicInject_tail R n s t a (q + 1) (by omega) (by omega) hs,
        ih (a + 1) (by omega) (by omega) x₂]
      apply Prod.ext
      · exact zero_add _
      · rfl

private theorem projectiveTotalBackwardAt_forward (s t m : Nat) (h : s + t = m)
    (x : AmbientStandardCechTotalForms R n s t) :
    projectiveTotalBackwardAt R n s t m h (projectiveTotalForward R n s t m h x) = x := by
  induction t generalizing s m with
  | zero =>
      change AmbientStandardCechForms R n s 0 at x
      rw [projectiveTotalForward_zero,
        projectiveTotalTermMap_backward_apply R n s 0 m h s 0 h le_rfl]
      exact projectiveAlgebraicInject_head R n s 0 x
  | succ t ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [projectiveTotalForward_succ, map_add,
        projectiveTotalTermMap_backward_apply R n s (t + 1) m h s (t + 1) h le_rfl,
        projectiveAlgebraicInject_head,
        projectiveTotalBackwardAt_forward_tail R n s t m h (s + 1) t (by omega) (by omega) x₂,
        ih (s + 1) m (by omega) x₂, ambientStandardCechTotalHead_succ]
      apply Prod.ext
      · exact add_zero _
      · exact zero_add _

private theorem projectiveTotalForward_backward (m : Nat) :
    projectiveTotalBackwardAt R n 0 m m (by omega) ≫
        ModuleCat.ofHom (projectiveTotalForward R n 0 m m (by omega)) = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a q h
  apply ModuleCat.hom_ext
  ext w
  have hp : a + q = m := by simpa using h
  let e := (projectiveRowComponents R n q a).toModuleIso
  have hw : projectiveTotalTermMap R n a q m hp (e.inv w) =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m hp w := by
    change cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m hp
      (e.hom (e.inv w)) = _
    exact congrArg (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m hp)
      (ModuleCat.hom_inv_apply e w)
  change projectiveTotalForward R n 0 m m (by omega)
      (projectiveTotalBackwardAt R n 0 m m (by omega)
        (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m hp w)) =
    cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m hp w
  rw [← hw,
    projectiveTotalTermMap_backward_apply R n 0 m m (by omega) a q hp (by omega),
    projectiveTotalForward_inject R n 0 m a q m (by omega) (by omega) (by omega)]

private theorem projectiveTotalForward_backward_apply (m : Nat)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m) :
    projectiveTotalForward R n 0 m m (by omega)
      (projectiveTotalBackwardAt R n 0 m m (by omega) y) = y := by
  have hh := congrArg
    (fun k : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m ⟶
        (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m => k.hom y)
    (projectiveTotalForward_backward R n m)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_id, LinearMap.id_apply] using hh

private def projectiveTotalComponents (m : Nat) :
    AmbientStandardCechTotalForms R n 0 m ≃ₗ[R]
      (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m where
  toFun := projectiveTotalForward R n 0 m m (by omega)
  invFun := projectiveTotalBackwardAt R n 0 m m (by omega)
  left_inv := projectiveTotalBackwardAt_forward R n 0 m m (by omega)
  right_inv := projectiveTotalForward_backward_apply R n m
  map_add' := (projectiveTotalForward R n 0 m m (by omega)).map_add
  map_smul' := (projectiveTotalForward R n 0 m m (by omega)).map_smul

private theorem projectiveSectionTransportInverseMap {T : TopCat.{0}}
    (F G : (TopologicalSpace.Opens T)ᵒᵖ ⥤ ModuleCat R) (η : F ⟶ G)
    {U U' : TopologicalSpace.Opens T} (h : U = U') (x : F.obj (op U)) :
    η.app (op U') ((F.mapIso (eqToIso h).op).toLinearEquiv.symm x) =
      (G.mapIso (eqToIso h).op).toLinearEquiv.symm (η.app (op U) x) := by
  subst U'
  change η.app (op U) (F.map (𝟙 (op U)) x) = G.map (𝟙 (op U)) (η.app (op U) x)
  rw [F.map_id, G.map_id]
  rfl

private def projectiveOrderedSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :=
  let F := ((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj
  let G := ((baseLinear (toBase R n)).obj (omega (toBase R n) (q + 1))).obj
  let hI := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  (projectiveSectionTransportInverseMap R F G (omegaDifferential (toBase R n) q).hom hI
    ((projectiveChartSections R n I q).symm w)).trans
      (congrArg (projectiveOrderedTransport R n I (q + 1)).symm
        (projectiveChartSections_inv_differential R n I q w))

private theorem projectiveOrderedSections_inv_apply (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveOrderedSections R n I q).symm w =
      (projectiveOrderedTransport R n I q).symm ((projectiveChartSections R n I q).symm w) := rfl

private theorem projectiveRowComponents_apply (q a : Nat) (x : AmbientStandardCechForms R n a q)
    (J : FiniteOrderedCech.Index (Fin (n + 1)) a) :
    projectiveRowComponents R n q a x J = (projectiveOrderedSections R n J.val q).symm (x J) := rfl

private theorem projectiveRowComponents_differential (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    OrderedSections.map (R := R) (projectiveOrderedCover R n)
        (omegaDifferential (toBase R n) q) a (projectiveRowComponents R n q a x) =
      projectiveRowComponents R n (q + 1) a (ambientStandardCechExteriorDerivative R n a q x) := by
  funext J
  let d := (omegaDifferential (toBase R n) q).hom.app
    (op (inter (projectiveOrderedCover R n) J))
  exact (OrderedSections.map_apply (projectiveOrderedCover R n)
      (omegaDifferential (toBase R n) q) a (projectiveRowComponents R n q a x) J).trans
    ((congrArg d (projectiveRowComponents_apply R n q a x J)).trans
      ((congrArg d (projectiveOrderedSections_inv_apply R n J.val q (x J))).trans
        ((projectiveOrderedSections_inv_differential R n J.val q (x J)).trans
          ((projectiveOrderedSections_inv_apply R n J.val (q + 1)
              (exteriorDerivative R (StandardIntersectionRing R n J.val.val)
                (standardIntersectionPolynomial R n J.val) q (x J))).symm.trans
            ((congrArg (projectiveOrderedSections R n J.val (q + 1)).symm
                (ambientStandardCechExteriorDerivative_apply R n a q x J)).symm.trans
              (projectiveRowComponents_apply R n (q + 1) a
                (ambientStandardCechExteriorDerivative R n a q x) J).symm)))))

private theorem projectiveCechHorizontal {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q : Nat) :
    ((cechBicomplex U K).d a (a + 1)).f q = OrderedSections.delta (R := R) U (K.X q) a := by
  dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
    OrderedSections.complexFunctor, OrderedSections.complex]
  erw [CochainComplex.of_d]

private theorem projectiveCechVertical {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q : Nat) :
    ((cechBicomplex U K).X a).d q (q + 1) =
      OrderedSections.map (R := R) U (K.d q (q + 1)) a := rfl

private theorem projectiveCechInjectDifferential {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q m : Nat) (h : a + q = m) (x : doubleTerm U K a q) :
    (cech U K).d m (m + 1) (cechInject U K a q m h x) =
      cechInject U K (a + 1) q (m + 1) (by omega)
          (OrderedSections.delta (R := R) U (K.X q) a x) +
        (-1 : R) ^ a • cechInject U K a (q + 1) (m + 1) (by omega)
          (OrderedSections.map (R := R) U (K.d q (q + 1)) a x) := by
  have hh := congrArg
    (fun f : ((cechBicomplex U K).X a).X q ⟶ ((cechBicomplex U K).X (a + 1)).X q =>
      f.hom x) (projectiveCechHorizontal R U K a q)
  have hv := congrArg
    (fun f : ((cechBicomplex U K).X a).X q ⟶ ((cechBicomplex U K).X a).X (q + 1) =>
      f.hom x) (projectiveCechVertical R U K a q)
  exact (cechTotal_d_ι (R := R) U K a q m h x).trans
    (congrArg₂ (fun u v : (cech U K).X (m + 1) => u + v)
      (congrArg (cechInject U K (a + 1) q (m + 1) (by omega)) hh)
      (congrArg (fun z : (cech U K).X (m + 1) => (-1 : R) ^ a • z)
        (congrArg (cechInject U K a (q + 1) (m + 1) (by omega)) hv)))


private theorem projectiveTotalTermMap_apply (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalTermMap R n a q m h x =
      cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h
        (projectiveRowComponents R n q a x) := rfl

private theorem projectiveRowComponents_deRhamDifferential (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    OrderedSections.map (R := R) (projectiveOrderedCover R n)
        ((deRham (toBase R n)).d q (q + 1)) a (projectiveRowComponents R n q a x) =
      projectiveRowComponents R n (q + 1) a (ambientStandardCechExteriorDerivative R n a q x) := by
  have hd := congrArg
    (fun f : (baseLinear (toBase R n)).obj (omega (toBase R n) q) ⟶
        (baseLinear (toBase R n)).obj (omega (toBase R n) (q + 1)) =>
      OrderedSections.map (R := R) (projectiveOrderedCover R n) f a)
    (deRham_d (toBase R n) q)
  have hh := congrArg
    (fun f : ModuleCat.of R (OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
          ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) ⟶
        ModuleCat.of R (OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
          ((baseLinear (toBase R n)).obj (omega (toBase R n) (q + 1))) a) =>
      f.hom (projectiveRowComponents R n q a x)) hd
  exact hh.trans (projectiveRowComponents_differential R n q a x)

private theorem projectiveTotalTermMap_differential (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d m (m + 1)
        (projectiveTotalTermMap R n a q m h x) =
      projectiveTotalTermMap R n (a + 1) q (m + 1) (by omega)
          (ambientStandardCechDelta R n a q x) +
        (-1 : R) ^ a • projectiveTotalTermMap R n a (q + 1) (m + 1) (by omega)
          (ambientStandardCechExteriorDerivative R n a q x) := by
  let U := projectiveOrderedCover R n
  let K := deRham (toBase R n)
  exact (congrArg ((cech U K).d m (m + 1))
      (projectiveTotalTermMap_apply R n a q m h x)).trans
    ((projectiveCechInjectDifferential R U K a q m h (projectiveRowComponents R n q a x)).trans
      (congrArg₂ (fun u v : (cech U K).X (m + 1) => u + v)
        ((congrArg (cechInject U K (a + 1) q (m + 1) (by omega))
            (projectiveRowComponents_delta R n q a x)).trans
          (projectiveTotalTermMap_apply R n (a + 1) q (m + 1) (by omega)
            (ambientStandardCechDelta R n a q x)).symm)
        (congrArg (fun z : (cech U K).X (m + 1) => (-1 : R) ^ a • z)
          ((congrArg (cechInject U K a (q + 1) (m + 1) (by omega))
              (projectiveRowComponents_deRhamDifferential R n q a x)).trans
            (projectiveTotalTermMap_apply R n a (q + 1) (m + 1) (by omega)
              (ambientStandardCechExteriorDerivative R n a q x)).symm))))

private theorem projectiveTotalForward_differential (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalForward R n a (q + 1) (m + 1) (by omega)
        (ambientStandardCechTotalDifferential R n a q x) =
      (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d m (m + 1)
        (projectiveTotalForward R n a q m h x) := by
  induction q generalizing a m with
  | zero =>
      change AmbientStandardCechForms R n a 0 at x
      rw [ambientStandardCechTotalDifferential_zero, projectiveTotalForward_succ,
        projectiveTotalForward_zero R n (a + 1) (m + 1) (by omega),
        projectiveTotalForward_zero R n a m h, map_smul,
        projectiveTotalTermMap_differential R n a 0 m h x]
      exact add_comm _ _
  | succ q ih =>
      rcases x with ⟨x₁, x₂⟩
      rw [ambientStandardCechTotalDifferential_succ,
        projectiveTotalForward_succ R n a (q + 1) (m + 1) (by omega), map_add,
        projectiveTotalForward_head R n (a + 1) (q + 1) (m + 1) (by omega),
        ih (a + 1) m (by omega) x₂,
        projectiveTotalForward_succ R n a q m h, map_add,
        projectiveTotalTermMap_differential R n a (q + 1) m h x₁, map_smul]
      abel

/-- The recursive algebraic diagonal maps to the actual Cech total through its bidegrees.
The inverse uses the Cech coproduct property.
The differential is alternating restriction plus `(-1)^a d` in Cech degree `a`. -/
def projectiveDeRhamCechIso :
    ambientStandardCechTotalComplex R n 0 ≅
      cech (projectiveOrderedCover R n) (deRham (toBase R n)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (projectiveTotalComponents R n m).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [ambientStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      ext x
      change AmbientStandardCechTotalForms R n 0 a at x
      change (cech (projectiveOrderedCover R n) (deRham (toBase R n))).d a (a + 1)
          (projectiveTotalForward R n 0 a a (by omega) x) =
        projectiveTotalForward R n 0 (a + 1) (a + 1) (by omega)
          (ambientStandardCechTotalDifferential R n 0 a x)
      exact (projectiveTotalForward_differential R n 0 a a (by omega) x).symm)

def projectiveDeRhamComparison (m : Nat) :
    (ambientStandardCechTotalComplex R n 0).homology m ≅ HdR (toBase R n) m :=
  HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) m ≪≫
    projectiveCechDeRhamComparison R n m

private def projectiveDeRhamModelIso (m : Nat) :
    (ambientStandardCechTotalComplex R n 0).homology m ≅
      (if Even m ∧ m ≤ 2 * n then ModuleCat.of R R else 0 : ModuleCat R) := by
  classical
  let B := Classical.choice (exists_basis_ambientStandardCechTotal_homology R n m)
  split_ifs with h
  · let B' : Module.Basis (Fin 1) R ((ambientStandardCechTotalComplex R n 0).homology m) := by
      simpa only [if_pos h] using B
    exact (B'.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)).toModuleIso
  · let B' : Module.Basis (Fin 0) R ((ambientStandardCechTotalComplex R n 0).homology m) := by
      simpa only [if_neg h] using B
    letI : Subsingleton ((ambientStandardCechTotalComplex R n 0).homology m) :=
      B'.equivFun.injective.subsingleton
    letI : Subsingleton ((0 : ModuleCat R) : Type) :=
      ModuleCat.subsingleton_of_isZero (CategoryTheory.Limits.isZero_zero (ModuleCat R))
    exact (LinearEquiv.ofSubsingleton (R := R)
      ((ambientStandardCechTotalComplex R n 0).homology m) ((0 : ModuleCat R) : Type)).toModuleIso

def projectiveDeRhamEquiv (m : Nat) : HdR (toBase R n) m ≃ₗ[R]
    ((if Even m ∧ m ≤ 2 * n then ModuleCat.of R R else 0 : ModuleCat R) : Type) :=
  ((projectiveDeRhamComparison R n m).symm ≪≫ projectiveDeRhamModelIso R n m).toLinearEquiv

/-- The Cech product is transported through the constructed total-complex isomorphism. -/
def projectiveTotalCup (a b : Nat) :
    (ambientStandardCechTotalComplex R n 0).homology a →ₗ[R]
      (ambientStandardCechTotalComplex R n 0).homology b →ₗ[R]
        (ambientStandardCechTotalComplex R n 0).homology (a + b) :=
  ((cechCup (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)).toSectionPairing a b).compl₁₂ (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) a).hom.hom
      (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) b).hom.hom).compr₂ (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) (a + b)).inv.hom

def projectiveTotalUnit : (ambientStandardCechTotalComplex R n 0).homology 0 :=
  (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).inv
    (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)))

theorem projectiveDeRhamComparison_cup (a b : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology a)
    (y : (ambientStandardCechTotalComplex R n 0).homology b) :
    (projectiveDeRhamComparison R n (a + b)).hom (projectiveTotalCup R n a b x y) =
      hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b
        ((projectiveDeRhamComparison R n a).hom x)
        ((projectiveDeRhamComparison R n b).hom y) := by
  change (projectiveCechDeRhamComparison R n (a + b)).hom
    ((HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) (a + b)).hom
      ((HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) (a + b)).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechDeRhamComparison_cup R n a b _ _

theorem projectiveDeRhamComparison_unit :
    (projectiveDeRhamComparison R n 0).hom (projectiveTotalUnit R n) =
      hyperHUnit (deRhamSectionDGA (toBase R n)) := by
  change (projectiveCechDeRhamComparison R n 0).hom
    ((HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).hom
      ((HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) 0).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechDeRhamComparison_unit R n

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
        congrArg (fun U : (complementOpen R n f).toScheme.Opens => (U : Set (complementOpen R n f).toScheme))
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
  let G := (moduleSheafToAbelian (Spec A)).obj (M.restrict (complementAffineInclusion R n f hf hd I))
  let e0 : G ≅ (TopCat.Sheaf.pushforward AddCommGrpCat e.hom.base).obj F :=
    (moduleSheafToAbelian (Spec A)).mapIso
      ((Scheme.Modules.restrictFunctorCongr
        (complementIntersectionIso_inv_ι R n f hf hd I).symm).app M ≪≫
          (Scheme.Modules.restrictFunctorComp e.inv U.ι).app M) ≪≫
        moduleSheafIsoRestrictPushforward e (M.restrict U.ι)
  have hv := affine_tilde_acyclic.{0,0} A (Forms R (StandardComplementIntersectionRing R n f hf I) q) r hr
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
    ((U.sheafRestrict (C := ModuleCat R)).obj ((baseLinear (complementToBase R n f)).obj M)) r).trans
      (sheafHCongr (moduleSheafOpenRestrictIso U M).symm r)
  have hv := complementIntersection_ext_acyclic R n f hf hd I q r hr
  rcases e with ⟨e, _⟩
  exact ⟨fun x y => e.injective (hv.allEq _ _)⟩



set_option backward.isDefEq.respectTransparency true in
def complementChartSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
  affineChartInverseRestriction R _ _ (complementToBase R n f)
    (complementAffineInclusion R n f hf hd I) (complementAffineInclusion R n f hf hd J)
    (complementAffineInclusion_toBase R n f hf hd I)
    (complementAffineInclusion_toBase R n f hf hd J)
    (standardComplementIntersectionMap R n f hf h)
    (complementAffineInclusion_restrict R n f hf hd h) q w

def complementChartSections_inv_generalDifferential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
  affineChartInverseDifferential R _ (complementToBase R n f)
    (complementAffineInclusion R n f hf hd I)
    (complementAffineInclusion_toBase R n f hf hd I) q w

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
    generalExteriorDerivative_eq_exteriorDerivative R (StandardComplementIntersectionRing R n f hf I)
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

def complementOrderedSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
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
          complementOrderedCover, ModuleCat.Hom.hom] using complementOrderedSections_inv_restrict R n f hf hd h q w) a) x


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
  simp [complementAlgebraicInject, show a ≠ s by omega] <;> rfl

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
  simp only [dif_pos ha]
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
    complementTotalForward R n f hf hd s t m hm (complementAlgebraicInject R n f hf s t a q h ha x) =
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
    complementTotalForward R n f hf hd a 0 m h x = complementTotalTermMap R n f hf hd a 0 m h x := rfl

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
        complementTotalTermMap_backward_apply R n f hf hd (s + 1) t m (by omega) a (q + 1) hq (by omega),
        complementAlgebraicInject_tail R n f hf s t a (q + 1) (by omega) (by omega) hs,
        ih (a + 1) (by omega) (by omega) x₂]
      apply Prod.ext
      · exact zero_add _
      · rfl

private theorem complementTotalBackwardAt_forward (s t m : Nat) (h : s + t = m)
    (x : IntegralStandardCechTotalForms R n f hf s t) :
    complementTotalBackwardAt R n f hf hd s t m h (complementTotalForward R n f hf hd s t m h x) = x := by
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
        complementTotalBackwardAt_forward_tail R n f hf hd s t m h (s + 1) t (by omega) (by omega) x₂,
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

private def complementOrderedSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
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
      (complementOrderedTransport R n f hf hd I q).symm ((complementChartSections R n f hf hd I q).symm w) := rfl

private theorem complementRowComponents_apply (q a : Nat) (x : IntegralStandardCechForms R n f hf a q)
    (J : FiniteOrderedCech.Index (Fin (n + 1)) a) :
    complementRowComponents R n f hf hd q a x J = (complementOrderedSections R n f hf hd J.val q).symm (x J) := rfl

private theorem complementRowComponents_differential (q a : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    OrderedSections.map (R := R) (complementOrderedCover R n f)
        (omegaDifferential (complementToBase R n f) q) a (complementRowComponents R n f hf hd q a x) =
      complementRowComponents R n f hf hd (q + 1) a (integralStandardCechExteriorDerivative R n f hf a q x) := by
  funext J
  let d := (omegaDifferential (complementToBase R n f) q).hom.app
    (op (inter (complementOrderedCover R n f) J))
  exact (OrderedSections.map_apply (complementOrderedCover R n f)
      (omegaDifferential (complementToBase R n f) q) a (complementRowComponents R n f hf hd q a x) J).trans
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
        ((deRham (complementToBase R n f)).d q (q + 1)) a (complementRowComponents R n f hf hd q a x) =
      complementRowComponents R n f hf hd (q + 1) a (integralStandardCechExteriorDerivative R n f hf a q x) := by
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
    ((projectiveCechInjectDifferential R U K a q m h (complementRowComponents R n f hf hd q a x)).trans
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
  LocalizedPresentationBaseChange.polynomialScalarTower LocalizedPresentationBaseChange.isLocalization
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
      ((K ⊗[R] StandardIntersectionRing R n I.val)) (StandardIntersectionRing K n I.val)).restrictScalars K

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
      (algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) (MvPolynomial.X k)) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val) (MvPolynomial.X k) := by
    rw [← intersectionEquation_coordinate R n I k, projectiveIntersectionCoefficientMap_equation]
    simpa only [MvPolynomial.map_X] using intersectionEquation_coordinate K n I k
  have hc (r : R) : projectiveIntersectionCoefficientMap R n (algebraMap R K) I
      (algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) (MvPolynomial.C r)) =
      algebraMap (MvPolynomial (Fin n) K) (StandardIntersectionRing K n I.val)
        (MvPolynomial.C (algebraMap R K r)) := by
    rw [show algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) (MvPolynomial.C r) =
      algebraMap R (StandardIntersectionRing R n I.val) r by
        exact (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
          (StandardIntersectionRing R n I.val) r).symm]
    rw [← intersectionEquation_constant R n I r, projectiveIntersectionCoefficientMap_equation]
    simpa only [MvPolynomial.map_C, MvPolynomial.algebraMap_eq] using (intersectionEquation_constant K n I (algebraMap R K r)).trans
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
  CochainComplex.ofHom (fun m => ModuleCat.ofHom (ambientStandardCechTotalToComplement R n f hf 0 m))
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














noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

private theorem functionSquare_forward
    {M N P Q : Sort*}
    (e : M → N) (ei : N → M) (e' : P → Q) (ei' : Q → P)
    (f : M → P) (g : N → Q)
    (he : ∀ x, ei (e x) = x) (he' : ∀ y, e' (ei' y) = y)
    (h : ∀ y, f (ei y) = ei' (g y)) (x : M) :
    e' (f x) = g (e x) :=
  (congrArg (fun z => e' (f z)) (he x).symm).trans
    ((congrArg e' (h (e x))).trans (he' (g (e x))))

private theorem functionSquare_inverse
    {M N P Q : Sort*}
    (e : M → N) (ei : N → M) (e' : P → Q) (ei' : Q → P)
    (f : M → P) (g : N → Q)
    (he : ∀ y, e (ei y) = y) (he' : ∀ x, ei' (e' x) = x)
    (h : ∀ x, e' (f x) = g (e x)) (y : N) :
    f (ei y) = ei' (g y) :=
  (he' (f (ei y))).symm.trans
    ((congrArg ei' (h (ei y))).trans
      (congrArg (fun z => ei' (g z)) (he y)))


/- These helpers keep the proofs below at the level of named maps and equivalences. -/

private theorem linearEquivSquare_forward
    {R : Type*} [Semiring R]
    {M N P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (e : M ≃ₗ[R] N) (e' : P ≃ₗ[R] Q)
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q)
    (h : ∀ y, f (e.symm y) = e'.symm (g y)) (x : M) :
    e' (f x) = g (e x) := by
  apply e'.eq_symm_apply.mp
  exact (congrArg f (e.symm_apply_apply x)).symm.trans (h (e x))

private theorem linearEquivSquare_forward_map
    {R : Type*} [Semiring R]
    {M N P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (e : M ≃ₗ[R] N) (e' : P ≃ₗ[R] Q)
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q)
    (h : f.comp e.symm.toLinearMap = e'.symm.toLinearMap.comp g) :
    e'.toLinearMap.comp f = g.comp e.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h (e x)
  change f (e.symm (e x)) = e'.symm (g (e x)) at hx
  rw [e.symm_apply_apply] at hx
  have hy := congrArg (fun y : P => e' y) hx
  rw [e'.apply_symm_apply] at hy
  exact hy

private theorem linearEquivSquare_transport_inverse
    {R : Type*} [Semiring R]
    {M M' N N' P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (u : M ≃ₗ[R] M') (v : N ≃ₗ[R] N')
    (e : M' ≃ₗ[R] P) (e' : N' ≃ₗ[R] Q)
    (f : M' →ₗ[R] N') (g : P →ₗ[R] Q)
    (h : ∀ y, f (e.symm y) = e'.symm (g y)) (x : P) :
    (v.symm.toLinearMap.comp (f.comp u.toLinearMap)) ((u.trans e).symm x) =
      (v.trans e').symm (g x) := by
  change v.symm (f (u (u.symm (e.symm x)))) = v.symm (e'.symm (g x))
  exact congrArg v.symm
    ((congrArg f (u.apply_symm_apply (e.symm x))).trans (h x))

private theorem comparisonSquare_paste
    {C : Type*} [Category C] {A B C₀ D E F : C}
    (u : A ⟶ B) (b : B ⟶ D) (a : A ⟶ C₀) (v : C₀ ⟶ D)
    (d : D ⟶ F) (c : C₀ ⟶ E) (w : E ⟶ F)
    (h : u ≫ b = a ≫ v) (h' : v ≫ d = c ≫ w) :
    u ≫ (b ≫ d) = (a ≫ c) ≫ w :=
  (Category.assoc u b d).symm.trans
    ((congrArg (fun k => k ≫ d) h).trans
      ((Category.assoc a v d).trans
        ((congrArg (fun k => a ≫ k) h').trans (Category.assoc a c w).symm)))

private theorem comparisonSquare_paste_factors
    {C : Type*} [Category C] {A B C₀ D E F : C}
    (u : A ⟶ B) (b : B ⟶ D) (a : A ⟶ C₀) (v : C₀ ⟶ D)
    (d : D ⟶ F) (c : C₀ ⟶ E) (w : E ⟶ F)
    (jB : B ⟶ F) (jA : A ⟶ E)
    (hb : jB = b ≫ d) (ha : jA = a ≫ c)
    (h : u ≫ b = a ≫ v) (h' : v ≫ d = c ≫ w) :
    u ≫ jB = jA ≫ w :=
  (congrArg (fun k => u ≫ k) hb).trans
    ((comparisonSquare_paste u b a v d c w h h').trans
      (congrArg (fun k => k ≫ w) ha.symm))

section LiteralLocalizationComponent

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem localizationFormMapOfHom_eq (T : Submonoid A) [IsLocalization T B]
    (q : Nat) :
    formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q = formMap R A B q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge, formMap_smul, formMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl


theorem localizationDeRhamPullbackComplex_inv_sections
    (T : Submonoid A) [IsLocalization T B] (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom
      ((omega_affine_sections R A q).symm w) =
        (omega_affine_sections R B q).symm (formMap R A B q w) := by
  calc
    _ = (omega_affine_sections R B q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      deRhamPullbackComplex_affine (R := R) A B
        (IsScalarTower.toAlgHom R A B) (omega_affine_structure R A B) q w
    _ = _ := congrArg (omega_affine_sections R B q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)


theorem localizationDeRhamPullbackComplex_inv_sections_map
    (T : Submonoid A) [IsLocalization T B] (q : Nat) :
    ((((deRhamPullbackComplex
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom).comp
      (omega_affine_sections R A q).symm.toLinearMap =
        (omega_affine_sections R B q).symm.toLinearMap.comp (formMap R A B q) := by
  ext w
  exact localizationDeRhamPullbackComplex_inv_sections R A B T q w


theorem localizationDeRhamPullbackComplex_sections
    (T : Submonoid A) [IsLocalization T B] (q : Nat)
    (s : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤) :
    omega_affine_sections R B q
      ((((deRhamPullbackComplex
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom s) =
        formMap R A B q (omega_affine_sections R A q s) := by
  exact linearEquivSquare_forward
    (omega_affine_sections R A q) (omega_affine_sections R B q)
    ((((deRhamPullbackComplex
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom)
    (formMap R A B q)
    (localizationDeRhamPullbackComplex_inv_sections R A B T q) s



private theorem localizationChartSections_inverse
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) (w : Forms R A q) :
    (((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op)
      ((omegaChartSections pX i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMap R A B q w) := by
  calc
    _ = (omegaChartSections pX j hj q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      affineChartInverseRestriction R A B pX i j hi hj
        (IsScalarTower.toAlgHom R A B) h q w
    _ = _ := congrArg (omegaChartSections pX j hj q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)

private theorem localizationChartSections_inverse_map
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) :
    ((((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op).hom).comp
        (omegaChartSections pX i hi q).symm.toLinearMap =
      (omegaChartSections pX j hj q).symm.toLinearMap.comp (formMap R A B q) := by
  apply LinearMap.ext
  intro w
  exact localizationChartSections_inverse R A B T pX i j hi hj h q w

private theorem localizationChartSections_forward_map
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) :
    (omegaChartSections pX j hj q).toLinearMap.comp
      (((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ h)).op).hom =
      (formMap R A B q).comp (omegaChartSections pX i hi q).toLinearMap :=
  linearEquivSquare_forward_map
    (omegaChartSections pX i hi q) (omegaChartSections pX j hj q)
    (((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op).hom
    (formMap R A B q)
    (localizationChartSections_inverse_map R A B T pX i j hi hj h q)

private theorem localizationChartSections_forward
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX j hj q
      ((((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ h)).op) s) =
      formMap R A B q (omegaChartSections pX i hi q s) := by
  have he : (IsScalarTower.toAlgHom R A B).toRingHom = algebraMap A B :=
    IsScalarTower.coe_toAlgHom R A B
  have hφ : Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A B).toRingHom) ≫ i = j := by
    rw [he]
    exact h
  have hn := omegaChartSections_natural R A B pX i j hi hj
    (IsScalarTower.toAlgHom R A B) hφ q s
  have hρ :
      homOfLE (omegaChartRange_le i j
        (Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A B).toRingHom)) hφ) =
      homOfLE (omegaChartRange_le i j
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) h) :=
    Subsingleton.elim _ _
  have hres := congrArg (fun t : j.opensRange ⟶ i.opensRange =>
    (((baseLinear pX).obj (omega pX q)).obj.map t.op) s) hρ
  exact (congrArg (fun z : SecR pX (omega pX q) j.opensRange =>
    omegaChartSections pX j hj q z) hres).symm.trans
      (hn.trans (congrArg (fun F : Forms R A q →ₗ[R] Forms R B q =>
        F (omegaChartSections pX i hi q s)) (localizationFormMapOfHom_eq R A B T q)))

end LiteralLocalizationComponent

section ProjectiveLocalizationComponent

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem ambientComplementChart_localization (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) ≫
      projectiveAffineInclusion R n I =
        projectiveComplementIntersectionι R n f hf I := by
  unfold projectiveAffineInclusion
  rw [projectiveIntersectionIso_inv_ι]
  rfl



theorem ambientComplementChart_open (hd : 0 < d) (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) ≫
      projectiveAffineInclusion R n I =
        complementAffineInclusion R n f hf hd I ≫ (complementOpen R n f).ι := by
  rw [complementAffineInclusion_ι]
  exact ambientComplementChart_localization R n f hf I



theorem ambientComplementChartRange_le (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionι R n f hf I).opensRange ≤
      (projectiveAffineInclusion R n I).opensRange :=
  omegaChartRange_le (projectiveAffineInclusion R n I)
    (projectiveComplementIntersectionι R n f hf I) _
    (ambientComplementChart_localization R n f hf I)



abbrev complementAmbientChartSections (I : StandardIntersectionIndex n) (q : Nat) :=
  omegaChartSections (toBase R n) (projectiveComplementIntersectionι R n f hf I)
    (projectiveComplementIntersectionι_toBase R n f hf I) q


def ambientComplementChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →ₗ[R]
      SecR (toBase R n) (omega (toBase R n) q)
        (projectiveComplementIntersectionι R n f hf I).opensRange :=
  ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
    (homOfLE (ambientComplementChartRange_le R n f hf I)).op)).hom


private theorem projectiveChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveChartSections R n I q).symm w =
      (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) q).symm w := by
  have he : projectiveChartSections R n I q =
      omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) q := by
    delta projectiveChartSections
    exact Eq.refl _
  exact congrArg
    (fun e : SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange ≃ₗ[R]
          Forms R (StandardIntersectionRing R n I.val) q => e.symm w) he

private theorem complementAmbientChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (complementAmbientChartSections R n f hf I q).symm w =
      (omegaChartSections (toBase R n) (projectiveComplementIntersectionι R n f hf I)
        (projectiveComplementIntersectionι_toBase R n f hf I) q).symm w := rfl

private theorem ambientComplementChartSectionMap_apply_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    ambientComplementChartSectionMap R n f hf I q s =
      (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion R n I)
          (projectiveComplementIntersectionι R n f hf I) _
          (ambientComplementChart_localization R n f hf I))).op) s := rfl

theorem ambientComplementChartSections_inv_restrict
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementChartSectionMap R n f hf I q
      ((projectiveChartSections R n I q).symm w) =
        (complementAmbientChartSections R n f hf I q).symm
          (formMap R (StandardIntersectionRing R n I.val)
            (StandardComplementIntersectionRing R n f hf I) q w) := by
  have h₁ := congrArg (fun x => ambientComplementChartSectionMap R n f hf I q x)
    (projectiveChartSections_symm_literal R n I q w)
  have h₂ := ambientComplementChartSectionMap_apply_literal R n f hf I q
    ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q).symm w)
  have h₃ := localizationChartSections_inverse R
    (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
    (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveComplementIntersectionι R n f hf I)
    (projectiveAffineInclusion_toBase R n I)
    (projectiveComplementIntersectionι_toBase R n f hf I)
    (ambientComplementChart_localization R n f hf I) q w
  have h₄ := complementAmbientChartSections_symm_literal R n f hf I q
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q w)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementChartSections_inv_restrict_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (ambientComplementChartSectionMap R n f hf I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap =
      (complementAmbientChartSections R n f hf I q).symm.toLinearMap.comp
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q) := by
  ext w
  exact ambientComplementChartSections_inv_restrict R n f hf I q w

private theorem ambientComplementChartSections_restrict_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (complementAmbientChartSections R n f hf I q).toLinearMap.comp
        (ambientComplementChartSectionMap R n f hf I q) =
      (formMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) q).comp
        (projectiveChartSections R n I q).toLinearMap :=
  linearEquivSquare_forward_map
    (projectiveChartSections R n I q) (complementAmbientChartSections R n f hf I q)
    (ambientComplementChartSectionMap R n f hf I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementChartSections_inv_restrict_map R n f hf I q)

theorem ambientComplementChartSections_restrict
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    complementAmbientChartSections R n f hf I q
      (ambientComplementChartSectionMap R n f hf I q s) =
        formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q
          (projectiveChartSections R n I q s) := by
  exact LinearMap.congr_fun
    (ambientComplementChartSections_restrict_map R n f hf I q) s

end ProjectiveLocalizationComponent

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section CrossSpaceChartComponent

attribute [local instance] projectiveSectionModule deRhamSectionModule

private theorem omegaSection_restrict_generator
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    (U W : X.Opens) (h : W ≤ U)
    (a : X.presheaf.obj (op U)) (t : Fin q → X.presheaf.obj (op U)) :
    ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom)
      (show SecR pX (omega pX q) U from
        a • sheafExteriorSection (cotangentSheaf pX) q (op U)
          (fun l => (cotangentDerivation pX).d (t l))) =
    (show SecR pX (omega pX q) W from
      (X.presheaf.map (homOfLE h).op a) •
        sheafExteriorSection (cotangentSheaf pX) q (op W)
          (fun l => (cotangentDerivation pX).d
            (X.presheaf.map (homOfLE h).op (t l)))) := by
  change (omega pX q).val.map (homOfLE h).op _ = _
  erw [((omega pX q).val.map (homOfLE h).op).hom.map_smul,
    sheafExteriorSection_restrict]
  apply congrArg (fun z : (omega pX q).val.obj (op W) =>
    (X.presheaf.map (homOfLE h).op a) • z)
  apply congrArg (sheafExteriorSection (cotangentSheaf pX) q (op W))
  funext l
  exact ((cotangentDerivation pX).d_map (homOfLE h).op (t l)).symm

private theorem deRhamPullback_restrict_generator
    {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (hg : g ≫ pY = pX) (q : Nat)
    (U : Y.Opens) (W : X.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (a : Y.presheaf.obj (op U)) (t : Fin q → Y.presheaf.obj (op U)) :
    ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom)
      (((((deRhamPullbackComplex g hg).f q).hom.app (op U)).hom)
        (show SecR pY (omega pY q) U from
          a • sheafExteriorSection (cotangentSheaf pY) q (op U)
            (fun l => (cotangentDerivation pY).d (t l)))) =
    (show SecR pX (omega pX q) W from
      g.appLE U W h a • sheafExteriorSection (cotangentSheaf pX) q (op W)
        (fun l => (cotangentDerivation pX).d (g.appLE U W h (t l)))) := by
  let res : SecR pX (omega pX q) (g ⁻¹ᵁ U) →ₗ[R]
      SecR pX (omega pX q) W :=
    (((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom
  exact (congrArg res (deRhamPullbackComplex_generator g hg q U a t)).trans
    (omegaSection_restrict_generator pX q (g ⁻¹ᵁ U) W h
      (g.app U a) (fun l => g.app U (t l)))


variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (hg : g ≫ pY = pX)
  (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (hi : i ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (φ : A →ₐ[R] B)
  (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = j ≫ g)

attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction



include hφ in
theorem affineChartPullbackRange_le : j.opensRange ≤ g ⁻¹ᵁ i.opensRange := by
  rintro x ⟨z, rfl⟩
  refine ⟨(Spec.map (CommRingCat.ofHom φ.toRingHom)).base z, ?_⟩
  exact congrArg (fun t : Spec (CommRingCat.of B) ⟶ Y => t.base z) hφ


private theorem projectiveAppLE_hom_congr
    {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  cases h
  rfl

private theorem affineChartPullbackRing
    (a : (Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) :
    g.appLE i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ)
      ((IsOpenImmersion.ΓIsoTop i).hom a) =
        (IsOpenImmersion.ΓIsoTop j).hom
          ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop a) := by
  have hs :
      g.appLE i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ) ≫
        (IsOpenImmersion.ΓIsoTop j).inv =
      (IsOpenImmersion.ΓIsoTop i).inv ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop := by
    rw [projectiveChartRingIsoInv, projectiveChartRingIsoInv]
    change g.appLE i.opensRange j.opensRange _ ≫ j.appLE j.opensRange ⊤ _ =
      i.appLE i.opensRange ⊤ _ ≫ (Spec.map (CommRingCat.ofHom φ.toRingHom)).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    change (j ≫ g).appLE i.opensRange ⊤ _ =
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i).appLE i.opensRange ⊤ _
    exact projectiveAppLE_hom_congr hφ.symm i.opensRange ⊤ _ _
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  change (IsOpenImmersion.ΓIsoTop j).inv _ = (IsOpenImmersion.ΓIsoTop j).inv _
  rw [← CommRingCat.comp_apply, hs]
  change (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
      ((IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a)) = _
  rw [show (IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a) = a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id a]
  exact (ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _).symm



def affineChartPullbackSections (q : Nat) :
    SecR pY (omega pY q) i.opensRange →ₗ[R]
      SecR pX (omega pX q) j.opensRange :=
  (((((baseLinear pX).obj (omega pX q)).obj.map
    (homOfLE (affineChartPullbackRange_le R A B g i j φ hφ)).op)).hom).comp
      ((((deRhamPullbackComplex g hg).f q).hom.app (op i.opensRange)).hom)



theorem affineChartPullbackSections_inv_map (q : Nat) :
    (affineChartPullbackSections R A B pY pX g hg i j φ hφ q).comp
        (omegaChartSections pY i hi q).symm.toLinearMap =
      (omegaChartSections pX j hj q).symm.toLinearMap.comp (formMapOfHom R A B φ q) := by
  apply forms_linearMap_ext_general R A q
  intro a t
  let cA (b : A) : Y.presheaf.obj (op i.opensRange) :=
    (IsOpenImmersion.ΓIsoTop i).hom
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) b)
  let cB (b : B) : X.presheaf.obj (op j.opensRange) :=
    (IsOpenImmersion.ΓIsoTop j).hom
      (algebraMap B ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤)) b)
  let r : SecR pY (omega pY q) i.opensRange →ₗ[R]
      SecR pX (omega pX q) j.opensRange :=
    affineChartPullbackSections R A B pY pX g hg i j φ hφ q
  let u : Forms R A q := a • exteriorPower.ιMulti A q
    (fun l => KaehlerDifferential.D R A (t l))
  let v : Forms R B q := φ a • exteriorPower.ιMulti B q
    (fun l => KaehlerDifferential.D R B (φ (t l)))
  let sA : SecR pY (omega pY q) i.opensRange :=
    cA a • sheafExteriorSection (cotangentSheaf pY) q (op i.opensRange)
      (fun l => (cotangentDerivation pY).d (cA (t l)))
  let sB : SecR pX (omega pX q) j.opensRange :=
    cB (φ a) • sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
      (fun l => (cotangentDerivation pX).d (cB (φ (t l))))
  have hsA : (omegaChartSections pY i hi q).symm u = sA :=
    omegaChartSections_symm_generator pY i hi q a t
  have hsB : (omegaChartSections pX j hj q).symm v = sB :=
    omegaChartSections_symm_generator pX j hj q (φ a) (fun l => φ (t l))
  have huv : formMapOfHom R A B φ q u = v :=
    (formMapOfHom_smul R A B φ q a _).trans
      (congrArg (fun z : Forms R B q => φ a • z)
        (formMapOfHom_exact_wedge R A B φ q t))
  have hc (b : A) :
      g.appLE i.opensRange j.opensRange
        (affineChartPullbackRange_le R A B g i j φ hφ) (cA b) = cB (φ b) :=
    (affineChartPullbackRing R A B g i j φ hφ
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) b)).trans
      (congrArg (IsOpenImmersion.ΓIsoTop j).hom (projectiveAffineAppTop R A B φ b))
  have hrs : r sA = sB := by
    have hgen := deRhamPullback_restrict_generator pY pX g hg q
      i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ)
      (cA a) (fun l => cA (t l))
    refine hgen.trans ?_
    exact congrArg₂
      (fun (b : X.presheaf.obj (op j.opensRange))
        (z : (omega pX q).val.obj (op j.opensRange)) => b • z)
      (hc a)
      (congrArg (sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange))
        (funext fun l => congrArg
          (fun b : X.presheaf.obj (op j.opensRange) => (cotangentDerivation pX).d b)
          (hc (t l))))
  change r ((omegaChartSections pY i hi q).symm u) =
    (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q u)
  exact (congrArg r hsA).trans
    (hrs.trans (hsB.symm.trans (congrArg (omegaChartSections pX j hj q).symm huv.symm)))


theorem affineChartPullbackSections_inv (q : Nat) (w : Forms R A q) :
    affineChartPullbackSections R A B pY pX g hg i j φ hφ q
        ((omegaChartSections pY i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q w) :=
  LinearMap.congr_fun
    (affineChartPullbackSections_inv_map R A B pY pX g hg i j hi hj φ hφ q) w


theorem affineChartPullbackSections_forward (q : Nat)
    (s : SecR pY (omega pY q) i.opensRange) :
    omegaChartSections pX j hj q
      (affineChartPullbackSections R A B pY pX g hg i j φ hφ q s) =
        formMapOfHom R A B φ q (omegaChartSections pY i hi q s) := by
  exact linearEquivSquare_forward
    (omegaChartSections pY i hi q) (omegaChartSections pX j hj q)
    (affineChartPullbackSections R A B pY pX g hg i j φ hφ q)
    (formMapOfHom R A B φ q)
    (affineChartPullbackSections_inv R A B pY pX g hg i j hi hj φ hφ q) s


end CrossSpaceChartComponent

section AffineLocalizationChartPullback

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem affineLocalizationChartPullback_inverse
    (T : Submonoid A) [IsLocalization T B] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (hg : g ≫ pY = pX)
    (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j ≫ g)
    (q : Nat) (w : Forms R A q) :
    affineChartPullbackSections R A B pY pX g hg i j
      (IsScalarTower.toAlgHom R A B) h q
        ((omegaChartSections pY i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMap R A B q w) := by
  calc
    _ = (omegaChartSections pX j hj q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      affineChartPullbackSections_inv R A B pY pX g hg i j hi hj
        (IsScalarTower.toAlgHom R A B) h q w
    _ = _ := congrArg (omegaChartSections pX j hj q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)

end AffineLocalizationChartPullback


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section ActualComplementChartComponent

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


def ambientComplementOpenChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →ₗ[R]
      SecR (complementToBase R n f) (omega (complementToBase R n f) q)
        (complementAffineInclusion R n f hf hd I).opensRange :=
  affineChartPullbackSections R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
    (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
    (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I))
    (ambientComplementChart_open R n f hf hd I) q


private theorem complementChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (complementChartSections R n f hf hd I q).symm w =
      (omegaChartSections (complementToBase R n f)
        (complementAffineInclusion R n f hf hd I)
        (complementAffineInclusion_toBase R n f hf hd I) q).symm w := rfl

private theorem ambientComplementOpenChartSectionMap_apply_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    ambientComplementOpenChartSectionMap R n f hf hd I q s =
      affineChartPullbackSections R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
        (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
        (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))
        (ambientComplementChart_open R n f hf hd I) q s := rfl

theorem ambientComplementOpenChartSections_inv
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementOpenChartSectionMap R n f hf hd I q
        ((projectiveChartSections R n I q).symm w) =
      (complementChartSections R n f hf hd I q).symm
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q w) := by
  have h₁ := congrArg (fun x => ambientComplementOpenChartSectionMap R n f hf hd I q x)
    (projectiveChartSections_symm_literal R n I q w)
  have h₂ := ambientComplementOpenChartSectionMap_apply_literal R n f hf hd I q
    ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q).symm w)
  have h₃ := affineLocalizationChartPullback_inverse R
    (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
    (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
    (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
    (projectiveAffineInclusion_toBase R n I)
    (complementAffineInclusion_toBase R n f hf hd I)
    (ambientComplementChart_open R n f hf hd I) q w
  have h₄ := complementChartSections_symm_literal R n f hf hd I q
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q w)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementOpenChartSections_inv_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (ambientComplementOpenChartSectionMap R n f hf hd I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap =
      (complementChartSections R n f hf hd I q).symm.toLinearMap.comp
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q) := by
  ext w
  exact ambientComplementOpenChartSections_inv R n f hf hd I q w


private theorem ambientComplementOpenChartSections_forward_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (complementChartSections R n f hf hd I q).toLinearMap.comp
        (ambientComplementOpenChartSectionMap R n f hf hd I q) =
      (formMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) q).comp
        (projectiveChartSections R n I q).toLinearMap :=
  linearEquivSquare_forward_map
    (projectiveChartSections R n I q) (complementChartSections R n f hf hd I q)
    (ambientComplementOpenChartSectionMap R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementOpenChartSections_inv_map R n f hf hd I q)

theorem ambientComplementOpenChartSections_forward
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    complementChartSections R n f hf hd I q
      (ambientComplementOpenChartSectionMap R n f hf hd I q s) =
        formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q
          (projectiveChartSections R n I q s) := by
  have hleft := congrArg
    (fun t : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange =>
      complementChartSections R n f hf hd I q
        (ambientComplementOpenChartSectionMap R n f hf hd I q t))
    (ComparisonEvaluation.leftInverse (projectiveChartSections R n I q) s)
  have hmiddle := congrArg
    (fun t : SecR (complementToBase R n f) (omega (complementToBase R n f) q)
      (complementAffineInclusion R n f hf hd I).opensRange =>
      complementChartSections R n f hf hd I q t)
    (ambientComplementOpenChartSections_inv R n f hf hd I q
      (projectiveChartSections R n I q s))
  have hright := ComparisonEvaluation.rightInverse
    (complementChartSections R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q
      (projectiveChartSections R n I q s))
  exact hleft.symm.trans (hmiddle.trans hright)



theorem complementAffineInclusion_preimage_range (I : StandardIntersectionIndex n) :
    (complementAffineInclusion R n f hf hd I).opensRange =
      (complementOpen R n f).ι ⁻¹ᵁ (projectiveAffineInclusion R n I).opensRange := by
  rw [complementAffineInclusion_range, projectiveAffineInclusion_range]
  exact (map_finset_inf (CechOpenResolution.inclusion (complementOpen R n f)).frameHom
    I.val (projectiveCover R n)).symm.trans
      (congrArg (fun U => (TopologicalSpace.Opens.map
        (CechOpenResolution.inclusion (complementOpen R n f))).obj U)
          (Finset.inf_eq_iInf I.val (projectiveCover R n)))



def ambientComplementOrderedSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I →ₗ[R]
      OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)) I :=
  (complementOrderedTransport R n f hf hd I q).symm.toLinearMap.comp
    ((ambientComplementOpenChartSectionMap R n f hf hd I q).comp
      (projectiveOrderedTransport R n I q).toLinearMap)


theorem ambientComplementOrderedSections_inv
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementOrderedSectionMap R n f hf hd I q
        ((projectiveOrderedSections R n I q).symm w) =
      (complementOrderedSections R n f hf hd I q).symm
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q w) := by
  exact linearEquivSquare_transport_inverse
    (projectiveOrderedTransport R n I q)
    (complementOrderedTransport R n f hf hd I q)
    (projectiveChartSections R n I q)
    (complementChartSections R n f hf hd I q)
    (ambientComplementOpenChartSectionMap R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementOpenChartSections_inv R n f hf hd I q) w


def ambientComplementGeometricRowMap (q a : Nat) :
    OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a →ₗ[R]
      OrderedSections.cochains (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)) a :=
  FiniteOrderedCech.map R
    (OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
    (OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj
        (omega (complementToBase R n f) q)))
    (fun I => ambientComplementOrderedSectionMap R n f hf hd I q) a



theorem ambientComplementGeometricRowMap_comparison (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientComplementGeometricRowMap R n f hf hd q a
      (projectiveRowComponents R n q a x) =
        complementRowComponents R n f hf hd q a
          (ambientStandardCechToComplement R n f hf a q x) := by
  funext I
  exact ambientComplementOrderedSections_inv R n f hf hd I.val q (x I)


theorem ambientComplementGeometricRowMap_comparison_map (q a : Nat) :
    (ambientComplementGeometricRowMap R n f hf hd q a).comp
        (projectiveRowComponents R n q a).toLinearMap =
      (complementRowComponents R n f hf hd q a).toLinearMap.comp
        (ambientStandardCechToComplement R n f hf a q) := by
  apply LinearMap.ext
  intro x
  exact ambientComplementGeometricRowMap_comparison R n f hf hd q a x

end ActualComplementChartComponent

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology


private theorem openRestriction_factor_apply
    {R : Type} [CommRing R] {T : TopCat.{0}} (V : TopologicalSpace.Opens T)
    (F : RSheaf R T) (G : RSheaf R (TopCat.of V))
    (alpha : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat R)
      (CechOpenResolution.inclusion V)).obj G)
    (beta : (V.sheafRestrict (C := ModuleCat R)).obj F ⟶ G)
    (hfactor : alpha = CechOpenResolution.restrictionUnit V F ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).map beta)
    (U : TopologicalSpace.Opens T) (W : TopologicalSpace.Opens (TopCat.of V))
    (hle : W ≤ (TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj U)
    (x : F.obj.obj (op U)) :
    G.obj.map (homOfLE hle).op (alpha.hom.app (op U) x) =
      beta.hom.app (op W)
        (F.obj.map (homOfLE (show V.isOpenEmbedding.functor.obj W ≤ U from by
          rintro z ⟨w, hw, rfl⟩
          exact hle hw)).op x) := by
  let Uv := (TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj U
  let t := (CechOpenResolution.restrictionUnit V F).hom.app (op U) x
  have hf : alpha.hom.app (op U) x = beta.hom.app (op Uv) t :=
    ConcreteCategory.congr_hom
      (congrArg (fun k : F ⟶
        (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj G =>
          k.hom.app (op U)) hfactor) x
  have hn := ConcreteCategory.congr_hom
    (beta.hom.naturality (homOfLE hle).op) t
  have hr :
      (((V.sheafRestrict (C := ModuleCat R)).obj F).obj.map (homOfLE hle).op) t =
        F.obj.map (homOfLE (show V.isOpenEmbedding.functor.obj W ≤ U from by
          rintro z ⟨w, hw, rfl⟩
          exact hle hw)).op x := by
    change F.obj.map _ (F.obj.map _ x) = F.obj.map _ x
    rw [← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  exact (congrArg (G.obj.map (homOfLE hle).op) hf).trans
    (hn.symm.trans (congrArg (beta.hom.app (op W)) hr))

section SectionTransportForPullback

variable {R : Type} [CommRing R]



private theorem crossSpaceSectionTransport
    {T S : TopCat.{0}} (g : S ⟶ T) (F : RSheaf R T) (G : RSheaf R S)
    (α : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj G)
    {U U' : TopologicalSpace.Opens T} {W W' : TopologicalSpace.Opens S}
    (hU : U = U') (hW : W = W')
    (hle : W ≤ (TopologicalSpace.Opens.map g).obj U)
    (hle' : W' ≤ (TopologicalSpace.Opens.map g).obj U')
    (x : F.obj.obj (op U')) :
    (G.obj.mapIso (eqToIso hW).op).toLinearEquiv.symm
      (G.obj.map (homOfLE hle).op
        (α.hom.app (op U) ((F.obj.mapIso (eqToIso hU).op).toLinearEquiv x))) =
      G.obj.map (homOfLE hle').op (α.hom.app (op U') x) := by
  subst U'
  subst W'
  change G.obj.map (𝟙 (op W))
      (G.obj.map (homOfLE hle).op
        (α.hom.app (op U) (F.obj.map (𝟙 (op U)) x))) = _
  rw [G.obj.map_id, F.obj.map_id]
  rfl

variable {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens)

private theorem imageSectionRestriction_le
    (U : X.Opens) (W : V.toScheme.Opens) (h : W ≤ V.ι ⁻¹ᵁ U) :
    V.isOpenEmbedding.functor.obj W ≤ U := by
  rintro x ⟨y, hy, rfl⟩
  exact h hy



private theorem openForms_restrict_section (q : Nat) (U : X.Opens)
    (W : V.toScheme.Opens) (hle : W ≤ V.ι ⁻¹ᵁ U)
    (x : SecR pX (omega pX q) U) :
    (((baseLinear (V.ι ≫ pX)).obj (omega (V.ι ≫ pX) q)).obj.map
      (homOfLE hle).op)
      ((((deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q).hom.app
        (op U)) x) =
      (openFormsIso pX V q).hom.hom.app (op W)
        ((((baseLinear pX).obj (omega pX q)).obj.map
          (homOfLE (imageSectionRestriction_le V U W hle)).op) x) := by
  exact openRestriction_factor_apply V
    ((baseLinear pX).obj (omega pX q))
    ((baseLinear (V.ι ≫ pX)).obj (omega (V.ι ≫ pX) q))
    ((deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q)
    (openFormsIso pX V q).hom (openForms_factor pX V q) U W hle x


end SectionTransportForPullback

section ActualComplementOrderedGeometricMap

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem complementOrderedSection_le (I : StandardIntersectionIndex n) :
    I.val.inf (complementOrderedCover R n f).opens ≤
      (complementOpen R n f).ι ⁻¹ᵁ I.val.inf (projectiveOrderedCover R n).opens := by
  have h := (map_finset_inf
    (CechOpenResolution.inclusion (complementOpen R n f)).frameHom I.val
      (projectiveCover R n)).symm
  exact h.le



private theorem ambientComplementOrderedSectionMap_actual
    (I : StandardIntersectionIndex n) (q : Nat)
    (x : OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    ambientComplementOrderedSectionMap R n f hf hd I q x =
      (((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)).obj.map
        (homOfLE (complementOrderedSection_le R n f I)).op)
        ((((deRhamPullbackComplex (complementOpen R n f).ι rfl).f q).hom.app
          (op (I.val.inf (projectiveOrderedCover R n).opens))) x) := by
  exact crossSpaceSectionTransport (complementOpen R n f).ι.base
    ((baseLinear (toBase R n)).obj (omega (toBase R n) q))
    ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q))
    ((deRhamPullbackComplex (complementOpen R n f).ι rfl).f q)
    ((projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm)
    (complementAffineInclusion_range R n f hf hd I)
    (affineChartPullbackRange_le R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) (complementOpen R n f).ι
      (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
      (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I))
      (ambientComplementChart_open R n f hf hd I))
    (complementOrderedSection_le R n f I) x



theorem ambientComplementGeometricRowMap_open (q a : Nat)
    (x : OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) :
    ambientComplementGeometricRowMap R n f hf hd q a x =
      OrderedSections.map (complementOrderedCover R n f)
        (openFormsIso (toBase R n) (complementOpen R n f) q).hom a
        (CechProducts.restrictionTerm (projectiveOrderedCover R n)
          (complementOpen R n f) ((deRham (toBase R n)).X q) a x) := by
  funext I
  change ambientComplementOrderedSectionMap R n f hf hd I.val q (x I) = _
  rw [ambientComplementOrderedSectionMap_actual]
  exact openForms_restrict_section (toBase R n) (complementOpen R n f) q
    (I.val.val.inf (projectiveOrderedCover R n).opens)
    (I.val.val.inf (complementOrderedCover R n f).opens)
    (complementOrderedSection_le R n f I.val) (x I)

end ActualComplementOrderedGeometricMap

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section LiteralAmbientTotalSquare

variable {R : Type} [CommRing R]


private theorem cechMap_inject_apply
    {T : TopCat.{0}} {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T J) {K L : RSheafComplex R T} (α : K ⟶ L)
    (a q m : Nat) (h : a + q = m) (x : doubleTerm U K a q) :
    (cechMap U α).f m (cechInject U K a q m h x) =
      cechInject U L a q m h (OrderedSections.map U (α.f q) a x) := by
  exact ConcreteCategory.congr_hom (cechInject_map U α a q m h) x


private theorem openCechDeRhamMap_inject
    {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens)
    {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover (TopCat.of X) J)
    (a q m : Nat) (h : a + q = m) (x : doubleTerm U (deRham pX) a q) :
    (openCechDeRhamMap pX V U).f m (cechInject U (deRham pX) a q m h x) =
      cechInject (U.restrict V) (deRham (V.ι ≫ pX)) a q m h
        (OrderedSections.map (U.restrict V) (openFormsIso pX V q).hom a
          (CechProducts.restrictionTerm U V ((deRham pX).X q) a x)) := by
  let F := (cechMap (U.restrict V) (openDeRhamIso pX V).hom).f m
  have hr := CechProducts.restriction_inject U V (deRham pX) a q m h x
  have hm := cechMap_inject_apply (U.restrict V) (openDeRhamIso pX V).hom
    a q m h (CechProducts.restrictionTerm U V ((deRham pX).X q) a x)
  exact (congrArg F hr).trans hm

variable (R) (n : Nat) {d : Nat} (f : Coordinates R n)
  (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra




theorem ambientComplementTotalTermMap (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
        (projectiveTotalTermMap R n a q m h x) =
      complementTotalTermMap R n f hf hd a q m h
        (ambientStandardCechToComplement R n f hf a q x) := by
  let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
    ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m).hom
  let z : OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a :=
    projectiveRowComponents R n q a x
  have hrow :
      OrderedSections.map (complementOrderedCover R n f)
        (openFormsIso (toBase R n) (complementOpen R n f) q).hom a
        (CechProducts.restrictionTerm (projectiveOrderedCover R n)
          (complementOpen R n f) ((deRham (toBase R n)).X q) a z) =
      complementRowComponents R n f hf hd q a
        (ambientStandardCechToComplement R n f hf a q x) :=
    (ambientComplementGeometricRowMap_open R n f hf hd q a z).symm.trans
      (ambientComplementGeometricRowMap_comparison R n f hf hd q a x)
  have h₁ := congrArg (fun v => F v)
    (projectiveTotalTermMap_apply R n a q m h x)
  have h₂ := openCechDeRhamMap_inject (toBase R n) (complementOpen R n f)
    (projectiveOrderedCover R n) a q m h z
  have h₃ := congrArg
    (fun v => (cechInject (complementOrderedCover R n f)
      (deRham (complementToBase R n f)) a q m h).hom v) hrow
  have h₄ := complementTotalTermMap_apply R n f hf hd a q m h
    (ambientStandardCechToComplement R n f hf a q x)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementTotalForward (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechTotalForms R n a q) :
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
        (projectiveTotalForward R n a q m h x) =
      complementTotalForward R n f hf hd a q m h
        (ambientStandardCechTotalToComplement R n f hf a q x) := by
  exact (Nat.rec
    (motive := fun q => ∀ (a m : Nat) (h : a + q = m)
      (x : AmbientStandardCechTotalForms R n a q),
      (openCechDeRhamMap (toBase R n) (complementOpen R n f)
        (projectiveOrderedCover R n)).f m
          (projectiveTotalForward R n a q m h x) =
        complementTotalForward R n f hf hd a q m h
          (ambientStandardCechTotalToComplement R n f hf a q x))
    (fun a m h x => by
      let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
          (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
        ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n)).f m).hom
      have h₁ := congrArg (fun v => F v) (projectiveTotalForward_zero R n a m h x)
      have h₂ := ambientComplementTotalTermMap R n f hf hd a 0 m h x
      have h₃ := congrArg
        (fun v => (complementTotalTermMap R n f hf hd a 0 m h).hom v)
        (ambientStandardCechTotalToComplement_zero R n f hf a x).symm
      have h₄ := complementTotalForward_zero R n f hf hd a m h
        (ambientStandardCechTotalToComplement R n f hf a 0 x)
      exact h₁.trans (h₂.trans (h₃.trans h₄.symm)))
    (fun q ih a m h x => by
      let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
          (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
        ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n)).f m).hom
      have htail : (a + 1) + q = m := by omega
      let y : IntegralStandardCechTotalForms R n f hf a (q + 1) :=
        (ambientStandardCechToComplement R n f hf a (q + 1) x.1,
          ambientStandardCechTotalToComplement R n f hf (a + 1) q x.2)
      have h₁ := congrArg (fun v => F v)
        (projectiveTotalForward_succ R n a q m h x)
      have h₂ := F.map_add
        ((projectiveTotalTermMap R n a (q + 1) m h).hom x.1)
        (projectiveTotalForward R n (a + 1) q m htail x.2)
      have h₃ := congrArg₂
        (fun (u v : (cech (complementOrderedCover R n f)
          (deRham (complementToBase R n f))).X m) => u + v)
        (ambientComplementTotalTermMap R n f hf hd a (q + 1) m h x.1)
        (ih (a + 1) m htail x.2)
      have h₄ := complementTotalForward_succ R n f hf hd a q m h y
      have h₅ := congrArg
        (fun v => complementTotalForward R n f hf hd a (q + 1) m h v)
        (ambientStandardCechTotalToComplement_succ R n f hf a q x).symm
      exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅))))
    q) a m h x


theorem ambientComplementMap_cech :
    ambientComplementMap R n f hf ≫ (complementDeRhamCechIso R n f hf hd).hom =
      (projectiveDeRhamCechIso R n).hom ≫
        openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  ext x
  change complementTotalForward R n f hf hd 0 m m (by omega)
      (ambientStandardCechTotalToComplement R n f hf 0 m x) =
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
      (projectiveTotalForward R n 0 m m (by omega) x)
  exact (ambientComplementTotalForward R n f hf hd 0 m m (by omega) x).symm



private theorem projectiveDeRhamComparison_hom_factor (m : Nat) :
    (projectiveDeRhamComparison R n m).hom =
      HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m ≫
        (projectiveCechDeRhamComparison R n m).hom := by
  rfl

private theorem complementDeRhamComparison_hom_factor (m : Nat) :
    (complementDeRhamComparison R n f hf hd m).hom =
      HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m ≫
        (complementCechDeRhamComparison R n f hf hd m).hom := by
  rfl

set_option maxHeartbeats 600000 in
-- Inferring the structural maps in the literal pullback statement needs extra reduction.
set_option backward.isDefEq.respectTransparency true in
theorem ambientComplementMap_homology (m : Nat) :
    HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m ≫
      (complementDeRhamComparison R n f hf hd m).hom =
    (projectiveDeRhamComparison R n m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen R n f).ι rfl m) := by
  have hc :
      HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m ≫
        HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m =
      HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m ≫
        HomologicalComplex.homologyMap
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m := by
    exact (HomologicalComplex.homologyMap_comp (ambientComplementMap R n f hf)
      (complementDeRhamCechIso R n f hf hd).hom m).symm.trans
      ((congrArg (fun k => HomologicalComplex.homologyMap k m)
        (ambientComplementMap_cech R n f hf hd)).trans
        (HomologicalComplex.homologyMap_comp (projectiveDeRhamCechIso R n).hom
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m))
  have ho :
      HomologicalComplex.homologyMap
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m ≫
        (complementCechDeRhamComparison R n f hf hd m).hom =
      (projectiveCechDeRhamComparison R n m).hom ≫
        ModuleCat.ofHom (deRhamPullback (complementOpen R n f).ι rfl m) := by
    exact openCechDeRhamComparison (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n) (projectiveDeRham_acyclic R n)
      (complementDeRham_acyclic R n f hf hd) m
  let A : ModuleCat R := (ambientStandardCechTotalComplex R n 0).homology m
  let B : ModuleCat R := (integralStandardCechTotalComplex R n f hf 0).homology m
  let C : ModuleCat R :=
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology m
  let D : ModuleCat R :=
    (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).homology m
  let E : ModuleCat R := HdR (toBase R n) m
  let F : ModuleCat R := HdR (complementToBase R n f) m
  let u : A ⟶ B := HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m
  let b : B ⟶ D :=
    HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m
  let a : A ⟶ C := HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m
  let v : C ⟶ D := HomologicalComplex.homologyMap
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)) m
  let dC : D ⟶ F := (complementCechDeRhamComparison R n f hf hd m).hom
  let c : C ⟶ E := (projectiveCechDeRhamComparison R n m).hom
  let w : E ⟶ F := ModuleCat.ofHom
    (deRhamPullback (pY := toBase R n) (pX := complementToBase R n f)
      (complementOpen R n f).ι rfl m)
  have hU := congrArg (fun z : B ⟶ F => u ≫ z)
    (complementDeRhamComparison_hom_factor R n f hf hd m)
  have hC := congrArg (fun z : A ⟶ D => z ≫ dC) hc
  have hO := congrArg (fun z : C ⟶ F => a ≫ z) ho
  have hP := congrArg (fun z : A ⟶ E => z ≫ w)
    (projectiveDeRhamComparison_hom_factor R n m)
  exact hU.trans ((Category.assoc u b dC).symm.trans
    (hC.trans ((Category.assoc a v dC).trans
      (hO.trans ((Category.assoc a c w).symm.trans hP.symm)))))


theorem ambientComplementMap_homology_apply (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    (complementDeRhamComparison R n f hf hd m).hom
      (HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m x) =
    deRhamPullback (complementOpen R n f).ι rfl m
      ((projectiveDeRhamComparison R n m).hom x) :=
  ConcreteCategory.congr_hom (ambientComplementMap_homology R n f hf hd m) x

end LiteralAmbientTotalSquare

end Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency true








noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section FormCongruence

variable (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower


theorem projectiveFormMapOfHom_comp (phi : A →ₐ[R] B) (psi : B →ₐ[R] C) (q : Nat) :
    (formMapOfHom R B C psi q).comp (formMapOfHom R A B phi q) =
      formMapOfHom R A C (psi.comp phi) q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [LinearMap.comp_apply, formMapOfHom_smul,
    formMapOfHom_exact_wedge, AlgHom.comp_apply]


theorem projectiveFormMapOfHom_id (q : Nat) :
    formMapOfHom R A A (AlgHom.id R A) q = LinearMap.id := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge,
    AlgHom.id_apply, LinearMap.id_apply]



def projectiveFormsCongr (e : A ≃ₐ[R] B) (q : Nat) : Forms R A q ≃ₗ[R] Forms R B q where
  toFun := formMapOfHom R A B e.toAlgHom q
  invFun := formMapOfHom R B A e.symm.toAlgHom q
  left_inv w := by
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by
      ext a
      exact e.symm_apply_apply a
    have h := projectiveFormMapOfHom_comp R A B A e.toAlgHom e.symm.toAlgHom q
    rw [he, projectiveFormMapOfHom_id] at h
    exact LinearMap.congr_fun h w
  right_inv w := by
    have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by
      ext b
      exact e.apply_symm_apply b
    have h := projectiveFormMapOfHom_comp R B A B e.symm.toAlgHom e.toAlgHom q
    rw [he, projectiveFormMapOfHom_id] at h
    exact LinearMap.congr_fun h w
  map_add' := (formMapOfHom R A B e.toAlgHom q).map_add
  map_smul' := (formMapOfHom R A B e.toAlgHom q).map_smul

theorem projectiveFormsCongr_apply (e : A ≃ₐ[R] B) (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R A B e q w = formMapOfHom R A B e.toAlgHom q w := rfl

theorem projectiveFormsCongr_symm_apply (e : A ≃ₐ[R] B) (q : Nat) (w : Forms R B q) :
    (projectiveFormsCongr R A B e q).symm w =
      formMapOfHom R B A e.symm.toAlgHom q w := rfl


theorem projectiveFormsCongr_generator (e : A ≃ₐ[R] B) (q : Nat)
    (a : A) (t : Fin q → A) :
    projectiveFormsCongr R A B e q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        e a • exteriorPower.ιMulti B q (fun i => D R B (e (t i))) := by
  change formMapOfHom R A B e.toAlgHom q _ = _
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl


theorem projectiveFormsCongr_symm_generator (e : A ≃ₐ[R] B) (q : Nat)
    (b : B) (t : Fin q → B) :
    (projectiveFormsCongr R A B e q).symm
      (b • exteriorPower.ιMulti B q (fun i => D R B (t i))) =
        e.symm b • exteriorPower.ιMulti A q (fun i => D R A (e.symm (t i))) := by
  change formMapOfHom R B A e.symm.toAlgHom q _ = _
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl

end FormCongruence

section HomogeneousScalarAction

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (G : Nat -> Submodule R A) [GradedAlgebra G] (M : Submonoid A)
variable (c : R →+* G 0) (hc : ∀ r, (c r : A) = algebraMap R A r)

include hc in
theorem homogeneousLocalization_coefficient_smul (r : R) (z : HomogeneousLocalization G M) :
    r • z = HomogeneousLocalization.fromZeroRingHom G M (c r) * z := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_smul, HomogeneousLocalization.val_mul]
  change r • z.val = (Localization.mk (c r : A) 1) * z.val
  rw [hc r, Localization.mk_algebraMap, Algebra.smul_def]

end HomogeneousScalarAction

section ActualTensorChart

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


theorem projectiveIntersectionCoefficientMap_algebraMap
    (I : StandardIntersectionIndex n) (r : R) :
    projectiveIntersectionCoefficientMap R n (algebraMap R S) I
      (algebraMap R (StandardIntersectionRing R n I.val) r) =
        algebraMap S (StandardIntersectionRing S n I.val) (algebraMap R S r) := by
  rw [← intersectionEquation_constant R n I r,
    projectiveIntersectionCoefficientMap_equation]
  simpa only [MvPolynomial.map_C] using
    intersectionEquation_constant S n I (algebraMap R S r)


theorem projectiveIntersectionTensorIso_tmul (I : StandardIntersectionIndex n)
    (s : S) (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionTensorIso R S n I (s ⊗ₜ[R] a) =
      s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a := by
  calc
    projectiveIntersectionTensorIso R S n I (s ⊗ₜ[R] a) =
        projectiveIntersectionTensorIso R S n I
          (algebraMap S (S ⊗[R] StandardIntersectionRing R n I.val) s *
            ((1 : S) ⊗ₜ[R] a)) := by
      congr 1
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = algebraMap S (StandardIntersectionRing S n I.val) s *
        projectiveIntersectionCoefficientMap R n (algebraMap R S) I a := by
      rw [map_mul, AlgEquiv.commutes, projectiveIntersectionTensorIso_right]
    _ = _ :=
      (homogeneousLocalization_coefficient_smul S (Coordinates S n) (grading S n)
        (Submonoid.powers (intersectionMonomial S n I.val)) (constants S n)
        (fun _ => rfl) s
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)).symm


theorem projectiveIntersectionTensorIso_symm_coefficient (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    (projectiveIntersectionTensorIso R S n I).symm
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        (1 : S) ⊗ₜ[R] a := by
  apply (projectiveIntersectionTensorIso R S n I).injective
  rw [AlgEquiv.apply_symm_apply, projectiveIntersectionTensorIso_right]


theorem projectiveIntersectionTensorIso_symm_smul_coefficient
    (I : StandardIntersectionIndex n) (s : S) (a : StandardIntersectionRing R n I.val) :
    (projectiveIntersectionTensorIso R S n I).symm
      (s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        s ⊗ₜ[R] a := by
  apply (projectiveIntersectionTensorIso R S n I).injective
  rw [AlgEquiv.apply_symm_apply, projectiveIntersectionTensorIso_tmul]


def projectiveTensorChartFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    Forms S (S ⊗[R] StandardIntersectionRing R n I.val) q ≃ₗ[S]
      Forms S (StandardIntersectionRing S n I.val) q :=
  projectiveFormsCongr S _ _ (projectiveIntersectionTensorIso R S n I) q

theorem projectiveTensorChartFormsEquiv_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveTensorChartFormsEquiv R S n I q
      ((s ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] StandardIntersectionRing R n I.val) q
        (fun i => D S (S ⊗[R] StandardIntersectionRing R n I.val) ((1 : S) ⊗ₜ[R] t i))) =
      (s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  rw [projectiveTensorChartFormsEquiv, projectiveFormsCongr_generator,
    projectiveIntersectionTensorIso_tmul]
  simp only [projectiveIntersectionTensorIso_right]

theorem projectiveTensorChartFormsEquiv_symm_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    (projectiveTensorChartFormsEquiv R S n I q).symm
      ((s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) =
      (s ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] StandardIntersectionRing R n I.val) q
        (fun i => D S (S ⊗[R] StandardIntersectionRing R n I.val) ((1 : S) ⊗ₜ[R] t i)) := by
  apply (projectiveTensorChartFormsEquiv R S n I q).injective
  rw [LinearEquiv.apply_symm_apply, projectiveTensorChartFormsEquiv_generator]

end ActualTensorChart

end Projective.GeometricCohomology







noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology



theorem projectiveRingHom_ext_of_specMap {A B : Type} [CommRing A] [CommRing B]
    (F G : A →+* B)
    (h : Spec.map (CommRingCat.ofHom F) = Spec.map (CommRingCat.ofHom G)) : F = G := by
  apply RingHom.ext
  intro a
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).injective
  calc
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv (F a) =
        (Spec.map (CommRingCat.ofHom F)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom F)) a
    _ = (Spec.map (CommRingCat.ofHom G)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by rw [h]
    _ = (Scheme.ΓSpecIso (CommRingCat.of B)).inv (G a) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom G)) a).symm

section CoefficientRestriction

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] (n : Nat) (c : R →+* S)


@[reassoc]
theorem projectiveAffineInclusion_coefficientRingHom (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n c I)) ≫
        projectiveAffineInclusion R n I =
      projectiveAffineInclusion S n I ≫ projectiveCoefficientMap R n c := by
  simp only [projectiveAffineInclusion, projectiveIntersectionIso_inv_ι]
  exact (projectiveIntersectionCoefficientMap_awayι R n c I).symm


theorem projectiveIntersectionCoefficientMap_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveIntersectionCoefficientMap R n c J).comp
        (standardIntersectionMap R n hIJ).toRingHom =
      (standardIntersectionMap S n hIJ).toRingHom.comp
        (projectiveIntersectionCoefficientMap R n c I) := by
  apply projectiveRingHom_ext_of_specMap
  simp only [CommRingCat.ofHom_comp, Spec.map_comp]
  apply (cancel_mono (projectiveAffineInclusion R n I)).1
  simp only [Category.assoc, projectiveAffineInclusion_restrict,
    projectiveAffineInclusion_coefficientRingHom]
  rw [← Category.assoc, projectiveAffineInclusion_restrict]

theorem projectiveIntersectionCoefficientMap_restrict_apply
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionCoefficientMap R n c J (standardIntersectionMap R n hIJ a) =
      standardIntersectionMap S n hIJ (projectiveIntersectionCoefficientMap R n c I a) :=
  RingHom.congr_fun (projectiveIntersectionCoefficientMap_restrict R S n c hIJ) a



theorem projectiveComplementIntersectionCoefficientMap_restrict
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveComplementIntersectionCoefficientMap R n c f hf J).comp
        (standardComplementIntersectionMap R n f hf hIJ).toRingHom =
      (standardComplementIntersectionMap S n (MvPolynomial.map c f) (hf.map c) hIJ).toRingHom.comp
        (projectiveComplementIntersectionCoefficientMap R n c f hf I) := by
  apply projectiveRingHom_ext_of_specMap
  simp only [CommRingCat.ofHom_comp, Spec.map_comp]
  apply (cancel_mono (projectiveComplementIntersectionι R n f hf I)).1
  simp only [Category.assoc, standardComplementIntersectionMap_ι,
    ← projectiveComplementIntersectionCoefficientMap_ι]
  rw [← Category.assoc, standardComplementIntersectionMap_ι]

theorem projectiveComplementIntersectionCoefficientMap_restrict_apply
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (a : StandardComplementIntersectionRing R n f hf I) :
    projectiveComplementIntersectionCoefficientMap R n c f hf J
        (standardComplementIntersectionMap R n f hf hIJ a) =
      standardComplementIntersectionMap S n (MvPolynomial.map c f) (hf.map c) hIJ
        (projectiveComplementIntersectionCoefficientMap R n c f hf I a) :=
  RingHom.congr_fun
    (projectiveComplementIntersectionCoefficientMap_restrict R S n c f hf hIJ) a

end CoefficientRestriction

end Projective.GeometricCohomology






noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

section GeneralDerivativeGenerators

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]



theorem projectiveGeneralDerivative_generator (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      exteriorPower.ιMulti A (q + 1)
        (fun i => KaehlerDifferential.D R A ((Fin.cons a t : Fin (q + 1) → A) i)) := by
  let p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A))
  let e (r : Nat) := omegaChartSections p (𝟙 (Spec (CommRingCat.of A)))
    (Category.id_comp p) r
  let w : Forms R A q :=
    a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))
  let dw : Forms R A (q + 1) :=
    exteriorPower.ιMulti A (q + 1)
      (fun i => KaehlerDifferential.D R A ((Fin.cons a t : Fin (q + 1) → A) i))
  have hd := ConcreteCategory.congr_hom
    (omegaDifferential_affine_map p (𝟙 (Spec (CommRingCat.of A)))
      (Category.id_comp p) q) ((e q).symm w)
  change e (q + 1)
      ((omegaDifferential p q).hom.app
        (op (Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))))) ((e q).symm w)) =
    generalExteriorDerivative R A q (e q ((e q).symm w)) at hd
  have hg := omegaDifferential_affine_generator p
    (𝟙 (Spec (CommRingCat.of A))) (Category.id_comp p) q a t
  change (omegaDifferential p q).hom.app
    (op (Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))))) ((e q).symm w) =
      (e (q + 1)).symm dw at hg
  rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hd
  exact hd.symm

variable (B : Type) [CommRing B] [Algebra R B]



theorem projectiveFormMapOfHom_generalDifferential (φ : A →ₐ[R] B) (q : Nat)
    (w : Forms R A q) :
    formMapOfHom R A B φ (q + 1) (generalExteriorDerivative R A q w) =
      generalExteriorDerivative R B q (formMapOfHom R A B φ q w) := by
  have h : (formMapOfHom R A B φ (q + 1)).comp (generalExteriorDerivative R A q) =
      (generalExteriorDerivative R B q).comp (formMapOfHom R A B φ q) := by
    apply forms_linearMap_ext_general R A q
    intro a t
    change formMapOfHom R A B φ (q + 1)
        (generalExteriorDerivative R A q
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) =
      generalExteriorDerivative R B q
        (formMapOfHom R A B φ q
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))))
    rw [projectiveGeneralDerivative_generator, formMapOfHom_exact_wedge,
      formMapOfHom_smul, formMapOfHom_exact_wedge, projectiveGeneralDerivative_generator]
    apply congrArg (exteriorPower.ιMulti B (q + 1))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact LinearMap.congr_fun h w


theorem projectiveFormMapOfHom_generalDifferential_map (φ : A →ₐ[R] B) (q : Nat) :
    (formMapOfHom R A B φ (q + 1)).comp (generalExteriorDerivative R A q) =
      (generalExteriorDerivative R B q).comp (formMapOfHom R A B φ q) := by
  apply LinearMap.ext
  intro w
  exact projectiveFormMapOfHom_generalDifferential R A B φ q w

end GeneralDerivativeGenerators

end Projective.GeometricCohomology











noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section LegacyPrincipalLocalization

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
  Algebra.TensorProduct.rightAlgebra
  LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization



theorem legacyTensorIntersectionEquation (I : StandardIntersectionIndex n) :
    projectiveIntersectionTensorIso R K n I
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I)) =
      standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I := by
  change projectiveIntersectionTensorIso R K n I
    ((1 : K) ⊗ₜ[R] standardIntersectionEquation R n f hf I) = _
  rw [projectiveIntersectionTensorIso_right,
    projectiveIntersectionCoefficientMap_equation]




def legacyComplementIntersectionTensorIso (I : StandardIntersectionIndex n) :
    TensorStandardComplementIntersectionRing R K n f hf I ≃ₐ[K]
      StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I :=
  IsLocalization.algEquivOfAlgEquiv
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (projectiveIntersectionTensorIso R K n I)
    (show (Submonoid.powers
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I))).map
        (projectiveIntersectionTensorIso R K n I) =
      Submonoid.powers
        (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) by
      rw [Submonoid.map_powers, legacyTensorIntersectionEquation])


theorem legacyComplementIntersectionTensorIso_regular (I : StandardIntersectionIndex n)
    (a : TensorStandardIntersectionRing R K n I) :
    legacyComplementIntersectionTensorIso R K n f hf I
        (algebraMap (TensorStandardIntersectionRing R K n I)
          (TensorStandardComplementIntersectionRing R K n f hf I) a) =
      algebraMap (StandardIntersectionRing K n I.val)
        (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I)
        (projectiveIntersectionTensorIso R K n I a) := by
  exact IsLocalization.algEquivOfAlgEquiv_eq
    (show (Submonoid.powers
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I))).map
        (projectiveIntersectionTensorIso R K n I) =
      Submonoid.powers
        (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) by
      rw [Submonoid.map_powers, legacyTensorIntersectionEquation]) a


theorem legacyComplementIntersectionTensorIso_inv_regular
    (I : StandardIntersectionIndex n) (a : StandardIntersectionRing K n I.val) :
    (legacyComplementIntersectionTensorIso R K n f hf I).symm
        (algebraMap (StandardIntersectionRing K n I.val)
          (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) I) a) =
      algebraMap (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I)
        ((projectiveIntersectionTensorIso R K n I).symm a) := by
  apply (legacyComplementIntersectionTensorIso R K n f hf I).injective
  rw [AlgEquiv.apply_symm_apply, legacyComplementIntersectionTensorIso_regular,
    AlgEquiv.apply_symm_apply]



theorem legacyComplementIntersectionTensorIso_right (I : StandardIntersectionIndex n)
    (a : StandardComplementIntersectionRing R n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf I ((1 : K) ⊗ₜ[R] a) =
      projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a := by
  let F : StandardComplementIntersectionRing R n f hf I →+*
      StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I :=
    (legacyComplementIntersectionTensorIso R K n f hf I).toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        StandardComplementIntersectionRing R n f hf I →ₐ[R]
          TensorStandardComplementIntersectionRing R K n f hf I).toRingHom
  have hF : F =
      projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (standardIntersectionEquation R n f hf I))
    apply RingHom.ext
    intro b
    change legacyComplementIntersectionTensorIso R K n f hf I
      ((1 : K) ⊗ₜ[R] algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) b) = _
    change legacyComplementIntersectionTensorIso R K n f hf I
      (algebraMap (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) ((1 : K) ⊗ₜ[R] b)) = _
    rw [legacyComplementIntersectionTensorIso_regular, projectiveIntersectionTensorIso_right]
    exact (projectiveComplementIntersectionCoefficientMap_map R n
      (algebraMap R K) f hf I b).symm
  exact RingHom.congr_fun hF a


theorem legacyComplementIntersectionTensorIso_tmul (I : StandardIntersectionIndex n)
    (s : K) (a : StandardComplementIntersectionRing R n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf I (s ⊗ₜ[R] a) =
      s • projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a := by
  calc
    legacyComplementIntersectionTensorIso R K n f hf I (s ⊗ₜ[R] a) =
        legacyComplementIntersectionTensorIso R K n f hf I (s • ((1 : K) ⊗ₜ[R] a)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = s • legacyComplementIntersectionTensorIso R K n f hf I ((1 : K) ⊗ₜ[R] a) :=
      (legacyComplementIntersectionTensorIso R K n f hf I).toLinearEquiv.map_smul s _
    _ = _ := by rw [legacyComplementIntersectionTensorIso_right]


theorem legacyComplementIntersectionTensorIso_symm_smul_coefficient
    (I : StandardIntersectionIndex n) (s : K)
    (a : StandardComplementIntersectionRing R n f hf I) :
    (legacyComplementIntersectionTensorIso R K n f hf I).symm
      (s • projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a) =
        s ⊗ₜ[R] a := by
  apply (legacyComplementIntersectionTensorIso R K n f hf I).injective
  rw [AlgEquiv.apply_symm_apply, legacyComplementIntersectionTensorIso_tmul]

end LegacyPrincipalLocalization

section LiteralCochainClasses

variable {k : Type} [CommRing k]


abbrev literalCochainCycles (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :=
  LinearMap.ker (C.d m (m + 1)).hom


def literalCochainCyclesLift (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    ModuleCat.of k (literalCochainCycles C m) ⟶ C.cycles m :=
  C.liftCycles (ModuleCat.ofHom (literalCochainCycles C m).subtype) (m + 1)
    (by simp) (by
      apply ModuleCat.hom_ext
      ext x
      exact x.property)

@[reassoc (attr := simp)]
theorem literalCochainCyclesLift_i (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    literalCochainCyclesLift C m ≫ C.iCycles m =
      ModuleCat.ofHom (literalCochainCycles C m).subtype := by
  simp [literalCochainCyclesLift]


def literalCochainClass (C : CochainComplex (ModuleCat k) Nat) (m : Nat)
    (x : literalCochainCycles C m) : C.homology m :=
  C.homologyπ m (literalCochainCyclesLift C m x)


def literalCochainCyclesMap {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) : literalCochainCycles C m →ₗ[k] literalCochainCycles D m :=
  ((F.f m).hom.comp (literalCochainCycles C m).subtype).codRestrict
    (literalCochainCycles D m) (by
      intro x
      have h := ConcreteCategory.congr_hom (F.comm m (m + 1)) x.val
      change D.d m (m + 1) (F.f m x.val) = F.f (m + 1) (C.d m (m + 1) x.val) at h
      rw [x.property, map_zero] at h
      exact h)

@[simp]
theorem literalCochainCyclesMap_val {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) (x : literalCochainCycles C m) :
    (literalCochainCyclesMap F m x).val = F.f m x.val := rfl

@[reassoc]
theorem literalCochainCyclesLift_naturality {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) :
    literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m =
      ModuleCat.ofHom (literalCochainCyclesMap F m) ≫ literalCochainCyclesLift D m := by
  apply (cancel_mono (D.iCycles m)).1
  simp [Category.assoc, literalCochainCyclesMap] <;> rfl


theorem literalCochainClass_naturality {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) (x : literalCochainCycles C m) :
    HomologicalComplex.homologyMap F m (literalCochainClass C m x) =
      literalCochainClass D m (literalCochainCyclesMap F m x) := by
  have h : literalCochainCyclesLift C m ≫ C.homologyπ m ≫
      HomologicalComplex.homologyMap F m =
      ModuleCat.ofHom (literalCochainCyclesMap F m) ≫
        literalCochainCyclesLift D m ≫ D.homologyπ m := by
    calc
      literalCochainCyclesLift C m ≫ C.homologyπ m ≫
          HomologicalComplex.homologyMap F m =
          literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m ≫
            D.homologyπ m := by rw [HomologicalComplex.homologyπ_naturality]
      _ = (literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m) ≫
            D.homologyπ m := (Category.assoc _ _ _).symm
      _ = (ModuleCat.ofHom (literalCochainCyclesMap F m) ≫
            literalCochainCyclesLift D m) ≫ D.homologyπ m := by
              rw [literalCochainCyclesLift_naturality]
      _ = _ := Category.assoc _ _ _
  exact ConcreteCategory.congr_hom h x

end LiteralCochainClasses

section LegacyChainMap

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)


def tensorAmbientComplementMap (a : Nat) :
    tensorAmbientStandardCechTotalComplex R K n a ⟶
      standardCechTotalComplex R K n f hf a :=
  CochainComplex.ofHom
    (fun m => ModuleCat.ofHom
      (tensorAmbientStandardCechTotalToComplement R K n f hf a m))
    (fun m => by
      rw [tensorAmbientStandardCechTotalComplex_d, standardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      ext x
      exact (tensorAmbientStandardCechTotalToComplement_differential R K n f hf a m x).symm)

@[simp]
theorem tensorAmbientComplementMap_f (a m : Nat) :
    (tensorAmbientComplementMap R K n f hf a).f m =
      ModuleCat.ofHom (tensorAmbientStandardCechTotalToComplement R K n f hf a m) := rfl


def tensorAmbientComplementHomologyMap (a m : Nat) :
    (tensorAmbientStandardCechTotalComplex R K n a).homology m ⟶
      (standardCechTotalComplex R K n f hf a).homology m :=
  HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf a) m


theorem tensorAmbientComplementMap_closed (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    standardCechTotalDifferential R K n f hf a m
      (tensorAmbientStandardCechTotalToComplement R K n f hf a m x) = 0 := by
  rw [← tensorAmbientStandardCechTotalToComplement_differential, hx, map_zero]


def tensorAmbientComplementCycleMap (a m : Nat) :
    LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m) →ₗ[K]
      LinearMap.ker (standardCechTotalDifferential R K n f hf a m) :=
  ((tensorAmbientStandardCechTotalToComplement R K n f hf a m).comp
    (LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m)).subtype).codRestrict
    (LinearMap.ker (standardCechTotalDifferential R K n f hf a m))
    (fun x => tensorAmbientComplementMap_closed R K n f hf a m x.val x.property)

@[simp]
theorem tensorAmbientComplementCycleMap_val (a m : Nat)
    (x : LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m)) :
    (tensorAmbientComplementCycleMap R K n f hf a m x).val =
      tensorAmbientStandardCechTotalToComplement R K n f hf a m x.val := rfl


theorem tensorAmbientComplementMap_primitive (a m : Nat)
    (y : TensorAmbientStandardCechPrimitiveForms R K n a m) :
    ∃ z : StandardCechPrimitiveForms R K n f hf a m,
      tensorAmbientStandardCechTotalToComplement R K n f hf a m
          (tensorAmbientStandardCechPrimitiveDifferential R K n a m y) =
        standardCechPrimitiveDifferential R K n f hf a m z := by
  cases m with
  | zero =>
      refine ⟨PUnit.unit, ?_⟩
      exact map_zero _
  | succ m =>
      refine ⟨tensorAmbientStandardCechTotalToComplement R K n f hf a m y, ?_⟩
      exact tensorAmbientStandardCechTotalToComplement_differential R K n f hf a m y


def tensorAmbientCechClass (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    (tensorAmbientStandardCechTotalComplex R K n a).homology m :=
  literalCochainClass (tensorAmbientStandardCechTotalComplex R K n a) m
    ⟨x, by
      change (tensorAmbientStandardCechTotalComplex R K n a).d m (m + 1) x = 0
      rw [tensorAmbientStandardCechTotalComplex_d]
      exact hx⟩


def legacyComplementCechClass (a m : Nat)
    (x : StandardCechTotalForms R K n f hf a m)
    (hx : standardCechTotalDifferential R K n f hf a m x = 0) :
    (standardCechTotalComplex R K n f hf a).homology m :=
  literalCochainClass (standardCechTotalComplex R K n f hf a) m
    ⟨x, by
      change (standardCechTotalComplex R K n f hf a).d m (m + 1) x = 0
      rw [standardCechTotalComplex_d]
      exact hx⟩


theorem tensorAmbientComplementHomologyMap_class (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    tensorAmbientComplementHomologyMap R K n f hf a m
        (tensorAmbientCechClass R K n a m x hx) =
      legacyComplementCechClass R K n f hf a m
        (tensorAmbientStandardCechTotalToComplement R K n f hf a m x)
        (tensorAmbientComplementMap_closed R K n f hf a m x hx) := by
  exact literalCochainClass_naturality (tensorAmbientComplementMap R K n f hf a) m _

end LegacyChainMap

end Projective.GeometricCohomology











noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section FormCongruenceLocalization

variable (R A B C E : Type) [CommRing R] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra R E] [Algebra A B] [Algebra C E]
  [IsScalarTower R A B] [IsScalarTower R C E]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem projectiveFormsCongr_localization
    (T : Submonoid A) (T' : Submonoid C) [IsLocalization T B] [IsLocalization T' E]
    (e : A ≃ₐ[R] C) (e' : B ≃ₐ[R] E)
    (h : ∀ a, e' (algebraMap A B a) = algebraMap C E (e a))
    (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R B E e' q (formMap R A B q w) =
      formMap R C E q (projectiveFormsCongr R A C e q w) := by
  have hh : e'.toAlgHom.comp (IsScalarTower.toAlgHom R A B) =
      (IsScalarTower.toAlgHom R C E).comp e.toAlgHom := by
    ext a
    exact h a
  have hm :
      (formMapOfHom R B E e'.toAlgHom q).comp
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q) =
      (formMapOfHom R C E (IsScalarTower.toAlgHom R C E) q).comp
        (formMapOfHom R A C e.toAlgHom q) := by
    rw [projectiveFormMapOfHom_comp, projectiveFormMapOfHom_comp, hh]
  rw [localizationFormMapOfHom_eq R A B T q,
    localizationFormMapOfHom_eq R C E T' q] at hm
  exact LinearMap.congr_fun hm w


theorem projectiveFormsCongr_generalDifferential (e : A ≃ₐ[R] C) (q : Nat)
    (w : Forms R A q) :
    projectiveFormsCongr R A C e (q + 1) (generalExteriorDerivative R A q w) =
      generalExteriorDerivative R C q (projectiveFormsCongr R A C e q w) :=
  projectiveFormMapOfHom_generalDifferential R A C e.toAlgHom q w


theorem projectiveFormsCongr_symm_generalDifferential (e : A ≃ₐ[R] C) (q : Nat)
    (w : Forms R C q) :
    (projectiveFormsCongr R A C e (q + 1)).symm (generalExteriorDerivative R C q w) =
      generalExteriorDerivative R A q ((projectiveFormsCongr R A C e q).symm w) :=
  projectiveFormMapOfHom_generalDifferential R C A e.symm.toAlgHom q w

end FormCongruenceLocalization

-- Replace the complete section LegacyFormComponents with this section.

section LegacyFormComponents

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


def legacyTensorComplementChartFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q ≃ₗ[K]
      Forms K (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) q :=
  projectiveFormsCongr K _ _ (legacyComplementIntersectionTensorIso R K n f hf I) q



theorem projectiveTensorChartFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardIntersectionRing R K n I) q) :
    projectiveTensorChartFormsEquiv R K n I (q + 1)
      (exteriorDerivative K (TensorStandardIntersectionRing R K n I)
        (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)) q w) =
      exteriorDerivative K (StandardIntersectionRing K n I.val)
        (standardIntersectionPolynomial K n I) q
        (projectiveTensorChartFormsEquiv R K n I q w) := by
  exact formMapOfHom_exteriorDerivative K
    (TensorStandardIntersectionRing R K n I) (StandardIntersectionRing K n I.val)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (standardIntersectionPolynomial K n I)
    (projectiveIntersectionTensorIso R K n I).toAlgHom q w



theorem legacyTensorComplementChartFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf I (q + 1)
      (exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
        (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
        q w) =
      exteriorDerivative K
        (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I)
        (standardComplementIntersectionPolynomial K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) q
        (legacyTensorComplementChartFormsEquiv R K n f hf I q w) := by
  exact formMapOfHom_exteriorDerivative K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
    (standardComplementIntersectionPolynomial K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (legacyComplementIntersectionTensorIso R K n f hf I).toAlgHom q w


theorem legacyTensorChartFormsEquiv_toComplement (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardIntersectionRing R K n I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf I q
      (formMap K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) q w) =
    formMap K (StandardIntersectionRing K n I.val)
      (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) q
      (projectiveTensorChartFormsEquiv R K n I q w) :=
  projectiveFormsCongr_localization K _ _ _ _
    (Submonoid.powers (algebraMap (StandardIntersectionRing R n I.val)
      (TensorStandardIntersectionRing R K n I) (standardIntersectionEquation R n f hf I)))
    (Submonoid.powers (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I))
    (projectiveIntersectionTensorIso R K n I)
    (legacyComplementIntersectionTensorIso R K n f hf I)
    (legacyComplementIntersectionTensorIso_regular R K n f hf I) q w


def legacyTensorAmbientRowEquiv (a q : Nat) :
    TensorAmbientStandardCechForms R K n a q ≃ₗ[K] AmbientStandardCechForms K n a q :=
  LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
    projectiveTensorChartFormsEquiv R K n I.val q


def legacyTensorComplementRowEquiv (a q : Nat) :
    StandardCechForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q :=
  LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
    legacyTensorComplementChartFormsEquiv R K n f hf I.val q

theorem legacyTensorAmbientRowEquiv_apply (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) (I : StandardCechIndex n a) :
    legacyTensorAmbientRowEquiv R K n a q x I =
      projectiveTensorChartFormsEquiv R K n I.val q (x I) := rfl

theorem legacyTensorComplementRowEquiv_apply (a q : Nat)
    (x : StandardCechForms R K n f hf a q) (I : StandardCechIndex n a) :
    legacyTensorComplementRowEquiv R K n f hf a q x I =
      legacyTensorComplementChartFormsEquiv R K n f hf I.val q (x I) := rfl


theorem legacyTensorRowEquiv_toComplement (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorComplementRowEquiv R K n f hf a q
      (tensorAmbientStandardCechToComplement R K n f hf a q x) =
      ambientStandardCechToComplement K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  funext I
  exact legacyTensorChartFormsEquiv_toComplement R K n f hf I.val q (x I)


def legacyTensorAmbientTotalEquiv (a q : Nat) :
    TensorAmbientStandardCechTotalForms R K n a q ≃ₗ[K]
      AmbientStandardCechTotalForms K n a q :=
  Nat.rec
    (motive := fun q => ∀ a, TensorAmbientStandardCechTotalForms R K n a q ≃ₗ[K]
      AmbientStandardCechTotalForms K n a q)
    (fun a => legacyTensorAmbientRowEquiv R K n a 0)
    (fun q ih a => (legacyTensorAmbientRowEquiv R K n a (q + 1)).prodCongr (ih (a + 1)))
    q a


def legacyTensorComplementTotalEquiv (a q : Nat) :
    StandardCechTotalForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q :=
  Nat.rec
    (motive := fun q => ∀ a, StandardCechTotalForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q)
    (fun a => legacyTensorComplementRowEquiv R K n f hf a 0)
    (fun q ih a =>
      (legacyTensorComplementRowEquiv R K n f hf a (q + 1)).prodCongr (ih (a + 1)))
    q a

theorem legacyTensorAmbientTotalEquiv_zero (a : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a 0) :
    legacyTensorAmbientTotalEquiv R K n a 0 x = legacyTensorAmbientRowEquiv R K n a 0 x := rfl

theorem legacyTensorAmbientTotalEquiv_succ (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a (q + 1)) :
    legacyTensorAmbientTotalEquiv R K n a (q + 1) x =
      (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1,
        legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2) := rfl

theorem legacyTensorComplementTotalEquiv_zero (a : Nat)
    (x : StandardCechTotalForms R K n f hf a 0) :
    legacyTensorComplementTotalEquiv R K n f hf a 0 x =
      legacyTensorComplementRowEquiv R K n f hf a 0 x := rfl

theorem legacyTensorComplementTotalEquiv_succ (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a (q + 1)) :
    legacyTensorComplementTotalEquiv R K n f hf a (q + 1) x =
      (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x.1,
        legacyTensorComplementTotalEquiv R K n f hf (a + 1) q x.2) := rfl



theorem legacyTensorTotalEquiv_toComplement (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    legacyTensorComplementTotalEquiv R K n f hf a q
      (tensorAmbientStandardCechTotalToComplement R K n f hf a q x) =
      ambientStandardCechTotalToComplement K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q (legacyTensorAmbientTotalEquiv R K n a q x) := by
  induction q generalizing a with
  | zero => exact legacyTensorRowEquiv_toComplement R K n f hf a 0 x
  | succ q ih =>
      change
        (legacyTensorComplementRowEquiv R K n f hf a (q + 1)
            (tensorAmbientStandardCechToComplement R K n f hf a (q + 1) x.1),
          legacyTensorComplementTotalEquiv R K n f hf (a + 1) q
            (tensorAmbientStandardCechTotalToComplement R K n f hf (a + 1) q x.2)) =
        (ambientStandardCechToComplement K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) a (q + 1)
            (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1),
          ambientStandardCechTotalToComplement K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) (a + 1) q
            (legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2))
      exact Prod.ext (legacyTensorRowEquiv_toComplement R K n f hf a (q + 1) x.1)
        (ih (a + 1) x.2)

end LegacyFormComponents

end Projective.GeometricCohomology

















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


/-!
## Legacy tensor comparison, its restriction square, and representatives
-/


noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct BigOperators
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section FormsFunctorialLaws

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (R A B C E : Type) [CommRing R] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra R E]

theorem projectiveFormsCongr_natural
    (eA : A ≃ₐ[R] C) (eB : B ≃ₐ[R] E)
    (φ : A →ₐ[R] B) (ψ : C →ₐ[R] E)
    (h : ∀ a, eB (φ a) = ψ (eA a)) (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R B E eB q (formMapOfHom R A B φ q w) =
      formMapOfHom R C E ψ q (projectiveFormsCongr R A C eA q w) := by
  have hs : eB.toAlgHom.comp φ = ψ.comp eA.toAlgHom := by
    apply AlgHom.ext
    exact h
  have h₁ := projectiveFormMapOfHom_comp R A B E φ eB.toAlgHom q
  have h₂ := projectiveFormMapOfHom_comp R A C E eA.toAlgHom ψ q
  have he : (formMapOfHom R B E eB.toAlgHom q).comp (formMapOfHom R A B φ q) =
      (formMapOfHom R C E ψ q).comp (formMapOfHom R A C eA.toAlgHom q) :=
    h₁.trans ((congrArg (fun u : A →ₐ[R] E => formMapOfHom R A E u q) hs).trans h₂.symm)
  exact LinearMap.congr_fun he w

private def projectiveAlgebraWedge (q r : Nat) :
    Forms R A q →ₗ[A] Forms R A r →ₗ[A] Forms R A (q + r) where
  toFun x :=
    { toFun := fun y => GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y
      map_add' := fun y z => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a y => Subtype.ext (by
        simp only [Submodule.coe_smul, RingHom.id_apply, SetLike.coe_gMul,
          Algebra.mul_smul_comm]) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul (x : ExteriorAlgebra A Ω[A⁄R]) y z)
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (Algebra.smul_mul_assoc a (x : ExteriorAlgebra A Ω[A⁄R]) y)

private theorem projectiveAlgebraWedge_exact (q r : Nat)
    (t : Fin q → A) (u : Fin r → A) :
    projectiveAlgebraWedge R A q r
      (exteriorPower.ιMulti A q (fun i => D R A (t i)))
      (exteriorPower.ιMulti A r (fun i => D R A (u i))) =
    exteriorPower.ιMulti A (q + r)
      (fun i => D R A (Fin.append t u i)) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A q (fun i => D R A (t i)) *
      ExteriorAlgebra.ιMulti A r (fun i => D R A (u i)) = _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply congrArg (ExteriorAlgebra.ιMulti A (q + r))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right]

theorem projectiveFormMapOfHom_wedge (φ : A →ₐ[R] B) (q r : Nat)
    (x : Forms R A q) (y : Forms R A r) :
    formMapOfHom R A B φ (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R B j)
      (formMapOfHom R A B φ q x) (formMapOfHom R A B φ r y) := by
  change formMapOfHom R A B φ (q + r) (projectiveAlgebraWedge R A q r x y) =
    projectiveAlgebraWedge R B q r
      (formMapOfHom R A B φ q x) (formMapOfHom R A B φ r y)
  have hx : x ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A q]
    trivial
  revert y
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      intro y
      have hy : y ∈ Submodule.span A (Set.range (fun u : Fin r → A =>
          exteriorPower.ιMulti A r (fun i => D R A (u i)))) := by
        rw [span_exactWedges R A r]
        trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨u, rfl⟩ := hy
          rw [projectiveAlgebraWedge_exact, formMapOfHom_exact_wedge,
            formMapOfHom_exact_wedge, formMapOfHom_exact_wedge,
            projectiveAlgebraWedge_exact]
          apply congrArg (exteriorPower.ιMulti B (q + r))
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp only [Fin.append_left, Fin.append_right]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx =>
          simp only [map_smul, formMapOfHom_smul, hx]
  | zero =>
      intro y
      simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy =>
      intro z
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul a x _ hx =>
      intro y
      simp only [map_smul, LinearMap.smul_apply, formMapOfHom_smul, hx]

theorem projectiveFormsCongr_wedge (e : A ≃ₐ[R] B) (q r : Nat)
    (x : Forms R A q) (y : Forms R A r) :
    projectiveFormsCongr R A B e (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R B j)
      (projectiveFormsCongr R A B e q x) (projectiveFormsCongr R A B e r y) :=
  projectiveFormMapOfHom_wedge R A B e.toAlgHom q r x y

theorem projectiveFormsCongr_unit (e : A ≃ₐ[R] B) :
    projectiveFormsCongr R A B e 0 (exteriorPower.ιMulti A 0 (fun i => Fin.elim0 i)) =
      exteriorPower.ιMulti B 0 (fun i => Fin.elim0 i) := by
  have h := formMapOfHom_exact_wedge R A B e.toAlgHom 0
    (fun i => Fin.elim0 i)
  have hA : (fun i : Fin 0 => D R A (Fin.elim0 i)) =
      (fun i : Fin 0 => (Fin.elim0 i : Ω[A⁄R])) := funext fun i => Fin.elim0 i
  have hB : (fun i : Fin 0 => D R B (e.toAlgHom (Fin.elim0 i))) =
      (fun i : Fin 0 => (Fin.elim0 i : Ω[B⁄R])) := funext fun i => Fin.elim0 i
  rw [hA, hB] at h
  exact h

end FormsFunctorialLaws

section LegacyRestrictionLaws

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem legacyStandardIntersectionMap_smul
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (k : K) (z : StandardIntersectionRing K n I.val) :
    standardIntersectionMap K n hIJ (k • z) =
      k • standardIntersectionMap K n hIJ z := by
  have hI : k • z =
      algebraMap K (StandardIntersectionRing K n I.val) k * z :=
    homogeneousLocalization_coefficient_smul K (Coordinates K n) (grading K n)
      (Submonoid.powers (intersectionMonomial K n I.val)) (constants K n)
      (fun _ => rfl) k z
  have hJ : k • standardIntersectionMap K n hIJ z =
      algebraMap K (StandardIntersectionRing K n J.val) k *
        standardIntersectionMap K n hIJ z :=
    homogeneousLocalization_coefficient_smul K (Coordinates K n) (grading K n)
      (Submonoid.powers (intersectionMonomial K n J.val)) (constants K n)
      (fun _ => rfl) k (standardIntersectionMap K n hIJ z)
  exact (congrArg (standardIntersectionMap K n hIJ) hI).trans
    (((standardIntersectionMap K n hIJ).map_mul _ _).trans
      ((congrArg (fun c => c * standardIntersectionMap K n hIJ z)
        ((standardIntersectionMap K n hIJ).commutes k)).trans hJ.symm))

theorem projectiveIntersectionTensorIso_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (x : TensorStandardIntersectionRing R K n I) :
    projectiveIntersectionTensorIso R K n J (tensorStandardIntersectionMap R K n hIJ x) =
      standardIntersectionMap K n hIJ (projectiveIntersectionTensorIso R K n I x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
      rw [tensorStandardIntersectionMap_tmul, projectiveIntersectionTensorIso_tmul,
        projectiveIntersectionTensorIso_tmul, legacyStandardIntersectionMap_smul,
        projectiveIntersectionCoefficientMap_restrict_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem legacyComplementIntersectionTensorIso_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (x : TensorStandardComplementIntersectionRing R K n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf J
      (tensorStandardComplementIntersectionMap R K n f hf hIJ x) =
    standardComplementIntersectionMap K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hIJ
      (legacyComplementIntersectionTensorIso R K n f hf I x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
      rw [tensorStandardComplementIntersectionMap_tmul,
        legacyComplementIntersectionTensorIso_tmul,
        legacyComplementIntersectionTensorIso_tmul, map_smul,
        projectiveComplementIntersectionCoefficientMap_restrict_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projectiveTensorChartFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (TensorStandardIntersectionRing R K n I) q) :
    projectiveTensorChartFormsEquiv R K n J q
      (tensorAmbientStandardCechRestriction R K n q hIJ x) =
    ambientStandardCechRestriction K n q hIJ
      (projectiveTensorChartFormsEquiv R K n I q x) :=
  projectiveFormsCongr_natural K _ _ _ _
    (projectiveIntersectionTensorIso R K n I)
    (projectiveIntersectionTensorIso R K n J)
    (tensorStandardIntersectionMap R K n hIJ) (standardIntersectionMap K n hIJ)
    (projectiveIntersectionTensorIso_restrict R K n hIJ) q x

theorem legacyTensorComplementChartFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf J q
      (standardCechRestriction R K n f hf q hIJ x) =
    integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) q hIJ
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x) :=
  projectiveFormsCongr_natural K _ _ _ _
    (legacyComplementIntersectionTensorIso R K n f hf I)
    (legacyComplementIntersectionTensorIso R K n f hf J)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (standardComplementIntersectionMap K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hIJ)
    (legacyComplementIntersectionTensorIso_restrict R K n f hf hIJ) q x

theorem projectiveTensorChartFormsEquiv_symm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (StandardIntersectionRing K n I.val) q) :
    (projectiveTensorChartFormsEquiv R K n J q).symm
      (ambientStandardCechRestriction K n q hIJ x) =
    tensorAmbientStandardCechRestriction R K n q hIJ
      ((projectiveTensorChartFormsEquiv R K n I q).symm x) := by
  exact (functionSquare_inverse
    (fun w : Forms K (TensorStandardIntersectionRing R K n I) q =>
      projectiveTensorChartFormsEquiv R K n I q w)
    (fun w => (projectiveTensorChartFormsEquiv R K n I q).symm w)
    (fun w : Forms K (TensorStandardIntersectionRing R K n J) q =>
      projectiveTensorChartFormsEquiv R K n J q w)
    (fun w => (projectiveTensorChartFormsEquiv R K n J q).symm w)
    (fun w => tensorAmbientStandardCechRestriction R K n q hIJ w)
    (fun w => ambientStandardCechRestriction K n q hIJ w)
    (fun w => (projectiveTensorChartFormsEquiv R K n I q).apply_symm_apply w)
    (fun w => (projectiveTensorChartFormsEquiv R K n J q).symm_apply_apply w)
    (projectiveTensorChartFormsEquiv_restrict R K n hIJ q) x).symm

theorem legacyTensorComplementChartFormsEquiv_symm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I) q) :
    (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm
      (integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) q hIJ x) =
    standardCechRestriction R K n f hf q hIJ
      ((legacyTensorComplementChartFormsEquiv R K n f hf I q).symm x) := by
  exact (functionSquare_inverse
    (fun w : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q =>
      legacyTensorComplementChartFormsEquiv R K n f hf I q w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf I q).symm w)
    (fun w : Forms K (TensorStandardComplementIntersectionRing R K n f hf J) q =>
      legacyTensorComplementChartFormsEquiv R K n f hf J q w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm w)
    (fun w => standardCechRestriction R K n f hf q hIJ w)
    (fun w => integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) q hIJ w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf I q).apply_symm_apply w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm_apply_apply w)
    (legacyTensorComplementChartFormsEquiv_restrict R K n f hf hIJ q) x).symm

theorem legacyTensorAmbientRowEquiv_delta (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientRowEquiv R K n (a + 1) q
      (tensorAmbientStandardCechDelta R K n a q x) =
    ambientStandardCechDelta K n a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  classical
  funext I
  simp only [legacyTensorAmbientRowEquiv_apply, tensorAmbientStandardCechDelta_apply,
    ambientStandardCechDelta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((projectiveTensorChartFormsEquiv R K n I.val q).map_smul
    ((-1 : K) ^ I.rank i)
    (tensorAmbientStandardCechRestriction R K n q (I.face_subset i) (x (I.face i)))).trans
      (congrArg (fun z => (-1 : K) ^ I.rank i • z)
        (projectiveTensorChartFormsEquiv_restrict R K n (I.face_subset i) q (x (I.face i))))

theorem legacyTensorComplementRowEquiv_delta (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementRowEquiv R K n f hf (a + 1) q
      (standardCechDelta R K n f hf a q x) =
    integralStandardCechDelta K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  classical
  funext I
  simp only [legacyTensorComplementRowEquiv_apply, standardCechDelta_apply,
    integralStandardCechDelta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((legacyTensorComplementChartFormsEquiv R K n f hf I.val q).map_smul
    ((-1 : K) ^ I.rank i)
    (standardCechRestriction R K n f hf q (I.face_subset i) (x (I.face i)))).trans
      (congrArg (fun z => (-1 : K) ^ I.rank i • z)
        (legacyTensorComplementChartFormsEquiv_restrict R K n f hf
          (I.face_subset i) q (x (I.face i))))

theorem legacyTensorAmbientRowEquiv_derivative (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientRowEquiv R K n a (q + 1)
      (tensorAmbientStandardCechExteriorDerivative R K n a q x) =
    ambientStandardCechExteriorDerivative K n a q
      (legacyTensorAmbientRowEquiv R K n a q x) := by
  funext I
  exact projectiveTensorChartFormsEquiv_derivative R K n I.val q (x I)

theorem legacyTensorComplementRowEquiv_derivative (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementRowEquiv R K n f hf a (q + 1)
      (standardCechExteriorDerivative R K n f hf a q x) =
    integralStandardCechExteriorDerivative K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  funext I
  exact legacyTensorComplementChartFormsEquiv_derivative R K n f hf I.val q (x I)

theorem legacyTensorAmbientTotalEquiv_head (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientTotalEquiv R K n a q
      (tensorAmbientStandardCechTotalHead R K n a q x) =
    ambientStandardCechTotalHead K n a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  cases q with
  | zero =>
      exact (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a 0 =>
        legacyTensorAmbientTotalEquiv R K n a 0 z)
        (tensorAmbientStandardCechTotalHead_zero R K n a x)).trans
          ((legacyTensorAmbientTotalEquiv_zero R K n a x).trans
            (ambientStandardCechTotalHead_zero K n a
              (legacyTensorAmbientRowEquiv R K n a 0 x)).symm)
  | succ q =>
      have hz : legacyTensorAmbientTotalEquiv R K n (a + 1) q 0 = 0 :=
        map_zero (legacyTensorAmbientTotalEquiv R K n (a + 1) q)
      exact (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a (q + 1) =>
        legacyTensorAmbientTotalEquiv R K n a (q + 1) z)
        (tensorAmbientStandardCechTotalHead_succ R K n a q x)).trans
          ((legacyTensorAmbientTotalEquiv_succ R K n a q (x, 0)).trans
            ((congrArg (fun z => (legacyTensorAmbientRowEquiv R K n a (q + 1) x, z)) hz).trans
              (ambientStandardCechTotalHead_succ K n a q
                (legacyTensorAmbientRowEquiv R K n a (q + 1) x)).symm))

theorem legacyTensorComplementTotalEquiv_head (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementTotalEquiv R K n f hf a q
      (standardCechTotalHead R K n f hf a q x) =
    integralStandardCechTotalHead K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  cases q with
  | zero =>
      exact (congrArg (fun z : StandardCechTotalForms R K n f hf a 0 =>
        legacyTensorComplementTotalEquiv R K n f hf a 0 z)
        (standardCechTotalHead_zero R K n f hf a x)).trans
          ((legacyTensorComplementTotalEquiv_zero R K n f hf a x).trans
            (integralStandardCechTotalHead_zero K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) a
              (legacyTensorComplementRowEquiv R K n f hf a 0 x)).symm)
  | succ q =>
      have hz : legacyTensorComplementTotalEquiv R K n f hf (a + 1) q 0 = 0 :=
        map_zero (legacyTensorComplementTotalEquiv R K n f hf (a + 1) q)
      exact (congrArg (fun z : StandardCechTotalForms R K n f hf a (q + 1) =>
        legacyTensorComplementTotalEquiv R K n f hf a (q + 1) z)
        (standardCechTotalHead_succ R K n f hf a q x)).trans
          ((legacyTensorComplementTotalEquiv_succ R K n f hf a q (x, 0)).trans
            ((congrArg (fun z => (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x, z))
              hz).trans
                (integralStandardCechTotalHead_succ K n (MvPolynomial.map (algebraMap R K) f)
                  (hf.map (algebraMap R K)) a q
                  (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x)).symm))

theorem legacyTensorAmbientTotalEquiv_differential (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    legacyTensorAmbientTotalEquiv R K n a (q + 1)
      (tensorAmbientStandardCechTotalDifferential R K n a q x) =
    ambientStandardCechTotalDifferential K n a q
      (legacyTensorAmbientTotalEquiv R K n a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : TensorAmbientStandardCechTotalForms R K n a q),
      legacyTensorAmbientTotalEquiv R K n a (q + 1)
        (tensorAmbientStandardCechTotalDifferential R K n a q x) =
      ambientStandardCechTotalDifferential K n a q
        (legacyTensorAmbientTotalEquiv R K n a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a 1 =>
          legacyTensorAmbientTotalEquiv R K n a 1 z)
          (tensorAmbientStandardCechTotalDifferential_zero R K n a x)).trans
            (legacyTensorAmbientTotalEquiv_succ R K n a 0
              ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0 x,
                tensorAmbientStandardCechDelta R K n a 0 x))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms K n a 0 =>
          ambientStandardCechTotalDifferential K n a 0 z)
          (legacyTensorAmbientTotalEquiv_zero R K n a x)).trans
            (ambientStandardCechTotalDifferential_zero K n a
              (legacyTensorAmbientRowEquiv R K n a 0 x))
      have hfst :=
        ((legacyTensorAmbientRowEquiv R K n a 1).map_smul ((-1 : K) ^ a)
          (tensorAmbientStandardCechExteriorDerivative R K n a 0 x)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorAmbientRowEquiv_derivative R K n a 0 x))
      have hsnd :=
        (legacyTensorAmbientTotalEquiv_zero R K n (a + 1)
          (tensorAmbientStandardCechDelta R K n a 0 x)).trans
            (legacyTensorAmbientRowEquiv_delta R K n a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a (q + 1 + 1) =>
          legacyTensorAmbientTotalEquiv R K n a (q + 1 + 1) z)
          (tensorAmbientStandardCechTotalDifferential_succ R K n a q x)).trans
            (legacyTensorAmbientTotalEquiv_succ R K n a (q + 1)
              ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1,
                tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
                    (tensorAmbientStandardCechDelta R K n a (q + 1) x.1) +
                  tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms K n a (q + 1) =>
          ambientStandardCechTotalDifferential K n a (q + 1) z)
          (legacyTensorAmbientTotalEquiv_succ R K n a q x)).trans
            (ambientStandardCechTotalDifferential_succ K n a q
              (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1,
                legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2))
      have hfst :=
        ((legacyTensorAmbientRowEquiv R K n a (q + 1 + 1)).map_smul ((-1 : K) ^ a)
          (tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorAmbientRowEquiv_derivative R K n a (q + 1) x.1))
      have hhead :=
        (legacyTensorAmbientTotalEquiv_head R K n (a + 1) (q + 1)
          (tensorAmbientStandardCechDelta R K n a (q + 1) x.1)).trans
            (congrArg (fun z : AmbientStandardCechForms K n (a + 1) (q + 1) =>
              ambientStandardCechTotalHead K n (a + 1) (q + 1) z)
              (legacyTensorAmbientRowEquiv_delta R K n a (q + 1) x.1))
      have hsnd :=
        (map_add (legacyTensorAmbientTotalEquiv R K n (a + 1) (q + 1))
          (tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
            (tensorAmbientStandardCechDelta R K n a (q + 1) x.1))
          (tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : AmbientStandardCechTotalForms K n (a + 1) (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x


theorem legacyTensorComplementTotalEquiv_differential (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) :
    legacyTensorComplementTotalEquiv R K n f hf a (q + 1)
      (standardCechTotalDifferential R K n f hf a q x) =
    integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementTotalEquiv R K n f hf a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : StandardCechTotalForms R K n f hf a q),
      legacyTensorComplementTotalEquiv R K n f hf a (q + 1)
        (standardCechTotalDifferential R K n f hf a q x) =
      integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a q
        (legacyTensorComplementTotalEquiv R K n f hf a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : StandardCechTotalForms R K n f hf a 1 =>
          legacyTensorComplementTotalEquiv R K n f hf a 1 z)
          (standardCechTotalDifferential_zero R K n f hf a x)).trans
            (legacyTensorComplementTotalEquiv_succ R K n f hf a 0
              ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a 0 x,
                standardCechDelta R K n f hf a 0 x))
      have hright :=
        (congrArg (fun z : IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a 0 =>
          integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a 0 z)
          (legacyTensorComplementTotalEquiv_zero R K n f hf a x)).trans
            (integralStandardCechTotalDifferential_zero K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a
              (legacyTensorComplementRowEquiv R K n f hf a 0 x))
      have hfst :=
        ((legacyTensorComplementRowEquiv R K n f hf a 1).map_smul ((-1 : K) ^ a)
          (standardCechExteriorDerivative R K n f hf a 0 x)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorComplementRowEquiv_derivative R K n f hf a 0 x))
      have hsnd :=
        (legacyTensorComplementTotalEquiv_zero R K n f hf (a + 1)
          (standardCechDelta R K n f hf a 0 x)).trans
            (legacyTensorComplementRowEquiv_delta R K n f hf a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : StandardCechTotalForms R K n f hf a (q + 1 + 1) =>
          legacyTensorComplementTotalEquiv R K n f hf a (q + 1 + 1) z)
          (standardCechTotalDifferential_succ R K n f hf a q x)).trans
            (legacyTensorComplementTotalEquiv_succ R K n f hf a (q + 1)
              ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a (q + 1) x.1,
                standardCechTotalHead R K n f hf (a + 1) (q + 1)
                    (standardCechDelta R K n f hf a (q + 1) x.1) +
                  standardCechTotalDifferential R K n f hf (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a (q + 1) =>
          integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a (q + 1) z)
          (legacyTensorComplementTotalEquiv_succ R K n f hf a q x)).trans
            (integralStandardCechTotalDifferential_succ K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) a q
              (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x.1,
                legacyTensorComplementTotalEquiv R K n f hf (a + 1) q x.2))
      have hfst :=
        ((legacyTensorComplementRowEquiv R K n f hf a (q + 1 + 1)).map_smul ((-1 : K) ^ a)
          (standardCechExteriorDerivative R K n f hf a (q + 1) x.1)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorComplementRowEquiv_derivative R K n f hf a (q + 1) x.1))
      have hhead :=
        (legacyTensorComplementTotalEquiv_head R K n f hf (a + 1) (q + 1)
          (standardCechDelta R K n f hf a (q + 1) x.1)).trans
            (congrArg (fun z : IntegralStandardCechForms K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) (a + 1) (q + 1) =>
              integralStandardCechTotalHead K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) (a + 1) (q + 1) z)
              (legacyTensorComplementRowEquiv_delta R K n f hf a (q + 1) x.1))
      have hsnd :=
        (map_add (legacyTensorComplementTotalEquiv R K n f hf (a + 1) (q + 1))
          (standardCechTotalHead R K n f hf (a + 1) (q + 1)
            (standardCechDelta R K n f hf a (q + 1) x.1))
          (standardCechTotalDifferential R K n f hf (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) (a + 1) (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x


end LegacyRestrictionLaws

section LegacyChainIsomorphisms

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def legacyTensorAmbientRowIso (q : Nat) :
    tensorAmbientStandardCechComplex R K n q ≅ ambientStandardCechComplex K n q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (legacyTensorAmbientRowEquiv R K n a q).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [tensorAmbientStandardCechComplex_d, ambientStandardCechComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorAmbientRowEquiv_delta R K n a q x).symm)

def legacyTensorComplementRowIso (q : Nat) :
    standardCechComplex R K n f hf q ≅
      integralStandardCechComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (legacyTensorComplementRowEquiv R K n f hf a q).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [standardCechComplex_d, integralStandardCechComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorComplementRowEquiv_delta R K n f hf a q x).symm)

def legacyTensorAmbientTotalIso (a : Nat) :
    tensorAmbientStandardCechTotalComplex R K n a ≅ ambientStandardCechTotalComplex K n a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (legacyTensorAmbientTotalEquiv R K n a m).toModuleIso)
    (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [tensorAmbientStandardCechTotalComplex_d, ambientStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorAmbientTotalEquiv_differential R K n a i x).symm)

def legacyTensorComplementTotalIso (a : Nat) :
    standardCechTotalComplex R K n f hf a ≅
      integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (legacyTensorComplementTotalEquiv R K n f hf a m).toModuleIso)
    (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [standardCechTotalComplex_d, integralStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorComplementTotalEquiv_differential R K n f hf a i x).symm)

@[simp]
theorem legacyTensorAmbientTotalIso_hom_f (a m : Nat) :
    (legacyTensorAmbientTotalIso R K n a).hom.f m =
      ModuleCat.ofHom (legacyTensorAmbientTotalEquiv R K n a m).toLinearMap := rfl

@[simp]
theorem legacyTensorComplementTotalIso_hom_f (a m : Nat) :
    (legacyTensorComplementTotalIso R K n f hf a).hom.f m =
      ModuleCat.ofHom (legacyTensorComplementTotalEquiv R K n f hf a m).toLinearMap := rfl

@[simp]
theorem legacyTensorAmbientTotalIso_inv_f (a m : Nat) :
    (legacyTensorAmbientTotalIso R K n a).inv.f m =
      ModuleCat.ofHom (legacyTensorAmbientTotalEquiv R K n a m).symm.toLinearMap := rfl

@[simp]
theorem legacyTensorComplementTotalIso_inv_f (a m : Nat) :
    (legacyTensorComplementTotalIso R K n f hf a).inv.f m =
      ModuleCat.ofHom (legacyTensorComplementTotalEquiv R K n f hf a m).symm.toLinearMap := rfl

theorem legacyTensorComparison_chain_square :
    tensorAmbientComplementMap R K n f hf 0 ≫
      (legacyTensorComplementTotalIso R K n f hf 0).hom =
    (legacyTensorAmbientTotalIso R K n 0).hom ≫
      ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact legacyTensorTotalEquiv_toComplement R K n f hf 0 m x

def PsiP (m : Nat) :
    (tensorAmbientStandardCechTotalComplex R K n 0).homology m ≅ HdR (toBase K n) m :=
  HomologicalComplex.homologyMapIso (legacyTensorAmbientTotalIso R K n 0) m ≪≫
    projectiveDeRhamComparison K n m

def PsiU (hd : 0 < d) (m : Nat) :
    (standardCechTotalComplex R K n f hf 0).homology m ≅
      HdR (complementToBase K n (MvPolynomial.map (algebraMap R K) f)) m :=
  HomologicalComplex.homologyMapIso (legacyTensorComplementTotalIso R K n f hf 0) m ≪≫
    complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m

theorem PsiP_hom (m : Nat) :
    (PsiP R K n m).hom =
      HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m ≫
        (projectiveDeRhamComparison K n m).hom := rfl

theorem PsiU_hom (hd : 0 < d) (m : Nat) :
    (PsiU R K n f hf hd m).hom =
      HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m ≫
        (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) hd m).hom := rfl

theorem legacyTensorComparison_square (hd : 0 < d) (m : Nat) :
    HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m ≫
      (PsiU R K n f hf hd m).hom =
    (PsiP R K n m).hom ≫
      ModuleCat.ofHom (deRhamPullback
        (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m) := by
  have hc :
      HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m ≫
        HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m =
      HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m ≫
        HomologicalComplex.homologyMap
          (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K))) m :=
    (HomologicalComplex.homologyMap_comp
      (tensorAmbientComplementMap R K n f hf 0)
      (legacyTensorComplementTotalIso R K n f hf 0).hom m).symm.trans
      ((congrArg (fun F => HomologicalComplex.homologyMap F m)
        (legacyTensorComparison_chain_square R K n f hf)).trans
        (HomologicalComplex.homologyMap_comp
          (legacyTensorAmbientTotalIso R K n 0).hom
          (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K))) m))
  exact comparisonSquare_paste_factors
    (C := ModuleCat K)
    (A := (tensorAmbientStandardCechTotalComplex R K n 0).homology m)
    (B := (standardCechTotalComplex R K n f hf 0).homology m)
    (C₀ := (ambientStandardCechTotalComplex K n 0).homology m)
    (D := (integralStandardCechTotalComplex K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) 0).homology m)
    (E := HdR (toBase K n) m)
    (F := HdR (complementToBase K n (MvPolynomial.map (algebraMap R K) f)) m)
    (HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m)
    (HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m)
    (HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m)
    (HomologicalComplex.homologyMap
      (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K))) m)
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
    (projectiveDeRhamComparison K n m).hom
    (ModuleCat.ofHom (deRhamPullback
      (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m))
    (PsiU R K n f hf hd m).hom (PsiP R K n m).hom
    (PsiU_hom R K n f hf hd m) (PsiP_hom R K n m)
    hc (ambientComplementMap_homology K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m)


theorem PsiP_homologyπ (m : Nat)
    (z : (tensorAmbientStandardCechTotalComplex R K n 0).cycles m) :
    (PsiP R K n m).hom
      ((tensorAmbientStandardCechTotalComplex R K n 0).homologyπ m z) =
    (projectiveDeRhamComparison K n m).hom
      ((ambientStandardCechTotalComplex K n 0).homologyπ m
        (HomologicalComplex.cyclesMap (legacyTensorAmbientTotalIso R K n 0).hom m z)) := by
  rw [PsiP_hom]
  exact congrArg (projectiveDeRhamComparison K n m).hom
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (legacyTensorAmbientTotalIso R K n 0).hom m) z)

theorem PsiU_homologyπ (hd : 0 < d) (m : Nat)
    (z : (standardCechTotalComplex R K n f hf 0).cycles m) :
    (PsiU R K n f hf hd m).hom
      ((standardCechTotalComplex R K n f hf 0).homologyπ m z) =
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
      ((integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) 0).homologyπ m
        (HomologicalComplex.cyclesMap
          (legacyTensorComplementTotalIso R K n f hf 0).hom m z)) := by
  rw [PsiU_hom]
  exact congrArg (complementDeRhamComparison K n
    (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) hd m).hom
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (legacyTensorComplementTotalIso R K n f hf 0).hom m) z)

theorem PsiP_literalCochainClass (m : Nat)
    (x : literalCochainCycles (tensorAmbientStandardCechTotalComplex R K n 0) m) :
    (PsiP R K n m).hom
      (literalCochainClass (tensorAmbientStandardCechTotalComplex R K n 0) m x) =
    (projectiveDeRhamComparison K n m).hom
      (literalCochainClass (ambientStandardCechTotalComplex K n 0) m
        (literalCochainCyclesMap (legacyTensorAmbientTotalIso R K n 0).hom m x)) := by
  rw [PsiP_hom]
  exact congrArg (fun z => (projectiveDeRhamComparison K n m).hom z)
    (literalCochainClass_naturality (legacyTensorAmbientTotalIso R K n 0).hom m x)

theorem PsiU_literalCochainClass (hd : 0 < d) (m : Nat)
    (x : literalCochainCycles (standardCechTotalComplex R K n f hf 0) m) :
    (PsiU R K n f hf hd m).hom
      (literalCochainClass (standardCechTotalComplex R K n f hf 0) m x) =
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
      (literalCochainClass (integralStandardCechTotalComplex K n
        (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) 0) m
        (literalCochainCyclesMap (legacyTensorComplementTotalIso R K n f hf 0).hom m x)) := by
  rw [PsiU_hom]
  exact congrArg (fun z => (complementDeRhamComparison K n
    (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) hd m).hom z)
    (literalCochainClass_naturality (legacyTensorComplementTotalIso R K n f hf 0).hom m x)

theorem legacyTensorComparison_square_class (hd : 0 < d) (m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n 0 m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n 0 m x = 0) :
    (PsiU R K n f hf hd m).hom
      (legacyComplementCechClass R K n f hf 0 m
        (tensorAmbientStandardCechTotalToComplement R K n f hf 0 m x)
        (tensorAmbientComplementMap_closed R K n f hf 0 m x hx)) =
    deRhamPullback (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m
      ((PsiP R K n m).hom (tensorAmbientCechClass R K n 0 m x hx)) := by
  have h := ConcreteCategory.congr_hom (legacyTensorComparison_square R K n f hf hd m)
    (tensorAmbientCechClass R K n 0 m x hx)
  change (PsiU R K n f hf hd m).hom
      (tensorAmbientComplementHomologyMap R K n f hf 0 m
        (tensorAmbientCechClass R K n 0 m x hx)) = _ at h
  rw [tensorAmbientComplementHomologyMap_class] at h
  exact h

end LegacyChainIsomorphisms

section PrincipalRefinementCoherence

variable (k A B C E : Type) [CommRing k] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra k E] [Algebra A C] [Algebra B E]
  [IsScalarTower k A C] [IsScalarTower k B E]
  (e : A ≃ₐ[k] B) (t : A) [IsLocalization.Away t C]
  [IsLocalization.Away (e t) E]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def projectivePrincipalRingIso : C ≃ₐ[k] E :=
  IsLocalization.algEquivOfAlgEquiv C E e
    (show (Submonoid.powers t).map e = Submonoid.powers (e t) by
      rw [Submonoid.map_powers])

theorem projectivePrincipalRingIso_regular (a : A) :
    projectivePrincipalRingIso k A B C E e t (algebraMap A C a) =
      algebraMap B E (e a) :=
  IsLocalization.algEquivOfAlgEquiv_eq
    (show (Submonoid.powers t).map e = Submonoid.powers (e t) by
      rw [Submonoid.map_powers]) a

def projectivePrincipalFormsEquiv (q : Nat) : Forms k C q ≃ₗ[k] Forms k E q :=
  projectiveFormsCongr k C E (projectivePrincipalRingIso k A B C E e t) q

theorem projectivePrincipalFormsEquiv_restrict (q : Nat) (x : Forms k A q) :
    projectivePrincipalFormsEquiv k A B C E e t q (formMap k A C q x) =
      formMap k B E q (projectiveFormsCongr k A B e q x) :=
  projectiveFormsCongr_localization k A C B E
    (Submonoid.powers t) (Submonoid.powers (e t)) e
    (projectivePrincipalRingIso k A B C E e t)
    (projectivePrincipalRingIso_regular k A B C E e t) q x

theorem projectivePrincipalFormsEquiv_symm_restrict (q : Nat) (x : Forms k B q) :
    (projectivePrincipalFormsEquiv k A B C E e t q).symm (formMap k B E q x) =
      formMap k A C q ((projectiveFormsCongr k A B e q).symm x) := by
  apply (projectivePrincipalFormsEquiv k A B C E e t q).injective
  rw [LinearEquiv.apply_symm_apply, projectivePrincipalFormsEquiv_restrict,
    LinearEquiv.apply_symm_apply]

theorem projectivePrincipalFormsEquiv_generalDifferential (q : Nat) (x : Forms k C q) :
    projectivePrincipalFormsEquiv k A B C E e t (q + 1)
      (generalExteriorDerivative k C q x) =
    generalExteriorDerivative k E q (projectivePrincipalFormsEquiv k A B C E e t q x) :=
  projectiveFormsCongr_generalDifferential k C E
    (projectivePrincipalRingIso k A B C E e t) q x

theorem projectivePrincipalFormsEquiv_wedge (q r : Nat)
    (x : Forms k C q) (y : Forms k C r) :
    projectivePrincipalFormsEquiv k A B C E e t (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms k C j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms k E j)
      (projectivePrincipalFormsEquiv k A B C E e t q x)
      (projectivePrincipalFormsEquiv k A B C E e t r y) :=
  projectiveFormsCongr_wedge k C E (projectivePrincipalRingIso k A B C E e t) q r x y

theorem projectivePrincipalFormsEquiv_unit :
    projectivePrincipalFormsEquiv k A B C E e t 0
      (exteriorPower.ιMulti C 0 (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti E 0 (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit k C E (projectivePrincipalRingIso k A B C E e t)

end PrincipalRefinementCoherence

section LegacyMultiplicativeLaws

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem projectiveTensorChartFormsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms K (TensorStandardIntersectionRing R K n I) q)
    (y : Forms K (TensorStandardIntersectionRing R K n I) r) :
    projectiveTensorChartFormsEquiv R K n I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms K (TensorStandardIntersectionRing R K n I) j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms K (StandardIntersectionRing K n I.val) j)
      (projectiveTensorChartFormsEquiv R K n I q x)
      (projectiveTensorChartFormsEquiv R K n I r y) :=
  projectiveFormsCongr_wedge K _ _ (projectiveIntersectionTensorIso R K n I) q r x y

theorem legacyTensorComplementChartFormsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q)
    (y : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) r) :
    legacyTensorComplementChartFormsEquiv R K n f hf I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms K
      (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) j)
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x)
      (legacyTensorComplementChartFormsEquiv R K n f hf I r y) :=
  projectiveFormsCongr_wedge K _ _ (legacyComplementIntersectionTensorIso R K n f hf I)
    q r x y

theorem projectiveTensorChartFormsEquiv_unit (I : StandardIntersectionIndex n) :
    projectiveTensorChartFormsEquiv R K n I 0
      (exteriorPower.ιMulti (TensorStandardIntersectionRing R K n I) 0
        (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti (StandardIntersectionRing K n I.val) 0 (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit K _ _ (projectiveIntersectionTensorIso R K n I)

theorem legacyTensorComplementChartFormsEquiv_unit (I : StandardIntersectionIndex n) :
    legacyTensorComplementChartFormsEquiv R K n f hf I 0
      (exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) 0
        (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I) 0
      (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit K _ _ (legacyComplementIntersectionTensorIso R K n f hf I)

end LegacyMultiplicativeLaws

section LegacyPrincipalChartRefinement

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def legacyTensorAmbientPrincipalFormsEquiv (I : StandardIntersectionIndex n)
    (t : TensorStandardIntersectionRing R K n I) (q : Nat) :
    Forms K (Localization.Away t) q ≃ₗ[K]
      Forms K (Localization.Away (projectiveIntersectionTensorIso R K n I t)) q :=
  projectivePrincipalFormsEquiv K _ _ _ _ (projectiveIntersectionTensorIso R K n I) t q

def legacyTensorComplementPrincipalFormsEquiv (I : StandardIntersectionIndex n)
    (t : TensorStandardComplementIntersectionRing R K n f hf I) (q : Nat) :
    Forms K (Localization.Away t) q ≃ₗ[K]
      Forms K (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t)) q :=
  projectivePrincipalFormsEquiv K _ _ _ _
    (legacyComplementIntersectionTensorIso R K n f hf I) t q

theorem legacyTensorAmbientPrincipalFormsEquiv_restrict (I : StandardIntersectionIndex n)
    (t : TensorStandardIntersectionRing R K n I) (q : Nat)
    (x : Forms K (TensorStandardIntersectionRing R K n I) q) :
    legacyTensorAmbientPrincipalFormsEquiv R K n I t q
      (formMap K (TensorStandardIntersectionRing R K n I) (Localization.Away t) q x) =
    formMap K (StandardIntersectionRing K n I.val)
      (Localization.Away (projectiveIntersectionTensorIso R K n I t)) q
      (projectiveTensorChartFormsEquiv R K n I q x) :=
  projectivePrincipalFormsEquiv_restrict K _ _ _ _
    (projectiveIntersectionTensorIso R K n I) t q x

theorem legacyTensorComplementPrincipalFormsEquiv_restrict (I : StandardIntersectionIndex n)
    (t : TensorStandardComplementIntersectionRing R K n f hf I) (q : Nat)
    (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementPrincipalFormsEquiv R K n f hf I t q
      (formMap K (TensorStandardComplementIntersectionRing R K n f hf I)
        (Localization.Away t) q x) =
    formMap K (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I)
      (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t)) q
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x) :=
by
  have h := projectivePrincipalFormsEquiv_restrict K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (Localization.Away t)
    (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t))
    (legacyComplementIntersectionTensorIso R K n f hf I) t q x
  set_option maxRecDepth 2000 in
    exact h

end LegacyPrincipalChartRefinement

end Projective.GeometricCohomology


/-!
## Arbitrary coefficient rings: forms, finite Cech rows and totals, and flat homology
-/


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct BigOperators ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section CoefficientForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

section TensorForms

variable (A B : Type) [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]

def coefficientTensorFormsEquiv (q : Nat) :
    S ⊗[R] Forms R A q ≃ₗ[S] Forms S B q :=
  formsBaseChangeEquiv R S A B q

theorem coefficientTensorFormsEquiv_tmul (q : Nat) (s : S) (w : Forms R A q) :
    coefficientTensorFormsEquiv R S A B q (s ⊗ₜ[R] w) =
      s • relativeFormMap R S A B q w :=
  formsBaseChangeEquiv_tmul R S A B q s w

theorem coefficientTensorFormsEquiv_relative (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A B q z =
      relativeFormsBaseChangeEquiv R S A B q
        ((@Algebra.IsPushout.cancelBaseChange R S _ _ _ A B _ _ _ _ _ _ _ _ _
          (Forms R A q) _ _ _ (formsScalarExtensionCoefficientTower R A q)).symm z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
      rw [coefficientTensorFormsEquiv_tmul,
        Algebra.IsPushout.cancelBaseChange_symm_tmul,
        relativeFormsBaseChangeEquiv_tmul_eq]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientTensorFormsEquiv_left_inverse (q : Nat)
    (z : S ⊗[R] Forms R A q) :
    (coefficientTensorFormsEquiv R S A B q).symm
      (coefficientTensorFormsEquiv R S A B q z) = z :=
  (coefficientTensorFormsEquiv R S A B q).symm_apply_apply z

theorem coefficientTensorFormsEquiv_right_inverse (q : Nat) (z : Forms S B q) :
    coefficientTensorFormsEquiv R S A B q
      ((coefficientTensorFormsEquiv R S A B q).symm z) = z :=
  (coefficientTensorFormsEquiv R S A B q).apply_symm_apply z

end TensorForms

private theorem coefficientTensorEquiv_square
    {M M' N N' : Type*}
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    [Module R M] [Module R M'] [Module S N] [Module S N']
    (e : S ⊗[R] M ≃ₗ[S] N) (e' : S ⊗[R] M' ≃ₗ[S] N')
    (u : M →ₗ[R] M') (v : N →ₗ[S] N')
    (h : ∀ s x, e' (s ⊗ₜ[R] u x) = v (e (s ⊗ₜ[R] x)))
    (z : S ⊗[R] M) : e' (u.baseChange S z) = v (e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      simpa only [LinearMap.baseChange_tmul] using h s x
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coefficientRelativeFormMap_generator
    (A : Type) [CommRing A] [Algebra R A] (q : Nat)
    (a : A) (t : Fin q → A) :
    relativeFormMap R S A (S ⊗[R] A) q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      ((1 : S) ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] A) q
        (fun i => D S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] t i)) := by
  rw [relativeFormMap_smul, relativeFormMap_exact_wedge]
  rfl

private theorem coefficientFormMap_generator
    (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (q : Nat) (a : A) (t : Fin q → A) :
    formMapOfHom k A B φ q
        (a • exteriorPower.ιMulti A q (fun i => D k A (t i))) =
      φ a • exteriorPower.ιMulti B q (fun i => D k B (φ (t i))) := by
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge]

private theorem coefficientGenerator_natural
    (A A' B B' : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra R A] [Algebra R A'] [Algebra S B] [Algebra S B']
    (φ : A →ₐ[R] A') (ψ : B →ₐ[S] B')
    (c : A →+* B) (c' : A' →+* B') (q : Nat)
    (F : Forms R A q →+ Forms S B q)
    (G : Forms R A' q →+ Forms S B' q)
    (hF : ∀ (a : A) (t : Fin q → A),
      F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        c a • exteriorPower.ιMulti B q (fun i => D S B (c (t i))))
    (hG : ∀ (a : A') (t : Fin q → A'),
      G (a • exteriorPower.ιMulti A' q (fun i => D R A' (t i))) =
        c' a • exteriorPower.ιMulti B' q (fun i => D S B' (c' (t i))))
    (hc : ∀ a : A, c' (φ a) = ψ (c a)) (w : Forms R A q) :
    G (formMapOfHom R A A' φ q w) = formMapOfHom S B B' ψ q (F w) := by
  have he : G.comp (formMapOfHom R A A' φ q).toAddMonoidHom =
      (formMapOfHom S B B' ψ q).toAddMonoidHom.comp F := by
    apply forms_addMonoidHom_ext R A q
    intro a t
    change G (formMapOfHom R A A' φ q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
        formMapOfHom S B B' ψ q
          (F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))))
    rw [coefficientFormMap_generator, hG, hF, coefficientFormMap_generator]
    simp only [hc]
  exact DFunLike.congr_fun he w

variable (n : Nat)

def projectiveChartCoefficientFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[S]
      Forms S (StandardIntersectionRing S n I.val) q :=
  (coefficientTensorFormsEquiv R S (StandardIntersectionRing R n I.val)
    (S ⊗[R] StandardIntersectionRing R n I.val) q).trans
      (projectiveTensorChartFormsEquiv R S n I q)

def projectiveChartCoefficientForm (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q →+
      Forms S (StandardIntersectionRing S n I.val) q :=
  (projectiveTensorChartFormsEquiv R S n I q).toLinearMap.toAddMonoidHom.comp
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q).toAddMonoidHom

theorem projectiveChartCoefficientForm_apply (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I q w =
      projectiveTensorChartFormsEquiv R S n I q
        (relativeFormMap R S (StandardIntersectionRing R n I.val)
          (S ⊗[R] StandardIntersectionRing R n I.val) q w) := by
  exact rfl

theorem projectiveChartCoefficientFormsEquiv_tmul (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n I q (s ⊗ₜ[R] w) =
      s • projectiveChartCoefficientForm R S n I q w := by
  change projectiveTensorChartFormsEquiv R S n I q
      (coefficientTensorFormsEquiv R S (StandardIntersectionRing R n I.val)
        (S ⊗[R] StandardIntersectionRing R n I.val) q (s ⊗ₜ[R] w)) = _
  exact (congrArg (projectiveTensorChartFormsEquiv R S n I q)
    (coefficientTensorFormsEquiv_tmul R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q s w)).trans
    ((projectiveTensorChartFormsEquiv R S n I q).map_smul s
      (relativeFormMap R S (StandardIntersectionRing R n I.val)
        (S ⊗[R] StandardIntersectionRing R n I.val) q w))

theorem projectiveChartCoefficientForm_smul (I : StandardIntersectionIndex n)
    (q : Nat) (r : R) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I q (r • w) =
      algebraMap R S r • projectiveChartCoefficientForm R S n I q w := by
  have hu (v : Forms R (StandardIntersectionRing R n I.val) q) :
      projectiveChartCoefficientForm R S n I q v =
        projectiveChartCoefficientFormsEquiv R S n I q ((1 : S) ⊗ₜ[R] v) := by
    simpa only [one_smul] using
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q 1 v).symm
  have ht : (1 : S) ⊗ₜ[R] (r • w) = algebraMap R S r ⊗ₜ[R] w := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  exact (hu (r • w)).trans ((congrArg
    (projectiveChartCoefficientFormsEquiv R S n I q) ht).trans
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q (algebraMap R S r) w))

theorem projectiveChartCoefficientForm_generator (I : StandardIntersectionIndex n)
    (q : Nat) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientForm R S n I q
        (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i))) =
      projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  have h₁ := projectiveChartCoefficientForm_apply R S n I q
    (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
      (fun i => D R (StandardIntersectionRing R n I.val) (t i)))
  have h₂ := congrArg (fun z : Forms S
      (S ⊗[R] StandardIntersectionRing R n I.val) q =>
        projectiveTensorChartFormsEquiv R S n I q z)
    (coefficientRelativeFormMap_generator R S
      (StandardIntersectionRing R n I.val) q a t)
  have h₃ := projectiveTensorChartFormsEquiv_generator R S n I q 1 a t
  have h₄ := homogeneousLocalization_coefficient_smul S (Coordinates S n) (grading S n)
    (Submonoid.powers (intersectionMonomial S n I.val)) (constants S n)
    (fun _ => rfl) 1 (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)
  simp only [map_one, one_mul] at h₄
  exact h₁.trans (h₂.trans (h₃.trans (congrArg
    (fun b : StandardIntersectionRing S n I.val =>
      b • exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
        (fun i => D S (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) h₄)))

theorem projectiveChartCoefficientForm_exact (I : StandardIntersectionIndex n)
    (q : Nat) (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientForm R S n I q
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i))) =
      exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
        (fun i => D S (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  simpa only [one_smul, map_one] using
    projectiveChartCoefficientForm_generator R S n I q 1 t

theorem projectiveChartCoefficientFormsEquiv_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientFormsEquiv R S n I q
        (s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i)))) =
      s • (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) := by
  rw [projectiveChartCoefficientFormsEquiv_tmul, projectiveChartCoefficientForm_generator]

theorem projectiveChartCoefficientFormsEquiv_symm_generator
    (I : StandardIntersectionIndex n) (q : Nat) (s : S)
    (a : StandardIntersectionRing R n I.val) (t : Fin q → StandardIntersectionRing R n I.val) :
    (projectiveChartCoefficientFormsEquiv R S n I q).symm
        (s • (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
          exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
            (fun i => D S (StandardIntersectionRing S n I.val)
              (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))))) =
      s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
        (fun i => D R (StandardIntersectionRing R n I.val) (t i))) := by
  apply (projectiveChartCoefficientFormsEquiv R S n I q).injective
  rw [LinearEquiv.apply_symm_apply, projectiveChartCoefficientFormsEquiv_generator]

theorem projectiveChartCoefficientForm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n J q
        (ambientStandardCechRestriction R n q hIJ w) =
      ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientForm R S n I q w) := by
  exact coefficientGenerator_natural R S
    (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
    (StandardIntersectionRing S n I.val) (StandardIntersectionRing S n J.val)
    (standardIntersectionMap R n hIJ) (standardIntersectionMap S n hIJ)
    (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)
    (projectiveIntersectionCoefficientMap R n (algebraMap R S) J) q
    (projectiveChartCoefficientForm R S n I q)
    (projectiveChartCoefficientForm R S n J q)
    (projectiveChartCoefficientForm_generator R S n I q)
    (projectiveChartCoefficientForm_generator R S n J q)
    (fun a => projectiveIntersectionCoefficientMap_restrict_apply R S n
      (algebraMap R S) hIJ a) w

theorem projectiveChartCoefficientFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n J q
        ((ambientStandardCechRestriction R n q hIJ).baseChange S z) =
      ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientFormsEquiv R S n I q z) := by
  apply coefficientTensorEquiv_square R S
    (projectiveChartCoefficientFormsEquiv R S n I q)
    (projectiveChartCoefficientFormsEquiv R S n J q)
    (ambientStandardCechRestriction R n q hIJ)
    (ambientStandardCechRestriction S n q hIJ) ?_ z
  intro s w
  calc
    _ = s • projectiveChartCoefficientForm R S n J q
        (ambientStandardCechRestriction R n q hIJ w) :=
      projectiveChartCoefficientFormsEquiv_tmul R S n J q s _
    _ = s • ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientForm R S n I q w) :=
      congrArg (fun z => s • z)
        (projectiveChartCoefficientForm_restrict R S n hIJ q w)
    _ = ambientStandardCechRestriction S n q hIJ
        (s • projectiveChartCoefficientForm R S n I q w) :=
      ((ambientStandardCechRestriction S n q hIJ).map_smul s _).symm
    _ = _ := congrArg (ambientStandardCechRestriction S n q hIJ)
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q s w).symm

theorem projectiveChartCoefficientForm_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) =
      exteriorDerivative S (StandardIntersectionRing S n I.val)
        (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientForm R S n I q w) := by
  let dR := exteriorDerivative R (StandardIntersectionRing R n I.val)
    (standardIntersectionPolynomial R n I) q
  let dS := exteriorDerivative S (StandardIntersectionRing S n I.val)
    (standardIntersectionPolynomial S n I) q
  have hh : (projectiveChartCoefficientForm R S n I (q + 1)).comp dR.toAddMonoidHom =
      dS.toAddMonoidHom.comp (projectiveChartCoefficientForm R S n I q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R _ (standardIntersectionPolynomial R n I) q _) =
      exteriorDerivative S _ (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientForm R S n I q _)
    rw [exteriorDerivative_smul_exact_wedge, projectiveChartCoefficientForm_generator,
      exteriorDerivative_smul_exact_wedge]
    have ht : Fin.cons (D R (StandardIntersectionRing R n I.val) a)
        (fun i => D R (StandardIntersectionRing R n I.val) (t i)) =
      (fun i => D R (StandardIntersectionRing R n I.val)
        ((Fin.cons a t : Fin (q + 1) → StandardIntersectionRing R n I.val) i)) := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    rw [ht, projectiveChartCoefficientForm_exact]
    apply congrArg (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) (q + 1))
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  exact DFunLike.congr_fun hh w

theorem projectiveChartCoefficientFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n I (q + 1)
        ((exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q).baseChange S z) =
      exteriorDerivative S (StandardIntersectionRing S n I.val)
        (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientFormsEquiv R S n I q z) := by
  apply coefficientTensorEquiv_square R S
    (projectiveChartCoefficientFormsEquiv R S n I q)
    (projectiveChartCoefficientFormsEquiv R S n I (q + 1))
    (exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q)
    (exteriorDerivative S (StandardIntersectionRing S n I.val)
      (standardIntersectionPolynomial S n I) q) ?_ z
  intro s w
  let dS := exteriorDerivative S (StandardIntersectionRing S n I.val)
    (standardIntersectionPolynomial S n I) q
  calc
    _ = s • projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) :=
      projectiveChartCoefficientFormsEquiv_tmul R S n I (q + 1) s _
    _ = s • dS (projectiveChartCoefficientForm R S n I q w) :=
      congrArg (fun z => s • z)
        (projectiveChartCoefficientForm_derivative R S n I q w)
    _ = dS (s • projectiveChartCoefficientForm R S n I q w) :=
      (dS.map_smul s _).symm
    _ = _ := congrArg dS
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q s w).symm

def projectiveChartCoefficientSectionsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[S]
      SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange :=
  (projectiveChartCoefficientFormsEquiv R S n I q).trans
    (projectiveChartSections S n I q).symm

private theorem projectiveChartCoefficientSectionsEquiv_apply
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientSectionsEquiv R S n I q z =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientFormsEquiv R S n I q z) :=
  rfl

private theorem projectiveChartCoefficientSectionsEquiv_one
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientSectionsEquiv R S n I q ((1 : S) ⊗ₜ[R] w) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  have h := (projectiveChartCoefficientFormsEquiv_tmul R S n I q 1 w).trans
    (one_smul S (projectiveChartCoefficientForm R S n I q w))
  exact (projectiveChartCoefficientSectionsEquiv_apply R S n I q _).trans
    (congrArg (fun u : Forms S (StandardIntersectionRing S n I.val) q =>
      (projectiveChartSections S n I q).symm u) h)

theorem projectiveChartCoefficientSectionsEquiv_left_inverse
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveChartCoefficientSectionsEquiv R S n I q).symm
      (projectiveChartCoefficientSectionsEquiv R S n I q z) = z := by
  generalize projectiveChartCoefficientSectionsEquiv R S n I q = E
  exact E.left_inv z

theorem projectiveChartCoefficientSectionsEquiv_right_inverse
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : SecR (toBase S n) (omega (toBase S n) q)
      (projectiveAffineInclusion S n I).opensRange) :
    projectiveChartCoefficientSectionsEquiv R S n I q
      ((projectiveChartCoefficientSectionsEquiv R S n I q).symm z) = z := by
  generalize projectiveChartCoefficientSectionsEquiv R S n I q = E
  exact E.right_inv z

theorem projectiveChartCoefficientSectionsEquiv_generator
    (I : StandardIntersectionIndex n) (q : Nat) (s : S)
    (a : StandardIntersectionRing R n I.val) (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientSectionsEquiv R S n I q
        (s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i)))) =
      s • (projectiveChartSections S n I q).symm
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
          exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
            (fun i => D S (StandardIntersectionRing S n I.val)
              (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) := by
  change (projectiveChartSections S n I q).symm
      (projectiveChartCoefficientFormsEquiv R S n I q _) = _
  rw [projectiveChartCoefficientFormsEquiv_generator, map_smul]

theorem projectiveChartCoefficientSectionsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (((baseLinear (toBase S n)).obj (omega (toBase S n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion S n I)
          (projectiveAffineInclusion S n J)
          (Spec.map (CommRingCat.ofHom (standardIntersectionMap S n hIJ).toRingHom))
          (projectiveAffineInclusion_restrict S n hIJ))).op)
      (projectiveChartCoefficientSectionsEquiv R S n I q z) =
    projectiveChartCoefficientSectionsEquiv R S n J q
      ((ambientStandardCechRestriction R n q hIJ).baseChange S z) := by
  let w := projectiveChartCoefficientFormsEquiv R S n I q z
  have hm (v : Forms S (StandardIntersectionRing S n I.val) q) :
      ambientStandardCechRestriction S n q hIJ v =
        formMapOfHom S (StandardIntersectionRing S n I.val)
          (StandardIntersectionRing S n J.val) (standardIntersectionMap S n hIJ) q v := by
    rfl
  have hI := (projectiveChartCoefficientSectionsEquiv_apply R S n I q z).trans
    (projectiveChartSections_symm_literal S n I q w)
  have hJA := projectiveChartCoefficientSectionsEquiv_apply R S n J q
    ((ambientStandardCechRestriction R n q hIJ).baseChange S z)
  have hJB := congrArg
    (fun v : Forms S (StandardIntersectionRing S n J.val) q =>
      (projectiveChartSections S n J q).symm v)
    (projectiveChartCoefficientFormsEquiv_restrict R S n hIJ q z)
  have hJC := projectiveChartSections_symm_literal S n J q
    (ambientStandardCechRestriction S n q hIJ w)
  have hJD := congrArg
    (fun v : Forms S (StandardIntersectionRing S n J.val) q =>
      (omegaChartSections (toBase S n) (projectiveAffineInclusion S n J)
        (projectiveAffineInclusion_toBase S n J) q).symm v) (hm w)
  let res := fun u => (((baseLinear (toBase S n)).obj (omega (toBase S n) q)).obj.map
    (homOfLE (omegaChartRange_le (projectiveAffineInclusion S n I)
      (projectiveAffineInclusion S n J)
      (Spec.map (CommRingCat.ofHom (standardIntersectionMap S n hIJ).toRingHom))
      (projectiveAffineInclusion_restrict S n hIJ))).op) u
  have hres := congrArg res hI
  have hr := projectiveChartSections_inv_restrict S n hIJ q w
  have hJ := hJA.trans (hJB.trans (hJC.trans hJD))
  exact hres.trans (hr.trans hJ.symm)

theorem projectiveChartCoefficientSectionsEquiv_derivative
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (omegaDifferential (toBase S n) q).hom.app
        (op (projectiveAffineInclusion S n I).opensRange)
        (projectiveChartCoefficientSectionsEquiv R S n I q z) =
      projectiveChartCoefficientSectionsEquiv R S n I (q + 1)
        ((exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q).baseChange S z) := by
  have h₁ := congrArg
    (fun w : SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange =>
      (omegaDifferential (toBase S n) q).hom.app
        (op (projectiveAffineInclusion S n I).opensRange) w)
    (projectiveChartCoefficientSectionsEquiv_apply R S n I q z)
  have h₂ := projectiveChartSections_inv_differential S n I q
    (projectiveChartCoefficientFormsEquiv R S n I q z)
  have h₃ := congrArg
    (fun w : Forms S (StandardIntersectionRing S n I.val) (q + 1) =>
      (projectiveChartSections S n I (q + 1)).symm w)
    (projectiveChartCoefficientFormsEquiv_derivative R S n I q z).symm
  have h₄ := projectiveChartCoefficientSectionsEquiv_apply R S n I (q + 1)
    ((exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q).baseChange S z)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

end CoefficientForms

section CoefficientCoherence

attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientTensorFormsEquiv_natural
    (A B A' B' : Type) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
    [Algebra.IsPushout R S A B]
    [Algebra R A'] [Algebra R B'] [Algebra S B'] [Algebra A' B']
    [IsScalarTower R A' B'] [IsScalarTower R S B'] [SMulCommClass S A' B']
    [Algebra.IsPushout R S A' B']
    (φ : A →ₐ[R] A') (ψ : B →ₐ[S] B')
    (h : ∀ a, ψ (algebraMap A B a) = algebraMap A' B' (φ a))
    (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A' B' q ((formMapOfHom R A A' φ q).baseChange S z) =
      formMapOfHom S B B' ψ q (coefficientTensorFormsEquiv R S A B q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
      rw [LinearMap.baseChange_tmul, coefficientTensorFormsEquiv_tmul,
        coefficientTensorFormsEquiv_tmul, map_smul,
        relativeFormMap_naturality R S A B A' B' φ ψ h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projectiveRelativeFormMap_wedge
    (A B : Type) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
    (q r : Nat) (x : Forms R A q) (y : Forms R A r) :
    relativeFormMap R S A B (q + r)
        (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
      GradedMonoid.GMul.mul (A := fun j => Forms S B j)
        (relativeFormMap R S A B q x) (relativeFormMap R S A B r y) := by
  change relativeFormMap R S A B (q + r) (projectiveAlgebraWedge R A q r x y) =
    projectiveAlgebraWedge S B q r
      (relativeFormMap R S A B q x) (relativeFormMap R S A B r y)
  have hx : x ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A q]
    trivial
  revert y
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      intro y
      have hy : y ∈ Submodule.span A (Set.range (fun u : Fin r → A =>
          exteriorPower.ιMulti A r (fun i => D R A (u i)))) := by
        rw [span_exactWedges R A r]
        trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨u, rfl⟩ := hy
          rw [projectiveAlgebraWedge_exact, relativeFormMap_exact_wedge,
            relativeFormMap_exact_wedge, relativeFormMap_exact_wedge,
            projectiveAlgebraWedge_exact]
          apply congrArg (exteriorPower.ιMulti B (q + r))
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp only [Fin.append_left, Fin.append_right]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx => simp only [map_smul, relativeFormMap_smul, hx]
  | zero => intro y; simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy =>
      intro z
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul a x _ hx =>
      intro y
      simp only [map_smul, LinearMap.smul_apply, relativeFormMap_smul, hx]

variable (n : Nat)

theorem projectiveChartCoefficientForm_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) r) :
    projectiveChartCoefficientForm R S n I (q + r)
        (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
      GradedMonoid.GMul.mul (A := fun j => Forms S (StandardIntersectionRing S n I.val) j)
        (projectiveChartCoefficientForm R S n I q x)
        (projectiveChartCoefficientForm R S n I r y) := by
  have h₁ := projectiveChartCoefficientForm_apply R S n I (q + r)
    (GradedMonoid.GMul.mul
      (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y)
  have h₂ := congrArg
    (fun w : Forms S (S ⊗[R] StandardIntersectionRing R n I.val) (q + r) =>
      projectiveTensorChartFormsEquiv R S n I (q + r) w)
    (projectiveRelativeFormMap_wedge R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q r x y)
  have h₃ := projectiveFormsCongr_wedge S
    (S ⊗[R] StandardIntersectionRing R n I.val)
    (StandardIntersectionRing S n I.val) (projectiveIntersectionTensorIso R S n I)
    q r
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q x)
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) r y)
  have h₄ := congrArg₂
    (fun u : Forms S (StandardIntersectionRing S n I.val) q =>
      fun v : Forms S (StandardIntersectionRing S n I.val) r =>
        GradedMonoid.GMul.mul
          (A := fun j => Forms S (StandardIntersectionRing S n I.val) j) u v)
    (projectiveChartCoefficientForm_apply R S n I q x).symm
    (projectiveChartCoefficientForm_apply R S n I r y).symm
  exact h₁.trans (h₂.trans (h₃.trans h₄))

theorem projectiveChartCoefficientForm_unit (I : StandardIntersectionIndex n) :
    projectiveChartCoefficientForm R S n I 0
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 (fun i => Fin.elim0 i)) =
      exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0 (fun i => Fin.elim0 i) := by
  have hR : (fun i : Fin 0 => (Fin.elim0 i :
      Ω[StandardIntersectionRing R n I.val⁄R])) =
      (fun i : Fin 0 => D R (StandardIntersectionRing R n I.val)
        (Fin.elim0 i)) := by
    funext i
    exact Fin.elim0 i
  have hS : (fun i : Fin 0 => D S (StandardIntersectionRing S n I.val)
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (Fin.elim0 i))) =
      (fun i : Fin 0 => (Fin.elim0 i :
        Ω[StandardIntersectionRing S n I.val⁄S])) := by
    funext i
    exact Fin.elim0 i
  exact (congrArg (fun w : Forms R (StandardIntersectionRing R n I.val) 0 =>
      projectiveChartCoefficientForm R S n I 0 w)
    (congrArg (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0) hR)).trans
      ((projectiveChartCoefficientForm_exact R S n I 0
        (fun i => Fin.elim0 i)).trans
          (congrArg (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0) hS))

theorem projectiveChartCoefficientSectionsEquiv_unit (I : StandardIntersectionIndex n) :
    projectiveChartCoefficientSectionsEquiv R S n I 0
        ((1 : S) ⊗ₜ[R]
          exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 (fun i => Fin.elim0 i)) =
      (projectiveChartSections S n I 0).symm
        (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0 (fun i => Fin.elim0 i)) := by
  change (projectiveChartSections S n I 0).symm
      (projectiveChartCoefficientFormsEquiv R S n I 0 _) = _
  rw [projectiveChartCoefficientFormsEquiv_tmul, one_smul, projectiveChartCoefficientForm_unit]

set_option backward.isDefEq.respectTransparency false in
theorem projectiveChartCoefficientSectionsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) r) :
    projectiveChartCoefficientSectionsEquiv R S n I (q + r)
        ((1 : S) ⊗ₜ[R]
          GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q r
        (op (projectiveAffineInclusion S n I).opensRange)
        (projectiveChartCoefficientSectionsEquiv R S n I q ((1 : S) ⊗ₜ[R] x))
        (projectiveChartCoefficientSectionsEquiv R S n I r ((1 : S) ⊗ₜ[R] y)) := by
  have hOne := projectiveChartCoefficientSectionsEquiv_one R S n I (q + r)
    (GradedMonoid.GMul.mul
      (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y)
  have hLit := projectiveChartSections_symm_literal S n I (q + r)
    (projectiveChartCoefficientForm R S n I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y))
  have hTwo := congrArg
    (fun w : Forms S (StandardIntersectionRing S n I.val) (q + r) =>
      (omegaChartSections (toBase S n) (projectiveAffineInclusion S n I)
        (projectiveAffineInclusion_toBase S n I) (q + r)).symm w)
    (projectiveChartCoefficientForm_wedge R S n I q r x y)
  have hThree := projectiveChartSections_inv_wedge S n I q r
    (projectiveChartCoefficientForm R S n I q x)
    (projectiveChartCoefficientForm R S n I r y)
  have hx := (projectiveChartCoefficientSectionsEquiv_one R S n I q x).trans
    (projectiveChartSections_symm_literal S n I q
      (projectiveChartCoefficientForm R S n I q x))
  have hy := (projectiveChartCoefficientSectionsEquiv_one R S n I r y).trans
    (projectiveChartSections_symm_literal S n I r
      (projectiveChartCoefficientForm R S n I r y))
  have hFour := congrArg₂
    (fun u : SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange =>
      fun v : SecR (toBase S n) (omega (toBase S n) r)
        (projectiveAffineInclusion S n I).opensRange =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q r
        (op (projectiveAffineInclusion S n I).opensRange) u v) hx.symm hy.symm
  exact hOne.trans (hLit.trans (hTwo.trans (hThree.trans hFour)))

end CoefficientCoherence

section ScalarModuleNormalization

open scoped ChangeOfRings

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
set_option backward.isDefEq.respectTransparency false in
def projectiveScalarModuleEquiv :
    ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)) ≃ₗ[R] S where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    let t : S := s
    change algebraMap R S r * t = r • t
    exact (Algebra.smul_def r t).symm

set_option backward.isDefEq.respectTransparency false in
def projectiveExtendScalarsTensorEquiv (M : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≃ₗ[S] S ⊗[R] M := by
  let e := TensorProduct.congr (projectiveScalarModuleEquiv R S) (LinearEquiv.refl R M)
  exact { e.toAddEquiv with
    map_smul' := fun s z => by
      induction z using TensorProduct.inductionOn with
      | tmul t x =>
        let u : S := t
        change e ((s * u) ⊗ₜ[R, algebraMap R S] x) = s • e (u ⊗ₜ[R, algebraMap R S] x)
        rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.smul_tmul']
        rfl
      | add x y hx hy =>
        change e _ = s • e _ at hx hy ⊢
        simp only [smul_add, map_add, hx, hy] }

theorem projectiveExtendScalarsTensorEquiv_tmul (M : ModuleCat R) (s : S) (x : M) :
    projectiveExtendScalarsTensorEquiv R S M (s ⊗ₜ[R, algebraMap R S] x) = s ⊗ₜ[R] x := rfl

private def coefficientComplexAdjoint
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) :
    C ⟶ ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D :=
  (NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
      (ComplexShape.up Nat)).app C ≫
    ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).map f

private theorem coefficientComplexAdjoint_apply
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) (m : Nat) (x : C.X m) :
    (coefficientComplexAdjoint R S C D f).f m x =
      f.f m ((1 : S) ⊗ₜ[R, algebraMap R S] x) := rfl

end ScalarModuleNormalization

section CoefficientCech

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

def projectiveCechCoefficientForm (a q : Nat) :
    AmbientStandardCechForms R n a q →+ AmbientStandardCechForms S n a q where
  toFun x I := projectiveChartCoefficientForm R S n I.val q (x I)
  map_zero' := by funext I; exact map_zero _
  map_add' x y := by funext I; exact map_add _ _ _

@[simp]
theorem projectiveCechCoefficientForm_apply (a q : Nat)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    projectiveCechCoefficientForm R S n a q x I =
      projectiveChartCoefficientForm R S n I.val q (x I) := rfl

theorem projectiveCechCoefficientForm_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a q (r • x) =
      algebraMap R S r • projectiveCechCoefficientForm R S n a q x := by
  funext I
  exact projectiveChartCoefficientForm_smul R S n I.val q r (x I)

def projectiveCechCoefficientEquiv (a q : Nat) :
    S ⊗[R] AmbientStandardCechForms R n a q ≃ₗ[S] AmbientStandardCechForms S n a q := by
  classical
  exact (TensorProduct.piRight R S S
    (fun I : StandardCechIndex n a => Forms R (StandardIntersectionRing R n I.val.val) q)).trans
      (LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
        projectiveChartCoefficientFormsEquiv R S n I.val q)

theorem projectiveCechCoefficientEquiv_tmul_apply (a q : Nat) (s : S)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    projectiveCechCoefficientEquiv R S n a q (s ⊗ₜ[R] x) I =
      s • projectiveChartCoefficientForm R S n I.val q (x I) := by
  change projectiveChartCoefficientFormsEquiv R S n I.val q (s ⊗ₜ[R] x I) = _
  exact projectiveChartCoefficientFormsEquiv_tmul R S n I.val q s (x I)

theorem projectiveCechCoefficientEquiv_tmul (a q : Nat) (s : S)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientEquiv R S n a q (s ⊗ₜ[R] x) =
      s • projectiveCechCoefficientForm R S n a q x := by
  funext I
  exact projectiveCechCoefficientEquiv_tmul_apply R S n a q s x I

theorem projectiveCechCoefficientForm_delta (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n (a + 1) q (ambientStandardCechDelta R n a q x) =
      ambientStandardCechDelta S n a q (projectiveCechCoefficientForm R S n a q x) := by
  classical
  funext I
  let F := projectiveChartCoefficientForm R S n I.val q
  have hleft := congrArg (fun w : Forms R
      (StandardIntersectionRing R n I.val.val) q => F w)
    (ambientStandardCechDelta_apply R n a q x I)
  have hsum :
      F (∑ i : I.val.val, (-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i))) =
      ∑ i : I.val.val, F ((-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i))) :=
    map_sum F _ _
  have hterms :
      (∑ i : I.val.val, F ((-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))) =
      ∑ i : I.val.val, (-1 : S) ^ I.rank i •
        ambientStandardCechRestriction S n q (I.face_subset i)
          (projectiveCechCoefficientForm R S n a q x (I.face i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hsign : algebraMap R S ((-1 : R) ^ I.rank i) = (-1 : S) ^ I.rank i := by
      simp only [map_pow, map_neg, map_one]
    have h₁ := projectiveChartCoefficientForm_smul R S n I.val q
      ((-1 : R) ^ I.rank i)
      (ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))
    have h₂ := congrArg (fun s : S => s • F
      (ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))) hsign
    have h₃ := congrArg
      (fun w : Forms S (StandardIntersectionRing S n I.val.val) q =>
        (-1 : S) ^ I.rank i • w)
      (projectiveChartCoefficientForm_restrict R S n (I.face_subset i) q (x (I.face i)))
    exact h₁.trans (h₂.trans h₃)
  exact hleft.trans (hsum.trans (hterms.trans
    (ambientStandardCechDelta_apply S n a q (projectiveCechCoefficientForm R S n a q x) I).symm))

theorem projectiveCechCoefficientForm_derivative (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a (q + 1)
        (ambientStandardCechExteriorDerivative R n a q x) =
      ambientStandardCechExteriorDerivative S n a q
        (projectiveCechCoefficientForm R S n a q x) := by
  funext I
  exact projectiveChartCoefficientForm_derivative R S n I.val q (x I)

theorem projectiveCechCoefficientEquiv_delta (a q : Nat)
    (z : S ⊗[R] AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientEquiv R S n (a + 1) q
        ((ambientStandardCechDelta R n a q).baseChange S z) =
      ambientStandardCechDelta S n a q (projectiveCechCoefficientEquiv R S n a q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      rw [LinearMap.baseChange_tmul, projectiveCechCoefficientEquiv_tmul,
        projectiveCechCoefficientEquiv_tmul, map_smul, projectiveCechCoefficientForm_delta]
  | add x y hx hy => simp only [map_add, hx, hy]

def projectiveTotalCoefficientForm (a q : Nat) :
    AmbientStandardCechTotalForms R n a q →+ AmbientStandardCechTotalForms S n a q :=
  (Nat.rec (motive := fun q => ∀ a,
      AmbientStandardCechTotalForms R n a q →+ AmbientStandardCechTotalForms S n a q)
    (fun a => projectiveCechCoefficientForm R S n a 0)
    (fun q ih a => (projectiveCechCoefficientForm R S n a (q + 1)).prodMap (ih (a + 1))) q) a

@[simp]
theorem projectiveTotalCoefficientForm_zero (a : Nat)
    (x : AmbientStandardCechTotalForms R n a 0) :
    projectiveTotalCoefficientForm R S n a 0 x = projectiveCechCoefficientForm R S n a 0 x := rfl

@[simp]
theorem projectiveTotalCoefficientForm_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    projectiveTotalCoefficientForm R S n a (q + 1) x =
      (projectiveCechCoefficientForm R S n a (q + 1) x.1,
        projectiveTotalCoefficientForm R S n (a + 1) q x.2) := rfl

theorem projectiveTotalCoefficientForm_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R S n a q (r • x) =
      algebraMap R S r • projectiveTotalCoefficientForm R S n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_smul R S n a 0 r x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_smul R S n a (q + 1) r x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientForm_head (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalCoefficientForm R S n a q (ambientStandardCechTotalHead R n a q x) =
      ambientStandardCechTotalHead S n a q (projectiveCechCoefficientForm R S n a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      erw [ambientStandardCechTotalHead_succ, projectiveTotalCoefficientForm_succ,
        ambientStandardCechTotalHead_succ, map_zero]

private theorem projectiveCechCoefficientForm_signedDerivative (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a (q + 1)
        ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a q x) =
      (-1 : S) ^ a • ambientStandardCechExteriorDerivative S n a q
        (projectiveCechCoefficientForm R S n a q x) := by
  have hsign : algebraMap R S ((-1 : R) ^ a) = (-1 : S) ^ a := by
    simp only [map_pow, map_neg, map_one]
  have h₁ := projectiveCechCoefficientForm_smul R S n a (q + 1) ((-1 : R) ^ a)
    (ambientStandardCechExteriorDerivative R n a q x)
  have h₂ := congrArg (fun s : S => s • projectiveCechCoefficientForm R S n a (q + 1)
    (ambientStandardCechExteriorDerivative R n a q x)) hsign
  have h₃ := congrArg (fun w : AmbientStandardCechForms S n a (q + 1) =>
    (-1 : S) ^ a • w) (projectiveCechCoefficientForm_derivative R S n a q x)
  exact h₁.trans (h₂.trans h₃)

theorem projectiveTotalCoefficientForm_differential (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R S n a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientForm R S n a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : AmbientStandardCechTotalForms R n a q),
      projectiveTotalCoefficientForm R S n a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientForm R S n a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : AmbientStandardCechTotalForms R n a 1 =>
          projectiveTotalCoefficientForm R S n a 1 z)
          (ambientStandardCechTotalDifferential_zero R n a x)).trans
            (projectiveTotalCoefficientForm_succ R S n a 0
              ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x,
                ambientStandardCechDelta R n a 0 x))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms S n a 0 =>
          ambientStandardCechTotalDifferential S n a 0 z)
          (projectiveTotalCoefficientForm_zero R S n a x)).trans
            (ambientStandardCechTotalDifferential_zero S n a
              (projectiveCechCoefficientForm R S n a 0 x))
      have hfst := projectiveCechCoefficientForm_signedDerivative R S n a 0 x
      have hsnd :=
        (projectiveTotalCoefficientForm_zero R S n (a + 1)
          (ambientStandardCechDelta R n a 0 x)).trans
            (projectiveCechCoefficientForm_delta R S n a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : AmbientStandardCechTotalForms R n a (q + 1 + 1) =>
          projectiveTotalCoefficientForm R S n a (q + 1 + 1) z)
          (ambientStandardCechTotalDifferential_succ R n a q x)).trans
            (projectiveTotalCoefficientForm_succ R S n a (q + 1)
              ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1) x.1,
                ambientStandardCechTotalHead R n (a + 1) (q + 1)
                    (ambientStandardCechDelta R n a (q + 1) x.1) +
                  ambientStandardCechTotalDifferential R n (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms S n a (q + 1) =>
          ambientStandardCechTotalDifferential S n a (q + 1) z)
          (projectiveTotalCoefficientForm_succ R S n a q x)).trans
            (ambientStandardCechTotalDifferential_succ S n a q
              (projectiveCechCoefficientForm R S n a (q + 1) x.1,
                projectiveTotalCoefficientForm R S n (a + 1) q x.2))
      have hfst := projectiveCechCoefficientForm_signedDerivative R S n a (q + 1) x.1
      have hhead :=
        (projectiveTotalCoefficientForm_head R S n (a + 1) (q + 1)
          (ambientStandardCechDelta R n a (q + 1) x.1)).trans
            (congrArg (fun z : AmbientStandardCechForms S n (a + 1) (q + 1) =>
              ambientStandardCechTotalHead S n (a + 1) (q + 1) z)
              (projectiveCechCoefficientForm_delta R S n a (q + 1) x.1))
      have hsnd :=
        (map_add (projectiveTotalCoefficientForm R S n (a + 1) (q + 1))
          (ambientStandardCechTotalHead R n (a + 1) (q + 1)
            (ambientStandardCechDelta R n a (q + 1) x.1))
          (ambientStandardCechTotalDifferential R n (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : AmbientStandardCechTotalForms S n (a + 1) (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x

def projectiveTotalCoefficientEquiv (a q : Nat) :
    S ⊗[R] AmbientStandardCechTotalForms R n a q ≃ₗ[S]
      AmbientStandardCechTotalForms S n a q :=
  (Nat.rec (motive := fun q => ∀ a,
      S ⊗[R] AmbientStandardCechTotalForms R n a q ≃ₗ[S]
        AmbientStandardCechTotalForms S n a q)
    (fun a => projectiveCechCoefficientEquiv R S n a 0)
    (fun q ih a =>
      (TensorProduct.prodRight R S S (AmbientStandardCechForms R n a (q + 1))
        (AmbientStandardCechTotalForms R n (a + 1) q)).trans
        ((projectiveCechCoefficientEquiv R S n a (q + 1)).prodCongr (ih (a + 1)))) q) a

theorem projectiveTotalCoefficientEquiv_tmul (a q : Nat) (s : S)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientEquiv R S n a q (s ⊗ₜ[R] x) =
      s • projectiveTotalCoefficientForm R S n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientEquiv_tmul R S n a 0 s x
  | succ q ih =>
      change (projectiveCechCoefficientEquiv R S n a (q + 1) (s ⊗ₜ[R] x.1),
        projectiveTotalCoefficientEquiv R S n (a + 1) q (s ⊗ₜ[R] x.2)) = _
      exact Prod.ext (projectiveCechCoefficientEquiv_tmul R S n a (q + 1) s x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientEquiv_differential (a q : Nat)
    (z : S ⊗[R] AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientEquiv R S n a (q + 1)
        ((ambientStandardCechTotalDifferential R n a q).baseChange S z) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientEquiv R S n a q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      rw [LinearMap.baseChange_tmul, projectiveTotalCoefficientEquiv_tmul,
        projectiveTotalCoefficientEquiv_tmul, map_smul,
        projectiveTotalCoefficientForm_differential]
  | add x y hx hy => simp only [map_add, hx, hy]

private def coefficientTensorComplexIso
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ∀ a, S ⊗[R] C.X a ≃ₗ[S] D.X a)
    (h : ∀ (a : Nat) (x : C.X a),
      e (a + 1) ((1 : S) ⊗ₜ[R] (C.d a (a + 1) x)) =
        D.d a (a + 1) (e a ((1 : S) ⊗ₜ[R] x))) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => ((projectiveExtendScalarsTensorEquiv R S (C.X a)).trans (e a)).toModuleIso)
    (by
      intro a b hab
      obtain rfl : a + 1 = b := hab
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      change D.d a (a + 1)
          (e a (projectiveExtendScalarsTensorEquiv R S (C.X a)
            ((1 : S) ⊗ₜ[R, algebraMap R S] x))) =
        e (a + 1) (projectiveExtendScalarsTensorEquiv R S (C.X (a + 1))
          (((ModuleCat.extendScalars (algebraMap R S)).map (C.d a (a + 1)))
            ((1 : S) ⊗ₜ[R, algebraMap R S] x)))
      have hleft := congrArg
        (fun z : S ⊗[R] C.X a => D.d a (a + 1) (e a z))
        (projectiveExtendScalarsTensorEquiv_tmul R S (C.X a) 1 x)
      have hright := congrArg
        (fun z : (ModuleCat.extendScalars (algebraMap R S)).obj (C.X (a + 1)) =>
          e (a + 1) (projectiveExtendScalarsTensorEquiv R S (C.X (a + 1)) z))
        (ModuleCat.ExtendScalars.map_tmul (algebraMap R S) (C.d a (a + 1)) 1 x)
      have hnormal := congrArg (fun z : S ⊗[R] C.X (a + 1) => e (a + 1) z)
        (projectiveExtendScalarsTensorEquiv_tmul R S (C.X (a + 1))
          1 (C.d a (a + 1) x))
      exact hleft.trans ((h a x).symm.trans (hright.trans hnormal).symm))

private theorem coefficientTensorComplexIso_hom_apply
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ∀ a, S ⊗[R] C.X a ≃ₗ[S] D.X a)
    (h : ∀ (a : Nat) (x : C.X a),
      e (a + 1) ((1 : S) ⊗ₜ[R] (C.d a (a + 1) x)) =
        D.d a (a + 1) (e a ((1 : S) ⊗ₜ[R] x)))
    (a : Nat) (s : S) (x : C.X a) :
    (coefficientTensorComplexIso R S C D e h).hom.f a
        (s ⊗ₜ[R, algebraMap R S] x) = e a (s ⊗ₜ[R] x) := by
  change e a (projectiveExtendScalarsTensorEquiv R S (C.X a)
    (s ⊗ₜ[R, algebraMap R S] x)) = e a (s ⊗ₜ[R] x)
  exact congrArg (fun z : S ⊗[R] C.X a => e a z)
    (projectiveExtendScalarsTensorEquiv_tmul R S (C.X a) s x)

def projectiveCechCoefficientIso (q : Nat) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R n q) ≅
        ambientStandardCechComplex S n q :=
  coefficientTensorComplexIso R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (fun a => projectiveCechCoefficientEquiv R S n a q)
    (fun a x => by
      have hR := ConcreteCategory.congr_hom (ambientStandardCechComplex_d R n a q) x
      have hS := ConcreteCategory.congr_hom (ambientStandardCechComplex_d S n a q)
        (projectiveCechCoefficientEquiv R S n a q ((1 : S) ⊗ₜ[R] x))
      have h := projectiveCechCoefficientEquiv_delta R S n a q ((1 : S) ⊗ₜ[R] x)
      have ht := congrArg
        (fun z : S ⊗[R] AmbientStandardCechForms R n (a + 1) q =>
          projectiveCechCoefficientEquiv R S n (a + 1) q z)
        (LinearMap.baseChange_tmul (ambientStandardCechDelta R n a q) (1 : S) x)
      exact (congrArg (fun w : AmbientStandardCechForms R n (a + 1) q =>
        projectiveCechCoefficientEquiv R S n (a + 1) q ((1 : S) ⊗ₜ[R] w)) hR).trans
          (ht.symm.trans (h.trans hS.symm)))

def projectiveTotalCoefficientIso :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex R n 0) ≅
        ambientStandardCechTotalComplex S n 0 :=
  coefficientTensorComplexIso R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (fun a => projectiveTotalCoefficientEquiv R S n 0 a)
    (fun a x => by
      have hR := ConcreteCategory.congr_hom (ambientStandardCechTotalComplex_d R n 0 a) x
      have hS := ConcreteCategory.congr_hom (ambientStandardCechTotalComplex_d S n 0 a)
        (projectiveTotalCoefficientEquiv R S n 0 a ((1 : S) ⊗ₜ[R] x))
      have h := projectiveTotalCoefficientEquiv_differential R S n 0 a ((1 : S) ⊗ₜ[R] x)
      have ht := congrArg
        (fun z : S ⊗[R] AmbientStandardCechTotalForms R n 0 (a + 1) =>
          projectiveTotalCoefficientEquiv R S n 0 (a + 1) z)
        (LinearMap.baseChange_tmul (ambientStandardCechTotalDifferential R n 0 a) (1 : S) x)
      exact (congrArg (fun w : AmbientStandardCechTotalForms R n 0 (a + 1) =>
        projectiveTotalCoefficientEquiv R S n 0 (a + 1) ((1 : S) ⊗ₜ[R] w)) hR).trans
          (ht.symm.trans (h.trans hS.symm)))

def projectiveCechCoefficientMap (q : Nat) :
    ambientStandardCechComplex R n q ⟶
      ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj (ambientStandardCechComplex S n q) :=
  coefficientComplexAdjoint R S (ambientStandardCechComplex R n q)
    (ambientStandardCechComplex S n q) (projectiveCechCoefficientIso R S n q).hom

def projectiveTotalCoefficientMap :
    ambientStandardCechTotalComplex R n 0 ⟶
      ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex S n 0) :=
  coefficientComplexAdjoint R S (ambientStandardCechTotalComplex R n 0)
    (ambientStandardCechTotalComplex S n 0) (projectiveTotalCoefficientIso R S n).hom

@[simp]
theorem projectiveCechCoefficientMap_f_apply (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    (projectiveCechCoefficientMap R S n q).f a x =
      projectiveCechCoefficientForm R S n a q x := by
  have ha := coefficientComplexAdjoint_apply R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientIso R S n q).hom a x
  have hb : (projectiveCechCoefficientIso R S n q).hom.f a
      ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      projectiveCechCoefficientEquiv R S n a q ((1 : S) ⊗ₜ[R] x) := by
    unfold projectiveCechCoefficientIso
    exact coefficientTensorComplexIso_hom_apply R S
      (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
      (fun b => projectiveCechCoefficientEquiv R S n b q) _ a 1 x
  exact ha.trans (hb.trans
    ((projectiveCechCoefficientEquiv_tmul R S n a q 1 x).trans (one_smul S _)))

@[simp]
theorem projectiveTotalCoefficientMap_f_apply (m : Nat)
    (x : AmbientStandardCechTotalForms R n 0 m) :
    (projectiveTotalCoefficientMap R S n).f m x =
      projectiveTotalCoefficientForm R S n 0 m x := by
  have ha := coefficientComplexAdjoint_apply R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientIso R S n).hom m x
  have hb : (projectiveTotalCoefficientIso R S n).hom.f m
      ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      projectiveTotalCoefficientEquiv R S n 0 m ((1 : S) ⊗ₜ[R] x) := by
    unfold projectiveTotalCoefficientIso
    exact coefficientTensorComplexIso_hom_apply R S
      (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
      (fun b => projectiveTotalCoefficientEquiv R S n 0 b) _ m 1 x
  exact ha.trans (hb.trans
    ((projectiveTotalCoefficientEquiv_tmul R S n 0 m 1 x).trans (one_smul S _)))

end CoefficientCech

section CoefficientIdentityComposition

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]

theorem projectiveIntersectionCoefficientMap_identity (n : Nat)
    (I : StandardIntersectionIndex n) :
    projectiveIntersectionCoefficientMap R n (RingHom.id R) I =
      RingHom.id (StandardIntersectionRing R n I.val) := by
  have h : projectiveCoefficientGradedMap R n (RingHom.id R) =
      GradedRingHom.id (grading R n) := by
    apply GradedRingHom.ext
    intro p
    exact MvPolynomial.map_id p
  change HomogeneousLocalization.map (projectiveCoefficientGradedMap R n (RingHom.id R)) _ = _
  simp only [h]
  exact HomogeneousLocalization.map_id (grading R n)
    (Submonoid.powers (intersectionMonomial R n I.val))

theorem projectiveIntersectionCoefficientMap_composition (n : Nat)
    (c : R →+* S) (e : S →+* T) (I : StandardIntersectionIndex n) :
    projectiveIntersectionCoefficientMap R n (e.comp c) I =
      (projectiveIntersectionCoefficientMap S n e I).comp
        (projectiveIntersectionCoefficientMap R n c I) := by
  have h : projectiveCoefficientGradedMap R n (e.comp c) =
      (projectiveCoefficientGradedMap S n e).comp (projectiveCoefficientGradedMap R n c) := by
    apply GradedRingHom.ext
    intro p
    exact (MvPolynomial.map_map c e p).symm
  change HomogeneousLocalization.map (projectiveCoefficientGradedMap R n (e.comp c)) _ = _
  simp only [h]
  exact HomogeneousLocalization.map_comp _ _

theorem projectiveChartCoefficientForm_identity (n : Nat)
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R R n I q w = w := by
  have h : projectiveChartCoefficientForm R R n I q =
      AddMonoidHom.id (Forms R (StandardIntersectionRing R n I.val) q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    rw [projectiveChartCoefficientForm_generator, Algebra.algebraMap_self,
      projectiveIntersectionCoefficientMap_identity]
    rfl
  exact DFunLike.congr_fun h w

variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

theorem projectiveChartCoefficientForm_composition (n : Nat)
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm S T n I q (projectiveChartCoefficientForm R S n I q w) =
      projectiveChartCoefficientForm R T n I q w := by
  have hc (a : StandardIntersectionRing R n I.val) :
      projectiveIntersectionCoefficientMap S n (algebraMap S T) I
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        projectiveIntersectionCoefficientMap R n (algebraMap R T) I a := by
    rw [← RingHom.comp_apply, ← projectiveIntersectionCoefficientMap_composition,
      ← IsScalarTower.algebraMap_eq R S T]
  have h : (projectiveChartCoefficientForm S T n I q).comp
      (projectiveChartCoefficientForm R S n I q) =
      projectiveChartCoefficientForm R T n I q := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveChartCoefficientForm S T n I q
        (projectiveChartCoefficientForm R S n I q _) = _
    rw [projectiveChartCoefficientForm_generator, projectiveChartCoefficientForm_generator,
      projectiveChartCoefficientForm_generator]
    simp only [hc]
  exact DFunLike.congr_fun h w

theorem projectiveCechCoefficientForm_identity (n a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R R n a q x = x := by
  funext I
  exact projectiveChartCoefficientForm_identity R n I.val q (x I)

theorem projectiveCechCoefficientForm_composition (n a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm S T n a q (projectiveCechCoefficientForm R S n a q x) =
      projectiveCechCoefficientForm R T n a q x := by
  funext I
  exact projectiveChartCoefficientForm_composition R S T n I.val q (x I)

theorem projectiveTotalCoefficientForm_identity (n a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R R n a q x = x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_identity R n a 0 x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_identity R n a (q + 1) x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientForm_composition (n a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm S T n a q (projectiveTotalCoefficientForm R S n a q x) =
      projectiveTotalCoefficientForm R T n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_composition R S T n a 0 x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_composition R S T n a (q + 1) x.1)
        (ih (a + 1) x.2)

end CoefficientIdentityComposition

section CoefficientPrincipalRefinement

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower

variable (R S A B A' B' : Type)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]
  [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
  [Algebra R B'] [Algebra S B'] [Algebra A' B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower R A' B'] [IsScalarTower R S B'] [SMulCommClass S A' B']
  [IsScalarTower S B B'] [IsScalarTower A B B'] [IsScalarTower A A' B']
  [Algebra.IsPushout R S A' B']

theorem coefficientTensorFormsEquiv_principal (t : A)
    [IsLocalization.Away t A'] [IsLocalization.Away (algebraMap A B t) B']
    (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A' B' q ((formMap R A A' q).baseChange S z) =
      formMap S B B' q (coefficientTensorFormsEquiv R S A B q z) := by
  have h (a : A) :
      (IsScalarTower.toAlgHom S B B') (algebraMap A B a) =
        algebraMap A' B' ((IsScalarTower.toAlgHom R A A') a) := by
    change algebraMap B B' (algebraMap A B a) = algebraMap A' B' (algebraMap A A' a)
    rw [← IsScalarTower.algebraMap_apply A B B', ← IsScalarTower.algebraMap_apply A A' B']
  have hn := coefficientTensorFormsEquiv_natural R S A B A' B'
    (IsScalarTower.toAlgHom R A A') (IsScalarTower.toAlgHom S B B') h q z
  rw [localizationFormMapOfHom_eq R A A' (Submonoid.powers t),
    localizationFormMapOfHom_eq S B B' (Submonoid.powers (algebraMap A B t))] at hn
  exact hn

end CoefficientPrincipalRefinement

section FlatHomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S]

private theorem projectiveExtendScalars_exact
    (C : ShortComplex (ModuleCat R)) (hC : C.Exact) :
    (C.map (ModuleCat.extendScalars (algebraMap R S))).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
  have hflat : Module.Flat R S := inferInstance
  have hm : Module.compHom S (algebraMap R S) = (inferInstance : Module R S) := by
    ext r x
    exact (Algebra.smul_def r x).symm
  letI : Module R S := Module.compHom S (algebraMap R S)
  haveI : Module.Flat R S := by
    change @Module.Flat R S _ _ (Module.compHom S (algebraMap R S))
    rw [hm]
    exact hflat
  exact Module.Flat.lTensor_exact S hC

local instance projectiveExtendScalars_preservesHomology :
    (ModuleCat.extendScalars (algebraMap R S)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (projectiveExtendScalars_exact R S)

def projectiveFlatHomologyTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (C.homology m) ≅
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).homology m :=
  ((C.sc m).mapHomologyIso (ModuleCat.extendScalars (algebraMap R S))).symm

def projectiveFlatCyclesTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (C.cycles m) ≅
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).cycles m :=
  ((C.sc m).mapCyclesIso (ModuleCat.extendScalars (algebraMap R S))).symm

@[reassoc]
theorem projectiveFlatHomologyTensorIso_naturality
    {C D : CochainComplex (ModuleCat R) Nat} (f : C ⟶ D) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).map (HomologicalComplex.homologyMap f m) ≫
        (projectiveFlatHomologyTensorIso R S D m).hom =
      (projectiveFlatHomologyTensorIso R S C m).hom ≫
        HomologicalComplex.homologyMap
          (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).map f) m :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up Nat) m).map f)
    (ModuleCat.extendScalars (algebraMap R S))

@[reassoc]
theorem projectiveFlatCyclesTensorIso_iCycles
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (projectiveFlatCyclesTensorIso R S C m).hom ≫
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).iCycles m =
      (ModuleCat.extendScalars (algebraMap R S)).map (C.iCycles m) := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let T := C.sc m
  change (T.mapCyclesIso E).inv ≫ (T.map E).iCycles = E.map T.iCycles
  rw [← T.mapCyclesIso_hom_iCycles E, Iso.inv_hom_id_assoc]

private theorem projectiveExactFunctor_homologyπ
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : ShortComplex A) :
    F.map T.homologyπ ≫ (T.mapHomologyIso F).inv =
      (T.mapCyclesIso F).inv ≫ (T.map F).homologyπ := by
  rw [T.leftHomologyData.mapHomologyIso_eq F, T.leftHomologyData.mapCyclesIso_eq F]
  change F.map T.homologyπ ≫
      (F.map T.leftHomologyData.homologyIso.hom ≫
        (T.leftHomologyData.map F).homologyIso.inv) =
    (F.map T.leftHomologyData.cyclesIso.hom ≫
        (T.leftHomologyData.map F).cyclesIso.inv) ≫ (T.map F).homologyπ
  erw [Category.assoc (F.map T.leftHomologyData.cyclesIso.hom)]
  erw [← Category.assoc, ← F.map_comp,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    F.map_comp, Category.assoc]
  congr 1
  exact (T.leftHomologyData.map F).π_comp_homologyIso_inv

private theorem projectiveExactFunctor_homologyπ_forward
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : ShortComplex A) :
    (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
  apply (cancel_epi (T.mapCyclesIso F).inv).mp
  rw [← Category.assoc, ← projectiveExactFunctor_homologyπ,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

@[reassoc]
theorem projectiveFlatHomologyTensorIso_homologyπ
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).map (C.homologyπ m) ≫
        (projectiveFlatHomologyTensorIso R S C m).hom =
      (projectiveFlatCyclesTensorIso R S C m).hom ≫
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).homologyπ m :=
  projectiveExactFunctor_homologyπ (ModuleCat.extendScalars (algebraMap R S)) (C.sc m)

theorem projectiveFlatHomologyTensorIso_homologyπ_apply
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    (z : (ModuleCat.extendScalars (algebraMap R S)).obj (C.cycles m)) :
    (projectiveFlatHomologyTensorIso R S C m).hom
        ((ModuleCat.extendScalars (algebraMap R S)).map (C.homologyπ m) z) =
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).homologyπ m
        ((projectiveFlatCyclesTensorIso R S C m).hom z) :=
  ConcreteCategory.congr_hom (projectiveFlatHomologyTensorIso_homologyπ R S C m) z

theorem projectiveFlatHomologyTensorIso_unit
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveFlatHomologyTensorIso R S C m).hom =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
          (ComplexShape.up Nat)).app C) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).obj C) m).hom := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let F := ModuleCat.restrictScalars (algebraMap R S)
  let CE := (E.mapHomologicalComplex (ComplexShape.up Nat)).obj C
  let η := (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
  let u : C ⟶ (F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE :=
    (NatTrans.mapHomologicalComplex η (ComplexShape.up Nat)).app C
  let zE := projectiveFlatCyclesTensorIso R S C m
  let zF : ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).cycles m ≅
      F.obj (CE.cycles m) := (CE.sc m).mapCyclesIso F
  have hz : HomologicalComplex.cyclesMap u m ≫ zF.hom =
      η.app (C.cycles m) ≫ F.map zE.hom := by
    apply (cancel_mono (F.map (CE.iCycles m))).mp
    have hF : zF.hom ≫ F.map (CE.iCycles m) =
        ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).iCycles m :=
      (CE.sc m).mapCyclesIso_hom_iCycles F
    have hE : zE.hom ≫ CE.iCycles m = E.map (C.iCycles m) :=
      projectiveFlatCyclesTensorIso_iCycles R S C m
    rw [Category.assoc, hF, HomologicalComplex.cyclesMap_i,
      Category.assoc, ← F.map_comp, hE]
    exact η.naturality (C.iCycles m)
  apply (cancel_epi (C.homologyπ m)).mp
  change C.homologyπ m ≫ (η.app (C.homology m) ≫ F.map _) =
    C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫ _)
  calc
    C.homologyπ m ≫ (η.app (C.homology m) ≫
        F.map (projectiveFlatHomologyTensorIso R S C m).hom) =
        η.app (C.cycles m) ≫
          F.map (E.map (C.homologyπ m) ≫
            (projectiveFlatHomologyTensorIso R S C m).hom) := by
      rw [Functor.map_comp, ← Category.assoc]
      exact congrArg (fun k => k ≫ F.map (projectiveFlatHomologyTensorIso R S C m).hom)
        (η.naturality (C.homologyπ m))
    _ = (η.app (C.cycles m) ≫ F.map zE.hom) ≫ F.map (CE.homologyπ m) := by
      rw [projectiveFlatHomologyTensorIso_homologyπ, Functor.map_comp, Category.assoc]
    _ = (HomologicalComplex.cyclesMap u m ≫ zF.hom) ≫
        F.map (CE.homologyπ m) := by exact congrArg (fun k => k ≫ F.map (CE.homologyπ m)) hz.symm
    _ = HomologicalComplex.cyclesMap u m ≫
        (((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).homologyπ m ≫
          (CechCoefficients.homologyRestrictionIso (algebraMap R S) CE m).hom) := by
      rw [Category.assoc]
      exact congrArg (fun k => HomologicalComplex.cyclesMap u m ≫ k)
        (projectiveExactFunctor_homologyπ_forward F (CE.sc m)).symm
    _ = C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S) CE m).hom) := by
      rw [← Category.assoc, ← HomologicalComplex.homologyπ_naturality, Category.assoc]

theorem projectiveFlatHomologyTensorIso_adjunction
    (C : CochainComplex (ModuleCat R) Nat) (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          ((projectiveFlatHomologyTensorIso R S C m).hom ≫
            HomologicalComplex.homologyMap f m) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
            (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
            (ComplexShape.up Nat)).app C ≫
          ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).map f) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom := by
  rw [Functor.map_comp, ← Category.assoc, projectiveFlatHomologyTensorIso_unit,
    Category.assoc, ← CechCoefficients.homologyRestriction_naturality,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp]

private theorem coefficientComplexAdjoint_homologyIso
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map
        ((projectiveFlatHomologyTensorIso R S C m ≪≫
          HomologicalComplex.homologyMapIso e m).hom) =
    HomologicalComplex.homologyMap (coefficientComplexAdjoint R S C D e.hom) m ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom :=
  projectiveFlatHomologyTensorIso_adjunction R S C D e.hom m

variable (n : Nat)

def betaDR_algIso (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ≅
      (ambientStandardCechTotalComplex S n 0).homology m :=
  projectiveFlatHomologyTensorIso R S (ambientStandardCechTotalComplex R n 0) m ≪≫
    HomologicalComplex.homologyMapIso (projectiveTotalCoefficientIso R S n) m

def betaH_algIso (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ≅
      (ambientStandardCechComplex S n q).homology a :=
  projectiveFlatHomologyTensorIso R S (ambientStandardCechComplex R n q) a ≪≫
    HomologicalComplex.homologyMapIso (projectiveCechCoefficientIso R S n q) a

end FlatHomology

section UniversalProjectiveCoefficientHomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

def betaDR_alg (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ⟶
      (ambientStandardCechTotalComplex S n 0).homology m :=
  ProjectiveUniversalCoefficientHomology.map (algebraMap R S)
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientMap R S n) m

def betaH_alg (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ⟶
      (ambientStandardCechComplex S n q).homology a :=
  ProjectiveUniversalCoefficientHomology.map (algebraMap R S)
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientMap R S n q) a

/-- The unrestricted map agrees with the original flat homology comparison. -/
theorem betaDR_alg_eq_flatIso [Module.Flat R S] (m : Nat) :
    betaDR_alg R S n m = (betaDR_algIso R S n m).hom := by
  apply ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction
  exact coefficientComplexAdjoint_homologyIso R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientIso R S n) m

/-- The unrestricted row map agrees with the original flat homology comparison. -/
theorem betaH_alg_eq_flatIso [Module.Flat R S] (q a : Nat) :
    betaH_alg R S n q a = (betaH_algIso R S n q a).hom := by
  apply ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction
  exact coefficientComplexAdjoint_homologyIso R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientIso R S n q) a

private instance betaDR_alg_isIso_of_flat [Module.Flat R S] (m : Nat) : IsIso (betaDR_alg R S n m) := by
  rw [betaDR_alg_eq_flatIso R S n m]
  infer_instance

private instance betaH_alg_isIso_of_flat [Module.Flat R S] (q a : Nat) : IsIso (betaH_alg R S n q a) := by
  rw [betaH_alg_eq_flatIso R S n q a]
  infer_instance

theorem betaDR_alg_adjunction (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        ((ambientStandardCechTotalComplex R n 0).homology m) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map (betaDR_alg R S n m) =
    HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S)
        (ambientStandardCechTotalComplex S n 0) m).hom :=
  ProjectiveUniversalCoefficientHomology.adjunction (algebraMap R S)
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientMap R S n) m

theorem betaH_alg_adjunction (q a : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        ((ambientStandardCechComplex R n q).homology a) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map (betaH_alg R S n q a) =
    HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S)
        (ambientStandardCechComplex S n q) a).hom :=
  ProjectiveUniversalCoefficientHomology.adjunction (algebraMap R S)
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientMap R S n q) a

end UniversalProjectiveCoefficientHomology

end Projective.GeometricCohomology


/-!
## Projective base change, actual relative coefficient maps, and geometric comparison squares
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct
namespace Projective.GeometricCohomology
namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

def pullbackCover {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T) :
    FinOpenCover S I where
  opens i := (Opens.map g).obj (U.opens i)
  covers := by
    ext x
    have hx : g x ∈ iSup U.opens := by rw [U.covers]; trivial
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨i, hi⟩

theorem pullback_inf {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    (s : Finset I) :
    s.inf (pullbackCover U g).opens = (Opens.map g).obj (s.inf U.opens) :=
  (map_finset_inf g.frameHom s U.opens).symm

def pullbackTerm {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ⟶ ModuleCat.of R (coverTerm (pullbackCover U g) N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R (OrderedSections.coefficients U M)
    (OrderedSections.coefficients (pullbackCover U g) N)
      (fun s => (f.hom.app (op (s.val.inf U.opens)) ≫
        N.obj.map (eqToHom (pullback_inf U g s.val)).op).hom) a)

theorem pullbackTerm_delta {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    pullbackTerm U g f a ≫ OrderedSections.delta (pullbackCover U g) N a =
      OrderedSections.delta U M a ≫ pullbackTerm U g f (a + 1) := by
  apply ModuleCat.hom_ext
  apply FiniteOrderedCech.delta_map
  intro s t h z
  have hs : ModuleCat.ofHom (OrderedSections.restrict U M h) ≫
      (f.hom.app (op (t.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g t.val)).op) =
    (f.hom.app (op (s.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val)).op) ≫
      ModuleCat.ofHom (OrderedSections.restrict (pullbackCover U g) N h) := by
    change M.obj.map _ ≫ (f.hom.app _ ≫ N.obj.map _) =
      (f.hom.app _ ≫ N.obj.map _) ≫ N.obj.map _
    rw [← Category.assoc, f.hom.naturality]
    simp only [Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs.symm z

theorem pullbackTerm_naturality {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (a : Nat) :
    OrderedSections.map U b a ≫ pullbackTerm U g f' a =
      pullbackTerm U g f a ≫ OrderedSections.map (pullbackCover U g) c a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs := congrArg (fun k => k.hom.app (op (inter U s))) h
  change b.hom.app _ ≫ f'.hom.app _ = f.hom.app _ ≫ c.hom.app _ at hs
  change (b.hom.app _ ≫ f'.hom.app _ ≫ N'.obj.map _) (z s) =
    (f.hom.app _ ≫ N.obj.map _ ≫ c.hom.app _) (z s)
  rw [← Category.assoc]
  erw [hs]
  simp only [Category.assoc]
  erw [← c.hom.naturality]
  rfl

def cechBicomplexPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechBicomplex U K ⟶ cechBicomplex (pullbackCover U g) L :=
  HomologicalComplex₂.homMk
    (fun ⟨a, q⟩ => pullbackTerm U g (alpha.f q) a)
    (by
      rintro a b q rfl
      dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact pullbackTerm_delta U g (alpha.f q) a)
    (by
      rintro a q p h
      exact (pullbackTerm_naturality U g _ _ _ _ (alpha.comm q p).symm a).symm)

def cechPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cech U K ⟶ cech (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (cechBicomplexPullback U g alpha) (ComplexShape.up Nat)

def iteratePullback {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :=
  (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map f ≫
    (Godement.godementPushforwardIterate g n).app N

theorem iteratePullback_naturality {S : TopCat.{0}} (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (n : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map b ≫
      iteratePullback g f' n = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) S) n).map c) := by
  unfold iteratePullback
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

theorem iteratePullback_differential {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :
    (Godement.MonadResolution.differential (Godement.stalkMonad (ModuleCat R) T) n).app M ≫
      iteratePullback g f (n + 1) = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.differential
            (Godement.stalkMonad (ModuleCat R) S) n).app N) := by
  unfold iteratePullback
  rw [← Category.assoc, ← (Godement.MonadResolution.differential
    (Godement.stalkMonad (ModuleCat R) T) n).naturality f, Category.assoc,
    Godement.godementPushforwardIterate_differential, ← Category.assoc]

def resolvedPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (a : Nat) :
    resolvedColumn U K a ⟶ resolvedColumn (pullbackCover U g) L a :=
  HomologicalComplex₂.homMk
    (fun ⟨r, q⟩ => pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a)
    (by
      rintro r s q rfl
      dsimp only [resolvedColumn, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        Functor.comp_obj, Godement.MonadResolution.complexFunctor, Godement.MonadResolution.complex]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_differential g (alpha.f q) (r + 1)) a).symm)
    (by
      intro r q p h
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_naturality g _ _ _ _ (alpha.comm q p).symm (r + 1)) a).symm)

def triplePullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    tripleBicomplex U K ⟶ tripleBicomplex (pullbackCover U g) L :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedPullback U g alpha a) (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact pullbackTerm_delta U g (iteratePullback g (alpha.f q) (r + 1)) a)

def tripleTotalPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechGodement U K ⟶ cechGodement (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (triplePullback U g alpha) (ComplexShape.up Nat)

theorem pullbackTerm_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (a : Nat) :
    pullbackTerm U g f a ≫ pullbackTerm (pullbackCover U g) h k a =
      pullbackTerm U (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  change (f.hom.app _ ≫ N.obj.map _ ≫ k.hom.app _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  erw [k.hom.naturality_assoc]
  change (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  rw [← P.obj.map_comp]
  rfl

theorem iteratePullback_comp {S Z : TopCat.{0}}
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (n : Nat) :
    iteratePullback (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) n =
      iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (iteratePullback h k n) := by
  unfold iteratePullback
  rw [Functor.map_comp, Godement.godementPushforwardIterate_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).map k))]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

theorem cechPullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a q n : Nat) (hn : a + q = n) :
    cechInject U K a q n hn ≫ (cechPullback U g alpha).f n =
      pullbackTerm U g (alpha.f q) a ≫ cechInject (pullbackCover U g) L a q n hn := by
  unfold cechInject cechPullback
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem triplePullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a r q n : Nat) (hn : a + (r + q) = n) :
    tripleInject U K a r q n hn ≫ (tripleTotalPullback U g alpha).f n =
      pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a ≫
        tripleInject (pullbackCover U g) L a r q n hn := by
  unfold tripleInject tripleTotalPullback
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map (resolvedPullback U g alpha a) _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

theorem cechPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    cechPullback U g alpha ≫ cechPullback (pullbackCover U g) h beta =
      cechPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _
  rw [← Category.assoc, cechPullback_inject, Category.assoc, cechPullback_inject,
    cechPullback_inject, ← Category.assoc, pullbackTerm_comp]
  rfl

theorem tripleTotalPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    tripleTotalPullback U g alpha ≫ tripleTotalPullback (pullbackCover U g) h beta =
      tripleTotalPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _
  rw [← Category.assoc, triplePullback_inject, Category.assoc, triplePullback_inject,
    triplePullback_inject, ← Category.assoc, pullbackTerm_comp, ← iteratePullback_comp]
  rfl

theorem cechUnit_pullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechPullback U g alpha ≫ cechUnit (pullbackCover U g) L =
      cechUnit U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechPullback_inject, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, triplePullback_inject]
  simp only [← Category.assoc]
  congr 1
  exact (pullbackTerm_naturality U g _ _ _ _ (by
    have h := iteratePullback_differential g (alpha.f q) 0
    change (Godement.adjunction (ModuleCat R) T).unit.app (K.X q) ≫ _ =
      alpha.f q ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((Godement.adjunction (ModuleCat R) S).unit.app (L.X q)) at h
    simpa only [Godement.adjunction_unit] using h) a).symm

theorem augment_pullback_generic {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) :
    (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      OrderedSections.augment (pullbackCover U g) N =
        OrderedSections.augment U M ≫ pullbackTerm U g f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs : (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      N.obj.map (homOfLE (le_top : inter (pullbackCover U g) s ≤ ⊤)).op =
    M.obj.map (homOfLE (le_top : inter U s ≤ ⊤)).op ≫
      f.hom.app (op (inter U s)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val.val)).op := by
    change f.hom.app (op ⊤) ≫ N.obj.map _ ≫ N.obj.map _ =
      M.obj.map _ ≫ f.hom.app _ ≫ N.obj.map _
    rw [← Category.assoc (M.obj.map _), f.hom.naturality, Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs z

theorem godementRestriction_pullback {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    Godement.rGammaPullback g alpha ≫ godementRestriction (pullbackCover U g) L =
      godementRestriction U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hn
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n hn ≫ _ ≫ _ = rgInject K r q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  change ((godementBicomplex K).ιTotal _ r q n hn ≫
    (HomologicalComplex₂.total.map _ _).f n) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map]
  change (((Godement.godementBicomplexPullback g alpha).f r).f q ≫
    rgInject L r q n hn) ≫ _ = _
  rw [Category.assoc, rgInject_restriction, rgInject_restriction,
    Category.assoc, triplePullback_inject]
  rw [Godement.godementBicomplexPullback_f_f]
  simp only [← Category.assoc]
  congr 1
  exact augment_pullback_generic U g (iteratePullback g (alpha.f q) (r + 1))


end ProjectiveCoefficientCech

namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false

variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B)
  {T V : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (g : V ⟶ T)

attribute [local instance] godementRestriction_isQIso

theorem comparison_pullback {K : RSheafComplex R T} {L : RSheafComplex R V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (m : Nat) :
    HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        CechCoefficients.comparisonMap (pullbackCover U g) L m =
      CechCoefficients.comparisonMap U K m ≫
        HomologicalComplex.homologyMap (Godement.rGammaPullback g alpha) m := by
  apply (cancel_mono
    (HomologicalComplex.homologyMap (godementRestriction (pullbackCover U g) L) m)).mp
  simp only [CechCoefficients.comparisonMap, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k m)
    (godementRestriction_pullback U g alpha)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k m)
    (cechUnit_pullback U g alpha)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

def coefficientCechComplex {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) :
    cech U K ⟶ (CechCoefficients.resComplex rho).obj (cech (pullbackCover U g) L) :=
  cechPullback U g alpha ≫ (CechCoefficients.cechIso rho (pullbackCover U g) L).hom

def coefficientCechHom {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (cech U K).homology m ⟶
      (ModuleCat.restrictScalars rho).obj ((cech (pullbackCover U g) L).homology m) :=
  HomologicalComplex.homologyMap (coefficientCechComplex rho U g alpha) m ≫
    (CechCoefficients.homologyRestrictionIso rho (cech (pullbackCover U g) L) m).hom

def coefficientHyperHHom {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    HyperH K m ⟶ (ModuleCat.restrictScalars rho).obj (HyperH L m) :=
  HomologicalComplex.homologyMap (Godement.rGammaPullback g alpha) m ≫
    (CechCoefficients.hyperHRestrictionIso rho V L m).hom

private theorem coefficientCechHomologyIso_hom
    (L : RSheafComplex B V) (m : Nat) :
    (CechCoefficients.cechHomologyIso rho (pullbackCover U g) L m).hom =
      HomologicalComplex.homologyMap
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom m ≫
      (CechCoefficients.homologyRestrictionIso rho (cech (pullbackCover U g) L) m).hom :=
  rfl

theorem coefficient_comparison {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    coefficientCechHom rho U g alpha m ≫
        (ModuleCat.restrictScalars rho).map
          (CechCoefficients.comparisonMap (pullbackCover U g) L m) =
      CechCoefficients.comparisonMap U K m ≫ coefficientHyperHHom rho g alpha m := by
  calc
    _ = HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        ((CechCoefficients.cechHomologyIso rho (pullbackCover U g) L m).hom ≫
          (ModuleCat.restrictScalars rho).map
            (CechCoefficients.comparisonMap (pullbackCover U g) L m)) := by
      simp only [coefficientCechHom, coefficientCechComplex,
        HomologicalComplex.homologyMap_comp, coefficientCechHomologyIso_hom,
        Category.assoc]
    _ = HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        (CechCoefficients.comparisonMap (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho V).obj L) m ≫
          (CechCoefficients.hyperHRestrictionIso rho V L m).hom) := by
      rw [CechCoefficients.comparison_square]
    _ = _ := by
      rw [← Category.assoc, comparison_pullback, Category.assoc]
      rfl

def coefficientCechTensor {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (ModuleCat.extendScalars rho).obj ((cech U K).homology m) ⟶
      (cech (pullbackCover U g) L).homology m :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (coefficientCechHom rho U g alpha m)

def coefficientHyperHTensor {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (ModuleCat.extendScalars rho).obj (HyperH K m) ⟶ HyperH L m :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (coefficientHyperHHom rho g alpha m)

theorem coefficient_tensor_comparison
    {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    coefficientCechTensor rho U g alpha m ≫
        CechCoefficients.comparisonMap (pullbackCover U g) L m =
      (ModuleCat.extendScalars rho).map (CechCoefficients.comparisonMap U K m) ≫
        coefficientHyperHTensor rho g alpha m := by
  apply ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [coefficientCechTensor, coefficientHyperHTensor, Equiv.apply_symm_apply]
  simpa only [coefficientCechHom, Category.assoc] using
    coefficient_comparison rho U g alpha m

end ProjectiveCoefficientCech

-- Projective coefficient geometry from the affine charts.

section ProjectiveCoefficientGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

private theorem coefficientCover_ext {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] {U V : FinOpenCover T I}
    (h : U.opens = V.opens) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem projectiveCoefficientMap_preimage_cover (i : Fin (n + 1)) :
    projectiveCoefficientMap R n (algebraMap R S) ⁻¹ᵁ projectiveCover R n i =
      projectiveCover S n i := by
  let I : StandardIntersectionIndex n := ⟨{i}, Finset.singleton_nonempty i⟩
  simpa only [projectiveIntersection, I, Finset.mem_singleton, iInf_iInf_eq_left] using
    projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I

theorem projectiveCoefficientCover_eq :
    ProjectiveCoefficientCech.pullbackCover (projectiveOrderedCover R n)
      (projectiveCoefficientMap R n (algebraMap R S)).base = projectiveOrderedCover S n := by
  apply coefficientCover_ext
  funext i
  exact projectiveCoefficientMap_preimage_cover R S n i

private theorem projectiveIntersectionCoefficient_pushout (I : StandardIntersectionIndex n) :
    IsPushout
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val)))
      (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val)))
      (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) := by
  refine (CommRingCat.isPushout_tensorProduct R S
    (StandardIntersectionRing R n I.val)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (projectiveIntersectionTensorIso R S n I).toCommRingCatIso
      (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact (projectiveIntersectionTensorIso R S n I).commutes s
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact projectiveIntersectionTensorIso_right R S n I a

theorem projectiveIntersectionCoefficient_cartesian (I : StandardIntersectionIndex n) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (projectiveIntersectionCoefficient_pushout R S n I)).flip

private theorem projectiveCoefficientIntersection_openSquare (I : StandardIntersectionIndex n) :
    IsPullback (projectiveIntersectionBaseChange R n (algebraMap R S) I)
      (projectiveIntersection S n I).ι (projectiveIntersection R n I).ι
      (projectiveCoefficientMap R n (algebraMap R S)) := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.Hom.resLE_comp_ι _ _).symm
  · simpa only [Scheme.Opens.opensRange_ι] using
      projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I

private def projectiveCoefficientIntersectionPullbackIso (I : StandardIntersectionIndex n) :
    pullback (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveIntersection R n I).ι ≅
        Spec (CommRingCat.of (StandardIntersectionRing S n I.val)) :=
  (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback.symm ≪≫
    projectiveIntersectionIso S n I

private theorem projectiveCoefficientIntersectionPullbackIso_fst
    (I : StandardIntersectionIndex n) :
    (projectiveCoefficientIntersectionPullbackIso R S n I).hom ≫
        Spec.map (CommRingCat.ofHom
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) =
      pullback.snd (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveIntersection R n I).ι ≫ (projectiveIntersectionIso R n I).hom := by
  rw [projectiveCoefficientIntersectionPullbackIso, Iso.trans_hom, Category.assoc,
    projectiveIntersectionIso_baseChange, ← Category.assoc]
  congr 1
  exact (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback_inv_snd

private theorem projectiveCoefficientIntersectionPullbackIso_snd
    (I : StandardIntersectionIndex n) :
    (projectiveCoefficientIntersectionPullbackIso R S n I).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))) =
      pullback.fst (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveIntersection R n I).ι ≫ toBase S n := by
  rw [projectiveCoefficientIntersectionPullbackIso, Iso.trans_hom, Category.assoc]
  have hi : (projectiveIntersectionIso S n I).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))) =
        (projectiveIntersection S n I).ι ≫ toBase S n := by
    rw [← projectiveIntersectionIso_toBase S n I, Iso.hom_inv_id_assoc]
  rw [hi, ← Category.assoc]
  congr 1
  exact (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback_inv_fst

theorem projectiveCoefficientMap_isPullback :
    IsPullback (projectiveCoefficientMap R n (algebraMap R S)) (toBase S n)
      (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let U := (space R n).openCoverOfIsOpenCover
    (projectiveIntersection R n) (projectiveIntersections_cover R n)
  apply Scheme.isPullback_of_openCover _ _ _ _ U
  intro I
  let e := projectiveCoefficientIntersectionPullbackIso R S n I
  have hbase : (projectiveIntersectionIso R n I).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))) =
      (projectiveIntersection R n I).ι ≫ toBase R n := by
    rw [← projectiveIntersectionIso_toBase R n I, Iso.hom_inv_id_assoc]
  refine (projectiveIntersectionCoefficient_cartesian R S n I).of_iso'
    e (projectiveIntersectionIso R n I) (Iso.refl _) (Iso.refl _)
    (projectiveCoefficientIntersectionPullbackIso_fst R S n I) ?_ ?_ ?_
  · exact (projectiveCoefficientIntersectionPullbackIso_snd R S n I).trans
      (Category.comp_id _).symm
  · exact hbase.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

def projectiveBaseChangeIso : space S n ≅
    pullback (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback

@[reassoc] theorem projectiveBaseChangeIso_fst :
    (projectiveBaseChangeIso R S n).hom ≫
        pullback.fst (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projectiveCoefficientMap R n (algebraMap R S) :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback_hom_fst

@[reassoc] theorem projectiveBaseChangeIso_snd :
    (projectiveBaseChangeIso R S n).hom ≫
        pullback.snd (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      toBase S n :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback_hom_snd


def betaDR_geom (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R n) m) ⟶
      HdR (toBase S n) m :=
  geometricDeRhamCoefficientTensor (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) m

def betaH_geom (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ⟶
      HodgeH (toBase S n) q a :=
  geometricHodgeCoefficientTensor (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) q a

end ProjectiveCoefficientGeometry

section GeometricCoefficientGenerators

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y)
  (h : g ≫ pY = pX ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))

attribute [local instance] projectiveSectionModule deRhamSectionModule

theorem geometricOmegaCoefficient_generator (q : Nat) (U : Y.Opens)
    (a : Y.ringCatSheaf.obj.obj (op U))
    (t : Fin q → Y.ringCatSheaf.obj.obj (op U)) :
    ((geometricOmegaCoefficient pY pX g h q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pY) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pY) q (op U)
          (fun k => (cotangentDerivation pY).d (t k))) =
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (op (g ⁻¹ᵁ U)) from
        (g.app U a) • sheafExteriorSection (cotangentSheaf pX) q (op (g ⁻¹ᵁ U))
          (fun k => (cotangentDerivation pX).d (g.app U (t k)))) := by
  change ((geometricBaseRestrictionComponent (g ≫ pY) pX h q).hom.app
      (op (g ⁻¹ᵁ U))).hom
      ((((deRhamPullbackComplex (pY := pY) (pX := g ≫ pY) g rfl).f q).hom.app
        (op U)).hom _) = _
  rw [deRhamPullbackComplex_generator]
  exact geometricBaseRestrictionComponent_generator (g ≫ pY) pX h q
    (g ⁻¹ᵁ U) (g.app U a) (fun k => g.app U (t k))

def geometricCoefficientRelativeForms (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pY q) ⟶ omega pX q :=
  omegaPullback pY (g ≫ pY) g rfl q ≫ omegaRestrictBase (g ≫ pY) pX h q

theorem geometricCoefficientRelativeForms_wedge (q t : Nat) :
    (Scheme.Modules.pullback g).map (omegaWedge pY q t) ≫
        geometricCoefficientRelativeForms pY pX g h (q + t) =
      (sheafTensorPullbackIso g (omega pY q) (omega pY t)).hom ≫
        sheafTensorMap (geometricCoefficientRelativeForms pY pX g h q)
          (geometricCoefficientRelativeForms pY pX g h t) ≫ omegaWedge pX q t := by
  unfold geometricCoefficientRelativeForms
  rw [← Category.assoc, omegaPullback_wedge]
  simp only [Category.assoc, sheafTensorMap_comp]
  rw [← omegaRestrictBase_wedge]

theorem geometricCoefficientRelativeForms_unit :
    geometricCoefficientRelativeForms pY pX g h 0 ≫ (omegaZeroIso pX).hom =
      (Scheme.Modules.pullback g).map (omegaZeroIso pY).hom ≫ (sheafUnitPullbackIso g).hom := by
  unfold geometricCoefficientRelativeForms
  erw [Category.assoc, omegaRestrictBase_zero, omegaPullback_zero]

theorem geometricOmegaCoefficient_naturality (q : Nat)
    {U V : Y.Opens} (i : V ⟶ U) :
    ((baseLinear pY).obj (omega pY q)).obj.map i.op ≫
        (geometricOmegaCoefficient pY pX g h q).hom.app (op V) =
      (geometricOmegaCoefficient pY pX g h q).hom.app (op U) ≫
        ((CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).obj
          ((baseLinear pX).obj (omega pX q))).obj.map
            ((TopologicalSpace.Opens.map g.base).map i).op :=
  (geometricOmegaCoefficient pY pX g h q).hom.naturality i.op

end GeometricCoefficientGenerators

section ProjectiveCoefficientSectionSquare

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  (n : Nat)
attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

private abbrev coefficientProjectiveMap := projectiveCoefficientMap R n (algebraMap R S)
private abbrev coefficientProjectiveOmega (q : Nat) :=
  geometricOmegaCoefficient (toBase R n) (toBase S n) (coefficientProjectiveMap R S n)
    (projectiveCoefficientMap_toBase R S n) q
private abbrev coefficientProjectiveSheaf (q : Nat) :=
  (CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of (space S n))).obj
    ((baseLinear (toBase S n)).obj (omega (toBase S n) q))

private theorem coefficientProjectiveRange_le (I : StandardIntersectionIndex n) :
    (projectiveAffineInclusion S n I).opensRange ≤
      coefficientProjectiveMap R S n ⁻¹ᵁ (projectiveAffineInclusion R n I).opensRange := by
  rw [projectiveAffineInclusion_range, projectiveAffineInclusion_range,
    projectiveCoefficientMap_preimage_intersection]

private theorem coefficientProjectiveChartRing (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    (coefficientProjectiveMap R S n).appLE
      (projectiveAffineInclusion R n I).opensRange
      (projectiveAffineInclusion S n I).opensRange (coefficientProjectiveRange_le R S n I)
      ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a)) =
      (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing S n I.val))).inv
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)) := by
  let i := projectiveAffineInclusion R n I
  let j := projectiveAffineInclusion S n I
  let c := projectiveIntersectionCoefficientMap R n (algebraMap R S) I
  have hs : (coefficientProjectiveMap R S n).appLE i.opensRange j.opensRange
        (coefficientProjectiveRange_le R S n I) ≫ (IsOpenImmersion.ΓIsoTop j).inv =
      (IsOpenImmersion.ΓIsoTop i).inv ≫ (Spec.map (CommRingCat.ofHom c)).appTop := by
    rw [projectiveChartRingIsoInv, projectiveChartRingIsoInv]
    change (coefficientProjectiveMap R S n).appLE i.opensRange j.opensRange _ ≫
        j.appLE j.opensRange ⊤ _ =
      i.appLE i.opensRange ⊤ _ ≫ (Spec.map (CommRingCat.ofHom c)).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact projectiveAppLE_hom_congr
      (projectiveAffineInclusion_coefficientRingHom R S n (algebraMap R S) I).symm
      i.opensRange ⊤ _ _
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  rw [← CommRingCat.comp_apply, hs]
  simp only [CommRingCat.comp_apply]
  rw [show (IsOpenImmersion.ΓIsoTop i).inv
      ((IsOpenImmersion.ΓIsoTop i).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a)) =
      (Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id _]
  rw [show (IsOpenImmersion.ΓIsoTop j).inv ((IsOpenImmersion.ΓIsoTop j).hom _) = _ from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom c)) a).symm

def projectiveCoefficientChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →+
      SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange :=
  (((coefficientProjectiveSheaf R S n q).obj.map
    (homOfLE (coefficientProjectiveRange_le R S n I)).op).hom.toAddMonoidHom).comp
      (((coefficientProjectiveOmega R S n q).hom.app
        (op (projectiveAffineInclusion R n I).opensRange)).hom.toAddMonoidHom)

set_option maxHeartbeats 600000 in
theorem projectiveCoefficientChartSectionMap_inv (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm w) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  have he : (projectiveCoefficientChartSectionMap R S n I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap.toAddMonoidHom =
      (projectiveChartSections S n I q).symm.toLinearMap.toAddMonoidHom.comp
        (projectiveChartCoefficientForm R S n I q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm
          (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
            (fun i => KaehlerDifferential.D R (StandardIntersectionRing R n I.val) (t i)))) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q
          (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
            (fun i => KaehlerDifferential.D R (StandardIntersectionRing R n I.val) (t i))))
    rw [projectiveChartSections_symm_literal,
      projectiveChartCoefficientForm_generator, projectiveChartSections_symm_literal,
      omegaChartSections_symm_generator, omegaChartSections_symm_generator]
    have hg := geometricOmegaCoefficient_generator (toBase R n) (toBase S n)
      (coefficientProjectiveMap R S n) (projectiveCoefficientMap_toBase R S n)
      q (projectiveAffineInclusion R n I).opensRange
      ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        (algebraMap (StandardIntersectionRing R n I.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj (op ⊤)) a))
      (fun k => (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        (algebraMap (StandardIntersectionRing R n I.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj (op ⊤)) (t k)))
    have hr := congrArg
      (((coefficientProjectiveSheaf R S n q).obj.map
        (homOfLE (coefficientProjectiveRange_le R S n I)).op).hom) hg
    refine hr.trans ?_
    have hs := omegaSection_restrict_generator (toBase S n) q
      ((coefficientProjectiveMap R S n) ⁻¹ᵁ
        (projectiveAffineInclusion R n I).opensRange)
      (projectiveAffineInclusion S n I).opensRange
      (coefficientProjectiveRange_le R S n I)
      ((coefficientProjectiveMap R S n).app
        (projectiveAffineInclusion R n I).opensRange
        ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
          (algebraMap (StandardIntersectionRing R n I.val)
            ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
              (op ⊤)) a)))
      (fun k => (coefficientProjectiveMap R S n).app
        (projectiveAffineInclusion R n I).opensRange
        ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
          (algebraMap (StandardIntersectionRing R n I.val)
            ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
              (op ⊤)) (t k))))
    refine hs.trans ?_
    have hc (b : StandardIntersectionRing R n I.val) :
        (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
          ((coefficientProjectiveMap R S n).app
            (projectiveAffineInclusion R n I).opensRange
            ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
              (algebraMap (StandardIntersectionRing R n I.val)
                ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
                  (op ⊤)) b))) =
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
            (algebraMap (StandardIntersectionRing S n I.val)
              ((Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
                (op ⊤)) (projectiveIntersectionCoefficientMap R n (algebraMap R S) I b)) := by
      have hleft := congrArg
        (fun z : (Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
            (op ⊤) =>
          (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
            ((coefficientProjectiveMap R S n).app
              (projectiveAffineInclusion R n I).opensRange
              ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom z)))
        (projectiveTopAlgebraMap (StandardIntersectionRing R n I.val) b)
      have hcomp :
          (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
            ((coefficientProjectiveMap R S n).app
              (projectiveAffineInclusion R n I).opensRange
              ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
                ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv b))) =
          (coefficientProjectiveMap R S n).appLE
            (projectiveAffineInclusion R n I).opensRange
            (projectiveAffineInclusion S n I).opensRange (coefficientProjectiveRange_le R S n I)
            ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
              ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv b)) := by
        rfl
      have hright := congrArg
        (fun z : (Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
            (op ⊤) =>
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom z)
        (projectiveTopAlgebraMap (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I b))
      exact hleft.trans (hcomp.trans
        ((coefficientProjectiveChartRing R S n I b).trans hright.symm))
    have ht := funext (fun k : Fin q => congrArg
      (fun z : (space S n).presheaf.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (cotangentDerivation (toBase S n)).d z) (hc (t k)))
    have hw := congrArg
      (sheafExteriorSection (cotangentSheaf (toBase S n)) q
        (op (projectiveAffineInclusion S n I).opensRange)) ht
    have hscalar := congrArg
      (fun b : (space S n).presheaf.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (show SecR (toBase S n) (omega (toBase S n) q)
            (projectiveAffineInclusion S n I).opensRange from
          b • sheafExteriorSection (cotangentSheaf (toBase S n)) q
            (op (projectiveAffineInclusion S n I).opensRange)
            (fun k => (cotangentDerivation (toBase S n)).d
              ((space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
                ((coefficientProjectiveMap R S n).app
                  (projectiveAffineInclusion R n I).opensRange
                  ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
                    (algebraMap (StandardIntersectionRing R n I.val)
                      ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
                        (op ⊤)) (t k)))))))) (hc a)
    have hvector := congrArg
      (fun z : (sheafExterior (cotangentSheaf (toBase S n)) q).val.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (show SecR (toBase S n) (omega (toBase S n) q)
            (projectiveAffineInclusion S n I).opensRange from
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
            (algebraMap (StandardIntersectionRing S n I.val)
              ((Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
                (op ⊤)) (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)) • z)) hw
    have hdiag := hscalar.trans hvector
    exact hdiag
  exact DFunLike.congr_fun he w

private theorem coefficientProjectiveOrdered_le (I : StandardIntersectionIndex n) :
    I.val.inf (projectiveOrderedCover S n).opens ≤
      coefficientProjectiveMap R S n ⁻¹ᵁ I.val.inf (projectiveOrderedCover R n).opens := by
  rw [Finset.inf_eq_iInf, Finset.inf_eq_iInf]
  exact (projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I).ge

def projectiveCoefficientOrderedSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I →ₗ[R]
      OrderedSections.coefficients (R := R) (projectiveOrderedCover S n)
        (coefficientProjectiveSheaf R S n q) I :=
  (((coefficientProjectiveSheaf R S n q).obj.map
    (homOfLE (coefficientProjectiveOrdered_le R S n I)).op).hom).comp
      (((coefficientProjectiveOmega R S n q).hom.app
        (op (I.val.inf (projectiveOrderedCover R n).opens))).hom)

theorem projectiveCoefficientOrderedSectionMap_inv (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveCoefficientOrderedSectionMap R S n I q
        ((projectiveOrderedSections R n I q).symm w) =
      (projectiveOrderedSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  let F := (baseLinear (toBase R n)).obj (omega (toBase R n) q)
  let G := coefficientProjectiveSheaf R S n q
  let hR := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  let hS := (projectiveAffineInclusion_range S n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover S n)).symm
  have ht := crossSpaceSectionTransport (coefficientProjectiveMap R S n).base F G
    (coefficientProjectiveOmega R S n q) hR hS
    (coefficientProjectiveRange_le R S n I)
    (coefficientProjectiveOrdered_le R S n I)
    ((projectiveOrderedSections R n I q).symm w)
  have hh := projectiveCoefficientChartSectionMap_inv R S n I q w
  have hR' : projectiveOrderedTransport R n I q
      ((projectiveOrderedSections R n I q).symm w) =
      (projectiveChartSections R n I q).symm w :=
    (congrArg (projectiveOrderedTransport R n I q)
      (projectiveOrderedSections_inv_apply R n I q w)).trans
        ((projectiveOrderedTransport R n I q).apply_symm_apply _)
  have hS' : projectiveOrderedTransport S n I q
      ((projectiveOrderedSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w)) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) :=
    (congrArg (projectiveOrderedTransport S n I q)
      (projectiveOrderedSections_inv_apply S n I q
        (projectiveChartCoefficientForm R S n I q w))).trans
        ((projectiveOrderedTransport S n I q).apply_symm_apply _)
  apply (projectiveOrderedTransport S n I q).injective
  calc
    _ = projectiveCoefficientChartSectionMap R S n I q
        ((projectiveOrderedTransport R n I q)
          ((projectiveOrderedSections R n I q).symm w)) :=
      (congrArg (projectiveOrderedTransport S n I q) ht).symm.trans
        ((projectiveOrderedTransport S n I q).apply_symm_apply _)
    _ = projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm w) :=
      congrArg (projectiveCoefficientChartSectionMap R S n I q) hR'
    _ = (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := hh
    _ = _ := hS'.symm

end ProjectiveCoefficientSectionSquare

namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false

variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B)
  {T W : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (g : W ⟶ T) (V : FinOpenCover W I)
  (hV : pullbackCover U g = V)

include hV in
theorem inter_to (J : FiniteOrderedCech.NonemptySet I) :
    J.val.inf V.opens = (Opens.map g).obj (J.val.inf U.opens) := by
  cases hV
  exact pullback_inf U g J.val

def coefficientTermTo {M : RSheaf R T} {N : RSheaf B W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ⟶
      (ModuleCat.restrictScalars rho).obj (ModuleCat.of B (coverTerm V N a)) :=
  pullbackTerm U g alpha a ≫
    (CechCoefficients.orderedTermIso rho (pullbackCover U g) N a).hom ≫
      (ModuleCat.restrictScalars rho).map
        (eqToHom (congrArg (fun V => ModuleCat.of B (coverTerm V N a)) hV))

theorem coefficientTermTo_apply {M : RSheaf R T} {N : RSheaf B W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat)
    (x : coverTerm U M a) (J : FiniteOrderedCech.Index I a) :
    coefficientTermTo rho U g V hV alpha a x J =
      N.obj.map (homOfLE (inter_to U g V hV J.val).le).op
        (alpha.hom.app (op (inter U J)) (x J)) := by
  cases hV
  simp only [coefficientTermTo, eqToHom_refl, Functor.map_id, Category.comp_id]
  rfl

def coefficientComplexTo {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L)) :
    cech U K ⟶ (CechCoefficients.resComplex rho).obj (cech V L) :=
  coefficientCechComplex rho U g alpha ≫
    (CechCoefficients.resComplex rho).map
      (eqToHom (congrArg (fun V => cech V L) hV))

theorem coefficientComplexTo_inject
    {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L))
    (a q m : Nat) (h : a + q = m) :
    cechInject U K a q m h ≫ (coefficientComplexTo rho U g V hV alpha).f m =
      coefficientTermTo rho U g V hV (alpha.f q) a ≫
        (ModuleCat.restrictScalars rho).map (cechInject V L a q m h) := by
  cases hV
  have hC : coefficientComplexTo rho U g (pullbackCover U g) rfl alpha =
      coefficientCechComplex rho U g alpha := by
    unfold coefficientComplexTo
    rw [eqToHom_refl, (CechCoefficients.resComplex rho).map_id, Category.comp_id]
  have hT : coefficientTermTo rho U g (pullbackCover U g) rfl (alpha.f q) a =
      pullbackTerm U g (alpha.f q) a ≫
        (CechCoefficients.orderedTermIso rho (pullbackCover U g) (L.X q) a).hom := by
    unfold coefficientTermTo
    rw [eqToHom_refl, (ModuleCat.restrictScalars rho).map_id, Category.comp_id]
  rw [hC, hT]
  have hP := cechPullback_inject U g alpha a q m h
  have hE := CechCoefficients.cechIso_inject rho (pullbackCover U g) L a q m h
  dsimp only [coefficientCechComplex, HomologicalComplex.comp_f]
  calc
    _ = (cechInject U K a q m h ≫ (cechPullback U g alpha).f m) ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m :=
      (Category.assoc _ _ _).symm
    _ = (pullbackTerm U g (alpha.f q) a ≫
        cechInject (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho W).obj L) a q m h) ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m :=
      congrArg (fun k => k ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m) hP
    _ = pullbackTerm U g (alpha.f q) a ≫
        (cechInject (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho W).obj L) a q m h ≫
          (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m) :=
      Category.assoc _ _ _
    _ = pullbackTerm U g (alpha.f q) a ≫
        ((CechCoefficients.orderedTermIso rho (pullbackCover U g) (L.X q) a).hom ≫
          (ModuleCat.restrictScalars rho).map
            (cechInject (pullbackCover U g) L a q m h)) :=
      congrArg (fun k => pullbackTerm U g (alpha.f q) a ≫ k) hE
    _ = _ := (Category.assoc _ _ _).symm

theorem coefficientComplexTo_comparison
    {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L)) (m : Nat) :
    HomologicalComplex.homologyMap (coefficientComplexTo rho U g V hV alpha) m ≫
      (CechCoefficients.homologyRestrictionIso rho (cech V L) m).hom ≫
        (ModuleCat.restrictScalars rho).map (CechCoefficients.comparisonMap V L m) =
      CechCoefficients.comparisonMap U K m ≫ coefficientHyperHHom rho g alpha m := by
  cases hV
  have hid : (CechCoefficients.resComplex rho).map
      (𝟙 (cech (pullbackCover U g) L)) =
      𝟙 ((CechCoefficients.resComplex rho).obj (cech (pullbackCover U g) L)) :=
    (CechCoefficients.resComplex rho).map_id _
  simp only [coefficientComplexTo, eqToHom_refl, hid, Category.comp_id]
  simpa only [coefficientCechHom, Category.assoc] using
    coefficient_comparison rho U g alpha m

end ProjectiveCoefficientCech

section ProjectiveCoefficientCechSquare

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  (n : Nat)

private abbrev coefficientDRComplex :=
  geometricDeRhamCoefficientComplex (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S)) (projectiveCoefficientMap_toBase R S n)

private abbrev coefficientHodgeComplex (q : Nat) :=
  coefficientDegreeZeroComplex (algebraMap R S)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q)

def projectiveGeometricCoefficientCechComplex :
    cech (projectiveOrderedCover R n) (deRham (toBase R n)) ⟶
      (CechCoefficients.resComplex (algebraMap R S)).obj
        (cech (projectiveOrderedCover S n) (deRham (toBase S n))) :=
  ProjectiveCoefficientCech.coefficientComplexTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n)

def projectiveGeometricCoefficientHodgeCechComplex (q : Nat) :
    cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) ⟶
    (CechCoefficients.resComplex (algebraMap R S)).obj
      (cech (projectiveOrderedCover S n)
        (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))) :=
  ProjectiveCoefficientCech.coefficientComplexTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q)

def projectiveGeometricCoefficientRow (q a : Nat) :
    ModuleCat.of R (OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) ⟶
    (ModuleCat.restrictScalars (algebraMap R S)).obj
      (ModuleCat.of S (OrderedSections.cochains (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) a)) :=
  ProjectiveCoefficientCech.coefficientTermTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q) a

theorem projectiveGeometricCoefficientRow_apply (q a : Nat)
    (x : OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a)
    (I : StandardCechIndex n a) :
    projectiveGeometricCoefficientRow R S n q a x I =
      projectiveCoefficientOrderedSectionMap R S n I.val q (x I) := by
  rw [projectiveGeometricCoefficientRow, ProjectiveCoefficientCech.coefficientTermTo_apply]
  rfl

theorem projectiveGeometricCoefficientRow_comparison (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveGeometricCoefficientRow R S n q a (projectiveRowComponents R n q a x) =
      projectiveRowComponents S n q a (projectiveCechCoefficientForm R S n a q x) := by
  funext I
  rw [projectiveGeometricCoefficientRow_apply]
  exact projectiveCoefficientOrderedSectionMap_inv R S n I.val q (x I)

@[reassoc]
theorem projectiveGeometricCoefficientCechComplex_inject
    (a q m : Nat) (h : a + q = m) :
    cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h ≫
        (projectiveGeometricCoefficientCechComplex R S n).f m =
      projectiveGeometricCoefficientRow R S n q a ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h) :=
  ProjectiveCoefficientCech.coefficientComplexTo_inject (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) a q m h

private theorem coefficientRestrictedSquare_apply
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀] (rho : R₀ →+* S₀)
    {A B : ModuleCat R₀} {C D : ModuleCat S₀}
    (u : A ⟶ B) (f : B ⟶ (ModuleCat.restrictScalars rho).obj D)
    (v : A ⟶ (ModuleCat.restrictScalars rho).obj C) (w : C ⟶ D)
    (h : u ≫ f = v ≫ (ModuleCat.restrictScalars rho).map w) (x : A) :
    f (u x) = w (v x) :=
  ConcreteCategory.congr_hom h x

private theorem projectiveCoefficientTotalTerm (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (projectiveGeometricCoefficientCechComplex R S n).f m
        (projectiveTotalTermMap R n a q m h x) =
      projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x) := by
  have h₁ := congrArg
    (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
      (projectiveGeometricCoefficientCechComplex R S n).f m z)
    (projectiveTotalTermMap_apply R n a q m h x)
  have h₂ := coefficientRestrictedSquare_apply (algebraMap R S)
    (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h)
    ((projectiveGeometricCoefficientCechComplex R S n).f m)
    (projectiveGeometricCoefficientRow R S n q a)
    (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h)
    (projectiveGeometricCoefficientCechComplex_inject R S n a q m h)
    (projectiveRowComponents R n q a x)
  have h₃ := congrArg
    (fun z => (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h) z)
    (projectiveGeometricCoefficientRow_comparison R S n q a x)
  have h₄ := projectiveTotalTermMap_apply S n a q m h
    (projectiveCechCoefficientForm R S n a q x)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

private def coefficientRestrictedAddHom
    {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars rho).obj N) : M →+ N :=
  f.hom.toAddMonoidHom

private theorem coefficientForwardFromRows
    (m : Nat)
    (F : ((cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m) →+
      ((cech (projectiveOrderedCover S n) (deRham (toBase S n))).X m))
    (hF : ∀ (a q : Nat) (h : a + q = m) (x : AmbientStandardCechForms R n a q),
      F (projectiveTotalTermMap R n a q m h x) =
        projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x))
    (a q : Nat) (h : a + q = m) (x : AmbientStandardCechTotalForms R n a q) :
    F (projectiveTotalForward R n a q m h x) =
      projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x) := by
  exact (Nat.rec
    (motive := fun q => ∀ (a : Nat) (h : a + q = m)
      (x : AmbientStandardCechTotalForms R n a q),
      F (projectiveTotalForward R n a q m h x) =
        projectiveTotalForward S n a q m h
          (projectiveTotalCoefficientForm R S n a q x))
    (fun a h x => by
      have h₁ := congrArg
        (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
          F z)
        (projectiveTotalForward_zero R n a m h x)
      have h₂ := hF a 0 h x
      have h₃ := congrArg
        (fun z : AmbientStandardCechForms S n a 0 =>
          projectiveTotalTermMap S n a 0 m h z)
        (projectiveTotalCoefficientForm_zero R S n a x).symm
      have h₄ := projectiveTotalForward_zero S n a m h
        (projectiveTotalCoefficientForm R S n a 0 x)
      exact h₁.trans (h₂.trans (h₃.trans h₄.symm)))
    (fun q ih a h x => by
      have htail : (a + 1) + q = m := by omega
      let y : AmbientStandardCechTotalForms S n a (q + 1) :=
        (projectiveCechCoefficientForm R S n a (q + 1) x.1,
          projectiveTotalCoefficientForm R S n (a + 1) q x.2)
      have h₁ := congrArg
        (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
          F z)
        (projectiveTotalForward_succ R n a q m h x)
      have h₂ := F.map_add
        (projectiveTotalTermMap R n a (q + 1) m h x.1)
        (projectiveTotalForward R n (a + 1) q m htail x.2)
      have h₃ := congrArg₂
        (fun u v : (cech (projectiveOrderedCover S n) (deRham (toBase S n))).X m =>
          u + v)
        (hF a (q + 1) h x.1)
        (ih (a + 1) htail x.2)
      have h₄ := projectiveTotalForward_succ S n a q m h y
      have h₅ := congrArg
        (fun z : AmbientStandardCechTotalForms S n a (q + 1) =>
          projectiveTotalForward S n a (q + 1) m h z)
        (projectiveTotalCoefficientForm_succ R S n a q x).symm
      exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅))))
    q) a h x

private theorem projectiveCoefficientTotalForward
    (a q m : Nat) (h : a + q = m) (x : AmbientStandardCechTotalForms R n a q) :
    (projectiveGeometricCoefficientCechComplex R S n).f m
        (projectiveTotalForward R n a q m h x) =
      projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x) := by
  have hRows : ∀ (a q : Nat) (h : a + q = m)
      (x : AmbientStandardCechForms R n a q),
      (projectiveGeometricCoefficientCechComplex R S n).f m
          (projectiveTotalTermMap R n a q m h x) =
        projectiveTotalTermMap S n a q m h
          (projectiveCechCoefficientForm R S n a q x) :=
    fun a q h x => projectiveCoefficientTotalTerm R S n a q m h x
  generalize (projectiveGeometricCoefficientCechComplex R S n).f m = F at hRows ⊢
  let G := coefficientRestrictedAddHom (algebraMap R S) F
  have hRows' := fun (a q : Nat) (h : a + q = m)
      (x : AmbientStandardCechForms R n a q) =>
    ComparisonEvaluation.restrictedComplexApply_to_native (algebraMap R S)
      (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m F G rfl
      (projectiveTotalTermMap R n a q m h x)
      (projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x))
      (hRows a q h x)
  have hn := coefficientForwardFromRows R S n m G hRows' a q h x
  exact ComparisonEvaluation.native_to_restrictedComplexApply (algebraMap R S)
    (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m F G rfl
    (projectiveTotalForward R n a q m h x)
    (projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x)) hn

theorem projectiveCoefficientTotal_cech :
    projectiveTotalCoefficientMap R S n ≫
        (CechCoefficients.resComplex (algebraMap R S)).map (projectiveDeRhamCechIso S n).hom =
      (projectiveDeRhamCechIso R n).hom ≫ projectiveGeometricCoefficientCechComplex R S n := by
  have hSquare
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {A B : CochainComplex (ModuleCat k) Nat}
      {C D : CochainComplex (ModuleCat l) Nat}
      (f : A ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C)
      (g : B ⟶ (CechCoefficients.resComplex rho).obj D)
      (i : A ⟶ B) (j : C ⟶ D)
      (h : ∀ (m : Nat) (x : A.X m), g.f m (i.f m x) = j.f m (f.f m x)) :
      f ≫ (CechCoefficients.resComplex rho).map j = i ≫ g := by
    as_aux_lemma =>
      ext m : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (h m x).symm
  have hIsoApply
      (k : Type) [CommRing k] (N m : Nat)
      (x : AmbientStandardCechTotalForms k N 0 m) :
      (projectiveDeRhamCechIso k N).hom.f m x =
        projectiveTotalForward k N 0 m m (Nat.zero_add m) x := by
    as_aux_lemma =>
      rfl
  have hRestrictEq
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      (C : CochainComplex (ModuleCat l) Nat) (m : Nat)
      (x y : C.X m) (h : x = y) :
      @Eq (((CechCoefficients.resComplex rho).obj C).X m) x y := by
    as_aux_lemma =>
      exact h
  apply hSquare (algebraMap R S)
    (A := ambientStandardCechTotalComplex R n 0)
    (B := cech (projectiveOrderedCover R n) (deRham (toBase R n)))
    (C := ambientStandardCechTotalComplex S n 0)
    (D := cech (projectiveOrderedCover S n) (deRham (toBase S n)))
    (projectiveTotalCoefficientMap R S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (projectiveDeRhamCechIso R n).hom (projectiveDeRhamCechIso S n).hom
  intro m x
  have hR := congrArg
    (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
      (projectiveGeometricCoefficientCechComplex R S n).f m z)
    (hIsoApply R n m x)
  have hF := projectiveCoefficientTotalForward R S n 0 m m (Nat.zero_add m) x
  have hS₁ := congrArg
    (fun z : AmbientStandardCechTotalForms S n 0 m =>
      (projectiveDeRhamCechIso S n).hom.f m z)
    (projectiveTotalCoefficientMap_f_apply R S n m x)
  have hS₂ := hIsoApply S n m (projectiveTotalCoefficientForm R S n 0 m x)
  have hS := hS₁.trans hS₂
  have hS' := hRestrictEq (algebraMap R S)
    (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m
    ((projectiveDeRhamCechIso S n).hom.f m
      ((projectiveTotalCoefficientMap R S n).f m x))
    (projectiveTotalForward S n 0 m m (Nat.zero_add m)
      (projectiveTotalCoefficientForm R S n 0 m x)) hS
  exact hR.trans (hF.trans hS'.symm)

private theorem coefficientRowOrdinaryIso_f
    {R₀ : Type} [CommRing R₀] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover T I) (M : RSheaf R₀ T) (a : Nat) :
    (projectiveRowOrdinaryTotalIso U M).hom.f a =
      cechInject U (degreeZero M) a 0 a (by simp) := by
  delta projectiveRowOrdinaryTotalIso
  change (projectiveRowOrdinaryInclusion U M).f a = _
  delta projectiveRowOrdinaryInclusion
  rfl

private theorem coefficientProjectiveRowIso_f
    (R₀ : Type) [CommRing R₀] (n q a : Nat) :
    (projectiveRowCechIso R₀ n q).hom.f a =
      (projectiveRowComponents R₀ n q a).toModuleIso.hom ≫
        cechInject (projectiveOrderedCover R₀ n)
          (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))
          a 0 a (by simp) := by
  rw [projectiveRowCechIso, Iso.trans_hom, HomologicalComplex.comp_f,
    coefficientRowOrdinaryIso_f]
  rfl

private theorem coefficientProjectiveRowIso_apply
    (R₀ : Type) [CommRing R₀] (n q a : Nat)
    (x : AmbientStandardCechForms R₀ n a q) :
    (projectiveRowCechIso R₀ n q).hom.f a x =
      cechInject (projectiveOrderedCover R₀ n)
        (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))
        a 0 a (by simp) (projectiveRowComponents R₀ n q a x) := by
  exact congrArg
    (fun k : (ambientStandardCechComplex R₀ n q).X a ⟶
      (cech (projectiveOrderedCover R₀ n)
        (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))).X a =>
          k.hom x)
    (coefficientProjectiveRowIso_f R₀ n q a)

private theorem coefficientComplexSquare_of_apply
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀] (rho : R₀ →+* S₀)
    {A B : CochainComplex (ModuleCat R₀) Nat}
    {C D : CochainComplex (ModuleCat S₀) Nat}
    (f : A ⟶ (CechCoefficients.resComplex rho).obj C)
    (g : B ⟶ (CechCoefficients.resComplex rho).obj D)
    (i : A ⟶ B) (j : C ⟶ D)
    (h : ∀ (a : Nat) (x : A.X a), j.f a (f.f a x) = g.f a (i.f a x)) :
    f ≫ (CechCoefficients.resComplex rho).map j = i ≫ g := by
  ext a : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h a

private theorem projectiveCoefficientHodge_inject (q a : Nat) :
    cechInject (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
        a 0 a (by simp) ≫
      (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a =
    projectiveGeometricCoefficientRow R S n q a ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map
        (cechInject (projectiveOrderedCover S n)
          (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
          a 0 a (by simp)) := by
  have hScheme
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l)) (g : X ⟶ Y)
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (hV : ProjectiveCoefficientCech.pullbackCover U g.base = V)
      (q a : Nat)
      (alpha : (baseLinear pY).obj (omega pY q) ⟶
        (TopCat.Sheaf.pushforward (ModuleCat k) g.base).obj
          ((CechCoefficients.forgetSheaf rho (TopCat.of X)).obj
            ((baseLinear pX).obj (omega pX q))))
      (F : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (G : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (hF : F = ProjectiveCoefficientCech.coefficientComplexTo rho U g.base V hV
        (coefficientDegreeZeroComplex rho g.base alpha))
      (hG : G = ProjectiveCoefficientCech.coefficientTermTo rho U g.base V hV alpha a) :
      cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a (Nat.add_zero a) ≫ F.f a =
      G ≫
        (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
            a 0 a (Nat.add_zero a)) := by
    as_aux_lemma =>
      subst F
      subst G
      have h := ProjectiveCoefficientCech.coefficientComplexTo_inject rho U g.base V hV
        (coefficientDegreeZeroComplex rho g.base alpha) a 0 a (Nat.add_zero a)
      rw [coefficientDegreeZeroComplex_f_zero] at h
      exact h
  exact hScheme (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveCoefficientCover_eq R S n) q a
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientRow R S n q a) rfl rfl

theorem projectiveCoefficientHodge_cech (q : Nat) :
    projectiveCechCoefficientMap R S n q ≫
        (CechCoefficients.resComplex (algebraMap R S)).map (projectiveRowCechIso S n q).hom =
      (projectiveRowCechIso R n q).hom ≫
        projectiveGeometricCoefficientHodgeCechComplex R S n q := by
  apply coefficientComplexSquare_of_apply (algebraMap R S)
    (projectiveCechCoefficientMap R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveRowCechIso R n q).hom (projectiveRowCechIso S n q).hom
  intro a x
  have hi := coefficientRestrictedSquare_apply (algebraMap R S)
    (cechInject (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      a 0 a (by simp))
    ((projectiveGeometricCoefficientHodgeCechComplex R S n q).f a)
    (projectiveGeometricCoefficientRow R S n q a)
    (cechInject (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      a 0 a (by simp))
    (projectiveCoefficientHodge_inject R S n q a)
    (projectiveRowComponents R n q a x)
  let jS := cechInject (projectiveOrderedCover S n)
    (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
    a 0 a (by simp)
  have h₁ := coefficientProjectiveRowIso_apply S n q a
    ((projectiveCechCoefficientMap R S n q).f a x)
  have h₂ := congrArg (fun z => jS (projectiveRowComponents S n q a z))
    (projectiveCechCoefficientMap_f_apply R S n q a x)
  have h₃ := congrArg (fun z => jS z)
    (projectiveGeometricCoefficientRow_comparison R S n q a x).symm
  have h₄ := congrArg
    (fun z : (cech (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).X a =>
      (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a z)
    (coefficientProjectiveRowIso_apply R n q a x).symm
  exact h₁.trans (h₂.trans (h₃.trans (hi.symm.trans h₄)))

end ProjectiveCoefficientCechSquare

section ProjectiveCoefficientHomologySquares

set_option backward.isDefEq.respectTransparency false

private theorem coefficientPasteThreeSquares
    {C : Type*} [Category* C]
    {A B C' D E F G H : C}
    (a : A ⟶ B) (b : B ⟶ C') (c : A ⟶ D) (d : D ⟶ C')
    (e : C' ⟶ E) (f : B ⟶ F) (g : F ⟶ E) (h : E ⟶ G)
    (i : D ⟶ H) (j : H ⟶ G)
    (hc : a ≫ b = c ≫ d) (hn : b ≫ e = f ≫ g)
    (ht : d ≫ e ≫ h = i ≫ j) :
    a ≫ f ≫ g ≫ h = (c ≫ i) ≫ j := by
  calc
    _ = a ≫ (f ≫ g) ≫ h := by simp only [Category.assoc]
    _ = a ≫ (b ≫ e) ≫ h := by rw [hn]
    _ = (a ≫ b) ≫ e ≫ h := by simp only [Category.assoc]
    _ = (c ≫ d) ≫ e ≫ h := congrArg (fun k => k ≫ e ≫ h) hc
    _ = c ≫ (d ≫ e ≫ h) := by simp only [Category.assoc]
    _ = c ≫ (i ≫ j) := congrArg (fun k => c ≫ k) ht
    _ = _ := (Category.assoc c i j).symm

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

private theorem projectiveCoefficientTotal_homology (m : Nat) :
    HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechTotalComplex S n 0) m).hom ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveDeRhamComparison S n m).hom =
      (projectiveDeRhamComparison R n m).hom ≫
        geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveCoefficientMap_toBase R S n) m := by
  let rho := algebraMap R S
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) m
  let Q := ModuleCat.restrictScalars rho
  have hc := congrArg (fun k => H.map k) (projectiveCoefficientTotal_cech R S n)
  simp only [Functor.map_comp] at hc
  have hn := CechCoefficients.homologyRestriction_naturality rho
    (projectiveDeRhamCechIso S n).hom m
  have ht := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n)) rho
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n rho).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) m
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic S n) m,
    CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic R n) m] at ht
  have ht' : H.map (projectiveGeometricCoefficientCechComplex R S n) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m).hom ≫
      Q.map (projectiveCechDeRhamComparison S n m).hom =
    (projectiveCechDeRhamComparison R n m).hom ≫
      geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) m := by
    simpa only [rho, H, Q, HomologicalComplex.homologyFunctor_map,
      HomologicalComplex.homologyFunctor_obj, HdR, projectiveGeometricCoefficientCechComplex,
      projectiveCechDeRhamComparison, ProjectiveCoefficientCech.coefficientHyperHHom,
      geometricDeRhamCoefficientHom, coefficientDRComplex, Category.assoc] using ht
  change H.map (projectiveTotalCoefficientMap R S n) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (ambientStandardCechTotalComplex S n 0) m).hom ≫
      Q.map (HomologicalComplex.homologyMap (projectiveDeRhamCechIso S n).hom m ≫
        (projectiveCechDeRhamComparison S n m).hom) =
    (H.map (projectiveDeRhamCechIso R n).hom ≫
      (projectiveCechDeRhamComparison R n m).hom) ≫
        geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) m
  rw [Q.map_comp]
  exact coefficientPasteThreeSquares _ _ _ _ _ _ _ _ _ _ hc hn ht'

private theorem projectiveCoefficientHodge_homology (q a : Nat) :
    HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechComplex S n q) a).hom ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveHodgeComparison S n q a).hom =
      (projectiveHodgeComparison R n q a).hom ≫
        geometricHodgeCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveCoefficientMap_toBase R S n) q a := by
  let rho := algebraMap R S
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) a
  let Q := ModuleCat.restrictScalars rho
  let C : CochainComplex (ModuleCat S) Nat :=
    cech (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
  let jS := (cechComparison (projectiveOrderedCover S n)
    (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      (projectiveRow_acyclic S n q) a).hom
  let jR := (cechComparison (projectiveOrderedCover R n)
    (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      (projectiveRow_acyclic R n q) a).hom
  have hc := congrArg (fun k => H.map k) (projectiveCoefficientHodge_cech R S n q)
  simp only [Functor.map_comp] at hc
  have hn := CechCoefficients.homologyRestriction_naturality rho
    (projectiveRowCechIso S n q).hom a
  have ht := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n)) rho
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n rho).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q) a
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic S n q) a,
    CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic R n q) a] at ht
  have ht' : H.map (projectiveGeometricCoefficientHodgeCechComplex R S n q) ≫
      (CechCoefficients.homologyRestrictionIso rho C a).hom ≫ Q.map jS =
    jR ≫ geometricHodgeCoefficientHom (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a := by
    change HomologicalComplex.homologyMap
        (projectiveGeometricCoefficientHodgeCechComplex R S n q) a ≫
      (CechCoefficients.homologyRestrictionIso rho C a).hom ≫ Q.map jS =
      jR ≫ geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a
    dsimp only [rho, Q, C, jS, jR,
      projectiveGeometricCoefficientHodgeCechComplex,
      geometricHodgeCoefficientHom, coefficientSheafHHom, coefficientHodgeComplex]
    dsimp only [rho, ProjectiveCoefficientCech.coefficientHyperHHom,
      coefficientHodgeComplex] at ht
    exact ht
  change H.map (projectiveCechCoefficientMap R S n q) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (ambientStandardCechComplex S n q) a).hom ≫
      Q.map (HomologicalComplex.homologyMap (projectiveRowCechIso S n q).hom a ≫ jS) =
    (H.map (projectiveRowCechIso R n q).hom ≫ jR) ≫
      geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a
  rw [Q.map_comp]
  exact coefficientPasteThreeSquares _ _ _ _ _ _ _ _ _ _ hc hn ht'

/-- The coefficient square uses the relative-differential/Godement map on its lower edge. -/
theorem projectiveDeRhamCoefficient_square (m : Nat) :
    betaDR_alg R S n m ≫ (projectiveDeRhamComparison S n m).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveDeRhamComparison R n m).hom ≫ betaDR_geom R S n m := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have ha : adj.homEquiv _ _ (betaDR_alg R S n m) =
      HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechTotalComplex S n 0) m).hom := by
    rw [Adjunction.homEquiv_unit]
    exact betaDR_alg_adjunction R S n m
  have hg : adj.homEquiv _ _ (betaDR_geom R S n m) =
      geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) m :=
    geometricDeRhamCoefficientTensor_adjunction (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) m
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, ha, hg]
  simpa only [Category.assoc] using projectiveCoefficientTotal_homology R S n m

/-- The same section map gives coefficient change for every Hodge row. -/
theorem projectiveHodgeCoefficient_square (q a : Nat) :
    betaH_alg R S n q a ≫ (projectiveHodgeComparison S n q a).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveHodgeComparison R n q a).hom ≫ betaH_geom R S n q a := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have ha : adj.homEquiv _ _ (betaH_alg R S n q a) =
      HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechComplex S n q) a).hom := by
    rw [Adjunction.homEquiv_unit]
    exact betaH_alg_adjunction R S n q a
  have hg : adj.homEquiv _ _ (betaH_geom R S n q a) =
      geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) q a :=
    geometricHodgeCoefficientTensor_adjunction (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q a
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, ha, hg]
  simpa only [Category.assoc] using projectiveCoefficientHodge_homology R S n q a

private instance betaDR_geom_isIso_of_flat [Module.Flat R S] (m : Nat) : IsIso (betaDR_geom R S n m) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveDeRhamComparison R n m)
  have he : betaDR_geom R S n m = e.inv ≫ betaDR_alg R S n m ≫
      (projectiveDeRhamComparison S n m).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveDeRhamCoefficient_square R S n m).symm
  rw [he]
  infer_instance

private instance betaH_geom_isIso_of_flat [Module.Flat R S] (q a : Nat) : IsIso (betaH_geom R S n q a) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveHodgeComparison R n q a)
  have he : betaH_geom R S n q a = e.inv ≫ betaH_alg R S n q a ≫
      (projectiveHodgeComparison S n q a).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveHodgeCoefficient_square R S n q a).symm
  rw [he]
  infer_instance

variable [Module.Flat R S]

def projectiveDeRhamFlatCoefficientIso (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R n) m) ≅
      HdR (toBase S n) m := asIso (betaDR_geom R S n m)

def projectiveHodgeFlatCoefficientIso (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ≅
      HodgeH (toBase S n) q a := asIso (betaH_geom R S n q a)

end ProjectiveCoefficientHomologySquares

end Projective.GeometricCohomology
end


/-!
## Coefficient compatibility with restrictions, cochain products, and the unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

private theorem coefficientEquiv_symm_binary
    {A B C A' B' C' : Type*}
    (fA : A → A') (gA : A' → A) (fB : B → B') (gB : B' → B)
    (fC : C → C') (gC : C' → C)
    (hA : ∀ x, fA (gA x) = x) (hB : ∀ y, fB (gB y) = y)
    (hC : ∀ z, gC (fC z) = z)
    (mu : A → B → C) (nu : A' → B' → C')
    (h : ∀ x y, fC (mu x y) = nu (fA x) (fB y)) (x : A') (y : B') :
    gC (nu x y) = mu (gA x) (gB y) := by
  have he : fC (mu (gA x) (gB y)) = nu x y :=
    (h (gA x) (gB y)).trans (congrArg₂ nu (hA x) (hB y))
  exact (congrArg gC he.symm).trans (hC (mu (gA x) (gB y)))

private theorem coefficientEquiv_unit
    {A B : Type*} (f : A → B) (g : B → A)
    (hfg : ∀ y, f (g y) = y) (x : A) (y : B) (h : g y = x) :
    f x = y :=
  (congrArg f h.symm).trans (hfg y)

private theorem coefficientModuleHom_apply
    {k : Type*} [CommRing k] {M N P : ModuleCat k}
    (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

private theorem coefficientModuleHom_congr
    {k : Type*} [CommRing k] {M N : ModuleCat k}
    {f g : M ⟶ N} (h : f = g) (x : M) : f.hom x = g.hom x :=
  congrArg (fun u : M ⟶ N => u.hom x) h

private theorem coefficientIso_hom_surjective
    {k : Type*} [CommRing k] {M N : ModuleCat k} (e : M ≅ N) :
    Function.Surjective e.hom := by
  intro y
  exact ⟨e.inv y, ModuleCat.hom_inv_apply e y⟩

private theorem coefficientRestriction_square_apply
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A B : ModuleCat R} {C D : ModuleCat S}
    (u : A ⟶ B) (v : C ⟶ D)
    (f : A ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj C)
    (g : B ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj D)
    (h : u ≫ g = f ≫ (ModuleCat.restrictScalars (algebraMap R S)).map v)
    (x : A) : g.hom (u.hom x) = v.hom (f.hom x) := by
  exact congrArg
    (fun k : A ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj D => k.hom x) h

private theorem coefficientRestriction_smul
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (r : R) (x : M) : f.hom (r • x) = (algebraMap R S r) • f.hom x :=
  f.hom.map_smul r x

private theorem coefficientBilinear_smul
    {k : Type*} [CommRing k]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C]
    (mu : A →ₗ[k] B →ₗ[k] C) (s t : k) (x : A) (y : B) :
    (s * t) • mu x y = mu (s • x) (t • y) := by
  simp only [map_smul, LinearMap.smul_apply, mul_smul]
  exact smul_comm s t (mu x y)

private theorem coefficientExtend_tmul
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj M ⟶ N)
    (s : S) (x : M) :
    f.hom (s ⊗ₜ[R, algebraMap R S] x) =
      s • f.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) := by
  have ht : s • ((1 : S) ⊗ₜ[R, algebraMap R S] x :
      (ModuleCat.extendScalars (algebraMap R S)).obj M) =
      s ⊗ₜ[R, algebraMap R S] x :=
    (ModuleCat.ExtendScalars.smul_tmul (algebraMap R S) s 1 x).trans
      (congrArg (fun t : S => t ⊗ₜ[R, algebraMap R S] x) (mul_one s))
  exact (congrArg
    (fun z : (ModuleCat.extendScalars (algebraMap R S)).obj M => f.hom z) ht.symm).trans
      (f.hom.map_smul s ((1 : S) ⊗ₜ[R, algebraMap R S] x))

private theorem coefficientAdjunction_one
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj M ⟶ N)
    (g : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (h : ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv M N) f = g)
    (x : M) : f.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) = g.hom x := by
  simpa only [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] using
    coefficientModuleHom_congr h x

private theorem coefficientTensor_square_apply
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A B : ModuleCat R} {C D : ModuleCat S}
    (u : A ⟶ B) (v : C ⟶ D)
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj A ⟶ C)
    (g : (ModuleCat.extendScalars (algebraMap R S)).obj B ⟶ D)
    (h : f ≫ v = (ModuleCat.extendScalars (algebraMap R S)).map u ≫ g)
    (s : S) (x : A) :
    g.hom (s ⊗ₜ[R, algebraMap R S] u.hom x) =
      v.hom (f.hom (s ⊗ₜ[R, algebraMap R S] x)) := by
  have he := coefficientModuleHom_congr h (s ⊗ₜ[R, algebraMap R S] x)
  change v.hom (f.hom (s ⊗ₜ[R, algebraMap R S] x)) =
    g.hom (((ModuleCat.extendScalars (algebraMap R S)).map u).hom
      (s ⊗ₜ[R, algebraMap R S] x)) at he
  erw [ModuleCat.ExtendScalars.map_tmul] at he
  exact he.symm

section CoefficientProductsOnSections

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable {R : Type} [CommRing R] {X : Scheme}
  (p : X ⟶ Spec (CommRingCat.of R))
attribute [local instance] projectiveSectionModule deRhamSectionModule

private theorem coefficientSectionTransport_wedge
    {U V : X.Opens} (h : U = V) (q t : Nat)
    (x : SecR p (omega p q) V) (y : SecR p (omega p t) V) :
    ((((baseLinear p).obj (omega p (q + t))).obj.mapIso (eqToIso h).op).toLinearEquiv)
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op V) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      (((((baseLinear p).obj (omega p q)).obj.mapIso (eqToIso h).op).toLinearEquiv) x)
      (((((baseLinear p).obj (omega p t)).obj.mapIso (eqToIso h).op).toLinearEquiv) y) := by
  cases h
  change (((baseLinear p).obj (omega p (q + t))).obj.map (𝟙 (op U)))
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      ((((baseLinear p).obj (omega p q)).obj.map (𝟙 (op U))) x)
      ((((baseLinear p).obj (omega p t)).obj.map (𝟙 (op U))) y)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_symm_wedge
    {U V : X.Opens} (h : U = V) (q t : Nat)
    (x : SecR p (omega p q) U) (y : SecR p (omega p t) U) :
    ((((baseLinear p).obj (omega p (q + t))).obj.mapIso (eqToIso h).op).toLinearEquiv).symm
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op V)
      (((((baseLinear p).obj (omega p q)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm x)
      (((((baseLinear p).obj (omega p t)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm y) := by
  cases h
  change (((baseLinear p).obj (omega p (q + t))).obj.map (𝟙 (op U)))
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      ((((baseLinear p).obj (omega p q)).obj.map (𝟙 (op U))) x)
      ((((baseLinear p).obj (omega p t)).obj.map (𝟙 (op U))) y)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_unit
    {U V : X.Opens} (h : U = V) :
    ((((baseLinear p).obj (omega p 0)).obj.mapIso (eqToIso h).op).toLinearEquiv)
      (sheafExteriorUnit (cotangentSheaf p) (op V)) =
    sheafExteriorUnit (cotangentSheaf p) (op U) := by
  cases h
  change (((baseLinear p).obj (omega p 0)).obj.map (𝟙 (op U))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_symm_unit
    {U V : X.Opens} (h : U = V) :
    ((((baseLinear p).obj (omega p 0)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm
      (sheafExteriorUnit (cotangentSheaf p) (op U)) =
    sheafExteriorUnit (cotangentSheaf p) (op V) := by
  cases h
  change (((baseLinear p).obj (omega p 0)).obj.map (𝟙 (op U))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

private theorem coefficientChartSections_symm_unit
    (A : Type) [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    (omegaChartSections p i hi 0).symm
      (exteriorPower.ιMulti A 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf p) (op i.opensRange) := by
  have h := omegaChartSections_symm_generator p i hi 0
    (1 : A) (fun j => Fin.elim0 j)
  have hA : (fun j : Fin 0 => KaehlerDifferential.D R A (Fin.elim0 j)) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have hV : (fun j : Fin 0 => (cotangentDerivation p).d
      ((IsOpenImmersion.ΓIsoTop i).hom
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (Fin.elim0 j)))) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have hOneA (z : Forms R A 0) : (1 : A) • z = z := by
    apply Subtype.ext
    change (1 : A) • (z : ExteriorAlgebra A Ω[A⁄R]) = (z : ExteriorAlgebra A Ω[A⁄R])
    exact one_smul A _
  have hOneV (z : SecR p (omega p 0) i.opensRange) :
      (1 : X.presheaf.obj (op i.opensRange)) • z = z :=
    @one_smul (X.presheaf.obj (op i.opensRange))
      (SecR p (omega p 0) i.opensRange) _
      (((omega p 0).val.obj (op i.opensRange)).isModule.toDistribMulAction.toMulAction) z
  simpa only [map_one, hOneA, hOneV, hA, hV, sheafExteriorUnit_section] using h



private theorem coefficientChartSections_unit
    (A : Type) [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    omegaChartSections p i hi 0
      (sheafExteriorUnit (cotangentSheaf p) (op i.opensRange)) =
      exteriorPower.ιMulti A 0 Fin.elim0 := by
  have h := congrArg
    (fun z : SecR p (omega p 0) i.opensRange => omegaChartSections p i hi 0 z)
    (coefficientChartSections_symm_unit p A i hi)
  exact h.symm.trans (ComparisonEvaluation.rightInverse (omegaChartSections p i hi 0)
    (exteriorPower.ιMulti A 0 Fin.elim0))


variable (R) (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem coefficientOrderedSections_def (I : StandardIntersectionIndex n) (q : Nat) :
    projectiveOrderedSections R n I q =
      (projectiveOrderedTransport R n I q).trans (projectiveChartSections R n I q) := rfl

private theorem coefficientTrans_apply
    {k : Type*} [Semiring k] {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module k A] [Module k B] [Module k C]
    (e : A ≃ₗ[k] B) (f : B ≃ₗ[k] C) (x : A) :
    (e.trans f) x = f (e x) := rfl

private theorem coefficientTrans_symm_apply
    {k : Type*} [Semiring k] {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module k A] [Module k B] [Module k C]
    (e : A ≃ₗ[k] B) (f : B ≃ₗ[k] C) (x : C) :
    (e.trans f).symm x = e.symm (f.symm x) := rfl

private def coefficientOrderedSections_apply (I : StandardIntersectionIndex n) (q : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :=
  (congrFun (congrArg DFunLike.coe (coefficientOrderedSections_def R n I q)) x).trans
    (coefficientTrans_apply (projectiveOrderedTransport R n I q)
      (projectiveChartSections R n I q) x)

private def coefficientOrderedSections_symm_apply (I : StandardIntersectionIndex n) (q : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q) :=
  (congrFun (congrArg (fun e => DFunLike.coe e.symm)
    (coefficientOrderedSections_def R n I q)) x).trans
      (coefficientTrans_symm_apply (projectiveOrderedTransport R n I q)
        (projectiveChartSections R n I q) x)

theorem projectiveOrderedSections_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I)
    (y : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) t)) I) :
    projectiveOrderedSections R n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j)
      (projectiveOrderedSections R n I q x) (projectiveOrderedSections R n I t y) := by
  let hI : (projectiveAffineInclusion R n I).opensRange =
      I.val.inf (projectiveOrderedCover R n).opens :=
    (projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  have hLiteral (j : Nat)
      (z : SecR (toBase R n) (omega (toBase R n) j)
        (projectiveAffineInclusion R n I).opensRange) :
      projectiveChartSections R n I j z =
        omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) j z := by
    as_aux_lemma =>
      have he : projectiveChartSections R n I j =
          omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
            (projectiveAffineInclusion_toBase R n I) j := by
        delta projectiveChartSections
        exact Eq.refl _
      exact congrArg
        (fun e : SecR (toBase R n) (omega (toBase R n) j)
            (projectiveAffineInclusion R n I).opensRange ≃ₗ[R]
              Forms R (StandardIntersectionRing R n I.val) j => e z) he
  have hTransport (j : Nat)
      (z : OrderedSections.coefficients (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) j)) I) :
      projectiveOrderedTransport R n I j z =
        ((((baseLinear (toBase R n)).obj (omega (toBase R n) j)).obj.mapIso
          (eqToIso hI).op).toLinearEquiv) z := by
    as_aux_lemma =>
      have he : projectiveOrderedTransport R n I j =
          ((((baseLinear (toBase R n)).obj (omega (toBase R n) j)).obj.mapIso
            (eqToIso hI).op).toLinearEquiv) := by
        delta projectiveOrderedTransport
        rfl
      exact congrArg
        (fun e : OrderedSections.coefficients (projectiveOrderedCover R n)
            ((baseLinear (toBase R n)).obj (omega (toBase R n) j)) I ≃ₗ[R]
              SecR (toBase R n) (omega (toBase R n) j)
                (projectiveAffineInclusion R n I).opensRange => e z) he
  have ht := coefficientSectionTransport_wedge (toBase R n) hI q t x y
  have htIn := congrArg₂
    (fun (u : SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange)
      (v : SecR (toBase R n) (omega (toBase R n) t)
        (projectiveAffineInclusion R n I).opensRange) =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (projectiveAffineInclusion R n I).opensRange) u v)
    (hTransport q x).symm (hTransport t y).symm
  have htActual := (hTransport (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens)) x y)).trans (ht.trans htIn)
  have hOne := coefficientOrderedSections_apply R n I (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens)) x y)
  have hLit := hLiteral (q + t)
    (projectiveOrderedTransport R n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y))
  have hTwo := congrArg
    (fun z : SecR (toBase R n) (omega (toBase R n) (q + t))
        (projectiveAffineInclusion R n I).opensRange =>
      omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + t) z) htActual
  have hThree := projectiveChartSections_wedge R n I q t
    (projectiveOrderedTransport R n I q x)
    (projectiveOrderedTransport R n I t y)
  have hx := (coefficientOrderedSections_apply R n I q x).trans
    (hLiteral q (projectiveOrderedTransport R n I q x))
  have hy := (coefficientOrderedSections_apply R n I t y).trans
    (hLiteral t (projectiveOrderedTransport R n I t y))
  have hFour := congrArg₂
    (fun (u : Forms R (StandardIntersectionRing R n I.val) q)
      (v : Forms R (StandardIntersectionRing R n I.val) t) =>
      GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
    hx.symm hy.symm
  exact hOne.trans (hLit.trans (hTwo.trans (hThree.trans hFour)))


theorem projectiveOrderedSections_symm_wedge (I : StandardIntersectionIndex n)
    (q t : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :
    (projectiveOrderedSections R n I (q + t)).symm
      (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens))
      ((projectiveOrderedSections R n I q).symm x)
      ((projectiveOrderedSections R n I t).symm y) := by
  have hf := projectiveOrderedSections_wedge R n I q t
    ((projectiveOrderedSections R n I q).symm x)
    ((projectiveOrderedSections R n I t).symm y)
  have hc := congrArg₂
    (fun (u : Forms R (StandardIntersectionRing R n I.val) q)
      (v : Forms R (StandardIntersectionRing R n I.val) t) =>
      GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I q) x)
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I t) y)
  have he := hf.trans hc
  have hi := congrArg
    (fun w : Forms R (StandardIntersectionRing R n I.val) (q + t) =>
      (projectiveOrderedSections R n I (q + t)).symm w) he.symm
  exact hi.trans
    (ComparisonEvaluation.leftInverse (projectiveOrderedSections R n I (q + t))
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens))
        ((projectiveOrderedSections R n I q).symm x)
        ((projectiveOrderedSections R n I t).symm y)))


private theorem projectiveChartSections_symm_unit (I : StandardIntersectionIndex n) :
    (projectiveChartSections R n I 0).symm
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (projectiveAffineInclusion R n I).opensRange) := by
  exact coefficientChartSections_symm_unit (toBase R n)
    (StandardIntersectionRing R n I.val) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I)

theorem projectiveOrderedSections_unit (I : StandardIntersectionIndex n) :
    projectiveOrderedSections R n I 0
      (sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens))) =
      exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0 := by
  have hinv :
      (projectiveOrderedSections R n I 0).symm
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
        sheafExteriorUnit (cotangentSheaf (toBase R n))
          (op (I.val.inf (projectiveOrderedCover R n).opens)) := by
    as_aux_lemma =>
      let hI := (projectiveAffineInclusion_range R n I).trans
        (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
      exact (coefficientOrderedSections_symm_apply R n I 0 _).trans
        ((congrArg (fun z => (projectiveOrderedTransport R n I 0).symm z)
          (projectiveChartSections_symm_unit R n I)).trans
          (coefficientSectionTransport_symm_unit (toBase R n) hI))
  have h := congrArg
    (fun z : OrderedSections.coefficients (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) 0)) I =>
      projectiveOrderedSections R n I 0 z) hinv
  exact h.symm.trans
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I 0)
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0))


theorem projectiveOrderedSections_symm_unit (I : StandardIntersectionIndex n) :
    (projectiveOrderedSections R n I 0).symm
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens)) := by
  let hI := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  exact (coefficientOrderedSections_symm_apply R n I 0 _).trans
    ((congrArg (fun z => (projectiveOrderedTransport R n I 0).symm z)
      (projectiveChartSections_symm_unit R n I)).trans
      (coefficientSectionTransport_symm_unit (toBase R n) hI))

end CoefficientProductsOnSections

section CoefficientProductsOnOrderedRows

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)
attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem coefficientOrderedSections_inv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    OrderedSections.restrict (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) hIJ
        ((projectiveOrderedSections R n I q).symm w) =
      (projectiveOrderedSections R n J q).symm
        (ambientStandardCechRestriction R n q hIJ w) := by
  simpa only [projectiveOrderedSections, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, projectiveOrderedTransport, projectiveChartSections,
    ambientStandardCechRestriction, OrderedSections.restrict, LinearMap.comp_apply,
    LinearEquiv.coe_coe, OrderedSections.coefficients, sections,
    projectiveOrderedCover, ModuleCat.Hom.hom] using
      projectiveOrderedSections_inv_restrict R n hIJ q w

theorem projectiveCoefficientOrderedSectionMap_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    projectiveCoefficientOrderedSectionMap R S n J q
      (OrderedSections.restrict (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) hIJ x) =
      OrderedSections.restrict (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) hIJ
          (projectiveCoefficientOrderedSectionMap R S n I q x) := by
  obtain ⟨w, rfl⟩ := (projectiveOrderedSections R n I q).symm.surjective x
  rw [coefficientOrderedSections_inv_restrict, projectiveCoefficientOrderedSectionMap_inv,
    projectiveCoefficientOrderedSectionMap_inv, projectiveChartCoefficientForm_restrict,
    coefficientOrderedSections_inv_restrict]

private theorem coefficientBinary_of_surjective
    {A B C A' B' : Type*} (u : A' → A) (v : B' → B)
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (f g : A → B → C) (h : ∀ a b, f (u a) (v b) = g (u a) (v b))
    (x : A) (y : B) : f x y = g x y := by
  obtain ⟨a, rfl⟩ := hu x
  obtain ⟨b, rfl⟩ := hv y
  exact h a b

theorem projectiveCoefficientOrderedSectionMap_wedge (I : StandardIntersectionIndex n)
    (q t : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I)
    (y : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) t)) I) :
    projectiveCoefficientOrderedSectionMap R S n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
        (op (I.val.inf (projectiveOrderedCover S n).opens))
        (projectiveCoefficientOrderedSectionMap R S n I q x)
        (projectiveCoefficientOrderedSectionMap R S n I t y) := by
  apply coefficientBinary_of_surjective
    (fun u => (projectiveOrderedSections R n I q).symm u)
    (fun v => (projectiveOrderedSections R n I t).symm v)
    (projectiveOrderedSections R n I q).symm.surjective
    (projectiveOrderedSections R n I t).symm.surjective
    (fun u v => projectiveCoefficientOrderedSectionMap R S n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) u v))
    (fun u v => sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
      (op (I.val.inf (projectiveOrderedCover S n).opens))
      (projectiveCoefficientOrderedSectionMap R S n I q u)
      (projectiveCoefficientOrderedSectionMap R S n I t v)) _ x y
  intro u v
  have h₁ := congrArg
    (fun z => projectiveCoefficientOrderedSectionMap R S n I (q + t) z)
    (projectiveOrderedSections_symm_wedge R n I q t u v).symm
  have h₂ := projectiveCoefficientOrderedSectionMap_inv R S n I (q + t)
    (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
  have h₃ := congrArg (fun z => (projectiveOrderedSections S n I (q + t)).symm z)
    (projectiveChartCoefficientForm_wedge R S n I q t u v)
  have h₄ := projectiveOrderedSections_symm_wedge S n I q t
    (projectiveChartCoefficientForm R S n I q u)
    (projectiveChartCoefficientForm R S n I t v)
  have h₅ := congrArg₂
    (fun (u' : OrderedSections.coefficients (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) I)
      (v' : OrderedSections.coefficients (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) t)) I) =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
        (op (I.val.inf (projectiveOrderedCover S n).opens)) u' v')
    (projectiveCoefficientOrderedSectionMap_inv R S n I q u).symm
    (projectiveCoefficientOrderedSectionMap_inv R S n I t v).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))


theorem projectiveCoefficientOrderedSectionMap_unit (I : StandardIntersectionIndex n) :
    projectiveCoefficientOrderedSectionMap R S n I 0
      (sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens))) =
      sheafExteriorUnit (cotangentSheaf (toBase S n))
        (op (I.val.inf (projectiveOrderedCover S n).opens)) := by
  rw [← projectiveOrderedSections_symm_unit R n I,
    projectiveCoefficientOrderedSectionMap_inv, projectiveChartCoefficientForm_unit,
    projectiveOrderedSections_symm_unit]

theorem projectiveGeometricCoefficientRow_orderedPairing (a q b t : Nat)
    (x : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) a q)
    (y : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) b t) :
    projectiveGeometricCoefficientRow R S n (q + t) (a + b)
      (CechProducts.orderedPairing (projectiveOrderedCover R n)
        ((deRhamSectionDGA (toBase R n)).pairing q t) a b x y) =
      CechProducts.orderedPairing (projectiveOrderedCover S n)
        ((deRhamSectionDGA (toBase S n)).pairing q t) a b
          (projectiveGeometricCoefficientRow R S n q a x)
          (projectiveGeometricCoefficientRow R S n t b y) := by
  funext J
  rw [projectiveGeometricCoefficientRow_apply]
  change projectiveCoefficientOrderedSectionMap R S n J.val (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (J.val.val.inf (projectiveOrderedCover R n).opens)) _ _) = _
  erw [projectiveCoefficientOrderedSectionMap_wedge R S n J.val q t]
  erw [projectiveCoefficientOrderedSectionMap_restrict R S n
    (CechProducts.subinterval_subset J 0 a (by omega)) q]
  erw [projectiveCoefficientOrderedSectionMap_restrict R S n
    (CechProducts.subinterval_subset J a b (le_refl _)) t]
  change _ = sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
    (op (J.val.val.inf (projectiveOrderedCover S n).opens)) _ _
  erw [projectiveGeometricCoefficientRow_apply R S n q a x (CechProducts.front a b J),
    projectiveGeometricCoefficientRow_apply R S n t b y (CechProducts.back a b J)]
  rfl

theorem projectiveGeometricCoefficientRow_bidegreePairing (a q b t : Nat)
    (x : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) a q)
    (y : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) b t) :
    projectiveGeometricCoefficientRow R S n (q + t) (a + b)
      (cechBidegreePairing (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a q b t x y) =
      cechBidegreePairing (projectiveOrderedCover S n)
        (deRhamSectionDGA (toBase S n)).toSectionPairing a q b t
          (projectiveGeometricCoefficientRow R S n q a x)
          (projectiveGeometricCoefficientRow R S n t b y) := by
  have hs := coefficientRestriction_smul
    (projectiveGeometricCoefficientRow R S n (q + t) (a + b))
    ((-1 : R) ^ (q * b))
    (CechProducts.orderedPairing (projectiveOrderedCover R n)
      ((deRhamSectionDGA (toBase R n)).pairing q t) a b x y)
  have hc : algebraMap R S ((-1 : R) ^ (q * b)) = (-1 : S) ^ (q * b) := by
    simp only [map_pow, map_neg, map_one]
  have he := hs.trans (congrArg₂ (fun c z => c • z) hc
    (projectiveGeometricCoefficientRow_orderedPairing R S n a q b t x y))
  simpa only [cechBidegreePairing, LinearMap.smul_apply] using he

end CoefficientProductsOnOrderedRows

section CoefficientProductsOnTotals

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Restriction of a bilinear map uses the actual restriction-of-scalars module actions. -/
def coefficientRestrictBilinear {A B C : ModuleCat S} (mu : A →ₗ[S] B →ₗ[S] C) :
    (ModuleCat.restrictScalars (algebraMap R S)).obj A →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R S)).obj B →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R S)).obj C where
  toFun x :=
    { toFun := fun y => mu x y
      map_add' := fun y z => (mu x).map_add y z
      map_smul' := fun r y => (mu x).map_smul (algebraMap R S r) y }
  map_add' x y := by
    ext z
    exact LinearMap.congr_fun (mu.map_add x y) z
  map_smul' r x := by
    ext y
    exact LinearMap.congr_fun (mu.map_smul (algebraMap R S r) x) y

private theorem coefficientTotalPairing
    (B : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (C : HomologicalComplex₂ (ModuleCat.{0} S) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (mu : ∀ a q b t, (B.X a).X q →ₗ[R] (B.X b).X t →ₗ[R] (B.X (a + b)).X (q + t))
    (nu : ∀ a q b t, (C.X a).X q →ₗ[S] (C.X b).X t →ₗ[S] (C.X (a + b)).X (q + t))
    (F : ∀ m, (B.total (ComplexShape.up Nat)).X m ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj ((C.total (ComplexShape.up Nat)).X m))
    (G : ∀ a q, (B.X a).X q ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj ((C.X a).X q))
    (hi : ∀ a q m (h : a + q = m) (x : (B.X a).X q),
      (F m).hom (B.ιTotal (ComplexShape.up Nat) a q m h x) =
        C.ιTotal (ComplexShape.up Nat) a q m h ((G a q).hom x))
    (hm : ∀ a q b t (x : (B.X a).X q) (y : (B.X b).X t),
      (G (a + b) (q + t)).hom (mu a q b t x y) =
        nu a q b t ((G a q).hom x) ((G b t).hom y))
    (a b : Nat) (x : (B.total (ComplexShape.up Nat)).X a)
    (y : (B.total (ComplexShape.up Nat)).X b) :
    (F (a + b)).hom (CechProducts.totalBilinear B B B mu a b x y) =
      CechProducts.totalBilinear C C C nu a b ((F a).hom x) ((F b).hom y) := by
  let lhs := (CechProducts.totalBilinear B B B mu a b).compr₂ (F (a + b)).hom
  let rhs := (coefficientRestrictBilinear (R := R)
    (CechProducts.totalBilinear C C C nu a b)).compl₁₂ (F a).hom (F b).hom
  have he : lhs = rhs := by
    apply CechProducts.total_linear_ext B a
      (A := ModuleCat.of R ((B.total (ComplexShape.up Nat)).X b →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R S)).obj
          ((C.total (ComplexShape.up Nat)).X (a + b))))
    intro c q hc u
    apply CechProducts.total_linear_ext B b
      (A := (ModuleCat.restrictScalars (algebraMap R S)).obj
        ((C.total (ComplexShape.up Nat)).X (a + b)))
    intro e t he v
    change (F (a + b)).hom
      (CechProducts.totalBilinear B B B mu a b
        (B.ιTotal (ComplexShape.up Nat) c q a hc u)
        (B.ιTotal (ComplexShape.up Nat) e t b he v)) =
      CechProducts.totalBilinear C C C nu a b
        ((F a).hom (B.ιTotal (ComplexShape.up Nat) c q a hc u))
        ((F b).hom (B.ιTotal (ComplexShape.up Nat) e t b he v))
    rw [CechProducts.totalBilinear_inject, hi, hi, hi,
      CechProducts.totalBilinear_inject, hm]
  exact congrArg (fun k => k x y) he

private theorem coefficientCechPairing
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    (K : RSheafComplex R T) (L : RSheafComplex S W)
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (G : ∀ a q, ModuleCat.of R (doubleTerm U K a q) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (doubleTerm V L a q)))
    (mu : SectionPairing K K K) (nu : SectionPairing L L L)
    (hi : ∀ a q m (h : a + q = m),
      cechInject U K a q m h ≫ F.f m =
        G a q ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
          (cechInject V L a q m h))
    (hm : ∀ a q b t (x : doubleTerm U K a q) (y : doubleTerm U K b t),
      G (a + b) (q + t) (cechBidegreePairing U mu a q b t x y) =
        cechBidegreePairing V nu a q b t (G a q x) (G b t y))
    (a b : Nat) (x : (cech U K).X a) (y : (cech U K).X b) :
    F.f (a + b) (cechPairing U mu a b x y) =
      cechPairing V nu a b (F.f a x) (F.f b y) := by
  exact coefficientTotalPairing (cechBicomplex U K) (cechBicomplex V L)
    (cechBidegreePairing U mu) (cechBidegreePairing V nu)
    (fun m => F.f m) G
    (fun c q m h z => coefficientRestriction_square_apply
      (cechInject U K c q m h) (cechInject V L c q m h)
      (G c q) (F.f m) (hi c q m h) z)
    hm a b x y

private theorem coefficientCechUnit
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (G : ModuleCat.of R (doubleTerm U K 0 0) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (doubleTerm V L 0 0)))
    (A : SectionDGA K) (B : SectionDGA L)
    (hi : cechInject U K 0 0 0 rfl ≫ F.f 0 =
      G ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
        (cechInject V L 0 0 0 rfl))
    (hu : G (fun J => A.unit (inter U J)) = fun J => B.unit (inter V J)) :
    F.f 0 (cechUnitCochain U A) = cechUnitCochain V B := by
  exact (coefficientRestriction_square_apply
    (cechInject U K 0 0 0 rfl) (cechInject V L 0 0 0 rfl)
    G (F.f 0) hi (fun J => A.unit (inter U J))).trans
      (congrArg (fun z => cechInject V L 0 0 0 rfl z) hu)

variable (R S) [Module.Flat R S] (n : Nat)

theorem projectiveGeometricCoefficientCechComplex_pairing (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X b) :
    (projectiveGeometricCoefficientCechComplex R S n).f (a + b)
      (cechPairing (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    cechPairing (projectiveOrderedCover S n)
      (deRhamSectionDGA (toBase S n)).toSectionPairing a b
        ((projectiveGeometricCoefficientCechComplex R S n).f a x)
        ((projectiveGeometricCoefficientCechComplex R S n).f b y) := by
  exact coefficientCechPairing
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (deRham (toBase R n)) (deRham (toBase S n))
    (projectiveGeometricCoefficientCechComplex R S n)
    (fun a q => projectiveGeometricCoefficientRow R S n q a)
    (deRhamSectionDGA (toBase R n)).toSectionPairing
    (deRhamSectionDGA (toBase S n)).toSectionPairing
    (projectiveGeometricCoefficientCechComplex_inject R S n)
    (fun c q e t u v =>
      projectiveGeometricCoefficientRow_bidegreePairing R S n c q e t u v)
    a b x y


theorem projectiveGeometricCoefficientCechComplex_unit :
    (projectiveGeometricCoefficientCechComplex R S n).f 0
      (cechUnitCochain (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
      cechUnitCochain (projectiveOrderedCover S n) (deRhamSectionDGA (toBase S n)) := by
  apply coefficientCechUnit
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (projectiveGeometricCoefficientRow R S n 0 0)
    (deRhamSectionDGA (toBase R n)) (deRhamSectionDGA (toBase S n))
    (projectiveGeometricCoefficientCechComplex_inject R S n 0 0 0 rfl)
  funext J
  exact (projectiveGeometricCoefficientRow_apply R S n 0 0 _ J).trans
    (projectiveCoefficientOrderedSectionMap_unit R S n J.val)


end CoefficientProductsOnTotals
end Projective.GeometricCohomology
end


/-!
## Coefficient compatibility with de Rham products and the unit on homology
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section CoefficientHomologyProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

/-- The homology map of a map into a scalar-restricted complex. -/
def coefficientHomologyMap {C : CochainComplex (ModuleCat R) Nat}
    {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D) (m : Nat) :
    C.homology m ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj (D.homology m) :=
  HomologicalComplex.homologyMap F m ≫
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom

private theorem cochainClass_eq_literal
    {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) Nat) (m : Nat)
    (x : literalCochainCycles C m) : cochainClass C m x = literalCochainClass C m x := by
  let z := literalCochainCyclesLift C m x
  have hz : C.iCycles m z = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i C m) x
  have hx : (⟨C.iCycles m z, cochain_cycles_closed C m z⟩ :
      literalCochainCycles C m) = x := Subtype.ext hz
  exact (congrArg (cochainClass C m) hx).symm.trans (cochainClass_of_cycles C m z)

theorem restrictionHomology_literalCochainClass
    (D : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (x : literalCochainCycles ((CechCoefficients.resComplex (algebraMap R S)).obj D) m) :
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (literalCochainClass ((CechCoefficients.resComplex (algebraMap R S)).obj D) m x) =
      literalCochainClass D m ⟨x.val, x.property⟩ := by
  let Q := ModuleCat.restrictScalars (algebraMap R S)
  let C := (CechCoefficients.resComplex (algebraMap R S)).obj D
  let z := literalCochainCyclesLift C m x
  let w := literalCochainCyclesLift D m ⟨x.val, x.property⟩
  let e := (D.sc m).mapCyclesIso Q
  have hi : Q.map (D.iCycles m) (e.hom z) = C.iCycles m z :=
    ConcreteCategory.congr_hom ((D.sc m).mapCyclesIso_hom_iCycles Q) z
  have hz : C.iCycles m z = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i C m) x
  have hw : D.iCycles m w = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i D m)
      (⟨x.val, x.property⟩ : literalCochainCycles D m)
  have he : e.hom z = w :=
    ((ModuleCat.mono_iff_injective (D.iCycles m)).mp inferInstance)
      (hi.trans (hz.trans hw.symm))
  have hπ := ConcreteCategory.congr_hom
    (projectiveExactFunctor_homologyπ_forward Q (D.sc m)) z
  change (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (C.homologyπ m z) = D.homologyπ m w
  exact hπ.trans (congrArg (D.homologyπ m) he)

theorem restrictionHomology_cochainClass
    (D : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (x : literalCochainCycles ((CechCoefficients.resComplex (algebraMap R S)).obj D) m) :
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass ((CechCoefficients.resComplex (algebraMap R S)).obj D) m x) =
      cochainClass D m ⟨x.val, x.property⟩ := by
  exact (congrArg
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass_eq_literal _ m x)).trans
    ((restrictionHomology_literalCochainClass R S D m x).trans
      (cochainClass_eq_literal D m ⟨x.val, x.property⟩).symm)

theorem coefficientHomologyMap_cochainClass
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D) (m : Nat)
    (x : literalCochainCycles C m) :
    coefficientHomologyMap R S F m (cochainClass C m x) =
      cochainClass D m
        ⟨F.f m x.val, (cochainCycleMap F m x).property⟩ := by
  exact (congrArg
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass_naturality F m x)).trans
    (restrictionHomology_cochainClass R S D m (cochainCycleMap F m x))

private theorem coefficientCechHomology_unit
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (A : SectionDGA K) (B : SectionDGA L)
    (h : F.f 0 (cechUnitCochain U A) = cechUnitCochain V B) :
    coefficientHomologyMap R S F 0 (cechHUnit U A) = cechHUnit V B := by
  exact (coefficientHomologyMap_cochainClass R S F 0
    ⟨cechUnitCochain U A, cechUnitCochain_closed U A⟩).trans
      (congrArg (cochainClass (cech V L) 0) (Subtype.ext h))

theorem coefficientHomologyMap_cup
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (mu : CechProducts.GradedPairing C C C) (nu : CechProducts.GradedPairing D D D)
    (hmu : ∀ a b (x : C.X a) (y : C.X b),
      F.f (a + b) (mu.app a b x y) = nu.app a b (F.f a x) (F.f b y))
    (a b : Nat) (x : C.homology a) (y : C.homology b) :
    coefficientHomologyMap R S F (a + b) (CechProducts.gradedCup mu a b x y) =
      CechProducts.gradedCup nu a b
        (coefficientHomologyMap R S F a x) (coefficientHomologyMap R S F b y) := by
  obtain ⟨z, rfl⟩ := CechProducts.cochainClass_surjective C a x
  obtain ⟨w, rfl⟩ := CechProducts.cochainClass_surjective C b y
  rw [CechProducts.gradedCup_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    CechProducts.gradedCup_cochainClass]
  apply congrArg (cochainClass D (a + b))
  exact Subtype.ext (hmu a b z.val w.val)

private theorem coefficientCechHomology_cup
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (mu : SectionPairing K K K) (nu : SectionPairing L L L)
    (hmu : ∀ a b (x : (cech U K).X a) (y : (cech U K).X b),
      F.f (a + b) (cechPairing U mu a b x y) =
        cechPairing V nu a b (F.f a x) (F.f b y))
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U K).homology b) :
    coefficientHomologyMap R S F (a + b) (cechCup U mu a b x y) =
      cechCup V nu a b (coefficientHomologyMap R S F a x)
        (coefficientHomologyMap R S F b y) := by
  exact coefficientHomologyMap_cup R S F
    (cechGradedPairing U mu) (cechGradedPairing V nu) hmu a b x y

end CoefficientHomologyProducts

section ProjectiveCoefficientProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

private abbrev coefficientCechDRHom (m : Nat) :=
  coefficientHomologyMap R S (projectiveGeometricCoefficientCechComplex R S n) m

private abbrev coefficientDRHom (m : Nat) :=
  geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) m

private theorem coefficientCechDRHom_comparison (m : Nat) :
    coefficientCechDRHom R S n m ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveCechDeRhamComparison S n m).hom =
      (projectiveCechDeRhamComparison R n m).hom ≫ coefficientDRHom R S n m := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n))
    (algebraMap R S) (projectiveOrderedCover R n)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) m
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic S n),
    CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic R n)] at h
  simpa only [coefficientCechDRHom, coefficientHomologyMap,
    projectiveGeometricCoefficientCechComplex, projectiveCechDeRhamComparison,
    coefficientDRHom, geometricDeRhamCoefficientHom,
    ProjectiveCoefficientCech.coefficientHyperHHom, coefficientDRComplex,
    HdR, Category.assoc] using h

private theorem coefficientCechDRHom_comparison_apply (m : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology m) :
    (coefficientDRHom R S n m).hom ((projectiveCechDeRhamComparison R n m).hom x) =
      (projectiveCechDeRhamComparison S n m).hom ((coefficientCechDRHom R S n m).hom x) := by
  exact coefficientRestriction_square_apply
    (projectiveCechDeRhamComparison R n m).hom
    (projectiveCechDeRhamComparison S n m).hom
    (coefficientCechDRHom R S n m) (coefficientDRHom R S n m)
    (coefficientCechDRHom_comparison R S n m).symm x

private theorem coefficientCechDRHom_cup (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology b) :
    coefficientCechDRHom R S n (a + b)
      (cechCup (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    cechCup (projectiveOrderedCover S n)
      (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (coefficientCechDRHom R S n a x) (coefficientCechDRHom R S n b y) :=
  coefficientCechHomology_cup R S (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (deRhamSectionDGA (toBase R n)).toSectionPairing
    (deRhamSectionDGA (toBase S n)).toSectionPairing
    (projectiveGeometricCoefficientCechComplex_pairing R S n) a b x y

private theorem coefficientCechDRHom_unit :
    coefficientCechDRHom R S n 0
      (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
    cechHUnit (projectiveOrderedCover S n) (deRhamSectionDGA (toBase S n)) := by
  exact coefficientCechHomology_unit R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (deRhamSectionDGA (toBase R n)) (deRhamSectionDGA (toBase S n))
    (projectiveGeometricCoefficientCechComplex_unit R S n)


theorem projectiveDeRhamCoefficientHom_cup (a b : Nat)
    (x : HdR (toBase R n) a) (y : HdR (toBase R n) b) :
    coefficientDRHom R S n (a + b)
      (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (coefficientDRHom R S n a x) (coefficientDRHom R S n b y) := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveCechDeRhamComparison R n a) x
  obtain ⟨w, rfl⟩ := coefficientIso_hom_surjective (projectiveCechDeRhamComparison R n b) y
  have hR := projectiveCechDeRhamComparison_cup R n a b z w
  have hC := coefficientCechDRHom_cup R S n a b z w
  have hS := projectiveCechDeRhamComparison_cup S n a b
    ((coefficientCechDRHom R S n a).hom z) ((coefficientCechDRHom R S n b).hom w)
  exact (congrArg (fun u => (coefficientDRHom R S n (a + b)).hom u) hR.symm).trans
    ((coefficientCechDRHom_comparison_apply R S n (a + b) _).trans
      ((congrArg (projectiveCechDeRhamComparison S n (a + b)).hom hC).trans
        (hS.trans (congrArg₂
          (fun (u : HdR (toBase S n) a) (v : HdR (toBase S n) b) =>
            hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b u v)
          (coefficientCechDRHom_comparison_apply R S n a z).symm
          (coefficientCechDRHom_comparison_apply R S n b w).symm))))

theorem projectiveDeRhamCoefficientHom_unit :
    coefficientDRHom R S n 0 (hyperHUnit (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase S n)) := by
  exact (congrArg (fun u => (coefficientDRHom R S n 0).hom u)
    (projectiveCechDeRhamComparison_unit R n).symm).trans
    ((coefficientCechDRHom_comparison_apply R S n 0 _).trans
      ((congrArg (projectiveCechDeRhamComparison S n 0).hom
        (coefficientCechDRHom_unit R S n)).trans
        (projectiveCechDeRhamComparison_unit S n)))

theorem betaDR_geom_tmul (m : Nat) (s : S) (x : HdR (toBase R n) m) :
    betaDR_geom R S n m (s ⊗ₜ[R,algebraMap R S] x) = s • coefficientDRHom R S n m x := by
  have h1 : (betaDR_geom R S n m).hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      (coefficientDRHom R S n m).hom x := by
    exact coefficientAdjunction_one (betaDR_geom R S n m) (coefficientDRHom R S n m)
      (geometricDeRhamCoefficientTensor_adjunction (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) m) x
  exact (coefficientExtend_tmul (betaDR_geom R S n m) s x).trans
    (congrArg (fun z : HdR (toBase S n) m => s • z) h1)

theorem betaDR_geom_cup (a b : Nat) (s t : S)
    (x : HdR (toBase R n) a) (y : HdR (toBase R n) b) :
    betaDR_geom R S n (a + b)
      ((s * t) ⊗ₜ[R,algebraMap R S] hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (betaDR_geom R S n a (s ⊗ₜ[R,algebraMap R S] x)) (betaDR_geom R S n b (t ⊗ₜ[R,algebraMap R S] y)) := by
  exact (betaDR_geom_tmul R S n (a + b) (s * t)
    (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y)).trans
    ((congrArg (fun z : HdR (toBase S n) (a + b) => (s * t) • z)
      (projectiveDeRhamCoefficientHom_cup R S n a b x y)).trans
      ((coefficientBilinear_smul
        (hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b)
        s t _ _).trans
        (congrArg₂ (fun (u : HdR (toBase S n) a) (v : HdR (toBase S n) b) =>
          hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b u v)
          (betaDR_geom_tmul R S n a s x).symm
          (betaDR_geom_tmul R S n b t y).symm)))

theorem betaDR_geom_unit :
    betaDR_geom R S n 0 ((1 : S) ⊗ₜ[R,algebraMap R S] hyperHUnit (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase S n)) := by
  exact (betaDR_geom_tmul R S n 0 1
    (hyperHUnit (deRhamSectionDGA (toBase R n)))).trans
    ((one_smul S _).trans (projectiveDeRhamCoefficientHom_unit R S n))

end ProjectiveCoefficientProducts
end Projective.GeometricCohomology
end


/-!
## Identity and composition of coefficient maps
-/


noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section CoefficientHomologyFunctoriality

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]

private theorem coefficientCochainClass_surjective
    {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    Function.Surjective (cochainClass C m) := by
  intro x
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective (C.homologyπ m)).mp inferInstance x
  refine ⟨⟨C.iCycles m z, cochain_cycles_closed C m z⟩, ?_⟩
  exact (cochainClass_of_cycles C m z).trans hz

theorem coefficientHomologyMap_identity
    (C : CochainComplex (ModuleCat R) Nat)
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R R)).obj C)
    (hF : ∀ i (x : C.X i), F.f i x = x) (m : Nat) (x : C.homology m) :
    coefficientHomologyMap R R F m x = x := by
  obtain ⟨z, rfl⟩ := coefficientCochainClass_surjective C m x
  rw [coefficientHomologyMap_cochainClass]
  apply congrArg (cochainClass C m)
  exact Subtype.ext (hF m z.val)

variable [Algebra R S] [Algebra S T] [Algebra R T]

theorem coefficientHomologyMap_composition
    {C : CochainComplex (ModuleCat R) Nat}
    {D : CochainComplex (ModuleCat S) Nat}
    {E : CochainComplex (ModuleCat T) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (G : D ⟶ (CechCoefficients.resComplex (algebraMap S T)).obj E)
    (H : C ⟶ (CechCoefficients.resComplex (algebraMap R T)).obj E)
    (h : ∀ i (x : C.X i), G.f i (F.f i x) = H.f i x)
    (m : Nat) (x : C.homology m) :
    coefficientHomologyMap S T G m (coefficientHomologyMap R S F m x) =
      coefficientHomologyMap R T H m x := by
  obtain ⟨z, rfl⟩ := coefficientCochainClass_surjective C m x
  rw [coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass]
  apply congrArg (cochainClass E m)
  exact Subtype.ext (h m z.val)

theorem coefficientHomologyMap_smul
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (m : Nat) (r : R) (x : C.homology m) :
    coefficientHomologyMap R S F m (r • x) =
      algebraMap R S r • coefficientHomologyMap R S F m x :=
  (coefficientHomologyMap R S F m).hom.map_smul r x

end CoefficientHomologyFunctoriality

section FlatCoefficientPureTensors

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

theorem betaDR_alg_one (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R S n m ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x :=
  ConcreteCategory.congr_hom (betaDR_alg_adjunction R S n m) x

theorem betaH_alg_one (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R S n q a ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x :=
  ConcreteCategory.congr_hom (betaH_alg_adjunction R S n q a) x

theorem betaDR_alg_tmul (m : Nat) (s : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x) =
      s • coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x := by
  exact (coefficientExtend_tmul (betaDR_alg R S n m) s x).trans
    (congrArg (fun z : (ambientStandardCechTotalComplex S n 0).homology m => s • z)
      (betaDR_alg_one R S n m x))

theorem betaH_alg_tmul (q a : Nat) (s : S)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x) =
      s • coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x := by
  exact (coefficientExtend_tmul (betaH_alg R S n q a) s x).trans
    (congrArg (fun z : (ambientStandardCechComplex S n q).homology a => s • z)
      (betaH_alg_one R S n q a x))

theorem betaDR_geom_comparison_tmul (m : Nat) (s : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_geom R S n m
        (s ⊗ₜ[R, algebraMap R S] (projectiveDeRhamComparison R n m).hom x) =
      (projectiveDeRhamComparison S n m).hom
        (betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x)) := by
  exact coefficientTensor_square_apply
    (projectiveDeRhamComparison R n m).hom (projectiveDeRhamComparison S n m).hom
    (betaDR_alg R S n m) (betaDR_geom R S n m)
    (projectiveDeRhamCoefficient_square R S n m) s x

theorem betaH_geom_comparison_tmul (q a : Nat) (s : S)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_geom R S n q a
        (s ⊗ₜ[R, algebraMap R S] (projectiveHodgeComparison R n q a).hom x) =
      (projectiveHodgeComparison S n q a).hom
        (betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x)) := by
  exact coefficientTensor_square_apply
    (projectiveHodgeComparison R n q a).hom (projectiveHodgeComparison S n q a).hom
    (betaH_alg R S n q a) (betaH_geom R S n q a)
    (projectiveHodgeCoefficient_square R S n q a) s x

end FlatCoefficientPureTensors

section FlatCoefficientIdentity

variable (R : Type) [CommRing R] (n : Nat)

theorem betaDR_alg_identity (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R R n m ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  rw [betaDR_alg_one]
  apply coefficientHomologyMap_identity
  intro i z
  exact (projectiveTotalCoefficientMap_f_apply R R n i z).trans
    (projectiveTotalCoefficientForm_identity R n 0 i z)

theorem betaH_alg_identity (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R R n q a ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  rw [betaH_alg_one]
  apply coefficientHomologyMap_identity
  intro i z
  exact (projectiveCechCoefficientMap_f_apply R R n q i z).trans
    (projectiveCechCoefficientForm_identity R n i q z)

theorem betaDR_geom_identity (m : Nat) (x : HdR (toBase R n) m) :
    betaDR_geom R R n m ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveDeRhamComparison R n m) x
  exact (betaDR_geom_comparison_tmul R R n m 1 z).trans
    (congrArg (projectiveDeRhamComparison R n m).hom (betaDR_alg_identity R n m z))

theorem betaH_geom_identity (q a : Nat) (x : HodgeH (toBase R n) q a) :
    betaH_geom R R n q a ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveHodgeComparison R n q a) x
  exact (betaH_geom_comparison_tmul R R n q a 1 z).trans
    (congrArg (projectiveHodgeComparison R n q a).hom (betaH_alg_identity R n q a z))

end FlatCoefficientIdentity

section FlatCoefficientComposition

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] (n : Nat)

def projectiveFlatComposite : Module.Flat R T := Module.Flat.trans R S T

omit [Module.Flat R S] [Module.Flat S T] in
theorem projectiveTotalCoefficientHomology_composition (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    coefficientHomologyMap S T (projectiveTotalCoefficientMap S T n) m
        (coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x) =
      coefficientHomologyMap R T (projectiveTotalCoefficientMap R T n) m x := by
  apply coefficientHomologyMap_composition
  intro i z
  exact (congrArg (fun w => (projectiveTotalCoefficientMap S T n).f i w)
      (projectiveTotalCoefficientMap_f_apply R S n i z)).trans
    ((projectiveTotalCoefficientMap_f_apply S T n i _).trans
      ((projectiveTotalCoefficientForm_composition R S T n 0 i z).trans
        (projectiveTotalCoefficientMap_f_apply R T n i z).symm))

omit [Module.Flat R S] [Module.Flat S T] in
theorem projectiveCechCoefficientHomology_composition (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    coefficientHomologyMap S T (projectiveCechCoefficientMap S T n q) a
        (coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x) =
      coefficientHomologyMap R T (projectiveCechCoefficientMap R T n q) a x := by
  apply coefficientHomologyMap_composition
  intro i z
  exact (congrArg (fun w => (projectiveCechCoefficientMap S T n q).f i w)
      (projectiveCechCoefficientMap_f_apply R S n q i z)).trans
    ((projectiveCechCoefficientMap_f_apply S T n q i _).trans
      ((projectiveCechCoefficientForm_composition R S T n i q z).trans
        (projectiveCechCoefficientMap_f_apply R T n q i z).symm))

theorem betaDR_alg_composition (m : Nat) (s : S) (t : T)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaDR_alg S T n m
        (t ⊗ₜ[S, algebraMap S T] (betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x))) =
      betaDR_alg R T n m ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := projectiveFlatComposite R S T
  rw [betaDR_alg_tmul, betaDR_alg_tmul, betaDR_alg_tmul,
    coefficientHomologyMap_smul, projectiveTotalCoefficientHomology_composition,
    mul_smul]

theorem betaH_alg_composition (q a : Nat) (s : S) (t : T)
    (x : (ambientStandardCechComplex R n q).homology a) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaH_alg S T n q a
        (t ⊗ₜ[S, algebraMap S T] (betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x))) =
      betaH_alg R T n q a ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := projectiveFlatComposite R S T
  rw [betaH_alg_tmul, betaH_alg_tmul, betaH_alg_tmul,
    coefficientHomologyMap_smul, projectiveCechCoefficientHomology_composition,
    mul_smul]

theorem betaDR_geom_composition (m : Nat) (s : S) (t : T) (x : HdR (toBase R n) m) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaDR_geom S T n m
        (t ⊗ₜ[S, algebraMap S T] (betaDR_geom R S n m (s ⊗ₜ[R, algebraMap R S] x))) =
      betaDR_geom R T n m ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := projectiveFlatComposite R S T
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveDeRhamComparison R n m) x
  rw [betaDR_geom_comparison_tmul, betaDR_geom_comparison_tmul,
    betaDR_geom_comparison_tmul, betaDR_alg_composition]

theorem betaH_geom_composition (q a : Nat) (s : S) (t : T)
    (x : HodgeH (toBase R n) q a) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaH_geom S T n q a
        (t ⊗ₜ[S, algebraMap S T] (betaH_geom R S n q a (s ⊗ₜ[R, algebraMap R S] x))) =
      betaH_geom R T n q a ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  letI : Module.Flat R T := projectiveFlatComposite R S T
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveHodgeComparison R n q a) x
  rw [betaH_geom_comparison_tmul, betaH_geom_comparison_tmul,
    betaH_geom_comparison_tmul, betaH_alg_composition]

end FlatCoefficientComposition

end Projective.GeometricCohomology


/-!
## Coefficient compatibility with the algebraic total product and unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
namespace Projective.GeometricCohomology

section ProjectiveAlgebraicCoefficientProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

theorem betaDR_alg_cup (a b : Nat) (s t : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology a)
    (y : (ambientStandardCechTotalComplex R n 0).homology b) :
    betaDR_alg R S n (a + b)
      ((s * t) ⊗ₜ[R, algebraMap R S] projectiveTotalCup R n a b x y) =
    projectiveTotalCup S n a b
      (betaDR_alg R S n a (s ⊗ₜ[R, algebraMap R S] x))
      (betaDR_alg R S n b (t ⊗ₜ[R, algebraMap R S] y)) := by
  apply (projectiveDeRhamComparison S n (a + b)).toLinearEquiv.injective
  change (projectiveDeRhamComparison S n (a + b)).hom _ =
    (projectiveDeRhamComparison S n (a + b)).hom _
  rw [← betaDR_geom_comparison_tmul, projectiveDeRhamComparison_cup,
    projectiveDeRhamComparison_cup, betaDR_geom_cup,
    betaDR_geom_comparison_tmul, betaDR_geom_comparison_tmul]

theorem betaDR_alg_unit :
    betaDR_alg R S n 0 ((1 : S) ⊗ₜ[R, algebraMap R S] projectiveTotalUnit R n) =
      projectiveTotalUnit S n := by
  apply (projectiveDeRhamComparison S n 0).toLinearEquiv.injective
  change (projectiveDeRhamComparison S n 0).hom _ =
    (projectiveDeRhamComparison S n 0).hom _
  rw [← betaDR_geom_comparison_tmul, projectiveDeRhamComparison_unit,
    projectiveDeRhamComparison_unit, betaDR_geom_unit]

end ProjectiveAlgebraicCoefficientProducts
end Projective.GeometricCohomology
end


/-!
## Coefficient compatibility with Hodge products and the unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

section ConcentratedSectionProducts
variable {R : Type} [CommRing R] {T : TopCat.{0}}

def degreeZeroSectionPairing {M N P : RSheaf R T} (mu : SectionBilinear M N P) :
    SectionPairing (degreeZero M) (degreeZero N) (degreeZero P) where
  pairing q t := by
    cases q with
    | zero =>
      cases t with
      | zero => exact mu
      | succ t => exact { app := fun _ => 0, naturality := by intros; simp }
    | succ q => exact { app := fun _ => 0, naturality := by intros; simp }
  leibniz q t V x y := by
    have hd (M : RSheaf R T) (a b : Nat) : (degreeZero M).d a b = 0 :=
      HomologicalComplex.single_obj_d _ _ _ _ _
    have hz (M : RSheaf R T) (a b : Nat)
        (z : ((degreeZero M).X a).obj.obj (op V)) :
        (((degreeZero M).d a b).hom.app (op V)) z = 0 := by
      rw [hd M a b]
      rfl
    simp only [hz, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

theorem degreeZeroSection_subsingleton (M : RSheaf R T) (q : Nat) (hq : q ≠ 0)
    (V : Opens T) : Subsingleton (((degreeZero M).X q).obj.obj (op V)) := by
  apply ModuleCat.subsingleton_of_isZero
  let F := TopCat.Sheaf.forget (ModuleCat R) T ⋙
    (evaluation _ (ModuleCat R)).obj (op V)
  letI : F.PreservesZeroMorphisms := ⟨by intro M N; rfl⟩
  exact F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

def degreeZeroSectionDGA {K : RSheafComplex R T} (A : SectionDGA K) :
    SectionDGA (degreeZero (K.X 0)) where
  toSectionPairing := degreeZeroSectionPairing (A.pairing 0 0)
  unit := A.unit
  unit_naturality := A.unit_naturality
  unit_closed V := by
    rw [show (degreeZero (K.X 0)).d 0 1 = 0 from
      HomologicalComplex.single_obj_d _ _ _ _ _]
    rfl
  unit_left q V x := by
    cases q with
    | zero => exact A.unit_left 0 V x
    | succ q =>
      letI := degreeZeroSection_subsingleton (K.X 0) (q + 1) (by omega) V
      exact Subsingleton.elim _ _
  unit_right q V x := by
    cases q with
    | zero => exact A.unit_right 0 V x
    | succ q =>
      letI := degreeZeroSection_subsingleton (K.X 0) (q + 1) (by omega) V
      exact Subsingleton.elim _ _
  assoc q t u V x y z := by
    by_cases h : q + (t + u) = 0
    · obtain ⟨rfl, ht⟩ := Nat.add_eq_zero_iff.mp h
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp ht
      exact A.assoc 0 0 0 V x y z
    · letI := degreeZeroSection_subsingleton (K.X 0) (q + (t + u)) h V
      exact Subsingleton.elim _ _

end ConcentratedSectionProducts

section IntrinsicHodgeProducts
variable {R : Type} [CommRing R] {X : Scheme}
  (p : X ⟶ Spec (CommRingCat.of R))

/-- The exterior product of forms, viewed as a pairing of concentrated sheaf complexes. -/
def hodgeSectionPairing (q t : Nat) :
    SectionPairing
      (degreeZero ((baseLinear p).obj (omega p q)))
      (degreeZero ((baseLinear p).obj (omega p t)))
      (degreeZero ((baseLinear p).obj (omega p (q + t)))) :=
  degreeZeroSectionPairing ((deRhamSectionDGA p).pairing q t)

@[simp] theorem hodgeSectionPairing_zero (q t : Nat) :
    (hodgeSectionPairing p q t).pairing 0 0 =
      (deRhamSectionDGA p).pairing q t := rfl

/-- Hodge products use the exterior section pairing and the Godement cup construction. -/
def hodgeCup (q t a b : Nat) :
    HodgeH p q a →ₗ[R] HodgeH p t b →ₗ[R] HodgeH p (q + t) (a + b) :=
  hyperHCup (hodgeSectionPairing p q t) a b

/-- The degree-zero exterior algebra supplies the intrinsic Hodge unit. -/
def hodgeSectionDGA :
    SectionDGA (degreeZero ((baseLinear p).obj (omega p 0))) :=
  degreeZeroSectionDGA (deRhamSectionDGA p)

def hodgeUnit : HodgeH p 0 0 := hyperHUnit (hodgeSectionDGA p)

end IntrinsicHodgeProducts

section ProjectiveHodgeCechProducts
variable (R : Type) [CommRing R] (n : Nat)

def projectiveCechHodgeComparison (q a : Nat) :
    (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a ≅
      HodgeH (toBase R n) q a :=
  cechComparison (projectiveOrderedCover R n)
    (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
    (projectiveRow_acyclic R n q) a

theorem projectiveCechHodgeComparison_cup (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).homology b) :
    (projectiveCechHodgeComparison R n (q + t) (a + b)).hom
      (cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b x y) =
    hodgeCup (toBase R n) q t a b
      ((projectiveCechHodgeComparison R n q a).hom x)
      ((projectiveCechHodgeComparison R n t b).hom y) :=
  cechComparison_cup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t)
    (projectiveRow_acyclic R n q) (projectiveRow_acyclic R n t)
    (projectiveRow_acyclic R n (q + t)) a b x y

theorem projectiveCechHodgeComparison_unit :
    (projectiveCechHodgeComparison R n 0 0).hom
      (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      hodgeUnit (toBase R n) :=
  cechComparison_unit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))
    (projectiveRow_acyclic R n 0)

/-- The ordered Cech wedge is transported through the already constructed row isomorphisms. -/
def projectiveHodgeRowCup (q t a b : Nat) :
    (ambientStandardCechComplex R n q).homology a →ₗ[R]
      (ambientStandardCechComplex R n t).homology b →ₗ[R]
        (ambientStandardCechComplex R n (q + t)).homology (a + b) :=
  ((cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b).compl₁₂
    (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n q) a).hom.hom
    (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n t) b).hom.hom).compr₂
      (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).inv.hom

def projectiveHodgeRowUnit : (ambientStandardCechComplex R n 0).homology 0 :=
  (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).inv
    (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n)))

theorem projectiveHodgeComparison_cup (q t a b : Nat)
    (x : (ambientStandardCechComplex R n q).homology a)
    (y : (ambientStandardCechComplex R n t).homology b) :
    (projectiveHodgeComparison R n (q + t) (a + b)).hom (projectiveHodgeRowCup R n q t a b x y) =
      hodgeCup (toBase R n) q t a b
        ((projectiveHodgeComparison R n q a).hom x)
        ((projectiveHodgeComparison R n t b).hom y) := by
  change (projectiveCechHodgeComparison R n (q + t) (a + b)).hom
    ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).hom
      ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechHodgeComparison_cup R n q t a b _ _

theorem projectiveHodgeComparison_unit :
    (projectiveHodgeComparison R n 0 0).hom (projectiveHodgeRowUnit R n) =
      hodgeUnit (toBase R n) := by
  change (projectiveCechHodgeComparison R n 0 0).hom
    ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).hom
      ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechHodgeComparison_unit R n

end ProjectiveHodgeCechProducts

section HodgeCoefficientCochainProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

private theorem coefficientConcentratedCech_inject
    {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
    {T W : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover T I) (g : W ⟶ T) (V : FinOpenCover W I)
    (hV : ProjectiveCoefficientCech.pullbackCover U g = V)
    {M : RSheaf k T} {N : RSheaf l W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat k) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat) :
    cechInject U (degreeZero M) a 0 a (Nat.add_zero a) ≫
        (ProjectiveCoefficientCech.coefficientComplexTo rho U g V hV
          (coefficientDegreeZeroComplex rho g alpha)).f a =
      ProjectiveCoefficientCech.coefficientTermTo rho U g V hV alpha a ≫
        (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero N) a 0 a (Nat.add_zero a)) := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_inject rho U g V hV
    (coefficientDegreeZeroComplex rho g alpha) a 0 a (Nat.add_zero a)
  rw [coefficientDegreeZeroComplex_f_zero] at h
  exact h

theorem projectiveGeometricCoefficientHodgeCechComplex_inject (q a : Nat)
    (x : OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) :
    (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a
      (cechInject (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
        a 0 a (by simp) x) =
    cechInject (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      a 0 a (by simp) (projectiveGeometricCoefficientRow R S n q a x) := by
  have hApply
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l))
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (q a : Nat) (ha : a + 0 = a)
      (F : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (G : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (h : cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a ha ≫ F.f a =
        G ≫ (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
            a 0 a ha))
      (x : OrderedSections.cochains U ((baseLinear pY).obj (omega pY q)) a) :
      F.f a (cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
        a 0 a ha x) =
      cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
        a 0 a ha (G x) := by
    as_aux_lemma =>
      exact ConcreteCategory.congr_hom h x
  exact hApply (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveOrderedCover R n) (projectiveOrderedCover S n) q a (by simp)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientRow R S n q a)
    (projectiveCoefficientHodge_inject R S n q a) x


private theorem degreeZeroCech_inject_surjective
    {k : Type} [CommRing k] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover T I) (M : RSheaf k T) (a : Nat) :
    Function.Surjective (cechInject U (degreeZero M) a 0 a (by simp)) := by
  intro x
  refine ⟨projectiveRowOrdinaryProjection U M a x, ?_⟩
  exact ConcreteCategory.congr_hom (projectiveRowOrdinaryProjection_inclusion U M a) x

private theorem coefficientDegreeZeroCechPairing_inject
    {k : Type} [CommRing k] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)
    {M N P : RSheaf k T} (mu : SectionBilinear M N P)
    (a b : Nat) (x : coverTerm U M a) (y : coverTerm U N b) :
    cechPairing U (degreeZeroSectionPairing mu) a b
      (cechInject U (degreeZero M) a 0 a (Nat.add_zero a) x)
      (cechInject U (degreeZero N) b 0 b (Nat.add_zero b) y) =
    cechInject U (degreeZero P) (a + b) 0 (a + b) (Nat.add_zero (a + b))
      (CechProducts.orderedPairing U mu a b x y) := by
  have h := cechPairing_inject U (degreeZeroSectionPairing mu)
    a b a 0 b 0 (Nat.add_zero a) (Nat.add_zero b) x y
  have hzero : cechBidegreePairing U (degreeZeroSectionPairing mu) a 0 b 0 x y =
      CechProducts.orderedPairing U mu a b x y := by
    change (-1 : k) ^ (0 * b) • CechProducts.orderedPairing U mu a b x y = _
    rw [Nat.zero_mul, pow_zero, one_smul]
  exact h.trans (congrArg (fun z : coverTerm U P (a + b) =>
    cechInject U (degreeZero P) (a + b) 0 (a + b) (Nat.add_zero (a + b)) z) hzero)

private theorem hodgeCechPairing_inject
    {k : Type} [CommRing k] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of k))
    {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover (TopCat.of X) I)
    (q t a b : Nat)
    (x : coverTerm U ((baseLinear p).obj (omega p q)) a)
    (y : coverTerm U ((baseLinear p).obj (omega p t)) b) :
    cechPairing U (hodgeSectionPairing p q t) a b
      (cechInject U (degreeZero ((baseLinear p).obj (omega p q))) a 0 a (by simp) x)
      (cechInject U (degreeZero ((baseLinear p).obj (omega p t))) b 0 b (by simp) y) =
    cechInject U (degreeZero ((baseLinear p).obj (omega p (q + t))))
      (a + b) 0 (a + b) (by simp)
      (CechProducts.orderedPairing U ((deRhamSectionDGA p).pairing q t) a b x y) := by
  exact coefficientDegreeZeroCechPairing_inject U
    ((deRhamSectionDGA p).pairing q t) a b x y


theorem projectiveGeometricCoefficientHodgeCechComplex_pairing (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).X a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).X b) :
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t)).f (a + b)
      (cechPairing (projectiveOrderedCover R n)
        (hodgeSectionPairing (toBase R n) q t) a b x y) =
    cechPairing (projectiveOrderedCover S n) (hodgeSectionPairing (toBase S n) q t) a b
      ((projectiveGeometricCoefficientHodgeCechComplex R S n q).f a x)
      ((projectiveGeometricCoefficientHodgeCechComplex R S n t).f b y) := by
  have hScheme
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l))
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (q t a b : Nat)
      (ha : a + 0 = a) (hb : b + 0 = b) (hab : (a + b) + 0 = a + b)
      (Fq : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (Ft : cech U (degreeZero ((baseLinear pY).obj (omega pY t))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX t)))))
      (Fqt : cech U (degreeZero ((baseLinear pY).obj (omega pY (q + t)))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))))
      (Gq : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (Gt : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY t)) b) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX t)) b)))
      (Gqt : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY (q + t))) (a + b)) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX (q + t))) (a + b))))
      (hq : ∀ u : OrderedSections.cochains U ((baseLinear pY).obj (omega pY q)) a,
        Fq.f a (cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a ha u) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
          a 0 a ha (Gq u))
      (ht : ∀ v : OrderedSections.cochains U ((baseLinear pY).obj (omega pY t)) b,
        Ft.f b (cechInject U (degreeZero ((baseLinear pY).obj (omega pY t)))
          b 0 b hb v) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX t)))
          b 0 b hb (Gt v))
      (hqt : ∀ z : OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY (q + t))) (a + b),
        Fqt.f (a + b) (cechInject U
          (degreeZero ((baseLinear pY).obj (omega pY (q + t))))
          (a + b) 0 (a + b) hab z) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))
          (a + b) 0 (a + b) hab (Gqt z))
      (hrow : ∀ (u : doubleTerm U (deRham pY) a q)
          (v : doubleTerm U (deRham pY) b t),
        Gqt (CechProducts.orderedPairing U ((deRhamSectionDGA pY).pairing q t)
          a b u v) =
        CechProducts.orderedPairing V ((deRhamSectionDGA pX).pairing q t)
          a b (Gq u) (Gt v))
      (x : (cech U (degreeZero ((baseLinear pY).obj (omega pY q)))).X a)
      (y : (cech U (degreeZero ((baseLinear pY).obj (omega pY t)))).X b) :
      Fqt.f (a + b) (cechPairing U (hodgeSectionPairing pY q t) a b x y) =
      cechPairing V (hodgeSectionPairing pX q t) a b (Fq.f a x) (Ft.f b y) := by
    as_aux_lemma =>
      obtain ⟨x', rfl⟩ := degreeZeroCech_inject_surjective U
        ((baseLinear pY).obj (omega pY q)) a x
      obtain ⟨y', rfl⟩ := degreeZeroCech_inject_surjective U
        ((baseLinear pY).obj (omega pY t)) b y
      rw [hodgeCechPairing_inject, hqt, hq, ht, hodgeCechPairing_inject]
      exact congrArg
        (cechInject V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))
          (a + b) 0 (a + b) hab) (hrow x' y')
  exact hScheme (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveOrderedCover R n) (projectiveOrderedCover S n) q t a b
    (by simp) (by simp)
    (by
      refine (?_ : ∀ i : Nat, i + 0 = i) (a + b)
      intro i
      simp)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n t)
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t))
    (projectiveGeometricCoefficientRow R S n q a)
    (projectiveGeometricCoefficientRow R S n t b)
    (projectiveGeometricCoefficientRow R S n (q + t) (a + b))
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n q a)
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n t b)
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n (q + t) (a + b))
    (fun u v => projectiveGeometricCoefficientRow_orderedPairing R S n a q b t u v)
    x y

theorem projectiveGeometricCoefficientHodgeCechComplex_unit :
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0).f 0
      (cechUnitCochain (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      cechUnitCochain (projectiveOrderedCover S n) (hodgeSectionDGA (toBase S n)) := by
  apply coefficientCechUnit
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0)
    (projectiveGeometricCoefficientRow R S n 0 0)
    (hodgeSectionDGA (toBase R n)) (hodgeSectionDGA (toBase S n))
    (projectiveCoefficientHodge_inject R S n 0 0)
  funext J
  exact (projectiveGeometricCoefficientRow_apply R S n 0 0 _ J).trans
    (projectiveCoefficientOrderedSectionMap_unit R S n J.val)


end HodgeCoefficientCochainProducts

section CoefficientHomologyThreeComplexProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientHomologyMap_pairing
    {C₁ C₂ C₃ : CochainComplex (ModuleCat R) Nat}
    {D₁ D₂ D₃ : CochainComplex (ModuleCat S) Nat}
    (F₁ : C₁ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₁)
    (F₂ : C₂ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₂)
    (F₃ : C₃ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₃)
    (mu : CechProducts.GradedPairing C₁ C₂ C₃)
    (nu : CechProducts.GradedPairing D₁ D₂ D₃)
    (hmu : ∀ a b (x : C₁.X a) (y : C₂.X b),
      F₃.f (a + b) (mu.app a b x y) = nu.app a b (F₁.f a x) (F₂.f b y))
    (a b : Nat) (x : C₁.homology a) (y : C₂.homology b) :
    coefficientHomologyMap R S F₃ (a + b) (CechProducts.gradedCup mu a b x y) =
      CechProducts.gradedCup nu a b
        (coefficientHomologyMap R S F₁ a x) (coefficientHomologyMap R S F₂ b y) := by
  obtain ⟨z, rfl⟩ := CechProducts.cochainClass_surjective C₁ a x
  obtain ⟨w, rfl⟩ := CechProducts.cochainClass_surjective C₂ b y
  rw [CechProducts.gradedCup_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    CechProducts.gradedCup_cochainClass]
  apply congrArg (cochainClass D₃ (a + b))
  exact Subtype.ext (hmu a b z.val w.val)

private theorem coefficientCechHomology_pairing
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K₁ K₂ K₃ : RSheafComplex R T} {L₁ L₂ L₃ : RSheafComplex S W}
    (F₁ : cech U K₁ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₁))
    (F₂ : cech U K₂ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₂))
    (F₃ : cech U K₃ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₃))
    (mu : SectionPairing K₁ K₂ K₃) (nu : SectionPairing L₁ L₂ L₃)
    (hmu : ∀ a b (x : (cech U K₁).X a) (y : (cech U K₂).X b),
      F₃.f (a + b) (cechPairing U mu a b x y) =
        cechPairing V nu a b (F₁.f a x) (F₂.f b y))
    (a b : Nat) (x : (cech U K₁).homology a) (y : (cech U K₂).homology b) :
    coefficientHomologyMap R S F₃ (a + b) (cechCup U mu a b x y) =
      cechCup V nu a b (coefficientHomologyMap R S F₁ a x)
        (coefficientHomologyMap R S F₂ b y) := by
  exact coefficientHomologyMap_pairing R S F₁ F₂ F₃
    (cechGradedPairing U mu) (cechGradedPairing V nu) hmu a b x y

end CoefficientHomologyThreeComplexProducts

section HodgeCoefficientProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

abbrev projectiveHodgeCoefficientHom (q a : Nat) :=
  geometricHodgeCoefficientHom (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) q a

private abbrev coefficientCechHodgeHom (q a : Nat) :=
  coefficientHomologyMap R S (projectiveGeometricCoefficientHodgeCechComplex R S n q) a

private theorem coefficientCechHodgeHom_comparison (q a : Nat) :
    coefficientCechHodgeHom R S n q a ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveCechHodgeComparison S n q a).hom =
      (projectiveCechHodgeComparison R n q a).hom ≫ projectiveHodgeCoefficientHom R S n q a := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (algebraMap R S) (projectiveOrderedCover R n)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q) a
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic S n q),
    CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic R n q)] at h
  simpa only [coefficientCechHodgeHom, coefficientHomologyMap,
    projectiveGeometricCoefficientHodgeCechComplex, projectiveCechHodgeComparison,
    projectiveHodgeCoefficientHom, geometricHodgeCoefficientHom,
    coefficientSheafHHom, ProjectiveCoefficientCech.coefficientHyperHHom,
    coefficientHodgeComplex, Category.assoc] using h

private theorem coefficientCechHodgeHom_comparison_apply (q a : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a) :
    (projectiveHodgeCoefficientHom R S n q a).hom
        ((projectiveCechHodgeComparison R n q a).hom x) =
      (projectiveCechHodgeComparison S n q a).hom
        ((coefficientCechHodgeHom R S n q a).hom x) := by
  exact coefficientRestriction_square_apply
    (projectiveCechHodgeComparison R n q a).hom
    (projectiveCechHodgeComparison S n q a).hom
    (coefficientCechHodgeHom R S n q a) (projectiveHodgeCoefficientHom R S n q a)
    (coefficientCechHodgeHom_comparison R S n q a).symm x

private theorem coefficientCechHodgeHom_cup (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).homology b) :
    coefficientCechHodgeHom R S n (q + t) (a + b)
      (cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b x y) =
    cechCup (projectiveOrderedCover S n) (hodgeSectionPairing (toBase S n) q t) a b
      (coefficientCechHodgeHom R S n q a x) (coefficientCechHodgeHom R S n t b y) :=
  coefficientCechHomology_pairing R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n t)
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t))
    (hodgeSectionPairing (toBase R n) q t)
    (hodgeSectionPairing (toBase S n) q t)
    (projectiveGeometricCoefficientHodgeCechComplex_pairing R S n q t) a b x y

private theorem coefficientCechHodgeHom_unit :
    coefficientCechHodgeHom R S n 0 0
      (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      cechHUnit (projectiveOrderedCover S n) (hodgeSectionDGA (toBase S n)) := by
  exact coefficientCechHomology_unit R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0)
    (hodgeSectionDGA (toBase R n)) (hodgeSectionDGA (toBase S n))
    (projectiveGeometricCoefficientHodgeCechComplex_unit R S n)


theorem projectiveHodgeCoefficientHom_cup (q t a b : Nat)
    (x : HodgeH (toBase R n) q a) (y : HodgeH (toBase R n) t b) :
    projectiveHodgeCoefficientHom R S n (q + t) (a + b)
      (hodgeCup (toBase R n) q t a b x y) =
    hodgeCup (toBase S n) q t a b
      (projectiveHodgeCoefficientHom R S n q a x)
      (projectiveHodgeCoefficientHom R S n t b y) := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveCechHodgeComparison R n q a) x
  obtain ⟨w, rfl⟩ := coefficientIso_hom_surjective (projectiveCechHodgeComparison R n t b) y
  have hR := projectiveCechHodgeComparison_cup R n q t a b z w
  have hC := coefficientCechHodgeHom_cup R S n q t a b z w
  have hS := projectiveCechHodgeComparison_cup S n q t a b
    ((coefficientCechHodgeHom R S n q a).hom z)
    ((coefficientCechHodgeHom R S n t b).hom w)
  exact (congrArg (fun u =>
    (projectiveHodgeCoefficientHom R S n (q + t) (a + b)).hom u) hR.symm).trans
    ((coefficientCechHodgeHom_comparison_apply R S n (q + t) (a + b) _).trans
      ((congrArg (projectiveCechHodgeComparison S n (q + t) (a + b)).hom hC).trans
        (hS.trans (congrArg₂
          (fun (u : HodgeH (toBase S n) q a) (v : HodgeH (toBase S n) t b) =>
            hodgeCup (toBase S n) q t a b u v)
          (coefficientCechHodgeHom_comparison_apply R S n q a z).symm
          (coefficientCechHodgeHom_comparison_apply R S n t b w).symm))))

theorem projectiveHodgeCoefficientHom_unit :
    projectiveHodgeCoefficientHom R S n 0 0 (hodgeUnit (toBase R n)) =
      hodgeUnit (toBase S n) := by
  exact (congrArg (fun u => (projectiveHodgeCoefficientHom R S n 0 0).hom u)
    (projectiveCechHodgeComparison_unit R n).symm).trans
    ((coefficientCechHodgeHom_comparison_apply R S n 0 0 _).trans
      ((congrArg (projectiveCechHodgeComparison S n 0 0).hom
        (coefficientCechHodgeHom_unit R S n)).trans
        (projectiveCechHodgeComparison_unit S n)))

theorem betaH_geom_tmul (q a : Nat) (s : S) (x : HodgeH (toBase R n) q a) :
    betaH_geom R S n q a (s ⊗ₜ[R,algebraMap R S] x) =
      s • projectiveHodgeCoefficientHom R S n q a x := by
  have h1 : (betaH_geom R S n q a).hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      (projectiveHodgeCoefficientHom R S n q a).hom x := by
    exact coefficientAdjunction_one (betaH_geom R S n q a)
      (projectiveHodgeCoefficientHom R S n q a)
      (geometricHodgeCoefficientTensor_adjunction (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) q a) x
  exact (coefficientExtend_tmul (betaH_geom R S n q a) s x).trans
    (congrArg (fun z : HodgeH (toBase S n) q a => s • z) h1)

theorem betaH_geom_cup (q t a b : Nat) (s u : S)
    (x : HodgeH (toBase R n) q a) (y : HodgeH (toBase R n) t b) :
    betaH_geom R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R,algebraMap R S] hodgeCup (toBase R n) q t a b x y) =
    hodgeCup (toBase S n) q t a b
      (betaH_geom R S n q a (s ⊗ₜ[R,algebraMap R S] x))
      (betaH_geom R S n t b (u ⊗ₜ[R,algebraMap R S] y)) := by
  exact (betaH_geom_tmul R S n (q + t) (a + b) (s * u)
    (hodgeCup (toBase R n) q t a b x y)).trans
    ((congrArg (fun z : HodgeH (toBase S n) (q + t) (a + b) => (s * u) • z)
      (projectiveHodgeCoefficientHom_cup R S n q t a b x y)).trans
      ((coefficientBilinear_smul (hodgeCup (toBase S n) q t a b) s u _ _).trans
        (congrArg₂
          (fun (u : HodgeH (toBase S n) q a) (v : HodgeH (toBase S n) t b) =>
            hodgeCup (toBase S n) q t a b u v)
          (betaH_geom_tmul R S n q a s x).symm
          (betaH_geom_tmul R S n t b u y).symm)))

theorem betaH_geom_unit :
    betaH_geom R S n 0 0 ((1 : S) ⊗ₜ[R,algebraMap R S] hodgeUnit (toBase R n)) =
      hodgeUnit (toBase S n) := by
  exact (betaH_geom_tmul R S n 0 0 1 (hodgeUnit (toBase R n))).trans
    ((one_smul S _).trans (projectiveHodgeCoefficientHom_unit R S n))

theorem betaH_alg_cup (q t a b : Nat) (s u : S)
    (x : (ambientStandardCechComplex R n q).homology a)
    (y : (ambientStandardCechComplex R n t).homology b) :
    betaH_alg R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R,algebraMap R S] projectiveHodgeRowCup R n q t a b x y) =
    projectiveHodgeRowCup S n q t a b
      (betaH_alg R S n q a (s ⊗ₜ[R,algebraMap R S] x))
      (betaH_alg R S n t b (u ⊗ₜ[R,algebraMap R S] y)) := by
  apply (projectiveHodgeComparison S n (q + t) (a + b)).toLinearEquiv.injective
  change (projectiveHodgeComparison S n (q + t) (a + b)).hom _ =
    (projectiveHodgeComparison S n (q + t) (a + b)).hom _
  rw [← betaH_geom_comparison_tmul, projectiveHodgeComparison_cup,
    projectiveHodgeComparison_cup, betaH_geom_cup,
    betaH_geom_comparison_tmul, betaH_geom_comparison_tmul]

theorem betaH_alg_unit :
    betaH_alg R S n 0 0 ((1 : S) ⊗ₜ[R,algebraMap R S] projectiveHodgeRowUnit R n) =
      projectiveHodgeRowUnit S n := by
  apply (projectiveHodgeComparison S n 0 0).toLinearEquiv.injective
  change (projectiveHodgeComparison S n 0 0).hom _ =
    (projectiveHodgeComparison S n 0 0).hom _
  rw [← betaH_geom_comparison_tmul, projectiveHodgeComparison_unit,
    projectiveHodgeComparison_unit, betaH_geom_unit]

end HodgeCoefficientProducts
end Projective.GeometricCohomology
end

/-!
## Arbitrary coefficient extension for projective cohomology

The integral standard complexes have torsion-free terms and cohomology.  Thus
all coefficient extensions out of the integers preserve their homology.  The
coherent coefficient maps and tensor associativity then imply the same result
for an arbitrary homomorphism of commutative coefficient rings.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

private theorem projectiveIntegralDeRhamCoefficient_isIso
    (S : Type) [CommRing S] (n m : Nat) : IsIso (betaDR_alg ℤ S n m) := by
  letI := ProjectiveIntegralHomologyBaseChange.preservesLeftHomology S
    (ambientStandardCechTotalComplex ℤ n 0)
    (projectiveIntegralCechTotal_term_torsionFree n 0)
    (projectiveIntegralCechTotal_homology_torsionFree n) m
  exact ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology
    (algebraMap ℤ S) (ambientStandardCechTotalComplex ℤ n 0)
    (ambientStandardCechTotalComplex S n 0) (projectiveTotalCoefficientIso ℤ S n) m

private theorem projectiveIntegralHodgeCoefficient_isIso
    (S : Type) [CommRing S] (n q a : Nat) : IsIso (betaH_alg ℤ S n q a) := by
  letI := ProjectiveIntegralHomologyBaseChange.preservesLeftHomology S
    (ambientStandardCechComplex ℤ n q)
    (projectiveIntegralCech_term_torsionFree n q)
    (projectiveIntegralCech_homology_torsionFree n q) a
  exact ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology
    (algebraMap ℤ S) (ambientStandardCechComplex ℤ n q)
    (ambientStandardCechComplex S n q) (projectiveCechCoefficientIso ℤ S n q) a

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

instance betaDR_alg_isIso (m : Nat) : IsIso (betaDR_alg R S n m) := by
  letI := projectiveIntegralDeRhamCoefficient_isIso R n m
  letI := projectiveIntegralDeRhamCoefficient_isIso S n m
  apply ProjectiveCoefficientTransitivity.isIso_of_composite
    (algebraMap ℤ R) (algebraMap R S) (algebraMap ℤ S)
    (RingHom.ext_int _ _) ((ambientStandardCechTotalComplex ℤ n 0).homology m)
    ((ambientStandardCechTotalComplex R n 0).homology m)
    ((ambientStandardCechTotalComplex S n 0).homology m)
    (betaDR_alg ℤ R n m) (betaDR_alg R S n m) (betaDR_alg ℤ S n m)
  intro x
  rw [betaDR_alg_one, betaDR_alg_one, betaDR_alg_one]
  exact projectiveTotalCoefficientHomology_composition ℤ R S n m x

instance betaH_alg_isIso (q a : Nat) : IsIso (betaH_alg R S n q a) := by
  letI := projectiveIntegralHodgeCoefficient_isIso R n q a
  letI := projectiveIntegralHodgeCoefficient_isIso S n q a
  apply ProjectiveCoefficientTransitivity.isIso_of_composite
    (algebraMap ℤ R) (algebraMap R S) (algebraMap ℤ S)
    (RingHom.ext_int _ _) ((ambientStandardCechComplex ℤ n q).homology a)
    ((ambientStandardCechComplex R n q).homology a)
    ((ambientStandardCechComplex S n q).homology a)
    (betaH_alg ℤ R n q a) (betaH_alg R S n q a) (betaH_alg ℤ S n q a)
  intro x
  rw [betaH_alg_one, betaH_alg_one, betaH_alg_one]
  exact projectiveCechCoefficientHomology_composition ℤ R S n q a x

instance betaDR_geom_isIso (m : Nat) : IsIso (betaDR_geom R S n m) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveDeRhamComparison R n m)
  have he : betaDR_geom R S n m = e.inv ≫ betaDR_alg R S n m ≫
      (projectiveDeRhamComparison S n m).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveDeRhamCoefficient_square R S n m).symm
  rw [he]
  infer_instance

instance betaH_geom_isIso (q a : Nat) : IsIso (betaH_geom R S n q a) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveHodgeComparison R n q a)
  have he : betaH_geom R S n q a = e.inv ≫ betaH_alg R S n q a ≫
      (projectiveHodgeComparison S n q a).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveHodgeCoefficient_square R S n q a).symm
  rw [he]
  infer_instance

end Projective.GeometricCohomology
end
