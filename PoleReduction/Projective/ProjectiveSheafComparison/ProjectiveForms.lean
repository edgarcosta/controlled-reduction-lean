import PoleReduction.Projective.ProjectiveCoefficientTransitivity
import PoleReduction.Projective.ProjectiveIntegralHomologyBaseChange
import PoleReduction.Projective.ProjectiveIntegralCechTorsionFree
import PoleReduction.Projective.ProjectiveSheafComparisonEquivalenceLaws
import PoleReduction.Projective.ProjectiveUniversalCoefficientHomology
import PoleReduction.Projective.TensorAmbientStandardCechInclusion
import PoleReduction.Projective.AmbientStandardCechInclusion
import PoleReduction.Projective.ProjectiveIntersectionSchemes
import PoleReduction.Projective.ProjectiveHodgeRows
import PoleReduction.Projective.ProjectiveTotalCohomology
import PoleReduction.Projective.IntegralStandardCechTotalComplex
import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafCechComparison
import PoleReduction.DifferentialForms.SheafCech.RowExactness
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

theorem projectiveTopAlgebraMap (a : A) :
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

theorem projectiveChartSections_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    omegaChartSections (toBase R n) (projectiveAffineInclusion R n J)
      (projectiveAffineInclusion_toBase R n J) q
      ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))).op)
            s) =
    formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
      (standardIntersectionMap R n h) q (omegaChartSections (toBase R n)
        (projectiveAffineInclusion R n I) (projectiveAffineInclusion_toBase R n I) q s) := by
  have result :=
    omegaChartSections_natural R _ _ (toBase R n)
      (projectiveAffineInclusion R n I) (projectiveAffineInclusion R n J)
      (projectiveAffineInclusion_toBase R n I) (projectiveAffineInclusion_toBase R n J)
      (standardIntersectionMap R n h) (projectiveAffineInclusion_restrict R n h) q s
  exact result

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

theorem projectiveChartSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
            (homOfLE
                (omegaChartRange_le (projectiveAffineInclusion R n I)
                  (projectiveAffineInclusion R n J)
                  (Spec.map (CommRingCat.ofHom (standardIntersectionMap R n h).toRingHom))
                  (projectiveAffineInclusion_restrict R n h))).op)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) q).symm
          w) =
      (omegaChartSections (toBase R n) (projectiveAffineInclusion R n J)
        (projectiveAffineInclusion_toBase R n J) q).symm
        ((formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n
          J.val) (standardIntersectionMap R n h)
            q)
          w) :=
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

/-- The ordered row as the total of a sheaf concentrated in degree zero. -/
abbrev projectiveRowOrdinaryTotalIso {R : Type} [CommRing R] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I) (M : RSheaf R T) :
    OrderedSections.complex U M ≅ cech U (degreeZero M) :=
  OrderedSections.rowTotalIso U M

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

theorem projectiveOrderedTransport_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (s : OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    projectiveOrderedTransport R n J q
        (OrderedSections.restrict (projectiveOrderedCover R n)
          ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) h s) =
      (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))).op)
        (projectiveOrderedTransport R n I q s) := by
  have result :=
    projectiveSectionTransportRestriction R
      (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj)
      ((projectiveAffineInclusion_range R n I).trans
        (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm)
      ((projectiveAffineInclusion_range R n J).trans
        (Finset.inf_eq_iInf J.val (projectiveCover R n)).symm)
      (omegaChartRange_le (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h))
      (OrderedSections.inter_le (projectiveOrderedCover R n) h) s
  exact result

theorem projectiveSectionTransportInverseRestriction {T : TopCat.{0}}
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

theorem projectiveOrderedSections_inv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
            (homOfLE (OrderedSections.inter_le (projectiveOrderedCover R n) h)).op)
        ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.mapIso
                (eqToIso
                    (Eq.trans (projectiveAffineInclusion_range R n I)
                      (Eq.symm (Finset.inf_eq_iInf (I.val) (projectiveCover R
                        n))))).op).toLinearEquiv.symm
          ((projectiveChartSections R n I q).symm w)) =
      (projectiveOrderedTransport R n J q).symm
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n J)
          (projectiveAffineInclusion_toBase R n J) q).symm
          ((formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n
            J.val)
              (standardIntersectionMap R n h) q)
            w)) :=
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
          projectiveOrderedCover, ModuleCat.Hom.hom] using
            projectiveOrderedSections_inv_restrict R n h q w) a) x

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
    OrderedSections.rowTotalIso (projectiveOrderedCover R n)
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



theorem projectiveIntrinsicHZero {T : TopCat.{0}} (M : RSheaf R T)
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
      simpa only [ite_eq_left h] using B
    exact (B'.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)).toModuleIso
  · let B' : Module.Basis (Fin 0) R ((ambientStandardCechComplex R n b).homology a) := by
      simpa only [ite_eq_right h] using B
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
private theorem affineChartInverseDifferential (A : Type) [CommRing A] [Algebra R A]
    {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (w : Forms R A q) :
    (omegaDifferential pX q).hom.app (op i.opensRange)
        ((omegaChartSections pX i hi q).toModuleIso.inv w) =
      (omegaChartSections pX i hi (q + 1)).toModuleIso.inv
        (ModuleCat.ofHom (generalExteriorDerivative R A q) w) := by
  have result :=
    projectiveInverseConjugate R (omegaChartSections pX i hi q).toModuleIso
      (omegaChartSections pX i hi (q + 1)).toModuleIso
      ((omegaDifferential pX q).hom.app (op i.opensRange))
      (ModuleCat.ofHom (generalExteriorDerivative R A q))
      (omegaDifferential_affine_map pX i hi q) w
  exact result

theorem projectiveChartSections_inv_generalDifferential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (omegaDifferential (toBase R n) q).hom.app (op (projectiveAffineInclusion R n I).opensRange)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) q).toModuleIso.inv w) =
      (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + 1)).toModuleIso.inv
        (ModuleCat.ofHom (generalExteriorDerivative R (StandardIntersectionRing R n I.val) q)
          w) := by
  have result :=
    affineChartInverseDifferential R _ (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q w
  exact result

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

theorem projectiveChartSections_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange)
    (y : SecR (toBase R n) (omega (toBase R n) t)
      (projectiveAffineInclusion R n I).opensRange) :
    omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + t)
        (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
          (op (projectiveAffineInclusion R n I).opensRange) x y) =
      GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j)
        (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) q x)
        (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) t y) := by
  have result :=
    omegaChartSections_wedge (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q t x y
  exact result

theorem projectiveChartSections_inv_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :
    (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + t)).symm
        (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j)
          x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (projectiveAffineInclusion R n I).opensRange)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) q).symm x)
        ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) t).symm y) := by
  have result :=
    omegaChartSections_symm_wedge (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q t x y
  exact result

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
  simp [projectiveAlgebraicInject, show a ≠ s by omega]; rfl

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
  rw [dite_eq_left ha, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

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

private theorem projectiveOrderedSections_inv_differential (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ((omegaDifferential (toBase R n) q).hom.app (op ((I.val).inf (projectiveCover R n))))
        ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.mapIso
                (eqToIso
                    (Eq.trans (projectiveAffineInclusion_range R n I)
                      (Eq.symm (Finset.inf_eq_iInf (I.val) (projectiveCover R
                        n))))).op).toLinearEquiv.symm
          ((projectiveChartSections R n I q).symm w)) =
      (projectiveOrderedTransport R n I (q + 1)).symm
        ((projectiveChartSections R n I (q + 1)).symm
          ((exteriorDerivative R (StandardIntersectionRing R n I.val)
            (standardIntersectionPolynomial R n I) q) w)) :=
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
      simpa only [ite_eq_left h] using B
    exact (B'.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)).toModuleIso
  · let B' : Module.Basis (Fin 0) R ((ambientStandardCechTotalComplex R n 0).homology m) := by
      simpa only [ite_eq_right h] using B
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
  ((cechCup (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n)).toSectionPairing a
    b).compl₁₂ (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) a).hom.hom
      (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) b).hom.hom).compr₂
        (HomologicalComplex.homologyMapIso (projectiveDeRhamCechIso R n) (a + b)).inv.hom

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

end Projective.GeometricCohomology
