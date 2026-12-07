import PoleReduction.Projective.ProjectiveIntersectionSchemes
import PoleReduction.Projective.ProjectiveHodgeRows
import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafCechComparison
import PoleReduction.DifferentialForms.SheafDeRhamPullback

/-!
# Projective forms and geometric Cech sections

Universal differentials identify forms on each standard intersection with sections
of the relative differential sheaf. Restriction commutes with these identifications.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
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


end Projective.GeometricCohomology

