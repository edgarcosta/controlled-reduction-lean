import PoleReduction.Projective.StandardIntersectionPairRestriction
import PoleReduction.DifferentialForms.ComplementChartGeometry
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Schemes of finite projective chart intersections

The product basic open realizes each nonempty finite intersection of the projective charts.
Homogeneous localization identifies the chart maps and the maps into the hypersurface complement.
The identifications commute with coefficient homomorphisms, including flat extensions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.GeometricCohomology

open Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

def projectiveCover (i : Fin (n + 1)) : (space R n).Opens := chart R n i

theorem projectiveCover_iSup : (⨆ i, projectiveCover R n i) = ⊤ :=
  charts_cover R n

def projectiveIntersection (I : StandardIntersectionIndex n) : (space R n).Opens :=
  ⨅ i ∈ I.val, projectiveCover R n i

private theorem intersectionMonomial_basicOpen (I : Finset (Fin (n + 1))) :
    Proj.basicOpen (grading R n) (intersectionMonomial R n I) =
      ⨅ i ∈ I, projectiveCover R n i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intersectionMonomial]
  | @insert i I hi h =>
    rw [show intersectionMonomial R n (insert i I) =
      X i * intersectionMonomial R n I by simp [intersectionMonomial, hi],
      Proj.basicOpen_mul, h]
    exact (Finset.iInf_insert i I (projectiveCover R n)).symm

theorem projectiveIntersection_eq_basicOpen (I : StandardIntersectionIndex n) :
    projectiveIntersection R n I =
      Proj.basicOpen (grading R n) (intersectionMonomial R n I.val) :=
  (intersectionMonomial_basicOpen R n I.val).symm

theorem projectiveIntersection_le_chart (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    projectiveIntersection R n I ≤ chart R n i :=
  iInf_le_of_le i (iInf_le _ hi)

theorem projectiveIntersection_antitone {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    projectiveIntersection R n J ≤ projectiveIntersection R n I := by
  exact le_iInf fun i => le_iInf fun hi => projectiveIntersection_le_chart R n J i (hIJ hi)

def projectiveIntersectionIso (I : StandardIntersectionIndex n) :
    (projectiveIntersection R n I).toScheme ≅ Spec (.of (StandardIntersectionRing R n I.val)) :=
  (space R n).isoOfEq (projectiveIntersection_eq_basicOpen R n I) ≪≫
    Proj.basicOpenIsoSpec _ _ (intersectionMonomial_homogeneous R n I.val)
      (Finset.card_pos.mpr I.property)

@[reassoc]
theorem projectiveIntersectionIso_inv_ι (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso R n I).inv ≫ (projectiveIntersection R n I).ι =
      Proj.awayι (grading R n) (intersectionMonomial R n I.val)
        (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) := by
  simp [projectiveIntersectionIso, Scheme.isoOfEq_inv_ι, Proj.awayι]

@[reassoc]
theorem projectiveIntersectionIso_hom_awayι (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso R n I).hom ≫
        Proj.awayι (grading R n) (intersectionMonomial R n I.val)
          (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) =
      (projectiveIntersection R n I).ι := by
  rw [← projectiveIntersectionIso_inv_ι, Iso.hom_inv_id_assoc]

@[reassoc]
theorem chartToStandardIntersection_awayι (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    Spec.map (CommRingCat.ofHom (chartToStandardIntersection R n I.val i hi).toRingHom) ≫
        Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide) =
      Proj.awayι (grading R n) (intersectionMonomial R n I.val)
        (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) := by
  exact Proj.SpecMap_awayMap_awayι (grading R n) (isHomogeneous_X R i) (by decide)
    (intersectionMonomial_homogeneous R n (I.val.erase i))
    (intersectionMonomial_erase R n I.val i hi)

@[reassoc]
theorem projectiveIntersectionIso_chart (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    (projectiveIntersectionIso R n I).hom ≫
        Spec.map (CommRingCat.ofHom (chartToStandardIntersection R n I.val i hi).toRingHom) =
      (space R n).homOfLE (projectiveIntersection_le_chart R n I i hi) ≫
        (chartIso R n i).hom := by
  rw [← cancel_mono ((chartIso R n i).inv ≫ (chart R n i).ι)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
  change (projectiveIntersectionIso R n I).hom ≫
    (Spec.map (CommRingCat.ofHom (chartToStandardIntersection R n I.val i hi).toRingHom) ≫
      Proj.awayι _ _ _ _) = _
  rw [chartToStandardIntersection_awayι, ← projectiveIntersectionIso_inv_ι,
    Iso.hom_inv_id_assoc]

@[reassoc]
theorem standardIntersectionMap_awayι {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Spec.map (CommRingCat.ofHom (standardIntersectionMap R n hIJ).toRingHom) ≫
        Proj.awayι (grading R n) (intersectionMonomial R n I.val)
          (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) =
      Proj.awayι (grading R n) (intersectionMonomial R n J.val)
        (intersectionMonomial_homogeneous R n J.val) (Finset.card_pos.mpr J.property) := by
  exact Proj.SpecMap_awayMap_awayι (grading R n)
    (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property)
    (intersectionMonomial_homogeneous R n (J.val \ I.val))
    (intersectionMonomial_sdiff R n hIJ)

@[reassoc]
theorem projectiveIntersectionIso_restriction {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    (projectiveIntersectionIso R n J).hom ≫
        Spec.map (CommRingCat.ofHom (standardIntersectionMap R n hIJ).toRingHom) =
      (space R n).homOfLE (projectiveIntersection_antitone R n hIJ) ≫
        (projectiveIntersectionIso R n I).hom := by
  rw [← cancel_mono ((projectiveIntersectionIso R n I).inv ≫
    (projectiveIntersection R n I).ι)]
  simp only [Category.assoc, projectiveIntersectionIso_inv_ι,
    projectiveIntersectionIso_hom_awayι, Scheme.homOfLE_ι]
  rw [standardIntersectionMap_awayι, ← projectiveIntersectionIso_inv_ι,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveIntersectionIso_toBase (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso R n I).inv ≫ (projectiveIntersection R n I).ι ≫
        toBase R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))) := by
  rw [projectiveIntersectionIso_inv_ι_assoc, toBase, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  rfl

def projectiveComplementIntersection (f : Coordinates R n) (I : StandardIntersectionIndex n) :
    (space R n).Opens :=
  projectiveIntersection R n I ⊓ complementOpen R n f

theorem projectiveIntersection_preimage_complement {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    Proj.awayι (grading R n) (intersectionMonomial R n I.val)
        (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) ⁻¹ᵁ
      complementOpen R n f =
        PrimeSpectrum.basicOpen (standardIntersectionEquation R n f hf I) := by
  rw [← chartToStandardIntersection_awayι R n I I.anchor I.anchor_mem,
    Scheme.Hom.comp_preimage, chart_preimage_complement R n f hf hd I.anchor]
  exact PrimeSpectrum.comap_basicOpen _ _

def projectiveComplementIntersectionι {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    Spec (.of (StandardComplementIntersectionRing R n f hf I)) ⟶ space R n :=
  Spec.map (CommRingCat.ofHom (algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I))) ≫
    Proj.awayι (grading R n) (intersectionMonomial R n I.val)
      (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property)

set_option backward.isDefEq.respectTransparency false in
set_option maxSynthPendingDepth 8 in
instance projectiveComplementIntersectionι_isOpenImmersion {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d)
    (I : StandardIntersectionIndex n) :
    IsOpenImmersion (projectiveComplementIntersectionι R n f hf I) := by
  dsimp only [projectiveComplementIntersectionι]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem projectiveComplementIntersectionι_opensRange {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionι R n f hf I).opensRange =
      projectiveComplementIntersection R n f I := by
  have h : (Spec.map (CommRingCat.ofHom (algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)))).opensRange =
      PrimeSpectrum.basicOpen (standardIntersectionEquation R n f hf I) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  dsimp only [projectiveComplementIntersectionι]
  rw [Scheme.Hom.opensRange_comp, h,
    ← projectiveIntersection_preimage_complement R n f hf hd I,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Proj.opensRange_awayι,
    ← projectiveIntersection_eq_basicOpen]
  rfl

def projectiveComplementIntersectionIso {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersection R n f I).toScheme ≅
      Spec (.of (StandardComplementIntersectionRing R n f hf I)) :=
  IsOpenImmersion.isoOfRangeEq (projectiveComplementIntersection R n f I).ι
    (projectiveComplementIntersectionι R n f hf I) (by
      simpa only [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange,
        Scheme.Opens.opensRange_ι] using
        congrArg (fun U : (space R n).Opens => (U : Set (space R n)))
          (projectiveComplementIntersectionι_opensRange R n f hf hd I).symm)

@[reassoc]
theorem projectiveComplementIntersectionIso_hom_ι {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionIso R n f hf hd I).hom ≫
        projectiveComplementIntersectionι R n f hf I =
      (projectiveComplementIntersection R n f I).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

@[reassoc]
theorem projectiveComplementIntersectionIso_localization {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionIso R n f hf hd I).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) =
      (space R n).homOfLE (show projectiveComplementIntersection R n f I ≤
        projectiveIntersection R n I from inf_le_left) ≫ (projectiveIntersectionIso R n I).hom := by
  rw [← cancel_mono ((projectiveIntersectionIso R n I).inv ≫
    (projectiveIntersection R n I).ι)]
  simp only [Category.assoc, projectiveIntersectionIso_inv_ι,
    projectiveIntersectionIso_hom_awayι, Scheme.homOfLE_ι]
  exact projectiveComplementIntersectionIso_hom_ι R n f hf hd I

theorem projectiveComplementIntersection_antitone (f : Coordinates R n)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    projectiveComplementIntersection R n f J ≤ projectiveComplementIntersection R n f I :=
  inf_le_inf (projectiveIntersection_antitone R n hIJ) le_rfl

@[reassoc]
theorem standardComplementIntersectionMap_ι {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    Spec.map (CommRingCat.ofHom (standardComplementIntersectionMap R n f hf hIJ).toRingHom) ≫
        projectiveComplementIntersectionι R n f hf I =
      projectiveComplementIntersectionι R n f hf J := by
  have he : (standardComplementIntersectionMap R n f hf hIJ).toRingHom.comp
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)) =
      (algebraMap (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)).comp
          (standardIntersectionMap R n hIJ).toRingHom := by
    ext a
    exact standardComplementIntersectionMap_map R n f hf hIJ a
  simp only [projectiveComplementIntersectionι, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, he]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, standardIntersectionMap_awayι]

@[reassoc]
theorem projectiveComplementIntersectionIso_restriction {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    (projectiveComplementIntersectionIso R n f hf hd J).hom ≫
        Spec.map (CommRingCat.ofHom (standardComplementIntersectionMap R n f hf hIJ).toRingHom) =
      (space R n).homOfLE (projectiveComplementIntersection_antitone R n f hIJ) ≫
        (projectiveComplementIntersectionIso R n f hf hd I).hom := by
  rw [← cancel_mono (projectiveComplementIntersectionι R n f hf I)]
  simp only [Category.assoc, projectiveComplementIntersectionIso_hom_ι,
    Scheme.homOfLE_ι, standardComplementIntersectionMap_ι]

@[reassoc]
theorem complementChartToStandardIntersection_ι {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    Spec.map (CommRingCat.ofHom
          (complementChartToStandardIntersection R n f hf I i hi).toRingHom) ≫
        complementChartι R n f hf i = projectiveComplementIntersectionι R n f hf I := by
  have he : (complementChartToStandardIntersection R n f hf I i hi).toRingHom.comp
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)) =
      (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)).comp
          (chartToStandardIntersection R n I.val i hi).toRingHom := by
    ext a
    exact complementChartToStandardIntersection_map R n f hf I i hi a
  simp only [complementChartι, projectiveComplementIntersectionι, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    chartToStandardIntersection_awayι]

@[reassoc]
theorem projectiveComplementIntersectionIso_chart {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    (projectiveComplementIntersectionIso R n f hf hd I).hom ≫
        Spec.map (CommRingCat.ofHom
          (complementChartToStandardIntersection R n f hf I i hi).toRingHom) ≫
        complementChartMap R n f hf hd i =
      (space R n).homOfLE (show projectiveComplementIntersection R n f I ≤
        complementOpen R n f from inf_le_right) := by
  rw [← cancel_mono (complementOpen R n f).ι]
  simp only [Category.assoc, complementChartMap_ι, complementChartToStandardIntersection_ι,
    projectiveComplementIntersectionIso_hom_ι, Scheme.homOfLE_ι]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveComplementIntersectionι_toBase {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    projectiveComplementIntersectionι R n f hf I ≫ toBase R n =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (StandardComplementIntersectionRing R n f hf I))) := by
  rw [projectiveComplementIntersectionι, Category.assoc, toBase,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

section Coefficients

variable {S : Type u} [CommRing S] (c : R →+* S)

def projectiveCoefficientGradedMap : grading R n →+*ᵍ grading S n where
  __ := MvPolynomial.map c
  map_mem h := h.map c

@[simp]
theorem projectiveCoefficientGradedMap_apply (f : Coordinates R n) :
    projectiveCoefficientGradedMap R n c f = MvPolynomial.map c f := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveCoefficient_irrelevant_le :
    HomogeneousIdeal.irrelevant (grading S n) ≤
      (HomogeneousIdeal.irrelevant (grading R n)).map (projectiveCoefficientGradedMap R n c) := by
  apply toIdeal_le_toIdeal_iff.mp
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd f hf
  have hvars : idealOfVars (Fin (n + 1)) S ≤
      ((HomogeneousIdeal.irrelevant (grading R n)).map
        (projectiveCoefficientGradedMap R n c)).toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (X i : Coordinates S n) ∈
      (HomogeneousIdeal.irrelevant (grading R n)).toIdeal.map
        (projectiveCoefficientGradedMap R n c)
    have hx : projectiveCoefficientGradedMap R n c (X i) = X i := by
      simp only [projectiveCoefficientGradedMap_apply, MvPolynomial.map_X]
    rw [← hx]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem (grading R n) (by decide : 0 < (1 : Nat))
        (isHomogeneous_X R i))
  apply hvars
  rw [← pow_one (idealOfVars (Fin (n + 1)) S)]
  apply (mem_pow_idealOfVars_iff' 1 f).mpr
  intro m hm
  exact IsHomogeneous.coeff_eq_zero hf (by omega)

def projectiveCoefficientMap : space S n ⟶ space R n :=
  Proj.map (projectiveCoefficientGradedMap R n c) (projectiveCoefficient_irrelevant_le R n c)

def projectiveIntersectionCoefficientMap (I : StandardIntersectionIndex n) :
    StandardIntersectionRing R n I.val →+* StandardIntersectionRing S n I.val :=
  HomogeneousLocalization.map (projectiveCoefficientGradedMap R n c) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp only [map_pow, projectiveCoefficientGradedMap_apply,
      intersectionMonomial, map_prod, MvPolynomial.map_X]⟩)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveIntersectionCoefficientMap_awayι (I : StandardIntersectionIndex n) :
    Proj.awayι (grading S n) (intersectionMonomial S n I.val)
        (intersectionMonomial_homogeneous S n I.val) (Finset.card_pos.mpr I.property) ≫
        projectiveCoefficientMap R n c =
      Spec.map (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n c I)) ≫
        Proj.awayι (grading R n) (intersectionMonomial R n I.val)
          (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) := by
  have hm : projectiveCoefficientGradedMap R n c (intersectionMonomial R n I.val) =
      intersectionMonomial S n I.val := by
    simp only [intersectionMonomial, map_prod, projectiveCoefficientGradedMap_apply,
      MvPolynomial.map_X]
  have aux (q : Coordinates S n) (hq : q.IsHomogeneous I.val.card)
      (he : projectiveCoefficientGradedMap R n c (intersectionMonomial R n I.val) = q) :
      Proj.awayι (grading S n) q hq (Finset.card_pos.mpr I.property) ≫
          projectiveCoefficientMap R n c =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map
          (P := Submonoid.powers (intersectionMonomial R n I.val))
          (Q := Submonoid.powers q) (projectiveCoefficientGradedMap R n c) (by
            rintro _ ⟨k, rfl⟩
            exact ⟨k, by rw [map_pow, he]⟩))) ≫
          Proj.awayι (grading R n) (intersectionMonomial R n I.val)
            (intersectionMonomial_homogeneous R n I.val) (Finset.card_pos.mpr I.property) := by
    subst q
    exact Proj.awayι_comp_map (projectiveCoefficientGradedMap R n c)
      (projectiveCoefficient_irrelevant_le R n c) (Finset.card_pos.mpr I.property)
      (intersectionMonomial R n I.val) (intersectionMonomial_homogeneous R n I.val)
  exact aux _ (intersectionMonomial_homogeneous S n I.val) hm

theorem projectiveCoefficientMap_preimage_intersection (I : StandardIntersectionIndex n) :
    projectiveCoefficientMap R n c ⁻¹ᵁ projectiveIntersection R n I =
      projectiveIntersection S n I := by
  simp [projectiveIntersection_eq_basicOpen, projectiveCoefficientMap,
    Proj.map_preimage_basicOpen, projectiveCoefficientGradedMap_apply, intersectionMonomial]

def projectiveIntersectionBaseChange (I : StandardIntersectionIndex n) :
    (projectiveIntersection S n I).toScheme ⟶ (projectiveIntersection R n I).toScheme :=
  (projectiveCoefficientMap R n c).resLE _ _
    (projectiveCoefficientMap_preimage_intersection R n c I).ge

@[reassoc]
theorem projectiveIntersectionIso_baseChange (I : StandardIntersectionIndex n) :
    (projectiveIntersectionIso S n I).hom ≫
        Spec.map (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n c I)) =
      projectiveIntersectionBaseChange R n c I ≫ (projectiveIntersectionIso R n I).hom := by
  rw [← cancel_mono ((projectiveIntersectionIso R n I).inv ≫
    (projectiveIntersection R n I).ι)]
  simp only [Category.assoc, projectiveIntersectionIso_inv_ι,
    projectiveIntersectionIso_hom_awayι]
  rw [← projectiveIntersectionCoefficientMap_awayι, ← projectiveIntersectionIso_inv_ι_assoc,
    Iso.hom_inv_id_assoc]
  exact (Scheme.Hom.resLE_comp_ι _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectiveIntersectionCoefficientMap_equation {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    projectiveIntersectionCoefficientMap R n c I (standardIntersectionEquation R n f hf I) =
      standardIntersectionEquation S n (MvPolynomial.map c f) (hf.map c) I := by
  dsimp only [standardIntersectionEquation, chartToStandardIntersection, chartEquation,
    AlgHom.coe_mk]
  rw [awayMap_mk, awayMap_mk]
  unfold projectiveIntersectionCoefficientMap
  simp only [Away.mk, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext _ ?_ ?_ ?_
  · rfl
  · simp [projectiveCoefficientGradedMap_apply, intersectionMonomial]
  · simp [projectiveCoefficientGradedMap_apply, intersectionMonomial]

def projectiveComplementIntersectionCoefficientMap {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    StandardComplementIntersectionRing R n f hf I →+*
      StandardComplementIntersectionRing S n (MvPolynomial.map c f) (hf.map c) I :=
  IsLocalization.map
    (M := Submonoid.powers (standardIntersectionEquation R n f hf I))
    (T := Submonoid.powers
      (standardIntersectionEquation S n (MvPolynomial.map c f) (hf.map c) I))
    _ (projectiveIntersectionCoefficientMap R n c I) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [map_pow, projectiveIntersectionCoefficientMap_equation]⟩)

theorem projectiveComplementIntersectionCoefficientMap_map {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    projectiveComplementIntersectionCoefficientMap R n c f hf I
        (algebraMap (StandardIntersectionRing R n I.val) _ a) =
      algebraMap (StandardIntersectionRing S n I.val) _
        (projectiveIntersectionCoefficientMap R n c I a) :=
by
  unfold projectiveComplementIntersectionCoefficientMap
  exact IsLocalization.map_eq _ _

@[reassoc]
theorem projectiveComplementIntersectionCoefficientMap_ι {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    projectiveComplementIntersectionι S n (MvPolynomial.map c f) (hf.map c) I ≫
        projectiveCoefficientMap R n c =
      Spec.map (CommRingCat.ofHom (projectiveComplementIntersectionCoefficientMap R n c f hf I)) ≫
        projectiveComplementIntersectionι R n f hf I := by
  have he : (projectiveComplementIntersectionCoefficientMap R n c f hf I).comp
        (algebraMap (StandardIntersectionRing R n I.val) _) =
      (algebraMap (StandardIntersectionRing S n I.val) _).comp
        (projectiveIntersectionCoefficientMap R n c I) := by
    ext a
    exact projectiveComplementIntersectionCoefficientMap_map R n c f hf I a
  simp only [projectiveComplementIntersectionι, Category.assoc,
    projectiveIntersectionCoefficientMap_awayι, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, he]

theorem projectiveCoefficientMap_preimage_complementIntersection
    (f : Coordinates R n) (I : StandardIntersectionIndex n) :
    projectiveCoefficientMap R n c ⁻¹ᵁ projectiveComplementIntersection R n f I =
      projectiveComplementIntersection S n (MvPolynomial.map c f) I := by
  rw [projectiveComplementIntersection, Scheme.Hom.preimage_inf,
    projectiveCoefficientMap_preimage_intersection]
  congr 1

def projectiveComplementIntersectionBaseChange (f : Coordinates R n)
    (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersection S n (MvPolynomial.map c f) I).toScheme ⟶
      (projectiveComplementIntersection R n f I).toScheme :=
  (projectiveCoefficientMap R n c).resLE _ _
    (projectiveCoefficientMap_preimage_complementIntersection R n c f I).ge

@[reassoc]
theorem projectiveComplementIntersectionIso_baseChange {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionIso S n (MvPolynomial.map c f) (hf.map c) hd I).hom ≫
        Spec.map (CommRingCat.ofHom (projectiveComplementIntersectionCoefficientMap R n c f hf I)) =
      projectiveComplementIntersectionBaseChange R n c f I ≫
        (projectiveComplementIntersectionIso R n f hf hd I).hom := by
  rw [← cancel_mono (projectiveComplementIntersectionι R n f hf I)]
  simp only [Category.assoc, projectiveComplementIntersectionIso_hom_ι,
    ← projectiveComplementIntersectionCoefficientMap_ι]
  rw [← Category.assoc, projectiveComplementIntersectionIso_hom_ι]
  exact (Scheme.Hom.resLE_comp_ι _ _).symm

end Coefficients

end Projective.GeometricCohomology
