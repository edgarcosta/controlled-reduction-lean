import PoleReduction.Toric.ToricProperAtlas
import PoleReduction.Toric.ToricFixedPointEvaluation

/-! The origin section and its principal neighborhood in the prescribed toric scheme. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

def originSection (c : F.Cone) : Spec (CommRingCat.of R) ⟶ F.schemeGlueData.glued :=
  Spec.map (CommRingCat.ofHom (constantCoeff : MvPolynomial s R →+* R)) ≫
    F.schemeGlueData.ι c

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem originSection_comp_base (c : F.Cone) :
    F.originSection c ≫ F.schemeBase = 𝟙 _ := by
  rw [originSection, Category.assoc, F.chart_schemeBase, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((constantCoeff : MvPolynomial s R →+* R).comp (algebraMap R (MvPolynomial s R)))) = _
  simp

def originNeighborhood (c : F.Cone) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (F.equation c)))

def originNeighborhoodι (c : F.Cone) : F.originNeighborhood c ⟶ F.schemeGlueData.glued :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial s R) (Localization.Away (F.equation c)))) ≫
      F.schemeGlueData.ι c

set_option backward.isDefEq.respectTransparency false in
instance (c : F.Cone) : IsOpenImmersion (F.originNeighborhoodι c) := by
  dsimp [originNeighborhoodι, originNeighborhood]
  infer_instance

def originInNeighborhood (c : F.Cone) (hu : IsUnit (f.coeff (F.vertex c))) :
    Spec (CommRingCat.of R) ⟶ F.originNeighborhood c :=
  Spec.map (CommRingCat.ofHom
    (Projective.ToricFixedPoint.atOrigin (F.equation c)
      (isUnit_constantCoeff_chartPolynomial f (F.basis c) (F.vertex c) (F.vertex_le c) hu)))

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem originInNeighborhood_comp_ι (c : F.Cone)
    (hu : IsUnit (f.coeff (F.vertex c))) :
    F.originInNeighborhood c hu ≫ F.originNeighborhoodι c = F.originSection c := by
  have h : CommRingCat.ofHom
      (algebraMap (MvPolynomial s R) (Localization.Away (F.equation c))) ≫
        CommRingCat.ofHom (Projective.ToricFixedPoint.atOrigin (F.equation c)
          (isUnit_constantCoeff_chartPolynomial f (F.basis c) (F.vertex c)
            (F.vertex_le c) hu)) =
      CommRingCat.ofHom (constantCoeff : MvPolynomial s R →+* R) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact IsLocalization.Away.lift_eq (F.equation c)
      (isUnit_constantCoeff_chartPolynomial f (F.basis c) (F.vertex c)
        (F.vertex_le c) hu) p
  dsimp [originInNeighborhood, originNeighborhoodι, originSection]
  rw [← Category.assoc, ← Spec.map_comp, h]

@[reassoc (attr := simp)]
theorem originInNeighborhood_comp_base (c : F.Cone)
    (hu : IsUnit (f.coeff (F.vertex c))) :
    F.originInNeighborhood c hu ≫ (F.originNeighborhoodι c ≫ F.schemeBase) = 𝟙 _ := by
  rw [← Category.assoc, F.originInNeighborhood_comp_ι, F.originSection_comp_base]

end Projective.ToricChart.SmoothFan
