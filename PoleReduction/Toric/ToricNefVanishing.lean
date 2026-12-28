import PoleReduction.Toric.ToricNefCech
import PoleReduction.Toric.ToricNefExactness
import PoleReduction.DifferentialForms.SheafCech.AcyclicOn
import PoleReduction.DifferentialForms.SheafCech.AdditiveComparison

/-!
# Higher cohomology of toric nef line sheaves

Affine intersections and quasicoherence make the line sheaf acyclic on the chart cover.
The numerator isomorphism and the additive Cech comparison carry positive homology
vanishing to the actual Godement cohomology over the original coefficient ring.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

open GeometricCohomology FiniteOrderedCech

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)
  {Q : Finset (s -> Int)} (a : F.CartierSupportData Q)

private theorem lineIntersectionHigher [LinearOrder F.Cone] (d : Nat)
    (J : Index F.Cone d) (n : Nat) (hn : 0 < n) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (GeometricCohomology.inter F.toricCechCover J))
      (((GeometricCohomology.inter F.toricCechCover J).sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n) := by
  let V : F.schemeGlueData.glued.Opens := GeometricCohomology.inter F.toricCechCover J
  have hV : IsAffineOpen V := by
    change IsAffine (F.toricIntersection J.val)
    infer_instance
  let e := (godementSheafHComparison (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj
        ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n).trans
    (sheafHCongr (moduleSheafOpenRestrictIso V (F.lineSheaf a)).symm n)
  exact @Function.Injective.subsingleton _ _ e e.injective
    (affine_open_quasicoherent_acyclic.{0,0} _ V hV
      (F.lineSheaf a) (inferInstance : (F.lineSheaf a).IsQuasicoherent) n hn)

private theorem lineAcyclic [LinearOrder F.Cone] : AcyclicOn F.toricCechCover
    (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) := by
  intro q d J n hn
  by_cases hq : q = 0
  case pos =>
    subst q
    simpa [degreeZero] using lineIntersectionHigher F a d J n hn
  case neg =>
    let V := GeometricCohomology.inter F.toricCechCover J
    let M : RSheaf R (TopCat.of V) := (V.sheafRestrict (C := ModuleCat R)).obj
      ((degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))).X q)
    have hM : IsZero M := (V.sheafRestrict (C := ModuleCat R)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)
    have hz : IsZero (((sectionResolutionFunctor R (TopCat.of V)).obj M).homology n) :=
      (Functor.comp (sectionResolutionFunctor R (TopCat.of V))
        (HomologicalComplex.homologyFunctor _ _ n)).map_isZero hM
    exact ModuleCat.isZero_iff_subsingleton.mp
      (hz.of_iso (HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) n))

/-- A compatible nef line sheaf has zero cohomology in every positive degree. -/
theorem toric_line_vanishing (r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r) := by
  classical
  let : LinearOrder F.Cone := LinearOrder.lift' (Fintype.equivFin F.Cone)
    (Fintype.equivFin F.Cone).injective
  have hz := (F.numeratorCech_homology_isZero a r hr).of_iso
    (HomologicalComplex.homologyMapIso (F.toricNumeratorCechIso a) r).symm
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso
    (cechComparison F.toricCechCover
      (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) (lineAcyclic F a) r).symm)

end Projective.ToricChart.SmoothFan
