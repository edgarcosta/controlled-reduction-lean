import PoleReduction.Toric.ToricCartierTwist

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

example : F.toricTwistData.val = F.toricCartier.val :=
  F.toricTwistData_val

example : F.toricTwistData.val =
    (CategoryStruct.comp F.torusHypersurfaceι F.torusImmersion).ker := rfl

example : F.toricTwistData.val.subscheme = F.toricDivisor := rfl

example : F.toricTwistData.val.subschemeι = F.toricDivisorι := rfl

example (c : F.Cone) : F.toricTwistData.val.comap (F.schemeGlueData.ι c) =
    Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
      (Ideal.span {F.equation c}) := F.toricTwistData_on_chart c

example (c : F.Cone) :
    F.toricTwistData.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} :=
  F.toricTwistData_chart_ideal c

example (c : F.Cone) : Function.Injective (fun a =>
    F.toricTwistChartEquiv c (F.equation c) * a) :=
  F.toricTwistData_chart_regular c

example : IsEffectiveCartierIdeal F.schemeGlueData.glued F.toricTwistData.val :=
  F.toricTwistData.property

example (c d : F.Cone) :
    (F.toricTwistData.val.comap (F.schemeGlueData.ι c)).comap
        (Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))))) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of
        (Localization.Away (F.overlapElement c d)))
        (Ideal.span {algebraMap (MvPolynomial s R) _ (F.equation c)}) := by
  rw [F.toricTwistData_on_chart, Projective.IdealGlue.comap_specIdeal,
    Ideal.map_span, Set.image_singleton]
  rfl

example (c d : F.Cone) :
    F.overlapHom c d (algebraMap (MvPolynomial s R) _ (F.equation d)) =
      F.equationCharacter c d (F.overlapPoint c d) *
        algebraMap (MvPolynomial s R) _ (F.equation c) :=
  F.overlapHom_equation c d

example (c d : F.Cone) :
    IsUnit (F.equationCharacter c d (F.overlapPoint c d)) :=
  F.isUnit_equationCharacter c d _ (F.isUnit_overlapPoint c d)

example {g : AddMonoidAlgebra R (Empty -> Int)} (G : SmoothFan g) :
    EffectiveCartierData G.schemeGlueData.glued := G.toricTwistData

open Opposite Projective.GeometricCohomology

-- The accepted affine frame, including pole order zero.
example (m : Nat) (c : F.Cone) :
    F.poleTwistChartFrame m c =
      cartierTwist_affine F.toricTwistData (F.toricTwistChart c)
        (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
        (F.toricTwistData_chart_regular c) m := rfl

example (m : Nat) :
    cartierTwist F.toricTwistData m ≅ F.lineSheaf (F.newtonSupportData m) :=
  F.poleTwistToNewtonLine m

example :
    cartierTwist F.toricTwistData 0 ≅ F.lineSheaf (F.newtonSupportData 0) :=
  F.poleTwistToNewtonLine 0

-- Coefficients on arbitrary opens of the glued scheme.
example (m : Nat) (c : F.Cone) (W : F.schemeGlueData.glued.Opens)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.lineCoefficientProjection (F.newtonSupportData m) c).app W
        ((F.poleTwistToNewtonLine m).hom.app W z) =
      ((F.schemeGlueData.ι c).appIso (F.schemeGlueData.ι c ⁻¹ᵁ W)).hom
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE
            (F.toricTwistChart_image_le c (F.schemeGlueData.ι c ⁻¹ᵁ W)))))
          ((cartierTwist F.toricTwistData m).val.map
            (homOfLE ((F.schemeGlueData.ι c).image_preimage_le W)).op z)) :=
  F.poleTwistToNewtonLine_coefficient m c W z

-- Reciprocal frame to character frame on every chart open.
example (m : Nat) (c : F.Cone) (V : (F.schemeGlueData.U c).Opens)
    (b : (F.schemeGlueData.U c).presheaf.obj (op V)) :
    (F.lineChartTrivialization (F.newtonSupportData m) c).hom.val.app (op V)
        (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.poleTwistToNewtonLine m).hom).val.app (op V)
          ((F.poleTwistChartFrame m c).inv.val.app
            (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V))))
            (((F.schemeGlueData.ι c).appIso V).inv b))) = b :=
  F.poleTwistToNewtonLine_reciprocalFrame m c V b

example (m : Nat) (c : F.Cone) (V : (F.schemeGlueData.U c).Opens)
    (x : (cartierTwist F.toricTwistData m).val.obj
      (op (F.schemeGlueData.ι c ''ᵁ V))) :
    (F.poleTwistChartCoefficient m c).val.app (op V) x =
      ((F.schemeGlueData.ι c).appIso V).hom
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V)))) x) :=
  F.poleTwistChartCoefficient_app m c V x

example (m : Nat) (c : F.Cone) : IsIso (F.poleTwistChartCoefficient m c) :=
  inferInstance

example (m : Nat) (c : F.Cone) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.poleTwistToNewtonLine m).hom ≫
      (F.lineChartTrivialization (F.newtonSupportData m) c).hom =
    F.poleTwistChartCoefficient m c :=
  F.poleTwistToNewtonLine_chart m c

example (m : Nat) {W W' : F.schemeGlueData.glued.Opens} (h : W' ≤ W)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.poleTwistToNewtonLine m).hom.app W'
        ((cartierTwist F.toricTwistData m).val.map (homOfLE h).op z) =
      (F.lineSheaf (F.newtonSupportData m)).val.map (homOfLE h).op
        ((F.poleTwistToNewtonLine m).hom.app W z) :=
  F.poleTwistToNewtonLine_restrict m h z

-- The inverse transition character and the actual reciprocal numerators.
example (m : Nat) (c d : F.Cone) :
    F.lineOverlapCharacter (F.newtonSupportData m) c d *
      F.equationCharacter c d (F.overlapPoint c d) ^ m = 1 :=
  F.newtonOverlapCharacter_mul_pow m c d

example (m : Nat) (c d : F.Cone)
    (W : F.schemeGlueData.glued.Opens)
    (hW : W ≤ (F.poleTwistOverlapOpen c d).val)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.poleTwistChartFrame m d).hom.val.app
        (op (Over.mk (homOfLE (hW.trans (F.poleTwistOverlapOpen_le_right c d))))) z =
      (F.schemeGlueData.glued.presheaf.map (homOfLE hW).op
        (F.poleTwistOverlapRingEquiv c d
          (F.equationCharacter c d (F.overlapPoint c d)))) ^ m *
        (show F.schemeGlueData.glued.presheaf.obj (op W) from
          (F.poleTwistChartFrame m c).hom.val.app
            (op (Over.mk (homOfLE (hW.trans (F.poleTwistOverlapOpen_le_left c d))))) z) :=
  F.poleTwistChartNumerator_overlap m c d W hW z

-- The canonical section is the accepted composite from the zero twist.
example (m : Nat) (c : F.Cone) :
    (F.lineCoefficientProjection (F.newtonSupportData m) c).app Top.top
        ((F.poleTwistToNewtonLine m).hom.app Top.top
          ((cartierTwistSection F.toricTwistData m).val.app (op Top.top)
            (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top)))) =
      (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.equation c ^ m)) :=
  F.poleTwistToNewtonLine_section_one m c

example (m : Nat) (c : F.Cone) :
    F.chartToLaurent c (F.equation c ^ m) *
      AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1 = f ^ m :=
  F.chartToLaurent_equation_pow_mul m c

-- The torus complement is the image of Spec R[M][1/f] under the actual immersion.
example :
    F.torusComplement =
      Spec.map (CommRingCat.ofHom
        (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f))) ≫
          F.torusImmersion := rfl

example : IsOpenImmersion F.torusComplement := inferInstance

example :
    F.toricTwistData.val.ideal F.torusComplementOpen = Ideal.span {1} :=
  F.toricTwistData_torusComplement_ideal

example (m : Nat) :
    (cartierTwist F.toricTwistData m).over F.torusComplementOpen.val ≅
      SheafOfModules.unit
        (F.schemeGlueData.glued.ringCatSheaf.over F.torusComplementOpen.val) :=
  F.poleTwistTorusFrame m

example (m : Nat) (c : F.Cone)
    (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
            F.torusComplementOpen.val
            ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val x))) *
      algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
        (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
    algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f) (f ^ m) *
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplement.appIso Top.top).hom
          ((F.poleTwistTorusFrame m).hom.val.app
            (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x)) :=
  F.poleTwistToNewtonLine_torusComplement m c x

example (m : Nat) :
    (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
      (F.poleTwistTorusFrame m).hom.val.app
        (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
        ((cartierTwistSection F.toricTwistData m).val.app (op F.torusComplementOpen.val)
          (1 : F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val)))) = 1 :=
  F.poleTwistTorusFrame_section_one m

example (m : Nat) (c : F.Cone) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
            F.torusComplementOpen.val
            ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val
              ((cartierTwistSection F.toricTwistData m).val.app
                (op F.torusComplementOpen.val)
                (1 : F.schemeGlueData.glued.presheaf.obj
                  (op F.torusComplementOpen.val)))))) *
      algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
        (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
    algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f) (f ^ m) :=
  F.poleTwistToNewtonLine_section_one_torusComplement m c

-- No nonempty-coordinate hypothesis is introduced.
example {g : AddMonoidAlgebra R (Empty → Int)} (G : SmoothFan g) (m : Nat) :
    cartierTwist G.toricTwistData m ≅ G.lineSheaf (G.newtonSupportData m) :=
  G.poleTwistToNewtonLine m

end Projective.ToricChart.SmoothFan
