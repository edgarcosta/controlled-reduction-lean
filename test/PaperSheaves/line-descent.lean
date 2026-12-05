import PoleReduction.Toric.ToricLineSheaf

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q)

example : F.schemeGlueData.glued.Modules := F.lineSheaf a

example (c d : F.Cone) :
    Localization.Away (F.overlapElement d c) ≃ₗ[R]
      Localization.Away (F.overlapElement c d) :=
  F.lineOverlapCoefficientEquiv a c d

example (c d : F.Cone) (b : Localization.Away (F.overlapElement d c)) :
    F.lineOverlapCoefficientEquiv a d c (F.lineOverlapCoefficientEquiv a c d b) = b :=
  (F.lineOverlapCoefficientEquiv a c d).left_inv b

example (c d : F.Cone) : IsIso (F.lineOverlapScalar a c d) := inferInstance

example (c : F.Cone) (i : s) : (F.newtonSupportData 0).q c i = 0 := by
  simp

example {A : Type} [CommRing A] (a₀ : F.CartierSupportData {0})
    (c d : F.Cone) (x : s → A) : F.supportCharacter a₀ c d x = 1 :=
  F.supportCharacter_singleton_zero a₀ c d x

example {M : F.schemeGlueData.glued.Modules}
    (b : ∀ c, M ⟶ F.lineCoefficientSheaf c)
    (hb : ∀ c d, b c ≫ F.lineLeftRestriction c d =
      b d ≫ F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d) (c : F.Cone) :
    F.lineSheafLift a b hb ≫ F.lineCoefficientProjection a c = b c :=
  F.lineSheafLift_projection a b hb c

example {M : F.schemeGlueData.glued.Modules} (g : M ⟶ F.lineSheaf a) (c d : F.Cone) :
    g ≫ F.lineCoefficientProjection a c ≫ F.lineLeftRestriction c d =
      g ≫ F.lineCoefficientProjection a d ≫
        F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d := by
  simpa only [Category.assoc] using
    congrArg (fun h => g ≫ h) (F.lineCoefficientProjection_compatibility a c d)

example (c d e : F.Cone) :
    F.lineLocalCoefficientExtension a c d ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineLeftRestriction d e) =
      F.lineLocalCoefficientExtension a c e ≫
        (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.lineRightRestriction d e ≫ F.lineOverlapScalar a d e) :=
  F.lineLocalCoefficientExtension_compatibility a c d e

example (c : F.Cone) : F.lineLocalCoefficientExtension a c c = 𝟙 _ :=
  F.lineLocalCoefficientExtension_self a c

example (c : F.Cone) :
    (F.lineSheaf a).restrict (F.schemeGlueData.ι c) ≅
      SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf :=
  F.lineChartTrivialization a c

example (c : F.Cone) :
    (F.lineChartTrivialization a c).hom = F.lineChartCoefficientMap a c := rfl

example (c : F.Cone) :
    F.lineChartCoefficientInverse a c ≫ F.lineChartCoefficientMap a c = 𝟙 _ :=
  F.lineChartCoefficientInverse_coefficientMap a c

example (c : F.Cone) :
    F.lineChartCoefficientMap a c ≫ F.lineChartCoefficientInverse a c = 𝟙 _ :=
  F.lineChartCoefficientMap_coefficientInverse a c

example (c d : F.Cone) :
    (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _
        (F.lineChartTrivialization a c).hom ≫ F.lineLeftRestriction c d =
      (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι d)).homEquiv _ _
        (F.lineChartTrivialization a d).hom ≫
          F.lineRightRestriction c d ≫ F.lineOverlapScalar a c d :=
  F.lineChartTrivialization_transition a c d

example (c d e : F.Cone) :
    F.lineCharacterScalar a c d (CategoryTheory.Limits.pullback.fst _ _) ≫
        F.lineCharacterScalar a d e
          (F.schemeGlueData.t' c d e ≫ CategoryTheory.Limits.pullback.fst _ _) =
      F.lineCharacterScalar a c e (CategoryTheory.Limits.pullback.snd _ _) :=
  F.lineTripleScalar_cocycle a c d e

example (c : F.Cone) :
    SheafOfModules.free (R := F.schemeGlueData.glued.ringCatSheaf.over
      (F.schemeGlueData.ι c).opensRange) PUnit ≅
        (F.lineSheaf a).over (F.schemeGlueData.ι c).opensRange :=
  F.lineChartRankOneIso a c

example (c : F.Cone) : ((F.lineLocalGeneratorsData a).generators c).I = PUnit := rfl

example : (F.lineSheaf a).IsLocallyFree := inferInstance

example : (F.lineSheaf a).IsQuasicoherent := inferInstance

end Projective.ToricChart.SmoothFan
