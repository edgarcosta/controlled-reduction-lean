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

end Projective.ToricChart.SmoothFan
