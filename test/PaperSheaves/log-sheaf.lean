import PoleReduction.Toric.ToricLogSheaf
import PoleReduction.DifferentialForms.SheafLogForms

/-! Public checks for the actual ray components, their chart restrictions, and empty boundaries. -/

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory

namespace Projective.ToricChart.SmoothFan.LogSheafTest

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

theorem containing_chart (c : F.Cone) (i : s) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap (F.schemeGlueData.ι c)) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {X i}) :=
  F.toricLogBoundary_on_chart c i

theorem absent_chart (c : F.Cone) (r : F.Ray)
    (h : forall i, F.basis c i ≠ r.val) :
    ((F.toricLogBoundary.component r).val.comap (F.schemeGlueData.ι c)) = Top.top :=
  F.toricLogBoundary_on_absent_chart c r h

theorem repeated_ray (c d : F.Cone) (i j : s) (h : F.basis c i = F.basis d j) :
    F.toricLogBoundary.component (F.rayOf c i) =
      F.toricLogBoundary.component (F.rayOf d j) := by
  rw [F.rayOf_eq_iff.mpr h]

theorem labels_are_actual (r : F.toricLogBoundary.J) :
    ∃ c i, F.rayOf c i = r := by
  obtain ⟨⟨c, i⟩, h⟩ := r.property
  exact ⟨c, i, Subtype.ext h⟩

theorem component_regular (r : F.toricLogBoundary.J) :
    IsEffectiveCartierIdeal F.schemeGlueData.glued (F.toricLogBoundary.component r).val :=
  (F.toricLogBoundary.component r).property

theorem containing_overlap (c d : F.Cone) (i : s) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c)) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of
        (Localization.Away (F.overlapElement c d)))
        (Ideal.span {algebraMap (MvPolynomial s R) _ (X i)}) := by
  rw [Scheme.IdealSheafData.comap_comp, F.toricLogBoundary_on_chart]
  change (Projective.IdealGlue.specIdeal _).comap (Spec.map _) = _
  rw [Projective.IdealGlue.comap_specIdeal, Ideal.map_span, Set.image_singleton]
  rfl

theorem absent_overlap (c d : F.Cone) (i : s)
    (h : forall j, F.basis d j ≠ F.basis c i) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c)) = Top.top := by
  rw [← F.schemeGlueData.glue_condition c d, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, F.toricLogBoundary_on_absent_chart d _ h,
    Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]

theorem actual_support :
    (⋃ r, ((F.toricLogBoundary.component r).val.support : Set F.schemeGlueData.glued)) =
      F.toricBoundary.support := F.toricLogBoundary_support

theorem empty_labels [IsEmpty s] : IsEmpty F.toricLogBoundary.J :=
  F.toricLogBoundary_isEmpty

theorem empty_support [IsEmpty s] :
    (F.toricBoundary.support : Set F.schemeGlueData.glued) = ∅ :=
  F.toricBoundary_support_empty

open Projective.GeometricCohomology Projective.CommonResidue

private instance chart_open (c : F.Cone) : IsOpenImmersion (F.schemeGlueData.ι c) :=
  Scheme.GlueData.ι_isOpenImmersion F.schemeGlueData c

def affine_presentation (c : F.Cone) (q : Nat) :
    (omegaLog F.schemeBase F.toricLogBoundary q).restrict (F.schemeGlueData.ι c) ≅
      tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q)) :=
  F.toricLogAffineIso c q

end Projective.ToricChart.SmoothFan.LogSheafTest
