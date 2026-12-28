import PoleReduction.Toric.ToricLineSheafSections
import PoleReduction.DifferentialForms.SheafCech.Complexes

/-!
# Numerator cochains and the toric Cech total

Inverse section maps identify Laurent numerators with the ordered section row.
The degree-zero complex has zero terms off that row, so projection from the finite
Cech total is inverse to its row injection.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Projective.ToricChart.SmoothFan

open GeometricCohomology FiniteOrderedCech

section Collapse

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (M : RSheaf R T)

private theorem offRow_isZero (p q : Nat) (hq : q ≠ 0) :
    IsZero (ModuleCat.of R (doubleTerm U (degreeZero M) p q)) :=
  (OrderedSections.functor U p).map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up Nat) 0 M q hq)

private def projectionComponent (n p q : Nat) (h : p + q = n) :
    ModuleCat.of R (doubleTerm U (degreeZero M) p q) ⟶ (OrderedSections.complex U M).X n :=
  if hq : q = 0 then
    eqToHom (by subst hq; simp only [Nat.add_zero] at h; subst h; rfl)
  else 0

private def rowProjection (n : Nat) :
    (cech U (degreeZero M)).X n ⟶ (OrderedSections.complex U M).X n :=
  (cechBicomplex U (degreeZero M)).totalDesc
    (fun p q h => projectionComponent U M n p q h)

private theorem injection_projection (n : Nat) :
    cechInject U (degreeZero M) n 0 n (Nat.add_zero n) ≫ rowProjection U M n = 𝟙 _ := by
  unfold cechInject rowProjection
  rw [HomologicalComplex₂.ι_totalDesc]
  simp [projectionComponent]

private theorem projection_injection (n : Nat) :
    rowProjection U M n ≫ cechInject U (degreeZero M) n 0 n (Nat.add_zero n) = 𝟙 _ := by
  refine HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat) ?_
  intro p q h
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have hp : p = n := h
    subst hp
    change cechInject U (degreeZero M) p 0 p (Nat.add_zero p) ≫ rowProjection U M p ≫
        cechInject U (degreeZero M) p 0 p (Nat.add_zero p) =
      cechInject U (degreeZero M) p 0 p (Nat.add_zero p) ≫ 𝟙 _
    rw [← Category.assoc, injection_projection, Category.id_comp, Category.comp_id]
  · exact (offRow_isZero U M p q (Nat.ne_of_gt hq)).eq_of_src _ _

private theorem constantKPart_zero (n : Nat) :
    cechKPart U (degreeZero M) n 0 n (Nat.add_zero n) = 0 := by
  unfold cechKPart
  have hd : (degreeZero M).d 0 (0 + 1) = 0 := by simp [degreeZero]
  rw [hd]
  change (OrderedSections.functor U n).map 0 ≫ _ = 0
  rw [Functor.map_zero, zero_comp]

private theorem injection_chain (n : Nat) :
    cechInject U (degreeZero M) n 0 n (Nat.add_zero n) ≫
        (cech U (degreeZero M)).d n (n + 1) =
      (OrderedSections.complex U M).d n (n + 1) ≫
        cechInject U (degreeZero M) (n + 1) 0 (n + 1) (Nat.add_zero _) := by
  rw [cechInject_d, constantKPart_zero, smul_zero, add_zero]
  dsimp only [OrderedSections.complex]
  rw [CochainComplex.of_d]
  rfl

private def rowTotalIso : OrderedSections.complex U M ≅ cech U (degreeZero M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ⟨cechInject U (degreeZero M) n 0 n (Nat.add_zero n), rowProjection U M n,
      injection_projection U M n, projection_injection U M n⟩)
    (by
      rintro i j (rfl : i + 1 = j)
      exact injection_chain U M i)

end Collapse

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q)

/-- The finite ordered cover by the fan's actual chart opens. -/
def toricCechCover [LinearOrder F.Cone] :
    FinOpenCover (TopCat.of F.schemeGlueData.glued) F.Cone :=
  ⟨F.toricCover, F.toricCover_eq_top⟩

private theorem inverse_restriction {I J : NonemptySet F.Cone} (h : I.val ⊆ J.val)
    (g : F.Numerators a I) :
    F.toricSectionRestriction a h ((F.toricSectionEquiv a I).symm g) =
      (F.toricSectionEquiv a J).symm (F.numeratorRestriction a h g) := by
  apply (F.toricSectionEquiv a J).injective
  change ((F.toricSectionMap a J).comp (F.toricSectionRestriction a h))
      ((F.toricSectionEquiv a I).symm g) = _
  rw [F.toricSectionMap_restriction a h]
  change F.numeratorRestriction a h
      ((F.toricSectionEquiv a I) ((F.toricSectionEquiv a I).symm g)) =
    (F.toricSectionEquiv a J) ((F.toricSectionEquiv a J).symm _)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable [LinearOrder F.Cone]

private def numeratorRowEquiv (n : Nat) :
    Cochains (fun I => F.Numerators a I) n ≃ₗ[R]
      OrderedSections.cochains F.toricCechCover
        ((baseLinear F.schemeBase).obj (F.lineSheaf a)) n :=
  LinearEquiv.piCongrRight fun J => (F.toricSectionEquiv a J.val).symm

private theorem numeratorRowEquiv_delta (n : Nat)
    (x : Cochains (fun I => F.Numerators a I) n) :
    numeratorRowEquiv F a (n + 1) (F.numeratorDelta a n x) =
      FiniteOrderedCech.delta R
        (OrderedSections.coefficients F.toricCechCover
          ((baseLinear F.schemeBase).obj (F.lineSheaf a)))
        (OrderedSections.restrict F.toricCechCover
          ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n (numeratorRowEquiv F a n x) :=
  (LinearMap.congr_fun (FiniteOrderedCech.delta_map R (fun I => F.Numerators a I)
    (fun h => F.numeratorRestriction a h) _ _
    (fun I => (F.toricSectionEquiv a I).symm.toLinearMap)
    (fun h z => inverse_restriction F a h z) n) x).symm

private def numeratorRowIso : F.numeratorCech a ≅
    OrderedSections.complex F.toricCechCover
      ((baseLinear F.schemeBase).obj (F.lineSheaf a)) :=
  DifferentialForms.linearCochainIso R _ _ (F.numeratorDelta a)
    (fun n => FiniteOrderedCech.delta R
      (OrderedSections.coefficients F.toricCechCover
        ((baseLinear F.schemeBase).obj (F.lineSheaf a)))
      (OrderedSections.restrict F.toricCechCover
        ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n)
    (fun n x => LinearMap.congr_fun (F.numeratorDelta_comp a n) x)
    (fun n x => LinearMap.congr_fun (FiniteOrderedCech.delta_comp R _ _
      (OrderedSections.restrict_comp F.toricCechCover _) n) x)
    (numeratorRowEquiv F a) (numeratorRowEquiv_delta F a)

/-- Inverse section maps followed by the degree-zero injection into the Cech total. -/
def toricNumeratorCechIso :
    F.numeratorCech a ≅ cech F.toricCechCover
      (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) :=
  numeratorRowIso F a ≪≫
    rowTotalIso F.toricCechCover ((baseLinear F.schemeBase).obj (F.lineSheaf a))

/-- Each numerator is converted to a section before injection in bidegree `(n, 0)`. -/
theorem toricNumeratorCechIso_hom_f (n : Nat) :
    (F.toricNumeratorCechIso a).hom.f n =
      ModuleCat.ofHom (LinearEquiv.piCongrRight
        (fun J : Index F.Cone n => (F.toricSectionEquiv a J.val).symm)).toLinearMap ≫
        cechInject F.toricCechCover
          (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n 0 n (Nat.add_zero n) := rfl

end Projective.ToricChart.SmoothFan
