import PoleReduction.Toric.ToricLineSheafSections

noncomputable section

open CategoryTheory AlgebraicGeometry Projective Projective.ToricChart.SmoothFan
open Projective.FiniteOrderedCech Projective.GeometricCohomology

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : ToricChart.SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q)
  (I J : NonemptySet F.Cone) (h : I.val ⊆ J.val)
  (c d : F.Cone) (hc : c ∈ I.val) (hd : d ∈ J.val)

#check (F.toricSectionMap a I :
  SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) →ₗ[R] F.Numerators a I)

#check (F.toricSectionEquivAt a I c hc :
  SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I) ≃ₗ[R] F.Numerators a I)

example (z : SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I)) :
    (F.toricSectionMap a I z).val = AddMonoidAlgebra.single (a.q c) 1 *
      F.lineIntersectionToLaurent I c (F.lineSectionCoefficient a I c hc z) := by
  rw [F.toricSectionMap_eq_anchor a I c hc]
  rfl

example (g : F.Numerators a I) :
    F.toricSectionMap a I ((F.toricSectionEquiv a I).symm g) = g :=
  (F.toricSectionEquiv a I).apply_symm_apply g

example (z : SecR F.schemeBase (F.lineSheaf a) (F.toricIntersectionOpen I)) :
    (F.toricSectionEquiv a I).symm (F.toricSectionMap a I z) = z :=
  (F.toricSectionEquiv a I).symm_apply_apply z

#check (F.toricSectionEquivAt_restriction a h c d hc hd :
  (F.toricSectionEquivAt a J d hd).toLinearMap.comp (F.toricSectionRestriction a h) =
    (F.numeratorRestriction a h).comp (F.toricSectionEquivAt a I c hc).toLinearMap)

example (hc' : c ∈ J.val) :
    (F.toricSectionEquivAt a J c hc').toLinearMap =
      (F.toricSectionEquivAt a J d hd).toLinearMap :=
  F.toricSectionEquivAt_anchor_independent a J c d hc' hd

#check (F.toric_line_sections a :
  SecR F.schemeBase (F.lineSheaf a) ⊤ ≃ₗ[R] F.polytopeNumerators a)

example (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ F.polytopeNumerators a ↔ ∀ u ∈ g.coeff.support,
      Toric.exponentPoint u ∈ convexHull ℝ (Toric.exponentPoint '' (Q : Set (s → ℤ))) :=
  Iff.rfl

example (u : s → ℤ) (_hnot : u ∉ Q) (r : R)
    (hu : Toric.exponentPoint u ∈ convexHull ℝ (Toric.exponentPoint '' (Q : Set (s → ℤ)))) :
    ∃ z : SecR F.schemeBase (F.lineSheaf a) ⊤,
      (F.toric_line_sections a z).val = AddMonoidAlgebra.single u r := by
  have hg : AddMonoidAlgebra.single u r ∈ F.polytopeNumerators a := by
    intro v hv
    change v ∈ (Finsupp.single u r).support at hv
    have he : v = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    simpa only [he, Set.mem_setOf_eq] using hu
  obtain ⟨z, hz⟩ := (F.toric_line_sections a).surjective ⟨_, hg⟩
  exact ⟨z, congrArg Subtype.val hz⟩

#check (F.toric_line_sections_coefficient a I c hc :
  ∀ z : SecR F.schemeBase (F.lineSheaf a) ⊤,
    (F.toric_line_sections a z).val = AddMonoidAlgebra.single (a.q c) 1 *
      F.lineIntersectionToLaurent I c
        (F.lineSectionCoefficient a I c hc (F.toricGlobalRestriction a I z)))

section Ordered
variable [LinearOrder F.Cone]

#check (F.numeratorCech a : CochainComplex (ModuleCat R) ℕ)
#check (F.numeratorDelta_comp a : ∀ r,
  (F.numeratorDelta a (r + 1)).comp (F.numeratorDelta a r) = 0)

end Ordered

section Newton
variable [IsDomain R] (m : ℕ)

#check (F.supportTwistedInterMap_newton m I c :
  F.supportTwistedInterMap (F.newtonSupportData m) I c = F.twistedInterMap m I c)

#check (F.toricSectionMap_newton m I c hc :
  ∀ z : SecR F.schemeBase (F.lineSheaf (F.newtonSupportData m)) (F.toricIntersectionOpen I),
    (F.toricSectionMap (F.newtonSupportData m) I z).val = F.twistedInterMap m I c
      (F.lineSectionCoefficient (F.newtonSupportData m) I c hc z))

variable [LinearOrder F.Cone]

#check (F.Numerators_newton m I :
  F.Numerators (F.newtonSupportData m) I = F.maximalNumeratorSections m I)

end Newton
