import PoleReduction.DifferentialForms.SheafCech.AdditiveComparison

/-! # Exactness of ordered Cech rows -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Projective.GeometricCohomology.OrderedSections

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

private theorem rowTermZero (U : FinOpenCover T I) (M : RSheaf R T)
    (a q : Nat) (hq : q ≠ 0) :
    IsZero (ModuleCat.of R (doubleTerm U (degreeZero M) a q)) := by
  change IsZero ((OrderedSections.functor U a).obj ((degreeZero M).X q))
  exact (OrderedSections.functor U a).map_isZero
    (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

private def rowTotalInclusion (U : FinOpenCover T I) (M : RSheaf R T) :
    OrderedSections.complex U M ⟶ cech U (degreeZero M) where
  f a := cechInject U (degreeZero M) a 0 a (by simp)
  comm' a b h := by
    obtain rfl : a + 1 = b := h
    erw [cechInject_d]
    have hz : OrderedSections.map U ((degreeZero M).d 0 1) a = 0 := by
      rw [show (degreeZero M).d 0 1 = 0 from HomologicalComplex.single_obj_d _ _ _ _ _,
        show OrderedSections.map U (0 : (degreeZero M).X 0 ⟶ (degreeZero M).X 1) a = 0
          from (OrderedSections.functor U a).map_zero _ _]
    dsimp only [cechKPart]
    rw [hz, zero_comp, smul_zero, add_zero]
    change OrderedSections.delta U M a ≫ _ =
      (OrderedSections.complex U M).d a (a + 1) ≫ _
    dsimp only [OrderedSections.complex, CochainComplex.of]
    erw [CochainComplex.of_d]

private def rowTotalProjection (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    (cech U (degreeZero M)).X n ⟶ (OrderedSections.complex U M).X n :=
  (cechBicomplex U (degreeZero M)).totalDesc (fun a q h =>
    if hq : q = 0 then by
      subst q
      exact (HomologicalComplex.XIsoOfEq (OrderedSections.complex U M)
        (show a = n by simpa using h)).hom
    else 0)

private theorem rowTotalInclusion_projection (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    (rowTotalInclusion U M).f n ≫ rowTotalProjection U M n = 𝟙 _ := by
  change (cechBicomplex U (degreeZero M)).ιTotal _ n 0 n _ ≫
    (cechBicomplex U (degreeZero M)).totalDesc _ = _
  erw [HomologicalComplex₂.ι_totalDesc]
  simp

private theorem rowTotalProjection_inclusion (U : FinOpenCover T I) (M : RSheaf R T) (n : Nat) :
    rowTotalProjection U M n ≫ (rowTotalInclusion U M).f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a q h
  change _ ≫ rowTotalProjection U M n ≫ _ = _ ≫ _
  dsimp only [rowTotalProjection]
  erw [HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases hq : q = 0
  · subst q
    have ha : a = n := by simpa using h
    subst a
    erw [dite_eq_left rfl]
    erw [Category.id_comp]
  · exact (rowTermZero U M a q hq).eq_of_src _ _

private theorem rowTotalInclusion_isIso (U : FinOpenCover T I) (M : RSheaf R T) :
    IsIso (rowTotalInclusion U M) := by
  have (n : Nat) : IsIso ((rowTotalInclusion U M).f n) :=
    ⟨⟨rowTotalProjection U M n, rowTotalInclusion_projection U M n,
      rowTotalProjection_inclusion U M n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The ordered Cech row is the total of the sheaf concentrated in degree zero. -/
def rowTotalIso (U : FinOpenCover T I) (M : RSheaf R T) :
    OrderedSections.complex U M ≅ cech U (degreeZero M) := by
  letI := rowTotalInclusion_isIso U M
  exact asIso (rowTotalInclusion U M)

/-- The row maps to the bidegree with exterior degree zero. -/
theorem rowTotalIso_hom_f (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat) :
    (rowTotalIso U M).hom.f a = cechInject U (degreeZero M) a 0 a (by simp) := rfl

/-- A sheaf acyclic on the intersections gives an acyclic one-term complex. -/
theorem acyclicOn_degreeZero (U : FinOpenCover T I) (M : RSheaf R T)
    (h : ∀ a (J : FiniteOrderedCech.Index I a) r, 0 < r →
      Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
        (((inter U J).sheafRestrict (C := ModuleCat R)).obj M) r)) :
    AcyclicOn U (degreeZero M) := by
  intro q a J r hr
  by_cases hq : q = 0
  · subst q
    exact h a J r hr
  · let V := TopCat.of (inter U J)
    let N := ((inter U J).sheafRestrict (C := ModuleCat R)).obj ((degreeZero M).X q)
    have hN : IsZero N := ((inter U J).sheafRestrict (C := ModuleCat R)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)
    have := Sheaf.subsingleton_H_of_isZero ((rSheafToAbelian R V).map_isZero hN) r
    exact (godementSheafHComparison (R := R) (T := V) N r).injective.subsingleton

/-- Sheaf vanishing implies exactness in positive Cech degrees on an acyclic cover. -/
theorem exists_preimage_delta (U : FinOpenCover T I) (M : RSheaf R T)
    (hU : AcyclicOn U (degreeZero M)) (a : Nat) (hM : Subsingleton (SheafH M (a + 1)))
    (z : cochains U M (a + 1)) (hz : delta U M (a + 1) z = 0) :
    ∃ y : cochains U M a, delta U M a y = z := by
  let e := HomologicalComplex.homologyMapIso (rowTotalIso U M) (a + 1) ≪≫
    cechComparison U (degreeZero M) hU (a + 1)
  have h : (complex U M).ExactAt (a + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((ModuleCat.isZero_of_subsingleton (SheafH M (a + 1))).of_iso e)
  rw [HomologicalComplex.exactAt_iff' _ (i := a) (j := a + 1) (k := a + 2)
    (by simp) (by simp)] at h
  have hd (i : Nat) : (complex U M).d i (i + 1) = delta U M i := by
    exact CochainComplex.of_d (fun a => ModuleCat.of R (cochains U M a)) (delta U M) i
  have he := (ShortComplex.moduleCat_exact_iff _).mp h
  change ∀ x : cochains U M (a + 1), (complex U M).d (a + 1) (a + 2) x = 0 →
    ∃ y : cochains U M a, (complex U M).d a (a + 1) y = x at he
  rw [hd, hd] at he
  exact he z hz

/-- A degree-zero Cech cocycle is the restriction of a global section. -/
theorem exists_augment_preimage (U : FinOpenCover T I) (M : RSheaf R T)
    (z : cochains U M 0) (hz : delta U M 0 z = 0) :
    ∃ s : sections M ⊤, augment U M s = z :=
  GodementCover.rawAugment_exact U.opens U.covers M z hz

end Projective.GeometricCohomology.OrderedSections
