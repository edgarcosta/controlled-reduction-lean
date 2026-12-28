import PoleReduction.Toric.ToricCartierTwist
import PoleReduction.Toric.ToricLineSheafSections

/-!
# Global Laurent numerators on the torus complement

The global-section equivalence for a toric line sheaf is compatible with
restriction to the actual open `Spec R[M][1/f]`.  The proof evaluates the
coefficient of a global section on a cone chart and uses naturality of the
chart coefficient projection and of `Scheme.ΓSpecIso`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

omit [IsDomain R] in
private theorem geometricRowsTorus_global_coefficient
    {Q : Finset (s -> Int)} (a : F.CartierSupportData Q) (c : F.Cone)
    (z : SecR F.schemeBase (F.lineSheaf a) Top.top) :
    ∃ b : MvPolynomial s R, ∀ W : F.schemeGlueData.glued.Opens,
      (F.lineCoefficientProjection a c).app W
          ((F.lineSheaf a).val.map (homOfLE le_top).op z) =
        (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv b) := by
  let t := (F.lineCoefficientProjection a c).app Top.top z
  let b := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).hom t
  refine ⟨b, ?_⟩
  intro W
  have hn := PresheafOfModules.naturality_apply
    (F.lineCoefficientProjection a c).val
    (homOfLE (show W ≤ Top.top from le_top)).op z
  change (F.lineCoefficientProjection a c).app W
      ((F.lineSheaf a).val.map (homOfLE le_top).op z) =
    (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op t at hn
  refine hn.trans (congrArg
    ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op) ?_)
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).hom_inv_id t).symm

omit [IsDomain R] in
private theorem geometricRowsTorus_intersection_polynomial
    (I : FiniteOrderedCech.NonemptySet F.Cone) (c : F.Cone)
    (p : MvPolynomial s R) :
    (F.lineCoefficientRingIso I c).hom.hom
      ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv p)) =
      algebraMap (MvPolynomial s R)
        (Localization.Away (F.maximalInterElement I c)) p := by
  let A := CommRingCat.of (MvPolynomial s R)
  let C := CommRingCat.of (Localization.Away (F.maximalInterElement I c))
  let φ : A ⟶ C := CommRingCat.ofHom (algebraMap (MvPolynomial s R)
    (Localization.Away (F.maximalInterElement I c)))
  let k := F.toricIntersectionChartMap I c
  let V := F.schemeGlueData.ι c ⁻¹ᵁ F.toricIntersectionOpen I
  have hm : (F.schemeGlueData.U c).presheaf.map
      (homOfLE (show V ≤ ⊤ from le_top)).op ≫
        (F.lineCoefficientRingIso I c).hom =
      (Scheme.ΓSpecIso A).hom ≫ φ := by
    rw [F.lineCoefficientRingIso_hom, Scheme.Hom.map_appLE_assoc]
    have ht : k.appLE ⊤ ⊤ (by simp) = k.appTop := by
      exact (Scheme.Hom.app_eq_appLE (f := k) (U := ⊤)).symm
    rw [ht]
    exact Scheme.ΓSpecIso_naturality φ
  have h := ConcreteCategory.congr_hom hm ((Scheme.ΓSpecIso A).inv p)
  have hi := ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id p
  change (Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p) = p at hi
  change (F.lineCoefficientRingIso I c).hom.hom
      ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso A).inv p)) =
    algebraMap (MvPolynomial s R) (Localization.Away (F.maximalInterElement I c))
      ((Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p)) at h
  rw [hi] at h
  exact h

private theorem geometricRowsTorus_chart_polynomial
    (c : F.Cone) (p : MvPolynomial s R) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv p))) =
      algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        (F.chartToLaurent c p) := by
  let A := CommRingCat.of (MvPolynomial s R)
  let C := CommRingCat.of (Localization.Away f)
  let φ : A ⟶ C := CommRingCat.ofHom
    ((algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)).comp
      (F.chartToLaurent c).toRingHom)
  have hk : F.torusComplementChart c = Spec.map φ := by
    rw [torusComplementChart, torusChart, ← Spec.map_comp]
    rfl
  have hm : (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op ≫
      (F.torusComplementChart c).appLE
        (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
        (F.torusComplementChart_preimage c) ≫ (Scheme.ΓSpecIso C).hom =
      (Scheme.ΓSpecIso A).hom ≫ φ := by
    rw [Scheme.Hom.map_appLE_assoc]
    have ht : (F.torusComplementChart c).appLE ⊤ ⊤ (by simp) =
        (F.torusComplementChart c).appTop := by
      exact (Scheme.Hom.app_eq_appLE (f := F.torusComplementChart c) (U := ⊤)).symm
    rw [ht, hk]
    exact Scheme.ΓSpecIso_naturality φ
  have h := ConcreteCategory.congr_hom hm ((Scheme.ΓSpecIso A).inv p)
  have hi := ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id p
  change (Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p) = p at hi
  change (Scheme.ΓSpecIso C).hom
      ((F.torusComplementChart c).appLE
        (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
        (F.torusComplementChart_preimage c)
        ((F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso A).inv p))) =
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
      (F.chartToLaurent c ((Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv p))) at h
  rw [hi] at h
  exact h

/-- The Laurent numerator of a global line section, evaluated on the actual
torus complement, is its chart coefficient times its support character. -/
theorem geometricRows_line_sections_torusComplement
    {Q : Finset (s -> Int)} (a : F.CartierSupportData Q) (c : F.Cone)
    (z : SecR F.schemeBase (F.lineSheaf a) Top.top) :
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        ((F.toric_line_sections a z).val) =
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection a c).app F.torusComplementOpen.val
            ((F.lineSheaf a).val.map (homOfLE le_top).op z))) *
      algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        (AddMonoidAlgebra.single (a.q c) 1) := by
  classical
  obtain ⟨b, hb⟩ := F.geometricRowsTorus_global_coefficient a c z
  let I : FiniteOrderedCech.NonemptySet F.Cone :=
    ⟨{c}, Finset.singleton_nonempty c⟩
  have hc : c ∈ I.val := Finset.mem_singleton_self c
  have hI : F.lineSectionCoefficient a I c hc (F.toricGlobalRestriction a I z) =
      algebraMap (MvPolynomial s R) (Localization.Away (F.maximalInterElement I c)) b := by
    change (F.lineCoefficientRingIso I c).hom.hom
      ((F.lineCoefficientProjection a c).app (F.toricIntersectionOpen I)
        ((F.lineSheaf a).val.map (homOfLE le_top).op z)) = _
    rw [hb]
    exact F.geometricRowsTorus_intersection_polynomial I c b
  rw [F.toric_line_sections_coefficient a I c hc z, hI,
    F.lineIntersectionToLaurent_eq_existing, F.maximalInterToLaurent_algebraMap,
    map_mul, hb, F.geometricRowsTorus_chart_polynomial, mul_comm]

#print axioms geometricRows_line_sections_torusComplement

end Projective.ToricChart.SmoothFan
