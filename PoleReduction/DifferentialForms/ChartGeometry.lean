import PoleReduction.DifferentialForms.ChartAlgebra
import PoleReduction.DifferentialForms.ChartOverlap
import PoleReduction.DifferentialForms.IdealSheafGlue
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Maps from polynomial equation charts to the projective divisor

The equation charts are the actual open charts of the constructed divisor.
Their ideals agree on overlaps, and restriction of the global equation ideal
recovers each local principal ideal. Smoothness over the coefficient base thus
implies formal smoothness of the displayed polynomial quotient algebras.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open Projective.IdealGlue

namespace Projective.Hypersurface
universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial quotient chart has the intended coefficient structure map. -/
theorem chartZeroMap_toBase {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    chartZeroMap R n f hf i ≫ toBase R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (DivisorChartRing R n f hf i))) := by
  simp only [chartZeroMap, toBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  rfl

/-- Each equation chart maps into the constructed projective divisor. -/
def divisorChartMap {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : Spec (.of (DivisorChartRing R n f hf i)) ⟶ divisor R n f hf :=
  (chartZeroMap R n f hf i).toImage ≫
    Scheme.IdealSheafData.inclusion (iInf_le (fun j => (chartZeroMap R n f hf j).ker) i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- Factoring through the scheme-theoretic image requires expensive ideal-sheaf elaboration.
@[reassoc (attr := simp)]
theorem divisorChartMap_divisorι {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    divisorChartMap R n f hf i ≫ divisorι R n f hf = chartZeroMap R n f hf i := by
  simp only [divisorChartMap, divisorι, Category.assoc,
    Scheme.IdealSheafData.inclusion_subschemeι]
  exact Scheme.Hom.toImage_imageι _

theorem divisorChartMap_toBase {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    divisorChartMap R n f hf i ≫ divisorToBase R n f hf =
      Spec.map (CommRingCat.ofHom (algebraMap R (DivisorChartRing R n f hf i))) := by
  rw [divisorToBase, ← Category.assoc, divisorChartMap_divisorι, chartZeroMap_toBase]

def chartIdeal {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : (Spec (.of (ChartRing R n i))).IdealSheafData :=
  specIdeal (Ideal.span {chartEquation R n f hf i})

theorem chartZeroMap_ker {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    (chartZeroMap R n f hf i).ker = (chartIdeal R n f hf i).map
      (Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide)) := by
  rw [chartZeroMap, Scheme.Hom.ker_comp, ker_SpecQuotient]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem overlap_isPullback (i j : Fin (n + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (overlapLeft R n i j)))
      (Spec.map (CommRingCat.ofHom (overlapRight R n i j)))
      (Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide))
      (Proj.awayι (grading R n) (X j) (isHomogeneous_X R j) (by decide)) := by
  let e := (Proj.pullbackAwayιIso (grading R n) (isHomogeneous_X R i)
    (by decide : 0 < (1 : ℕ)) (isHomogeneous_X R j) (by decide : 0 < (1 : ℕ)) rfl).symm
  have h₁ : e.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (overlapLeft R n i j)) :=
    Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ rfl
  have h₂ : e.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (overlapRight R n i j)) :=
    Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ rfl
  refine IsPullback.of_iso_pullback ⟨?_⟩ e h₁ h₂
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]

theorem chartIdeal_overlap {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i j : Fin (n + 1)) :
    (chartIdeal R n f hf i).comap (Spec.map (CommRingCat.ofHom (overlapLeft R n i j))) =
      (chartIdeal R n f hf j).comap
        (Spec.map (CommRingCat.ofHom (overlapRight R n i j))) := by
  rw [chartIdeal, chartIdeal, comap_specIdeal, comap_specIdeal]
  exact congrArg specIdeal (overlap_equation_ideals R n f hf i j)

set_option backward.isDefEq.respectTransparency false in
theorem equationIdeal_comap_chart {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    (equationIdeal R n f hf).comap
      (Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide)) =
      chartIdeal R n f hf i := by
  rw [equationIdeal, comap_iInf_open]
  simp only [chartZeroMap_ker]
  apply le_antisymm
  · exact (iInf_le _ i).trans_eq (comap_map_open _ _)
  · apply le_iInf
    intro j
    rw [comap_map_of_isPullback_open _ _ _ _ _ (overlap_isPullback R n i j)]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr (chartIdeal_overlap R n f hf i j).le

instance divisorι_isClosedImmersion {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    IsClosedImmersion (divisorι R n f hf) := by
  exact inferInstanceAs (IsClosedImmersion (equationIdeal R n f hf).subschemeι)

set_option backward.isDefEq.respectTransparency false in
theorem divisorChart_isPullback {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {chartEquation R n f hf i}))))
      (divisorChartMap R n f hf i)
      (Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide))
      (divisorι R n f hf) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {chartEquation R n f hf i})))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of (ChartRing R n i)) _
  apply isPullback_of_isClosedImmersion
  · exact (divisorChartMap_divisorι R n f hf i).symm
  · rw [divisorι, Scheme.IdealSheafData.ker_subschemeι, equationIdeal_comap_chart,
      ker_SpecQuotient]
    rfl

set_option backward.isDefEq.respectTransparency false in
instance divisorChartMap_isOpenImmersion {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    IsOpenImmersion (divisorChartMap R n f hf i) :=
  MorphismProperty.of_isPullback (divisorChart_isPullback R n f hf i) inferInstance

theorem divisorChart_formallySmooth {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) :
    Algebra.FormallySmooth R (DivisorChartRing R n f hf i) := by
  have h : Smooth (divisorChartMap R n f hf i ≫ divisorToBase R n f hf) := inferInstance
  rw [divisorChartMap_toBase] at h
  exact RingHom.formallySmooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h).formallySmooth

theorem sliceDivisor_formallySmooth_of_smooth {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) :
    Algebra.FormallySmooth R (SliceDivisorRing R n f i) := by
  have := divisorChart_formallySmooth R n f hf i
  exact sliceDivisor_formallySmooth R n f hf i

end Projective.Hypersurface
