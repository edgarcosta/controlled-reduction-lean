import PoleReduction.DifferentialForms.ChartGeometry
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Support of the projective hypersurface

For a positive-degree homogeneous equation, the support of the constructed
divisor is exactly the complement of D_+(f). The result works over an arbitrary
commutative ring and does not discard nonreduced structure in the definition.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface
universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem charts_cover : (⨆ i, chart R n i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' (grading R n) (X : Fin (n + 1) → Coordinates R n)
    (fun i => ⟨1, isHomogeneous_X R i⟩)
  apply top_unique
  intro f _
  induction f using MvPolynomial.induction_on with
  | C r =>
    exact (Algebra.adjoin (grading R n 0)
      (Set.range (X : Fin (n + 1) → Coordinates R n))).algebraMap_mem (constants R n r)
  | add f g hf hg => exact Subalgebra.add_mem _ (hf (by trivial)) (hg (by trivial))
  | mul_X f i hf => exact Subalgebra.mul_mem _ (hf (by trivial)) (Algebra.subset_adjoin ⟨i, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
theorem chart_preimage_complement {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (i : Fin (n + 1)) :
    Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide) ⁻¹ᵁ
      complementOpen R n f = PrimeSpectrum.basicOpen (chartEquation R n f hf i) := by
  simpa only [complementOpen, Away.isLocalizationElem, pow_one, chartEquation] using
    Proj.awayι_preimage_basicOpen (𝒜 := grading R n) (isHomogeneous_X R i)
      (by decide : 0 < (1 : ℕ)) hf hd

set_option backward.isDefEq.respectTransparency false in
theorem chartZeroMap_range {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (i : Fin (n + 1)) :
    Set.range (chartZeroMap R n f hf i) =
      (complementOpen R n f : Set (space R n))ᶜ ∩ (chart R n i : Set (space R n)) := by
  have hq : Set.range (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {chartEquation R n f hf i})))) =
      (PrimeSpectrum.basicOpen (chartEquation R n f hf i) :
        Set (PrimeSpectrum (ChartRing R n i)))ᶜ := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk
      (Ideal.span {chartEquation R n f hf i}))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
    simp only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  change Set.range ((Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide)) ∘
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)))) = _
  rw [Set.range_comp, hq]
  have hp := congrArg (fun U : (Spec (.of (ChartRing R n i))).Opens =>
      (U : Set (Spec (.of (ChartRing R n i)))))
    (chart_preimage_complement R n f hf hd i)
  rw [← hp]
  change _ '' ((_ ⁻¹' (complementOpen R n f : Set (space R n)))ᶜ) = _
  rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range]
  congr 1
  exact congrArg (fun U : (space R n).Opens => (U : Set (space R n)))
    (Proj.opensRange_awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide))

instance chartZeroMap_quasiCompact {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : QuasiCompact (chartZeroMap R n f hf i) := by
  dsimp [chartZeroMap]
  infer_instance

theorem equationIdeal_support {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) :
    ((equationIdeal R n f hf).support : Set (space R n)) =
      (complementOpen R n f : Set (space R n))ᶜ := by
  rw [equationIdeal, Projective.IdealGlue.finite_support_iInf]
  simp only [Scheme.Hom.support_ker]
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro i
    rw [chartZeroMap_range R n f hf hd i]
    exact closure_minimal Set.inter_subset_left (complementOpen R n f).isOpen.isClosed_compl
  · intro x hx
    have hx' : x ∈ (⨆ i, chart R n i) := by rw [charts_cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    apply Set.mem_iUnion.mpr
    refine ⟨i, subset_closure ?_⟩
    rw [chartZeroMap_range R n f hf hd i]
    exact ⟨hx, hi⟩

set_option backward.isDefEq.respectTransparency false in
theorem divisorChartMap_opensRange {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    (divisorChartMap R n f hf i).opensRange = divisorι R n f hf ⁻¹ᵁ chart R n i := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (divisorChart_isPullback R n f hf i) ⊤
  simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange,
    Proj.opensRange_awayι, chart] using h

theorem divisorCharts_cover {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    (⨆ i, (divisorChartMap R n f hf i).opensRange) = ⊤ := by
  simp_rw [divisorChartMap_opensRange]
  apply top_unique
  intro x _
  have hx := (charts_cover R n).ge (Set.mem_univ ((divisorι R n f hf) x))
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

def divisorAffineOpenCover {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) :
    (divisor R n f hf).AffineOpenCover where
  I₀ := Fin (n + 1)
  X i := .of (DivisorChartRing R n f hf i)
  f i := divisorChartMap R n f hf i
  idx x := (TopologicalSpace.Opens.mem_iSup.mp
    ((divisorCharts_cover R n f hf).ge (Set.mem_univ x))).choose
  covers x := (TopologicalSpace.Opens.mem_iSup.mp
    ((divisorCharts_cover R n f hf).ge (Set.mem_univ x))).choose_spec

end Projective.Hypersurface
