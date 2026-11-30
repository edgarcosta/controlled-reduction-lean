import PoleReduction.DifferentialForms.ComplementChartAlgebra
import PoleReduction.DifferentialForms.ChartSupport

/-! # The original complement charts form an affine open cover

These maps land in the already constructed projective open D_+(f). The affine
rings are the same original chart localizations used by the de Rham comparison.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Inclusion of the localized original chart into projective space. -/
def complementChartι {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : Spec (.of (ComplementChartRing R n f hf i)) ⟶ space R n :=
  Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i))) ≫
    Proj.awayι _ _ (isHomogeneous_X R i) (by decide)

instance complementChartι_isOpenImmersion {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) : IsOpenImmersion (complementChartι R n f hf i) := by
  dsimp [complementChartι]
  infer_instance

theorem complementChartι_opensRange {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    (complementChartι R n f hf i).opensRange = chart R n i ⊓ complementOpen R n f := by
  have hl : (Spec.map (CommRingCat.ofHom
      (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)))).opensRange =
      PrimeSpectrum.basicOpen (chartEquation R n f hf i) := by
    apply TopologicalSpace.Opens.ext
    exact PrimeSpectrum.localization_away_comap_range _ _
  dsimp only [complementChartι]
  rw [Scheme.Hom.opensRange_comp, hl,
    ← chart_preimage_complement R n f hf hd i, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Proj.opensRange_awayι]
  rfl

/-- The localized chart maps into the original complement. -/
def complementChartMap {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (i : Fin (n + 1)) :
    Spec (.of (ComplementChartRing R n f hf i)) ⟶ complement R n f :=
  IsOpenImmersion.lift (complementOpen R n f).ι (complementChartι R n f hf i) (by
    rw [Scheme.Opens.range_ι]
    intro x hx
    have hx' : x ∈ (complementChartι R n f hf i).opensRange := hx
    rw [complementChartι_opensRange R n f hf hd i] at hx'
    exact hx'.2)

@[reassoc (attr := simp)]
theorem complementChartMap_ι {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (i : Fin (n + 1)) :
    complementChartMap R n f hf hd i ≫ (complementOpen R n f).ι =
      complementChartι R n f hf i := by
  simp [complementChartMap]

instance complementChartMap_isOpenImmersion {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    IsOpenImmersion (complementChartMap R n f hf hd i) := by
  have : IsOpenImmersion (complementChartMap R n f hf hd i ≫ (complementOpen R n f).ι) := by
    rw [complementChartMap_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (complementOpen R n f).ι

theorem complementChartMap_opensRange {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    (complementChartMap R n f hf hd i).opensRange =
      (complementOpen R n f).ι ⁻¹ᵁ chart R n i := by
  apply (complementOpen R n f).ι.image_injective
  dsimp only
  rw [← Scheme.Hom.opensRange_comp]
  simp only [complementChartMap_ι, complementChartι_opensRange R n f hf hd,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

/-- These affine charts cover the actual projective complement. -/
theorem complementCharts_cover {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) :
    (⨆ i, (complementChartMap R n f hf hd i).opensRange) = ⊤ := by
  simp_rw [complementChartMap_opensRange]
  apply top_unique
  intro x _
  have hx := (charts_cover R n).ge (Set.mem_univ ((complementOpen R n f).ι x))
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

/-- The affine open cover has precisely the original localized chart rings. -/
def complementAffineOpenCover {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) : (complement R n f).AffineOpenCover where
  I₀ := Fin (n + 1)
  X i := .of (ComplementChartRing R n f hf i)
  f i := complementChartMap R n f hf hd i
  idx x := (TopologicalSpace.Opens.mem_iSup.mp
    ((complementCharts_cover R n f hf hd).ge (Set.mem_univ x))).choose
  covers x := (TopologicalSpace.Opens.mem_iSup.mp
    ((complementCharts_cover R n f hf hd).ge (Set.mem_univ x))).choose_spec

/-- The chart structure morphism is the specified R-algebra map. -/
theorem complementChartMap_toBase {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    complementChartMap R n f hf hd i ≫ complementToBase R n f =
      Spec.map (CommRingCat.ofHom (algebraMap R (ComplementChartRing R n f hf i))) := by
  rw [complementToBase, ← Category.assoc, complementChartMap_ι]
  simp only [complementChartι, toBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

end Projective.Hypersurface
