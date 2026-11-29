import PoleReduction.DifferentialForms.ComplementGlobalAlgebra
import PoleReduction.DifferentialForms.ComplementOverlapGeometry

/-! # The principal affine cover of the global complement ring

The algebraic restrictions are the actual original chart inclusions. Their
principal elements generate the unit ideal, and both overlap restrictions
agree on the global ring.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

@[reassoc]
theorem complementChartHomogeneousEquiv_spec {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (complementChartHomogeneousEquiv R n f hf i).toRingHom) ≫
        complementChartι R n f hf i =
      Proj.awayι (grading R n) (X i * f) ((isHomogeneous_X R i).mul hf)
        (by omega : 0 < 1 + d) := by
  have he : (complementChartHomogeneousEquiv R n f hf i).toRingHom.comp
      (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i)) =
        awayMap (grading R n) hf rfl :=
    RingHom.ext (complementChartHomogeneousEquiv_map R n f hf i)
  dsimp only [complementChartι]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  exact Proj.SpecMap_awayMap_awayι (grading R n) (isHomogeneous_X R i) (by decide) hf rfl

/-- The restriction ring map induces the original chart inclusion into D_+(f). -/
@[reassoc]
theorem complementRestriction_spec {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom) ≫
        (complementIso R n f hf hd).inv =
      complementChartMap R n f hf hd i := by
  apply (cancel_mono (complementOpen R n f).ι).mp
  rw [Category.assoc, complementChartMap_ι]
  change Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom) ≫
      Proj.awayι (grading R n) f hf hd = _
  let e := complementChartHomogeneousEquiv R n f hf i
  have hr : (complementRestriction R n f hf i).toRingHom =
      e.symm.toRingHom.comp
        (awayMap (grading R n) (isHomogeneous_X R i) (mul_comm _ _)) := rfl
  rw [hr, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Proj.awayι (grading R n) (X i * f) ((isHomogeneous_X R i).mul hf)
      (by omega : 0 < 1 + d) = _
  rw [← complementChartHomogeneousEquiv_spec R n f hf i, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hi : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext e.symm_apply_apply
  rw [hi]
  simp

@[reassoc]
theorem complementChartMap_global {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    complementChartMap R n f hf hd i ≫ (complementIso R n f hf hd).hom =
      Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom) := by
  rw [← complementRestriction_spec R n f hf hd i, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem complementRestriction_range {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 1)) :
    Set.range (PrimeSpectrum.comap (complementRestriction R n f hf i).toRingHom) =
      (PrimeSpectrum.basicOpen (complementChartElement R n f hf i) :
        Set (PrimeSpectrum (ComplementRing R n f))) := by
  let := complementChart_global_isLocalization R n f hf hd i
  exact PrimeSpectrum.localization_away_comap_range _ _

/-- The principal opens X_i^d/f cover the spectrum of the global complement ring. -/
theorem complementChartElements_cover {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) :
    (⨆ i, PrimeSpectrum.basicOpen (complementChartElement R n f hf i)) = ⊤ := by
  have hi (i : Fin (n + 1)) : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom)) := by
    rw [← complementChartMap_global R n f hf hd i]
    infer_instance
  have he (i : Fin (n + 1)) :
      (Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom)).opensRange =
        PrimeSpectrum.basicOpen (complementChartElement R n f hf i) := by
    apply TopologicalSpace.Opens.ext
    exact complementRestriction_range R n f hf hd i
  simp_rw [← he, ← complementChartMap_global R n f hf hd, Scheme.Hom.opensRange_comp]
  rw [← Scheme.Hom.image_iSup, complementCharts_cover R n f hf hd,
    Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso]

/-- These actual principal chart elements generate the unit ideal. -/
theorem complementChartElements_span {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) :
    Ideal.span (Set.range (complementChartElement R n f hf)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (complementChartElements_cover R n f hf hd)

/-- The existing overlap maps agree on restriction of every global function. -/
theorem complementRestriction_overlap {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i j : Fin (n + 1)) :
    (complementOverlapLeft R n f hf i j).comp (complementRestriction R n f hf i) =
      (complementOverlapRight R n f hf i j).comp (complementRestriction R n f hf j) := by
  have h := congrArg (fun a => a ≫ (complementIso R n f hf hd).hom)
    (complementOverlap_isPullback R n f hf hd i j).w
  simp only [Category.assoc, complementChartMap_global] at h
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp] at h
  have he := Spec.map_injective h
  exact AlgHom.ext (fun a => congrArg (fun g => g.hom a) he)

end Projective.Hypersurface
