import PoleReduction.DifferentialForms.ComplementGlobalGeometry
import Mathlib.RingTheory.Localization.BaseChange

/-! # The actual overlaps are base changes of the global principal localizations -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original overlap ring is the pushout of the restrictions from the global ring. -/
theorem complementOverlap_global_isPushout {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i j : Fin (n + 1)) :
    IsPushout
      (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom)
      (CommRingCat.ofHom (complementRestriction R n f hf j).toRingHom)
      (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom)
      (CommRingCat.ofHom (complementOverlapRight R n f hf i j).toRingHom) := by
  have h : IsPullback
      (Spec.map (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom))
      (Spec.map (CommRingCat.ofHom (complementOverlapRight R n f hf i j).toRingHom))
      (Spec.map (CommRingCat.ofHom (complementRestriction R n f hf i).toRingHom))
      (Spec.map (CommRingCat.ofHom (complementRestriction R n f hf j).toRingHom)) := by
    apply (complementOverlap_isPullback R n f hf hd i j).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (complementIso R n f hf hd)
    · simp
    · simp
    · simpa using complementChartMap_global R n f hf hd i
    · simpa using complementChartMap_global R n f hf hd j
  exact (IsPullback.of_map_of_faithful Scheme.Spec h).unop.flip

/-- Restriction to the overlap localizes the right chart at the left global chart element. -/
theorem complementOverlapRight_global_isLocalization {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i j : Fin (n + 1)) :
    letI : Algebra (ComplementChartRing R n f hf j) (ComplementOverlapRing R n f hf i j) :=
      (complementOverlapRight R n f hf i j).toAlgebra
    IsLocalization.Away
      (complementRestriction R n f hf j (complementChartElement R n f hf i))
      (ComplementOverlapRing R n f hf i j) := by
  let : Algebra (ComplementChartRing R n f hf j) (ComplementOverlapRing R n f hf i j) :=
    (complementOverlapRight R n f hf i j).toAlgebra
  let : Algebra (ComplementChartRing R n f hf i) (ComplementOverlapRing R n f hf i j) :=
    (complementOverlapLeft R n f hf i j).toAlgebra
  let : Algebra (ComplementRing R n f) (ComplementOverlapRing R n f hf i j) :=
    ((complementOverlapLeft R n f hf i j).comp (complementRestriction R n f hf i)).toAlgebra
  have : IsScalarTower (ComplementRing R n f) (ComplementChartRing R n f hf i)
      (ComplementOverlapRing R n f hf i j) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (ComplementRing R n f) (ComplementChartRing R n f hf j)
      (ComplementOverlapRing R n f hf i j) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact AlgHom.congr_fun (complementRestriction_overlap R n f hf hd i j) a
  let := complementChart_global_isLocalization R n f hf hd i
  have hpo : Algebra.IsPushout (ComplementRing R n f) (ComplementChartRing R n f hf j)
      (ComplementChartRing R n f hf i) (ComplementOverlapRing R n f hf i j) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (complementOverlap_global_isPushout R n f hf hd i j).flip
  have hloc := (Algebra.isLocalization_iff_isPushout
    (Submonoid.powers (complementChartElement R n f hf i))
    (ComplementChartRing R n f hf i)).mpr hpo
  simp only [Algebra.algebraMapSubmonoid_powers] at hloc
  convert hloc using 1

end Projective.Hypersurface
