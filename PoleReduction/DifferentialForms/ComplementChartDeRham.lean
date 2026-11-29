import PoleReduction.DifferentialForms.ComplementChartAlgebra
import PoleReduction.DifferentialForms.LocalizedDeRhamEquiv
import PoleReduction.DifferentialForms.DeRhamChartReduction

/-! # De Rham reduction on the original projective complement chart rings

The complexes use the original homogeneous chart rings localized at the chart
equation. The polynomial comparison preserves top forms and their orientation.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous coordinates specialized to the original complement chart. -/
def complementChartSpecialization (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) : Coordinates R (n + 1) →ₐ[R] ComplementChartRing R (n + 1) f hf i :=
  (IsScalarTower.toAlgHom R (ChartRing R (n + 1) i) _).comp
    (chartSpecialization R (n + 1) i)

@[simp]
theorem complementChartSpecialization_X (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i j : Fin (n + 2)) :
    complementChartSpecialization R f hf i (X j) =
      algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (chartCoordinate R (n + 1) i j) := by
  simp [complementChartSpecialization, IsScalarTower.coe_toAlgHom']

@[simp]
theorem complementChartSpecialization_self (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartSpecialization R f hf i (X i) = 1 := by simp

/-- The ordered top form made from the original ratios X_j/X_i. -/
def complementChartVolume (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) : Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1) :=
  exteriorPower.ιMulti (ComplementChartRing R (n + 1) f hf i) (n + 1) (fun j =>
    D R _ (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
      (chartCoordinate R (n + 1) i (i.succAbove j))))

theorem complementChartVolume_eq_volumeForm (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartVolume R f hf i = volumeForm R (ComplementChartRing R (n + 1) f hf i) := by
  simp only [complementChartVolume, volumeForm, polynomialCoordinates, complementChart_map_X]

/-- Pullback along the localization equivalence preserves the ordered top form. -/
theorem complementChartAlgEquiv_volume (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (Localization.Away (dehomogenize R i f))
        (complementChartAlgEquiv R n f hf i).toAlgHom (n + 1)
        (complementChartVolume R f hf i) =
      volumeForm R (Localization.Away (dehomogenize R i f)) := by
  simp only [complementChartVolume, formMapOfHom_exact_wedge, AlgEquiv.coe_toAlgHom,
    complementChartAlgEquiv_map, chartAlgEquivFin_coordinate, volumeForm, polynomialCoordinates]

/-- The Euler volume pulls back with the expected (-1)^i orientation. -/
theorem complementChart_euler_orientation (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    formMapOfHom R (Coordinates R (n + 1)) (ComplementChartRing R (n + 1) f hf i)
        (complementChartSpecialization R f hf i) (n + 1)
        (eulerVolumeForm R (Coordinates R (n + 1))) =
      (-1 : ℤ) ^ (i : ℕ) • complementChartVolume R f hf i := by
  let P := Coordinates R (n + 1)
  let A := ComplementChartRing R (n + 1) f hf i
  let h := complementChartSpecialization R f hf i
  let : Algebra P A := h.toRingHom.toAlgebra
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  change formMap R P A (n + 1) (eulerVolumeForm R P) = _
  rw [formMap_eulerVolumeForm]
  have hi : polynomialCoordinates R A i = 1 := complementChartSpecialization_self R f hf i
  rw [eulerVolumeForm_of_coordinate_eq_one R A i hi]
  congr 1
  change exteriorPower.ιMulti A (n + 1) _ = exteriorPower.ιMulti A (n + 1) _
  congr 1
  funext j
  change D R A (complementChartSpecialization R f hf i (X (i.succAbove j))) = _
  rw [complementChartSpecialization_X]

/-- A pole form written using the original chart equation and chart coordinates. -/
def complementChartPoleForm (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (k : ℕ) :
    Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1) :=
  (complementChartSpecialization R f hf i b *
    IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
      (chartEquation R (n + 1) f hf i) ^ k) • complementChartVolume R f hf i

/-- Agreement with the pole forms used by the checked affine reduction theorem. -/
theorem complementChartPoleForm_eq (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (k : ℕ) :
    complementChartPoleForm R f hf i b k =
      poleForm R (ComplementChartRing R (n + 1) f hf i)
        (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
          (dehomogenize R i f)) (dehomogenize R i b) k := by
  simp only [complementChartPoleForm, poleForm, complementChart_invSelf,
    complementChartVolume_eq_volumeForm, complementChart_map_dehomogenize,
    complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']

/-- The complex comparison carries the original rational pole form to the affine one. -/
theorem complementChartAlgEquiv_poleForm (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (k : ℕ) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (Localization.Away (dehomogenize R i f))
        (complementChartAlgEquiv R n f hf i).toAlgHom (n + 1)
        (complementChartPoleForm R f hf i b k) =
      poleForm R (Localization.Away (dehomogenize R i f))
        (IsLocalization.Away.invSelf (S := Localization.Away (dehomogenize R i f))
          (dehomogenize R i f)) (dehomogenize R i b) k := by
  simp only [complementChartPoleForm, formMapOfHom_smul, map_mul, map_pow,
    AlgEquiv.coe_toAlgHom, complementChartAlgEquiv_invSelf, complementChartAlgEquiv_volume,
    complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    complementChartAlgEquiv_map, chartAlgEquivFin_specialization, poleForm]

/-- A homogeneous numerator is its original degree-zero chart fraction. -/
theorem complementChartPoleForm_homogeneous (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) {m : ℕ} (b : Coordinates R (n + 1))
    (hb : b.IsHomogeneous m) (k : ℕ) :
    complementChartPoleForm R f hf i b k =
      (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
          (chartEquation R (n + 1) b hb i) *
        IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
          (chartEquation R (n + 1) f hf i) ^ k) • complementChartVolume R f hf i := by
  simp only [complementChartPoleForm, complementChartSpecialization, AlgHom.comp_apply,
    IsScalarTower.coe_toAlgHom', chartSpecialization_homogeneous R n b hb i]

/-- The de Rham complex on the actual original complement chart ring. -/
abbrev complementChartDeRhamComplex (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) : CochainComplex (ModuleCat R) ℕ :=
  localizedDeRhamComplex R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f)

/-- Ordered coordinate comparison is an isomorphism of actual complexes. -/
def complementChartDeRhamIso (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartDeRhamComplex R f hf i ≅
      localizedDeRhamComplex R (Localization.Away (dehomogenize R i f)) (dehomogenize R i f) :=
  localizedDeRhamIso R (ComplementChartRing R (n + 1) f hf i)
    (Localization.Away (dehomogenize R i f)) (dehomogenize R i f) (dehomogenize R i f)
    (complementChartAlgEquiv R n f hf i)

/-- Hence the two chart presentations have canonically isomorphic cohomology in every degree. -/
def complementChartCohomologyIso (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (q : ℕ) :
    (complementChartDeRhamComplex R f hf i).homology q ≅
      (localizedDeRhamComplex R (Localization.Away (dehomogenize R i f))
        (dehomogenize R i f)).homology q :=
  HomologicalComplex.homologyMapIso (complementChartDeRhamIso R f hf i) q

/-- The top class of a form on the original complement chart. -/
abbrev complementChartClass (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :=
  topDeRhamClass R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) n (by simp)

/-- Fixed-splitting pole reduction in the top cohomology of an original projective chart. -/
theorem complementChart_splitting_reduction {m : ℕ}
    (f : Coordinates R (n + 1)) (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m)
    (i : Fin (n + 2)) (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    k • complementChartClass R f hf i (complementChartPoleForm R f hf i b.val (k + 1)) =
      complementChartClass R f hf i
        (complementChartPoleForm R f hf i (s.reductionOperator b) k) := by
  simp only [complementChartPoleForm_eq, complementChartClass]
  exact dehomogenized_splitting_deRham_reduction R (ComplementChartRing R (n + 1) f hf i)
    i f hd hf s b k hm

/-- The difference in the reduction step has a primitive on this actual chart. -/
theorem complementChart_reduction_has_primitive {m : ℕ}
    (f : Coordinates R (n + 1)) (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m)
    (i : Fin (n + 2)) (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    ∃ η : Forms R (ComplementChartRing R (n + 1) f hf i) n,
      exteriorDerivative R (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) n η =
        k • complementChartPoleForm R f hf i b.val (k + 1) -
          complementChartPoleForm R f hf i (s.reductionOperator b) k := by
  change _ ∈ LinearMap.range (exteriorDerivative R
    (ComplementChartRing R (n + 1) f hf i) (dehomogenize R i f) n)
  rw [range_exteriorDerivative]
  apply (topDeRhamClass_eq_iff R (ComplementChartRing R (n + 1) f hf i)
    (dehomogenize R i f) n (by simp) _ _).mp
  simpa only [map_nsmul] using complementChart_splitting_reduction R f hd hf s i b k hm

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 1600000 in
-- Original homogeneous chart rings add several coefficient-ring scalar towers.
/-- Smoothness supplies one integral splitting on all original complement chart cohomologies. -/
theorem witt_splitting_reduces_original_charts {m : ℕ}
    (f : Coordinates (WittVector p K) (n + 1))
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) (n + 1) f hf)]
    (hd : ¬p ∣ d) (hcut : (n + 2) * (d - 2) < m) :
    ∃ s : Koszul.HomogeneousSplitting
        (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m,
      (∀ b : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ),
        (s.reductionOperator b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
          ((m : ℤ) - (d : ℤ))) ∧
      ∀ (i : Fin (n + 2))
        (b : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ))
        (k : ℕ), m + (n + 2) = (k + 1) * d →
        k • complementChartClass (WittVector p K) f hf i
            (complementChartPoleForm (WittVector p K) f hf i b.val (k + 1)) =
          complementChartClass (WittVector p K) f hf i
            (complementChartPoleForm (WittVector p K) f hf i (s.reductionOperator b) k) := by
  obtain ⟨s, hs, _⟩ := witt_splitting_reduces_all_charts_of_smooth f hf h0 hd hcut
  refine ⟨s, hs, ?_⟩
  intro i b k hm
  have hdpos : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    exact hd (by simp [this])
  exact complementChart_splitting_reduction (WittVector p K) f hdpos hf s i b k hm

end Projective.DifferentialForms
