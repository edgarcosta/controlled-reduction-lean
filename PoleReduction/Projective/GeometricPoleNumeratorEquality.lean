import PoleReduction.Projective.GeometricPoleLaurentTransport
import PoleReduction.Projective.ComplementGeometricPoleComparison

/-! # Actual geometric top-form pole bounds equal homogeneous numerator bounds

Over a domain, for a nonzero homogeneous equation, every compatible bounded-pole
top form on the actual original projective charts comes from a homogeneous
polynomial of the required degree. The proof extracts ordinary chart
coefficients, derives their transition from differential-form compatibility,
and reconstructs the polynomial from actual coordinate localizations.

The resulting equality concerns the independently defined geometric form
filtration on the actual complement ring. Its images in the existing top
de Rham complex and after coefficient extension are consequently equal as
well. No injectivity of a torus restriction on cohomology is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R : Type u) [CommRing R] [IsDomain R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)

omit [IsDomain R] in
/-- A dehomogenized global numerator is the literal polynomial numerator on its chart. -/
theorem complementChartPoleForm_eq_chartPolynomial (i : Fin (n + 2))
    (m : ℕ) (B : Coordinates R (n + 1)) :
    complementChartPoleForm R f hf i B m =
      chartPolynomialPoleForm R f hf i m (dehomogenize R i B) := by
  simp only [complementChartPoleForm, chartPolynomialPoleForm,
    chartPolynomialPoleCoefficient, complementChart_map_dehomogenize,
    complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']

include hf0

set_option maxHeartbeats 1600000 in
-- Extracting the chart numerators and rewriting their homogeneous lifts dominate elaboration.
/-- Every geometrically bounded compatible top form has a homogeneous polynomial numerator. -/
theorem exists_complementCompatibleNumerator_of_geometricPole (m : ℕ)
    (w : complementCompatibleForms R f hf (n + 1))
    (hw : w ∈ complementCompatibleGeometricPoleForms R f hf (n + 1) m) :
    ∃ B : complementNumeratorSpace R n d m,
      complementCompatibleNumeratorLinear R f hf m B = w := by
  obtain ⟨b, hb⟩ := exists_compatible_chartPolynomialNumerators R f hf m w hw
  have ht := compatible_chartPolynomialNumerators_laurent_transition
    (n := n) (d := d) R f hf hf0 m w b hb
  have hrec := Projective.existsUnique_homogeneous_polynomial_of_laurent_chart_transitions
    (n := n) R (m * d) (n + 2) b
  have hex := hrec ht
  obtain ⟨B, hB, _⟩ := hex
  have hdeg : B.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ)) := by
    simpa only [Nat.cast_mul] using hB.1
  refine ⟨⟨B, hdeg⟩, ?_⟩
  apply Subtype.ext
  funext i
  change (-1 : ℤ) ^ (i : ℕ) • complementChartPoleForm R f hf i B m = w.val i
  rw [complementChartPoleForm_eq_chartPolynomial, hB.2 i]
  exact (hb i).symm

/-- Every actual global bounded-pole top form has the required homogeneous numerator. -/
theorem exists_complementGlobalNumerator_of_geometricPole (hd : 0 < d) (m : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) (n + 1))
    (hw : w ∈ complementGeometricPoleForms R f hf (n + 1) m) :
    ∃ B : complementNumeratorSpace R n d m,
      complementGlobalNumeratorLinear R f hf hd m B = w := by
  have hlocal :=
    (complementGlobalFormsEquiv_mem_geometricPoleForms R f hf hd (n + 1) m w).mpr hw
  obtain ⟨B, hB⟩ := exists_complementCompatibleNumerator_of_geometricPole R f hf hf0 m
    (complementGlobalFormsEquiv R f hf hd (n + 1) w) hlocal
  refine ⟨B, ?_⟩
  apply (complementGlobalFormsEquiv R f hf hd (n + 1)).injective
  simpa only [complementGlobalNumeratorLinear, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hB

/-- The actual homogeneous numerator image is exactly the independently defined geometric stage. -/
theorem complementGlobalNumerator_range_eq_geometricPoleForms (hd : 0 < d) (m : ℕ) :
    LinearMap.range (complementGlobalNumeratorLinear R f hf hd m) =
      complementGeometricPoleForms R f hf (n + 1) m := by
  apply le_antisymm
  · exact complementGlobalNumerator_range_le_geometricPoleForms R f hf hd m
  · intro w hw
    exact exists_complementGlobalNumerator_of_geometricPole R f hf hf0 hd m w hw

/-- Every actual global top de Rham class admits a homogeneous numerator representative. -/
theorem exists_complementGlobalNumerator_class (hd : 0 < d)
    (c : (complementGlobalDeRhamComplex R f hf hd).homology (n + 1)) :
    ∃ (m : ℕ) (B : complementNumeratorSpace R n d m),
      complementGlobalTopClass R f hf hd
        (complementGlobalNumeratorLinear R f hf hd m B) = c := by
  obtain ⟨w, hw⟩ := complementGlobalTopClass_surjective R f hf hd c
  obtain ⟨m, hm⟩ := exists_mem_complementGeometricPoleForms R f hf (n + 1) w
  obtain ⟨B, hB⟩ := exists_complementGlobalNumerator_of_geometricPole R f hf hf0 hd m w hm
  refine ⟨m, B, ?_⟩
  rw [hB]
  exact hw

/-- Geometric top cohomology stages are exactly the images of homogeneous numerator forms. -/
theorem complementGeometricPoleCohomology_eq_numeratorRange (hd : 0 < d) (m : ℕ) :
    complementGeometricPoleCohomology R f hf hd m =
      LinearMap.range ((complementGlobalTopClass R f hf hd).comp
        (complementGlobalNumeratorLinear R f hf hd m)) := by
  rw [complementGeometricPoleCohomology,
    ← complementGlobalNumerator_range_eq_geometricPoleForms R f hf hf0 hd m]
  exact LinearMap.range_comp _ _ |>.symm

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/--
Integral geometric and homogeneous numerator pole stages agree after actual coefficient extension.
-/
theorem complementNumeratorPoleSubmodule_eq_geometric (hd : 0 < d) (m : ℕ) :
    complementNumeratorPoleSubmodule R S f hf hd m =
      complementGeometricPoleSubmodule R f hf S hd m := by
  rw [complementNumeratorPoleSubmodule_eq_range, complementGeometricPoleSubmodule,
    complementGeometricPoleCohomology_eq_numeratorRange R f hf hf0 hd m]
  exact LinearMap.range_comp _ _

end BaseChange

end Projective.DifferentialForms
