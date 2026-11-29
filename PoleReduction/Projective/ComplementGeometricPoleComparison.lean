import PoleReduction.Projective.ComplementGeometricPoleFiltration
import PoleReduction.DifferentialForms.ComplementNumeratorBaseChange

/-! # Numerator classes and the independent geometric pole filtration

Homogeneous numerator classes lie in the geometric pole stage defined by
regular extension of actual chart forms. The geometric stages exhaust actual
top cohomology. Equality with the homogeneous numerator stages remains a
separate reconstruction statement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R : Type u) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- Homogeneous numerator forms satisfy the independent geometric pole bound. -/
theorem complementGlobalNumeratorLinear_mem_geometricPoleForms (hd : 0 < d)
    (m : ℕ) (b : complementNumeratorSpace R n d m) :
    complementGlobalNumeratorLinear R f hf hd m b ∈
      complementGeometricPoleForms R f hf (n + 1) m := by
  rw [mem_complementGeometricPoleForms_iff]
  intro i
  rw [complementGlobalNumeratorLinear_restrict]
  have h := (complementChartPoleForms R f hf i (n + 1) m).smul_mem
    ((((-1 : ℤ) ^ (i : ℕ)) : ℤ) : R) (complementChartPoleForm_mem R f hf i b.val m)
  simpa only [Int.cast_smul_eq_zsmul] using h

/-- In particular the actual homogeneous numerator image lies in the geometric form stage. -/
theorem complementGlobalNumerator_range_le_geometricPoleForms (hd : 0 < d) (m : ℕ) :
    LinearMap.range (complementGlobalNumeratorLinear R f hf hd m) ≤
      complementGeometricPoleForms R f hf (n + 1) m := by
  rintro _ ⟨b, rfl⟩
  exact complementGlobalNumeratorLinear_mem_geometricPoleForms R f hf hd m b

/-- Every actual top cohomology class is represented by an actual global top form. -/
theorem complementGlobalTopClass_surjective (hd : 0 < d) :
    Function.Surjective (complementGlobalTopClass R f hf hd) := by
  exact (complementGlobalTopIso R f hf hd).symm.toLinearEquiv.surjective.comp
    (Submodule.mkQ_surjective _)

/-- The geometric pole filtration on actual top de Rham cohomology. -/
def complementGeometricPoleCohomology (hd : 0 < d) (m : ℕ) :
    Submodule R ((complementGlobalDeRhamComplex R f hf hd).homology (n + 1)) :=
  (complementGeometricPoleForms R f hf (n + 1) m).map
    (complementGlobalTopClass R f hf hd)

/-- Geometric pole classes increase with their allowed pole order. -/
theorem complementGeometricPoleCohomology_mono (hd : 0 < d) :
    Monotone (complementGeometricPoleCohomology R f hf hd) := by
  intro m k hmk
  exact Submodule.map_mono (complementGeometricPoleForms_mono R f hf (n + 1) hmk)

/-- Every top cohomology class has a finite geometric pole representative. -/
theorem exists_mem_complementGeometricPoleCohomology (hd : 0 < d)
    (c : (complementGlobalDeRhamComplex R f hf hd).homology (n + 1)) :
    ∃ m : ℕ, c ∈ complementGeometricPoleCohomology R f hf hd m := by
  obtain ⟨w, rfl⟩ := complementGlobalTopClass_surjective R f hf hd c
  obtain ⟨m, hm⟩ := exists_mem_complementGeometricPoleForms R f hf (n + 1) w
  exact ⟨m, w, hm, rfl⟩

/-- The independently defined geometric pole filtration exhausts actual top cohomology. -/
theorem iSup_complementGeometricPoleCohomology (hd : 0 < d) :
    (⨆ m : ℕ, complementGeometricPoleCohomology R f hf hd m) = ⊤ := by
  apply top_unique
  intro c _
  obtain ⟨m, hm⟩ := exists_mem_complementGeometricPoleCohomology R f hf hd c
  exact (le_iSup (complementGeometricPoleCohomology R f hf hd) m) hm

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]
attribute [local instance] complementCoefficientAlgebra complementCoefficientTower
attribute [local instance] complementBaseChangeAlgebra complementBaseChangeTower
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Integral geometric pole classes after the actual coefficient-extension map. -/
def complementGeometricPoleSubmodule (hd : 0 < d) (m : ℕ) :
    Submodule R
      ((complementGlobalDeRhamComplex S (MvPolynomial.map (algebraMap R S) f)
        (hf.map (algebraMap R S)) hd).homology (n + 1)) :=
  (complementGeometricPoleCohomology R f hf hd m).map
    (complementBaseChangeTopMap R S f hf hd)

/-- Existing integral numerator bounds refer to a submodule of the independent geometric stage. -/
theorem complementNumeratorPoleSubmodule_le_geometric (hd : 0 < d) (m : ℕ) :
    complementNumeratorPoleSubmodule R S f hf hd m ≤
      complementGeometricPoleSubmodule R f hf S hd m := by
  rw [complementNumeratorPoleSubmodule_eq_range]
  rintro _ ⟨b, rfl⟩
  refine ⟨complementGlobalTopClass R f hf hd
    (complementGlobalNumeratorLinear R f hf hd m b), ?_, rfl⟩
  exact ⟨complementGlobalNumeratorLinear R f hf hd m b,
    complementGlobalNumeratorLinear_mem_geometricPoleForms R f hf hd m b, rfl⟩

/-- Coefficient extension preserves the increasing geometric pole filtration. -/
theorem complementGeometricPoleSubmodule_mono (hd : 0 < d) :
    Monotone (complementGeometricPoleSubmodule R f hf S hd) := by
  intro m k hmk
  exact Submodule.map_mono (complementGeometricPoleCohomology_mono R f hf hd hmk)

/-- Every class in the integral coefficient-extension image has a finite geometric pole bound. -/
theorem exists_mem_complementGeometricPoleSubmodule (hd : 0 < d)
    (c : (complementGlobalDeRhamComplex R f hf hd).homology (n + 1)) :
    ∃ m : ℕ, complementBaseChangeTopMap R S f hf hd c ∈
      complementGeometricPoleSubmodule R f hf S hd m := by
  obtain ⟨m, hm⟩ := exists_mem_complementGeometricPoleCohomology R f hf hd c
  exact ⟨m, c, hm, rfl⟩

end BaseChange

end Projective.DifferentialForms
