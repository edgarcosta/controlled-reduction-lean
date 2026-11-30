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
    Function.Surjective (complementGlobalTopClass R f hf hd) :=
  (complementGlobalTopIso R f hf hd).symm.toLinearEquiv.surjective.comp
    (Submodule.mkQ_surjective _)

/-- The geometric pole filtration on actual top de Rham cohomology. -/
def complementGeometricPoleCohomology (hd : 0 < d) (m : ℕ) :
    Submodule R ((complementGlobalDeRhamComplex R f hf hd).homology (n + 1)) :=
  (complementGeometricPoleForms R f hf (n + 1) m).map
    (complementGlobalTopClass R f hf hd)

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

end BaseChange

end Projective.DifferentialForms
