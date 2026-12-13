import PoleReduction.Projective.ProjectiveTotalCohomology
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.Algebra.Module.Torsion.Prod

/-!
# Integral torsion freeness for the actual projective Cech complexes

The standard intersection rings embed into the homogeneous Laurent ring.
The actual coordinate exterior bases then show that all integral chart form
modules are torsion free.  Finite products give the same statement for the
ordered rows and their signed totals.  The previously computed homology bases
give torsion freeness of their homology.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 3000] ambientStandardCechTotalFormsModule
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

private theorem integralTorsionFree_changeModule (M : Type) [AddCommGroup M]
    (m₁ m₂ : Module ℤ M) (h : @Module.IsTorsionFree ℤ M _ _ m₁) :
    @Module.IsTorsionFree ℤ M _ _ m₂ := by
  cases Subsingleton.elim m₁ m₂
  exact h

private theorem integralIntersection_torsionFree (n : Nat)
    (I : StandardIntersectionIndex n) :
    Module.IsTorsionFree ℤ (StandardIntersectionRing ℤ n I.val) := by
  exact Function.Injective.moduleIsTorsionFree
    (standardIntersectionToLaurent ℤ n I.val)
    (standardIntersectionToLaurent_injective ℤ n I.val)
    (fun r x => map_zsmul (standardIntersectionToLaurent ℤ n I.val) r x)

private theorem integralIntersectionForms_torsionFree (n : Nat)
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module.IsTorsionFree ℤ (Forms ℤ (StandardIntersectionRing ℤ n I.val) q) := by
  let A := StandardIntersectionRing ℤ n I.val
  let : Module.IsTorsionFree ℤ A := integralIntersection_torsionFree n I
  let : Module.Free A (Forms ℤ A q) :=
    Module.Free.of_basis
      ((standardIntersectionAnchorBasis ℤ n I I.anchor I.anchor_mem).exteriorPower q)
  exact Module.IsTorsionFree.trans A

private theorem integralCechForms_torsionFree (n a q : Nat) :
    Module.IsTorsionFree ℤ (AmbientStandardCechForms ℤ n a q) := by
  let : ∀ I : StandardCechIndex n a,
      Module ℤ (Forms ℤ (StandardIntersectionRing ℤ n I.val.val) q) :=
    fun I => coefficientModule ℤ (StandardIntersectionRing ℤ n I.val.val) q
  let : ∀ I : StandardCechIndex n a,
      Module.IsTorsionFree ℤ (Forms ℤ (StandardIntersectionRing ℤ n I.val.val) q) :=
    fun I => integralTorsionFree_changeModule _ _ _
      (integralIntersectionForms_torsionFree n I.val q)
  exact Pi.instModuleIsTorsionFree

private theorem integralCechTotalForms_torsionFree (n a q : Nat) :
    Module.IsTorsionFree ℤ (AmbientStandardCechTotalForms ℤ n a q) := by
  induction q generalizing a with
  | zero => exact integralCechForms_torsionFree n a 0
  | succ q ih =>
      let := integralCechForms_torsionFree n a (q + 1)
      let := ih (a + 1)
      exact Prod.moduleIsTorsionFree

/-- Every term of an actual integral projective Hodge row is torsion free. -/
theorem projectiveIntegralCech_term_torsionFree (n q a : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechComplex ℤ n q).X a) :=
  integralCechForms_torsionFree n a q

/-- Every term of the actual signed integral projective total is torsion free. -/
theorem projectiveIntegralCechTotal_term_torsionFree (n a m : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechTotalComplex ℤ n a).X m) :=
  integralCechTotalForms_torsionFree n a m

/-- The computed integral Hodge-row homology has no coefficient torsion. -/
theorem projectiveIntegralCech_homology_torsionFree (n q a : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechComplex ℤ n q).homology a) := by
  obtain ⟨b⟩ := exists_basis_ambientStandardCech_homology ℤ n a q
  exact b.isTorsionFree

/-- The computed integral de Rham total homology has no coefficient torsion. -/
theorem projectiveIntegralCechTotal_homology_torsionFree (n m : Nat) :
    Module.IsTorsionFree ℤ ((ambientStandardCechTotalComplex ℤ n 0).homology m) := by
  obtain ⟨b⟩ := exists_basis_ambientStandardCechTotal_homology ℤ n m
  exact b.isTorsionFree

end Projective.GeometricCohomology
