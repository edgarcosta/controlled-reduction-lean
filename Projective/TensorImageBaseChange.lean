import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Scalar extension of actual ranges and quotients

Quotients commute with extension of scalars without a flatness hypothesis.
Flatness is used only to identify the tensor product of a submodule with
its image in the extended ambient module. The representative formulas
retain the original linear maps.
-/

noncomputable section

open scoped TensorProduct

namespace Projective.TensorImageBaseChange

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The extension of an image is the image of the extended map, without flatness. -/
theorem range_baseChange (f : M →ₗ[R] N) :
    (LinearMap.range f).baseChange S = LinearMap.range (f.baseChange S) := by
  have hf : f.baseChange S =
      ((LinearMap.range f).subtype.baseChange S).comp (f.rangeRestrict.baseChange S) := by
    rw [← LinearMap.baseChange_comp]
    rfl
  rw [hf]
  exact (LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr
      (LinearMap.baseChange_surjective S (LinearMap.surjective_rangeRestrict f)))).symm

variable {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
  [Module S M'] [Module S N']
  (f : M →ₗ[R] N) (g : M' →ₗ[S] N')
  (eM : S ⊗[R] M ≃ₗ[S] M') (eN : S ⊗[R] N ≃ₗ[S] N')
  (h : eN.toLinearMap.comp (f.baseChange S) = g.comp eM.toLinearMap)

include h in
/-- A commuting scalar-extension square identifies the actual image submodules. -/
theorem map_range_baseChange :
    ((LinearMap.range f).baseChange S).map eN.toLinearMap = LinearMap.range g := by
  rw [range_baseChange, ← LinearMap.range_comp, h, LinearEquiv.range_comp]

/-- A commuting scalar-extension square induces a quotient comparison without flatness. -/
def quotientRangeEquiv :
    S ⊗[R] (N ⧸ LinearMap.range f) ≃ₗ[S] N' ⧸ LinearMap.range g :=
  (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S (LinearMap.range f)).trans
    (Submodule.Quotient.equiv _ _ eN (map_range_baseChange R S f g eM eN h))

/-- The quotient comparison retains the original ambient tensor representative. -/
@[simp]
theorem quotientRangeEquiv_tmul_mk (s : S) (n : N) :
    quotientRangeEquiv R S f g eM eN h (s ⊗ₜ[R] (LinearMap.range f).mkQ n) =
      (LinearMap.range g).mkQ (eN (s ⊗ₜ[R] n)) := rfl

variable [Module.Flat R S]

/-- Under flatness the tensor product of an actual image is the target actual image. -/
def rangeEquiv : S ⊗[R] LinearMap.range f ≃ₗ[S] LinearMap.range g :=
  (Submodule.toBaseChange.toLinearEquiv S (LinearMap.range f)).trans
    (eN.ofSubmodules _ _ (map_range_baseChange R S f g eM eN h))

/-- The image comparison retains the actual ambient element of a pure tensor. -/
@[simp]
theorem rangeEquiv_tmul_coe (s : S) (n : LinearMap.range f) :
    (rangeEquiv R S f g eM eN h (s ⊗ₜ[R] n) : N') =
      eN (s ⊗ₜ[R] (n : N)) := rfl

/-- On original image representatives the comparison is the given commuting square. -/
@[simp]
theorem rangeEquiv_tmul_rangeRestrict (s : S) (m : M) :
    rangeEquiv R S f g eM eN h (s ⊗ₜ[R] f.rangeRestrict m) =
      g.rangeRestrict (eM (s ⊗ₜ[R] m)) := by
  apply Subtype.ext
  change eN (s ⊗ₜ[R] f m) = g (eM (s ⊗ₜ[R] m))
  exact LinearMap.congr_fun h (s ⊗ₜ[R] m)

end Projective.TensorImageBaseChange
