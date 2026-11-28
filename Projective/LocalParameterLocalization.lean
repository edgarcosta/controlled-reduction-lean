import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.Basic

/-!
# Localizing the ambient ring of a smooth divisor

The actual quotient after ambient localization is a localization of the
original quotient. Formal smoothness over the original coefficient ring
and regularity of the original parameter therefore survive this restriction.
No normal splitting or invertibility of an integer is used.
-/

noncomputable section

open scoped TensorProduct

namespace Projective.LocalParameterLocalization

universe u v w
variable (R : Type u) (P : Type v) (Q : Type w)
  [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]

/-- The canonical map on quotient algebras preserves the original base action. -/
local instance quotientScalarTower (I : Ideal P) :
    IsScalarTower R (P ⧸ I) (Q ⧸ I.map (algebraMap P Q)) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change Ideal.Quotient.mk (I.map (algebraMap P Q)) (algebraMap R Q r) =
      Ideal.Quotient.mk (I.map (algebraMap P Q))
        (algebraMap P Q (algebraMap R P r))
    rw [← IsScalarTower.algebraMap_apply R P Q]

/-- Quotienting an actual localization gives the corresponding localization
of the original quotient, with its canonical quotient algebra map. -/
theorem quotient_isLocalization (z : P) [IsLocalization.Away z Q] (I : Ideal P) :
    IsLocalization.Away (algebraMap P (P ⧸ I) z)
      (Q ⧸ I.map (algebraMap P Q)) := by
  have : IsLocalization.Away (algebraMap P (P ⧸ I) z) ((P ⧸ I) ⊗[P] Q) :=
    inferInstance
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (algebraMap P (P ⧸ I) z))
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Q I).symm

/-- Formal smoothness of the divisor quotient is preserved by ambient localization. -/
theorem quotient_formallySmooth (z : P) [IsLocalization.Away z Q] (I : Ideal P)
    [Algebra.FormallySmooth R (P ⧸ I)] :
    Algebra.FormallySmooth R (Q ⧸ I.map (algebraMap P Q)) := by
  have := quotient_isLocalization P Q z I
  have : Algebra.FormallySmooth (P ⧸ I) (Q ⧸ I.map (algebraMap P Q)) :=
    Algebra.FormallySmooth.of_isLocalization
      (Submonoid.powers (algebraMap P (P ⧸ I) z))
  exact Algebra.FormallySmooth.comp R (P ⧸ I) (Q ⧸ I.map (algebraMap P Q))

/-- The equation of the restricted divisor generates the extended principal ideal. -/
theorem parameterIdeal_map (t : P) :
    (Ideal.span ({t} : Set P)).map (algebraMap P Q) =
      Ideal.span ({algebraMap P Q t} : Set Q) := by
  rw [Ideal.map_span]
  simp only [Set.image_singleton]

/-- The actual principal quotient remains formally smooth over the original base. -/
theorem divisor_formallySmooth (z t : P) [IsLocalization.Away z Q]
    [Algebra.FormallySmooth R (P ⧸ Ideal.span ({t} : Set P))] :
    Algebra.FormallySmooth R (Q ⧸ Ideal.span ({algebraMap P Q t} : Set Q)) := by
  have := quotient_formallySmooth R P Q z (Ideal.span {t})
  exact Algebra.FormallySmooth.of_equiv
    (Ideal.quotientEquivAlgOfEq R (parameterIdeal_map P Q t))

/-- A regular parameter stays regular after localizing the ambient ring. -/
theorem parameter_mul_injective (z t : P) [IsLocalization.Away z Q]
    (ht : Function.Injective (fun x : P => t * x)) :
    Function.Injective (fun x : Q => algebraMap P Q t * x) := by
  have hreg : IsRegular t := isRegular_iff.mpr ⟨ht, fun a b h => ht (by
    simpa only [mul_comm] using h)⟩
  have hmem : algebraMap P Q t ∈ nonZeroDivisors Q :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers z) Q
      hreg.mem_nonZeroDivisors
  exact (isRegular_iff.mp (isRegular_iff_mem_nonZeroDivisors.mpr hmem)).1

end Projective.LocalParameterLocalization
