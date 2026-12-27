import PoleReduction.Projective.ProjectiveChartLaurentMaps
import PoleReduction.Projective.GeometricNumeratorTransition
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! # Transport actual projective numerator transitions to Laurent coefficients

The original complement charts and overlaps map to the localization of the
homogeneous Laurent ring at the original equation. Their maps commute with
both actual restrictions. Over a domain and for a nonzero equation, localization
is injective on functions, so the proved geometric numerator transition holds
already in the Laurent polynomial ring. No assertion about cohomology
restriction injectivity is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- The chart equation is invertible in the original homogeneous Laurent complement. -/
theorem projectiveChart_equation_isUnit_inLaurentComplement (i : Fin (n + 2)) :
    IsUnit (algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f)
      (projectiveChartToLaurent R i (chartEquation R (n + 1) f hf i))) := by
  have he := congrArg
    (algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f))
    (Projective.normalizeLaurent_dehomogenize_nat R i d f hf)
  simp only [Projective.normalizeLaurent, map_mul] at he
  rw [projectiveChartToLaurent_equation]
  have hu : IsUnit (algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R)
      (CHK.LaurentComplementRing R f) (CHK.polynomialToLaurent R f)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [← he] at hu
  exact (IsUnit.mul_iff.mp hu).2

/-- The actual original complement chart maps to the original Laurent complement. -/
def projectiveComplementChartToLaurent (i : Fin (n + 2)) :
    ComplementChartRing R (n + 1) f hf i →ₐ[R] CHK.LaurentComplementRing R f :=
  IsLocalization.Away.liftAlgHom (chartEquation R (n + 1) f hf i)
    (f := (Algebra.algHom R (CHK.LaurentRing (ι := Fin (n + 2)) R)
      (CHK.LaurentComplementRing R f)).comp (projectiveChartToLaurent R i))
    (projectiveChart_equation_isUnit_inLaurentComplement R f hf i)

@[simp]
theorem projectiveComplementChartToLaurent_base (i : Fin (n + 2))
    (b : ChartRing R (n + 1) i) :
    projectiveComplementChartToLaurent R f hf i
        (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i) b) =
      algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f)
        (projectiveChartToLaurent R i b) := by
  exact IsLocalization.Away.lift_eq (S := ComplementChartRing R (n + 1) f hf i)
    (g := ((Algebra.algHom R (CHK.LaurentRing (ι := Fin (n + 2)) R)
      (CHK.LaurentComplementRing R f)).comp (projectiveChartToLaurent R i)).toRingHom)
    (chartEquation R (n + 1) f hf i)
    (projectiveChart_equation_isUnit_inLaurentComplement R f hf i) b

@[simp]
theorem projectiveComplementChartToLaurent_polynomial (i : Fin (n + 2))
    (b : MvPolynomial (Fin (n + 1)) R) :
    projectiveComplementChartToLaurent R f hf i
        (algebraMap (MvPolynomial (Fin (n + 1)) R)
          (ComplementChartRing R (n + 1) f hf i) b) =
      algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f)
        (Projective.chartPolynomialToLaurent R i b) := by
  change projectiveComplementChartToLaurent R f hf i
      (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        ((chartAlgEquivFin R (n + 1) i).symm b)) = _
  rw [projectiveComplementChartToLaurent_base, projectiveChartToLaurent_polynomial]

/-- The actual common complement overlap has the same Laurent target. -/
def projectiveComplementOverlapToLaurent (i j : Fin (n + 2)) :
    ComplementOverlapRing R (n + 1) f hf i j →ₐ[R] CHK.LaurentComplementRing R f :=
  IsLocalization.Away.liftAlgHom (overlapLeft R (n + 1) i j (chartEquation R (n + 1) f hf i))
    (f := (Algebra.algHom R (CHK.LaurentRing (ι := Fin (n + 2)) R)
      (CHK.LaurentComplementRing R f)).comp (projectiveOverlapToLaurent R i j)) (by
        change IsUnit (algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R)
          (CHK.LaurentComplementRing R f) (projectiveOverlapToLaurent R i j
            (overlapLeft R (n + 1) i j (chartEquation R (n + 1) f hf i))))
        rw [projectiveOverlapToLaurent_left]
        exact projectiveChart_equation_isUnit_inLaurentComplement R f hf i)

@[simp]
theorem projectiveComplementOverlapToLaurent_base (i j : Fin (n + 2))
    (b : OverlapRing R (n + 1) i j) :
    projectiveComplementOverlapToLaurent R f hf i j
        (algebraMap (OverlapRing R (n + 1) i j) (ComplementOverlapRing R (n + 1) f hf i j) b) =
      algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f)
        (projectiveOverlapToLaurent R i j b) := by
  simp only [projectiveComplementOverlapToLaurent, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

set_option maxHeartbeats 800000 in
/-- The map from the actual overlap agrees with the left chart map. -/
theorem projectiveComplementOverlapToLaurent_left (i j : Fin (n + 2))
    (b : ComplementChartRing R (n + 1) f hf i) :
    projectiveComplementOverlapToLaurent R f hf i j
        (complementOverlapLeft R (n + 1) f hf i j b) =
      projectiveComplementChartToLaurent R f hf i b := by
  have h : (projectiveComplementOverlapToLaurent R f hf i j).comp
      (complementOverlapLeft R (n + 1) f hf i j) = projectiveComplementChartToLaurent R f hf i := by
    apply IsLocalization.algHom_ext (Submonoid.powers (chartEquation R (n + 1) f hf i))
    apply AlgHom.ext
    intro a
    change projectiveComplementOverlapToLaurent R f hf i j
        (complementOverlapLeft R (n + 1) f hf i j
          (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i) a)) =
      projectiveComplementChartToLaurent R f hf i
        (algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i) a)
    rw [complementOverlapLeft_map, projectiveComplementOverlapToLaurent_base,
      projectiveOverlapToLaurent_left, projectiveComplementChartToLaurent_base]
  exact AlgHom.congr_fun h b

set_option maxHeartbeats 800000 in
/-- The map from the actual overlap agrees with the right chart map. -/
theorem projectiveComplementOverlapToLaurent_right (i j : Fin (n + 2))
    (b : ComplementChartRing R (n + 1) f hf j) :
    projectiveComplementOverlapToLaurent R f hf i j
        (complementOverlapRight R (n + 1) f hf i j b) =
      projectiveComplementChartToLaurent R f hf j b := by
  have h : (projectiveComplementOverlapToLaurent R f hf i j).comp
      (complementOverlapRight R (n + 1) f hf i j) =
        projectiveComplementChartToLaurent R f hf j := by
    apply IsLocalization.algHom_ext (Submonoid.powers (chartEquation R (n + 1) f hf j))
    apply AlgHom.ext
    intro a
    change projectiveComplementOverlapToLaurent R f hf i j
        (complementOverlapRight R (n + 1) f hf i j
          (algebraMap (ChartRing R (n + 1) j) (ComplementChartRing R (n + 1) f hf j) a)) =
      projectiveComplementChartToLaurent R f hf j
        (algebraMap (ChartRing R (n + 1) j) (ComplementChartRing R (n + 1) f hf j) a)
    rw [complementOverlapRight_map, projectiveComplementOverlapToLaurent_base,
      projectiveOverlapToLaurent_right, projectiveComplementChartToLaurent_base]
  exact AlgHom.congr_fun h b

@[simp]
theorem projectiveComplementOverlapToLaurent_scale (i j : Fin (n + 2)) :
    projectiveComplementOverlapToLaurent R f hf i j (complementOverlapScale R (n + 1) f hf i j) =
      algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R) (CHK.LaurentComplementRing R f)
        (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1)) := by
  rw [complementOverlapScale, projectiveComplementOverlapToLaurent_base,
    projectiveOverlapToLaurent_left, projectiveChartToLaurent_coordinate]

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
universe u
variable (R : Type u) [CommRing R] [IsDomain R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
include hf0

/-- The Laurent localization used for coefficient comparison is injective on functions. -/
theorem laurentComplement_algebraMap_injective :
    Function.Injective (algebraMap (CHK.LaurentRing (ι := Fin (n + 2)) R)
      (CHK.LaurentComplementRing R f)) := by
  have hne : CHK.polynomialToLaurent R f ≠ 0 := by
    simpa only [map_zero] using (CHK.polynomialToLaurent_injective R).ne hf0
  exact IsLocalization.injective (CHK.LaurentComplementRing R f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hne)

set_option maxHeartbeats 1600000 in
/-- Actual compatible polynomial numerators satisfy their twisted law before localizing at f. -/
theorem compatible_chartPolynomialNumerators_laurent_transition (m : ℕ)
    (w : complementCompatibleForms R f hf (n + 1))
    (b : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R)
    (hb : ∀ i, w.val i = (-1 : ℤ) ^ (i : ℕ) • chartPolynomialPoleForm R f hf i m (b i))
    (i j : Fin (n + 2)) :
    Projective.chartPolynomialToLaurent R i (b i) *
        (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) ^ (n + 2) =
      Projective.chartPolynomialToLaurent R j (b j) *
        (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) ^ (m * d) := by
  have h := congrArg (projectiveComplementOverlapToLaurent R f hf i j)
    (compatible_chartPolynomialNumerators_transition R f hf m w b hb i j)
  apply laurentComplement_algebraMap_injective R f hf0
  simpa only [map_mul, map_pow, projectiveComplementOverlapToLaurent_left,
    projectiveComplementOverlapToLaurent_right, projectiveComplementChartToLaurent_polynomial,
    projectiveComplementOverlapToLaurent_scale] using h

end Projective.DifferentialForms
