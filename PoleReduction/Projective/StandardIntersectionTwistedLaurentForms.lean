import PoleReduction.Projective.StandardIntersectionLaurentCoordinates
import PoleReduction.Projective.StandardIntersectionLaurentHomogeneity
import PoleReduction.Projective.AmbientStandardCechComplex

/-!
# Actual twisted intersection forms in homogeneous Laurent coordinates

The numerator module on each intersection is the original regular form
module. Transition multiplies by the inverse coordinate-unit power for
O(t). Multiplication by the anchor coordinate to power t gives a compatible
injective common Laurent embedding, homogeneous of degree t.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul principalPartBaseChangeCoefficientTower

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- The literal O(t) numerator transition on the original ambient regular forms. -/
def standardIntersectionTwistedFormRestriction (t q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    Forms R (StandardIntersectionRing R n I.val) q →ₗ[R]
      Forms R (StandardIntersectionRing R n J.val) q where
  toFun w := (↑(standardIntersectionCoordinateUnit R n J I.anchor J.anchor
      (hIJ I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R n J.val) ^ t •
    ambientStandardCechRestriction R n q hIJ w
  map_add' w v := by rw [map_add, smul_add]
  map_smul' r w := by rw [map_smul]; exact smul_comm _ _ _

/-- A regular numerator for O(t) is embedded with its literal homogeneous anchor power. -/
def standardIntersectionTwistedFormToLaurent (t q : Nat) (I : StandardIntersectionIndex n) :
    Forms R (StandardIntersectionRing R n I.val) q →ₗ[R] Forms R L q where
  toFun w := (CHK.laurentCoordinateUnit R I.anchor : L) ^ t •
    standardIntersectionFormToLaurent R n I q w
  map_add' w v := by rw [map_add, smul_add]
  map_smul' r w := by rw [map_smul]; exact smul_comm _ _ _

@[simp]
theorem standardIntersectionTwistedFormToLaurent_apply (t q : Nat)
    (I : StandardIntersectionIndex n) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionTwistedFormToLaurent R n t q I w =
      (CHK.laurentCoordinateUnit R I.anchor : L) ^ t •
        standardIntersectionFormToLaurent R n I q w := rfl

/-- Twisting by a Laurent unit preserves injectivity of actual form pullback. -/
theorem standardIntersectionTwistedFormToLaurent_injective (t q : Nat)
    (I : StandardIntersectionIndex (n + 1)) :
    Function.Injective (standardIntersectionTwistedFormToLaurent R (n + 1) t q I) := by
  intro w v h
  apply standardIntersectionFormToLaurent_injective R n I q
  have hs := congrArg (fun z : Forms R (CHK.LaurentRing (ι := Fin (n + 2)) R) q =>
    (↑(CHK.laurentCoordinateUnit R I.anchor)⁻¹ :
      CHK.LaurentRing (ι := Fin (n + 2)) R) ^ t • z) h
  simpa only [standardIntersectionTwistedFormToLaurent_apply, smul_smul, ← mul_pow,
    Units.inv_mul, one_pow, one_smul] using hs

/-- The twisted numerator restrictions agree in the same actual Laurent form module. -/
theorem standardIntersectionTwistedFormToLaurent_restriction (t q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionTwistedFormToLaurent R n t q J
        (standardIntersectionTwistedFormRestriction R n t q hIJ w) =
      standardIntersectionTwistedFormToLaurent R n t q I w := by
  have hu : standardIntersectionToLaurent R n J.val
      (↑(standardIntersectionCoordinateUnit R n J I.anchor J.anchor
        (hIJ I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R n J.val) =
      (CHK.laurentCoordinateUnit R I.anchor : L) *
        (↑(CHK.laurentCoordinateUnit R J.anchor)⁻¹ : L) :=
    standardIntersectionToLaurent_ratio R n J.val J.anchor J.anchor_mem
      I.anchor
  have hp : (CHK.laurentCoordinateUnit R J.anchor : L) ^ t *
      ((CHK.laurentCoordinateUnit R I.anchor : L) *
        (↑(CHK.laurentCoordinateUnit R J.anchor)⁻¹ : L)) ^ t =
      (CHK.laurentCoordinateUnit R I.anchor : L) ^ t := by
    rw [← mul_pow, mul_left_comm, Units.mul_inv, mul_one]
  change (CHK.laurentCoordinateUnit R J.anchor : L) ^ t •
    standardIntersectionFormToLaurent R n J q
      ((↑(standardIntersectionCoordinateUnit R n J I.anchor J.anchor
        (hIJ I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R n J.val) ^ t •
        ambientStandardCechRestriction R n q hIJ w) = _
  rw [show standardIntersectionFormToLaurent R n J q
      ((↑(standardIntersectionCoordinateUnit R n J I.anchor J.anchor
        (hIJ I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R n J.val) ^ t •
        ambientStandardCechRestriction R n q hIJ w) =
      standardIntersectionToLaurent R n J.val
        ((↑(standardIntersectionCoordinateUnit R n J I.anchor J.anchor
          (hIJ I.anchor_mem) J.anchor_mem)⁻¹ : StandardIntersectionRing R n J.val) ^ t) •
        standardIntersectionFormToLaurent R n J q
          (ambientStandardCechRestriction R n q hIJ w) from
      formMapOfHom_smul R _ _ (standardIntersectionToLaurent R n J.val) q _ _,
    map_pow, hu, ambientStandardCechRestriction,
    standardIntersectionFormToLaurent_restriction, smul_smul, hp]
  rfl

/-- A coordinate power is the literal character concentrated at that coordinate. -/
theorem laurentCoordinateUnit_pow_character (t : Nat) (i : Fin (n + 1)) :
    (CHK.laurentCoordinateUnit R i : L) ^ t =
      AddMonoidAlgebra.single (Pi.single i (t : Int)) 1 := by
  classical
  induction t with
  | zero => simp only [pow_zero, Nat.cast_zero, Pi.single_zero]; rfl
  | succ t ih =>
      rw [pow_succ, ih]
      change AddMonoidAlgebra.single (Pi.single i (t : Int)) (1 : R) *
        AddMonoidAlgebra.single (Pi.single i (1 : Int) : Fin (n + 1) → Int) (1 : R) = _
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      ext j
      by_cases hj : j = i <;> simp [hj]

/-- Every actual twisted numerator has the specified positive or zero homogeneous degree. -/
theorem standardIntersectionTwistedFormToLaurent_homogeneous (t q : Nat)
    (I : StandardIntersectionIndex n) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    StandardLaurentFormHomogeneous R n q (t : Int)
      (standardIntersectionTwistedFormToLaurent R n t q I w) := by
  classical
  intro s alpha ha
  rw [standardIntersectionTwistedFormToLaurent_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, laurentCoordinateUnit_pow_character,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at ha
  have h := standardIntersectionFormToLaurent_homogeneous R n I q w s
    (-(Pi.single I.anchor (t : Int)) + alpha) ha
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at h
  simp at h
  omega

end Projective.Hypersurface
