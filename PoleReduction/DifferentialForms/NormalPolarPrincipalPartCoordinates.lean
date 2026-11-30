import PoleReduction.DifferentialForms.NormalPrincipalPartCoordinates
import PoleReduction.DifferentialForms.PolarCoefficientComplex

/-! # Finite Laurent coordinates on actual bounded principal parts

Both normal numerator arrays are reversed. At ordinary pole bound `m`, the
tangential entry at index `i` has logarithmic weight `i + 1`, while the normal
entry has weight `i`. Thus the zero normal index is the residue candidate.
These are equivalences on the original principal-part modules. Increasing
the pole bound appends a zero to both Laurent arrays.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.NormalPolarPrincipalPartCoordinates

open DifferentialForms
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

section Arrays

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Reverse a finite numerator array to its increasing Laurent-weight order. -/
def reverseArray (m : ℕ) : (Fin m → M) ≃ₗ[R] (Fin m → M) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem reverseArray_apply (m : ℕ) (a : Fin m → M) (i : Fin m) :
    reverseArray R M m a i = a i.rev := rfl

/-- A zero prefix in numerator order is a zero suffix in Laurent order. -/
theorem reverseArray_cons_zero (m : ℕ) (a : Fin m → M) :
    reverseArray R M (m + 1) (Fin.cons 0 a) =
      PolarCoefficientComplex.extend R M m (reverseArray R M m a) := by
  exact Fin.cons_comp_rev 0 a

end Arrays

universe u v
variable (R : Type u) (P : Type v) [CommRing R] [CommRing P] [Algebra R P]
variable (t : P) [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
variable (A : Type v) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)

/-- Actual bounded principal parts in increasing tangential and normal Laurent weights. -/
def finitePrincipalPartCoordinates (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1))) :
    polePrincipalParts R P A t (q + 1) m ≃ₗ[R]
      (Fin m → BaseForms R B (q + 1)) × (Fin m → BaseForms R B q) :=
  (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates R P t ht A q m hinj).trans
    ((reverseArray R (BaseForms R B (q + 1)) m).prodCongr
      (reverseArray R (BaseForms R B q) m))

/-- Actual degree-zero principal parts in increasing negative-power order. -/
def finiteZeroPrincipalPartCoordinates (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0)) :
    polePrincipalParts R P A t 0 m ≃ₗ[R] (Fin m → BaseForms R B 0) :=
  (NormalPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates R P t ht A m hinj).trans
    (reverseArray R (BaseForms R B 0) m)

@[simp]
theorem finitePrincipalPartCoordinates_apply (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) :
    finitePrincipalPartCoordinates R P t ht A q m hinj x =
      ((fun i => (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates
        R P t ht A q m hinj x).1 i.rev),
        (fun i => (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates
          R P t ht A q m hinj x).2 i.rev)) := rfl

@[simp]
theorem finiteZeroPrincipalPartCoordinates_apply (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0))
    (x : polePrincipalParts R P A t 0 m) (i : Fin m) :
    finiteZeroPrincipalPartCoordinates R P t ht A m hinj x i =
      NormalPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
        R P t ht A m hinj x i.rev := rfl

/-- Actual pole inclusion is the finite polar model's append-zero inclusion. -/
theorem finitePrincipalPartCoordinates_inclusion (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) :
    finitePrincipalPartCoordinates R P t ht A q (m + 1) hinj
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ m) x) =
      PolarCoefficientComplex.includePositive R (fun j => ↥(BaseForms R B j)) m q
        (finitePrincipalPartCoordinates R P t ht A q m hinj x) := by
  change
    (reverseArray R (BaseForms R B (q + 1)) (m + 1)
        (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates
          R P t ht A q (m + 1) hinj
            (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ m) x)).1,
      reverseArray R (BaseForms R B q) (m + 1)
        (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates
          R P t ht A q (m + 1) hinj
            (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ m) x)).2) = _
  rw [NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates_inclusion]
  exact Prod.ext (reverseArray_cons_zero R (BaseForms R B (q + 1)) m _)
    (reverseArray_cons_zero R (BaseForms R B q) m _)

/-- Actual degree-zero pole inclusion appends one zero Laurent coefficient. -/
theorem finiteZeroPrincipalPartCoordinates_inclusion (m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0))
    (x : polePrincipalParts R P A t 0 m) :
    finiteZeroPrincipalPartCoordinates R P t ht A (m + 1) hinj
        (polePrincipalPartsInclusion R P A t 0 (Nat.le_succ m) x) =
      PolarCoefficientComplex.extend R (BaseForms R B 0) m
        (finiteZeroPrincipalPartCoordinates R P t ht A m hinj x) := by
  change reverseArray R (BaseForms R B 0) (m + 1)
      (NormalPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
        R P t ht A (m + 1) hinj
          (polePrincipalPartsInclusion R P A t 0 (Nat.le_succ m) x)) = _
  rw [NormalPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates_inclusion]
  exact reverseArray_cons_zero R (BaseForms R B 0) m _

/-- The zero normal Laurent coefficient on actual finite principal parts.
This uses the selected normal splitting; its intrinsic residue properties
are separate obligations. -/
def residueCandidate (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1))) :
    polePrincipalParts R P A t (q + 1) (m + 1) →ₗ[R] BaseForms R B q :=
  (PolarCoefficientComplex.residue R (fun j => ↥(BaseForms R B j)) m q).comp
    (finitePrincipalPartCoordinates R P t ht A q (m + 1) hinj).toLinearMap

@[simp]
theorem residueCandidate_apply (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    residueCandidate R P t ht A q m hinj x =
      (finitePrincipalPartCoordinates R P t ht A q (m + 1) hinj x).2 0 := rfl

/-- The residue candidate is exactly the last normal numerator coefficient. -/
theorem residueCandidate_eq_last_numerator (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    residueCandidate R P t ht A q m hinj x =
      (NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates
        R P t ht A q (m + 1) hinj x).2 (Fin.last m) := by
  simp only [residueCandidate_apply, finitePrincipalPartCoordinates_apply, Fin.rev_zero]

set_option maxRecDepth 2048 in
/-- The actual finite residue candidate is stable when the pole bound is increased. -/
theorem residueCandidate_inclusion (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    residueCandidate R P t ht A q (m + 1) hinj
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.le_succ (m + 1)) x) =
      residueCandidate R P t ht A q m hinj x := by
  rw [residueCandidate_eq_last_numerator, residueCandidate_eq_last_numerator]
  exact NormalPrincipalPartCoordinates.finitePrincipalPartCoordinates_inclusion_last
    R P t ht A q m hinj x

end Projective.NormalPolarPrincipalPartCoordinates
