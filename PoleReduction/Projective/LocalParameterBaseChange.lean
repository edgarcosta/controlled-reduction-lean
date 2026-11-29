import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# The actual localized and divisor algebras after scalar extension

The tensor product of an actual principal localization is again the actual
principal localization of the tensor product algebra. The divisor quotient
commutes with this scalar extension. Formal smoothness is transported through
the displayed quotient equivalence, and parameter regularity is preserved
under flat scalar extension. No normal section is selected here.
-/

noncomputable section

open scoped TensorProduct

namespace Projective.LocalParameterBaseChange

universe u v w z
variable (R : Type u) (S : Type v) (P : Type w)
  [CommRing R] [CommRing S] [CommRing P]
  [Algebra R S] [Algebra R P]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The base-changed divisor equation in the original tensor product algebra. -/
abbrev parameter (t : P) : S ⊗[R] P := (1 : S) ⊗ₜ[R] t

/-- The principal ideal of the base-changed parameter is the extended ideal. -/
theorem parameterIdeal_map (t : P) :
    (Ideal.span ({t} : Set P)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := S)) =
      Ideal.span ({parameter R S P t} : Set (S ⊗[R] P)) := by
  rw [Ideal.map_span]
  simp only [Set.image_singleton, Algebra.TensorProduct.includeRight_apply]

/-- The quotient of the base-changed ambient algebra is the extended divisor algebra. -/
def divisorEquiv (t : P) :
    S ⊗[R] (P ⧸ Ideal.span ({t} : Set P)) ≃ₐ[S]
      (S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P)) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S P S (Ideal.span {t})).trans
    (Ideal.quotientEquivAlgOfEq S (parameterIdeal_map R S P t))

@[simp]
theorem divisorEquiv_tmul_mk (t : P) (s : S) (p : P) :
    divisorEquiv R S P t (s ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {t}) p) =
      Ideal.Quotient.mk (Ideal.span {parameter R S P t}) (s ⊗ₜ[R] p) := by
  simp [divisorEquiv]

/-- Formal smoothness of the actual divisor quotient survives scalar extension. -/
theorem divisor_formallySmooth (t : P)
    [Algebra.FormallySmooth R (P ⧸ Ideal.span ({t} : Set P))] :
    Algebra.FormallySmooth S
      ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P))) :=
  Algebra.FormallySmooth.of_equiv (divisorEquiv R S P t)

/-- Flat scalar extension preserves multiplication-injectivity of the parameter. -/
theorem parameter_mul_injective [Module.Flat R S] (t : P)
    (ht : Function.Injective (fun x : P => t * x)) :
    Function.Injective (fun x : S ⊗[R] P => parameter R S P t * x) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (Algebra.lmul R P t) ht
  change Function.Injective ((Algebra.lmul R P t).baseChange S) at h
  rw [Algebra.baseChange_lmul] at h
  exact h

section Complement

variable (A : Type z) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A]

/-- The tensor extension of regular restriction. Activate locally when needed. -/
local instance complementAlgebra : Algebra (S ⊗[R] P) (S ⊗[R] A) :=
  (Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R P A)).toAlgebra

/-- The scalar action through the base-changed chart is the original one. -/
local instance complementScalarTower : IsScalarTower S (S ⊗[R] P) (S ⊗[R] A) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    change s ⊗ₜ[R] (1 : A) = s ⊗ₜ[R] algebraMap P A 1
    rw [map_one]

/-- The base-changed regular restriction is the literal tensor map. -/
@[simp]
theorem complement_algebraMap_tmul (s : S) (p : P) :
    algebraMap (S ⊗[R] P) (S ⊗[R] A) (s ⊗ₜ[R] p) =
      s ⊗ₜ[R] algebraMap P A p := by
  rfl

/-- The regular restriction square commutes on the original ambient algebra. -/
theorem complement_commutes (p : P) :
    algebraMap (S ⊗[R] P) (S ⊗[R] A) (algebraMap P (S ⊗[R] P) p) =
      algebraMap A (S ⊗[R] A) (algebraMap P A p) := by
  exact complement_algebraMap_tmul R S P A 1 p

/-- The tensor product complement is localized at the tensor product parameter. -/
theorem complement_isLocalization (t : P) [IsLocalization.Away t A] :
    IsLocalization.Away (parameter R S P t) (S ⊗[R] A) := by
  have h := IsLocalization.tensorProduct_tensorProduct_right R S (Submonoid.powers t) A
    (by ext p; exact complement_commutes R S P A p)
  simpa only [Submonoid.map_powers, Algebra.TensorProduct.includeRight_apply] using h

end Complement
end Projective.LocalParameterBaseChange
