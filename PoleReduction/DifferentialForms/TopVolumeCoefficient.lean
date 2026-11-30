import PoleReduction.DifferentialForms.LocalizedDifferentialBasis
import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.LocalizedPoleFiltration
import Mathlib.LinearAlgebra.Determinant

/-! # Literal coefficients of top differential forms

The determinant of the actual coordinate basis identifies its top exterior
power with the coefficient algebra. This proves both existence and uniqueness
of scalar coefficients, and converts geometric top-form pole bounds to ordinary
polynomial numerator conditions. No field hypothesis is needed.
-/

noncomputable section
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

section Exterior

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
variable (q : ℕ) (b : Module.Basis (Fin q) A M)

/-- The coefficient of a top exterior form in an ordered basis. -/
def basisTopCoefficient : (⋀[A]^q M) →ₗ[A] A :=
  exteriorPower.alternatingMapLinearEquiv b.det

@[simp]
theorem basisTopCoefficient_basis :
    basisTopCoefficient A M q b (exteriorPower.ιMulti A q b) = 1 := by
  rw [basisTopCoefficient, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self]

/-- Every top exterior form is its determinant coefficient times the basis volume. -/
theorem basisTopCoefficient_smul_volume (w : ⋀[A]^q M) :
    basisTopCoefficient A M q b w • exteriorPower.ιMulti A q b = w := by
  let S : A →ₗ[A] (⋀[A]^q M) := (LinearMap.id : A →ₗ[A] A).smulRight
    (exteriorPower.ιMulti A q b)
  have h : S.comp (basisTopCoefficient A M q b) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply b.ext_alternating
    intro e he
    let s : Equiv.Perm (Fin q) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)
    change S (basisTopCoefficient A M q b (exteriorPower.ιMulti A q (b ∘ s))) =
      exteriorPower.ιMulti A q (b ∘ s)
    rw [AlternatingMap.map_perm]
    change S (basisTopCoefficient A M q b
        ((Equiv.Perm.sign s : ℤ) • exteriorPower.ιMulti A q b)) =
      (Equiv.Perm.sign s : ℤ) • exteriorPower.ιMulti A q b
    rw [map_zsmul, basisTopCoefficient_basis]
    change ((Equiv.Perm.sign s : ℤ) • (1 : A)) • exteriorPower.ιMulti A q b =
      (Equiv.Perm.sign s : ℤ) • exteriorPower.ιMulti A q b
    exact smul_assoc _ _ _ |>.trans (by rw [one_smul])
  exact LinearMap.congr_fun h w

/-- The top exterior power is free of rank one with its literal ordered basis volume. -/
def basisTopExteriorEquiv : A ≃ₗ[A] (⋀[A]^q M) where
  toFun a := a • exteriorPower.ιMulti A q b
  invFun := basisTopCoefficient A M q b
  left_inv a := by rw [map_smul, basisTopCoefficient_basis, smul_eq_mul, mul_one]
  right_inv := basisTopCoefficient_smul_volume A M q b
  map_add' a c := add_smul a c _
  map_smul' a c := smul_assoc a c _

end Exterior

universe u v

/-- Ordered polynomial coordinate differentials give the literal coefficient of every top form. -/
def polynomialTopVolumeEquiv (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₗ[MvPolynomial (Fin (n + 1)) R]
      Forms R (MvPolynomial (Fin (n + 1)) R) (n + 1) :=
  basisTopExteriorEquiv (MvPolynomial (Fin (n + 1)) R)
    Ω[MvPolynomial (Fin (n + 1)) R⁄R] (n + 1) (mvPolynomialBasis R (Fin (n + 1)))

@[simp]
theorem polynomialTopVolumeEquiv_apply (R : Type u) [CommRing R] (n : ℕ)
    (b : MvPolynomial (Fin (n + 1)) R) :
    polynomialTopVolumeEquiv R n b =
      b • volumeForm R (MvPolynomial (Fin (n + 1)) R) := by
  change b • exteriorPower.ιMulti _ (n + 1) (mvPolynomialBasis R (Fin (n + 1))) = _
  apply congrArg (fun v => b • exteriorPower.ιMulti _ (n + 1) v)
  funext i
  rw [mvPolynomialBasis_apply]
  rfl

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]
variable (f : MvPolynomial (Fin (n + 1)) R) [IsLocalization.Away f A]

/-- The actual coordinate volume is a basis of localized top forms. -/
def localizedTopVolumeEquiv : A ≃ₗ[A] Forms R A (n + 1) :=
  basisTopExteriorEquiv A Ω[A⁄R] (n + 1) (localizedCoordinateBasis R A f)

@[simp]
theorem localizedTopVolumeEquiv_apply (a : A) :
    localizedTopVolumeEquiv R A f a = a • volumeForm R A := by
  change a • exteriorPower.ιMulti A (n + 1) (localizedCoordinateBasis R A f) = _
  exact congrArg (fun v => a • exteriorPower.ιMulti A (n + 1) v)
    (funext (localizedCoordinateBasis_apply R A f))

include f in
/-- Scalar coefficients of the localized coordinate volume are unique. -/
theorem volumeForm_smul_injective :
    Function.Injective (fun a : A => a • volumeForm R A (n := n)) := by
  intro a b h
  apply (localizedTopVolumeEquiv R A f).injective
  simpa only [localizedTopVolumeEquiv_apply] using h

include f in
/-- Every actual localized top form has a unique coefficient in its ordered coordinate volume. -/
theorem existsUnique_volumeForm_coefficient (w : Forms R A (n + 1)) :
    ∃! a : A, a • volumeForm R A = w := by
  refine ⟨(localizedTopVolumeEquiv R A f).symm w, ?_, ?_⟩
  · change (localizedTopVolumeEquiv R A f).symm w • volumeForm R A = w
    rw [← localizedTopVolumeEquiv_apply R A f, LinearEquiv.apply_symm_apply]
  · intro a ha
    apply (localizedTopVolumeEquiv R A f).injective
    rw [localizedTopVolumeEquiv_apply R A f, ha, LinearEquiv.apply_symm_apply]

end Projective.DifferentialForms
