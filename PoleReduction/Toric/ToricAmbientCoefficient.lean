import PoleReduction.Toric.ToricLogarithmicDifferential
import PoleReduction.DifferentialForms.TorusLocalization

/-!
# Integral ambient coefficients detected at a toric fixed section

This file constructs the restriction from a principal affine chart to its
torus part, compares fixed-section evaluation under extension of the base,
and proves integrality of a constant logarithmic top coefficient from an
actual differential-form equality. The cochain argument that supplies that
equality on a smooth complete toric scheme remains a separate dependency.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped BigOperators
open MvPolynomial

namespace Projective.ToricFixedPoint

open DifferentialForms

variable (R : Type*) [CommRing R] {n : Nat}
  (s : MvPolynomial (Fin (n + 1)) R)

/-- Restriction from the principal chart to its intersection with the torus. -/
def chartToTorus : AlgHom R (Localization.Away s) (CHK.TorusRing R s) :=
  IsLocalization.Away.liftAlgHom s
    (f := Algebra.algHom R (MvPolynomial (Fin (n + 1)) R) (CHK.TorusRing R s))
    (CHK.torus_equation_isUnit R s)

@[simp]
theorem chartToTorus_polynomial (a : MvPolynomial (Fin (n + 1)) R) :
    chartToTorus R s
        (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away s) a) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) (CHK.TorusRing R s) a := by
  rw [chartToTorus, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- The coefficient extension used to interpret chart logarithmic forms as
actual differential forms on its torus part. -/
@[instance_reducible]
def chartTorusAlgebra : Algebra (Localization.Away s) (CHK.TorusRing R s) :=
  (chartToTorus R s).toAlgebra

attribute [local instance] chartTorusAlgebra

instance chartTorusBaseTower : IsScalarTower R (Localization.Away s) (CHK.TorusRing R s) :=
  IsScalarTower.of_algebraMap_eq (fun r => ((chartToTorus R s).commutes r).symm)

instance chartTorusPolynomialTower :
    IsScalarTower (MvPolynomial (Fin (n + 1)) R) (Localization.Away s)
      (CHK.TorusRing R s) :=
  IsScalarTower.of_algebraMap_eq (fun a => (chartToTorus_polynomial R s a).symm)

/-- Over a domain, restricting this fixed-point neighborhood to the torus is injective. -/
theorem chartToTorus_injective [IsDomain R] (hs : IsUnit (constantCoeff s)) :
    Function.Injective (chartToTorus R s) := by
  have hs0 : Not (s = 0) := by
    intro he
    apply hs.ne_zero
    simp [he]
  have hd : Not (CHK.torusDenominator R s = 0) := by
    apply mul_ne_zero _ hs0
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact MvPolynomial.X_ne_zero i
  have hi : Function.Injective
      (algebraMap (MvPolynomial (Fin (n + 1)) R) (CHK.TorusRing R s)) :=
    IsLocalization.injective (CHK.TorusRing R s)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers s)
    (Localization.Away s) (chartToTorus R s).toRingHom
  intro a ha
  change chartToTorus R s
    (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away s) a) = 0 at ha
  rw [chartToTorus_polynomial] at ha
  have ha0 : a = 0 := hi (by simpa only [map_zero] using ha)
  simp [ha0]

/-- Evaluation on a principal chart fixes the base coefficients. -/
theorem atOrigin_algebraMap (hs : IsUnit (constantCoeff s)) (r : R) :
    atOrigin s hs (algebraMap R (Localization.Away s) r) = r := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (n + 1)) R)
    (Localization.Away s)]
  simp [atOrigin]

variable (K : Type*) [CommRing K] [Algebra R K]

/-- The literal coefficient base-change map on the principal chart. -/
def chartBaseChange : RingHom (Localization.Away s)
    (Localization.Away (MvPolynomial.map (algebraMap R K) s)) :=
  IsLocalization.Away.map _ _ (MvPolynomial.map (algebraMap R K)) s

/-- The unit constant coefficient survives extension of the base. -/
theorem constantCoeff_map_isUnit (hs : IsUnit (constantCoeff s)) :
    IsUnit (constantCoeff (MvPolynomial.map (algebraMap R K) s)) := by
  rw [MvPolynomial.constantCoeff_map]
  exact hs.map (algebraMap R K)

/-- Fixed-section evaluation commutes with the literal extension of coefficients. -/
theorem atOrigin_chartBaseChange (hs : IsUnit (constantCoeff s))
    (a : Localization.Away s) :
    atOrigin (MvPolynomial.map (algebraMap R K) s) (constantCoeff_map_isUnit R s K hs)
        (chartBaseChange R s K a) =
      algebraMap R K (atOrigin s hs a) := by
  have he : (atOrigin (MvPolynomial.map (algebraMap R K) s)
        (constantCoeff_map_isUnit R s K hs)).comp (chartBaseChange R s K) =
      (algebraMap R K).comp (atOrigin s hs) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro q
    simp only [RingHom.comp_apply, chartBaseChange, IsLocalization.Away.map,
      IsLocalization.map_eq, atOrigin, IsLocalization.Away.lift_eq,
      MvPolynomial.constantCoeff_map]
  exact RingHom.congr_fun he a

local notation "sK" => MvPolynomial.map (algebraMap R K) s
local notation "TK" => CHK.TorusRing K sK
local notation "xK" => CHK.torusCoordinateUnit K sK

/-- An actual logarithmic boundary on a principal fixed-point chart forces
its constant ambient coefficient to come from the integral base ring.
The boundary equality is a local input, not a claim of global Cech descent. -/
theorem ambientCoefficient_integral_of_logarithmic_boundary [IsDomain K]
    (hs : IsUnit (constantCoeff s)) (a : Localization.Away s) (c : K)
    (h : Fin (n + 1) -> Localization.Away sK)
    (he : exteriorDerivative K TK (CHK.torusDenominator K sK) n
        (Finset.univ.sum (fun i => logarithmicSlotPrimitive K TK xK i
          (chartToTorus K sK (h i)))) =
      HSMul.hSMul (chartToTorus K sK
        (chartBaseChange R s K a - algebraMap K (Localization.Away sK) c))
          (logarithmicVolumeForm K TK xK)) :
    Exists (fun r : R => algebraMap R K r = c) := by
  have hsK := constantCoeff_map_isUnit R s K hs
  have hx : forall i, (xK i : TK) = polynomialCoordinates K TK i := by
    intro i
    exact CHK.torusCoordinateUnit_val K sK i
  have hv := atOrigin_eq_of_logarithmic_boundary K sK TK
    (CHK.torusDenominator K sK) xK hx (chartToTorus_injective K sK hsK)
    hsK (chartBaseChange R s K a) (algebraMap K (Localization.Away sK) c) h he
  rw [atOrigin_chartBaseChange R s K hs a, atOrigin_algebraMap K sK hsK c] at hv
  exact Exists.intro (atOrigin s hs a) hv

end Projective.ToricFixedPoint
