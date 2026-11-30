import PoleReduction.Projective.StandardIntersectionAlgebra
import PoleReduction.Projective.ComplementConeForms
import PoleReduction.Projective.LaurentCoordinateRegularity

/-!
# Actual standard intersections inside the homogeneous Laurent algebra

The maps start with the original degree-zero homogeneous localization at
its coordinate product. Every product is sent to its literal Laurent unit.
Restriction along any inclusion is compatible with this common embedding.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal Laurent unit attached to a finite coordinate product. -/
def intersectionLaurentUnit (I : Finset (Fin (n + 1))) :
    (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ :=
  ∏ i ∈ I, CHK.laurentCoordinateUnit R i

/-- The homogeneous denominator retains its literal coordinate product. -/
theorem polynomialToLaurent_intersectionMonomial (I : Finset (Fin (n + 1))) :
    CHK.polynomialToLaurent R (intersectionMonomial R n I) =
      (intersectionLaurentUnit R n I : CHK.LaurentRing (ι := Fin (n + 1)) R) := by
  simp [intersectionMonomial, intersectionLaurentUnit]

/-- The ordinary cone localization maps into Laurent coordinates. -/
def intersectionConeToLaurent (I : Finset (Fin (n + 1))) :
    Localization.Away (intersectionMonomial R n I) →ₐ[R]
      CHK.LaurentRing (ι := Fin (n + 1)) R :=
  IsLocalization.Away.liftAlgHom (intersectionMonomial R n I)
    (f := CHK.polynomialToLaurent R) (by
      rw [polynomialToLaurent_intersectionMonomial]
      exact (intersectionLaurentUnit R n I).isUnit)

@[simp]
theorem intersectionConeToLaurent_base (I : Finset (Fin (n + 1))) (b : Coordinates R n) :
    intersectionConeToLaurent R n I
        (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I)) b) =
      CHK.polynomialToLaurent R b := by
  simp [intersectionConeToLaurent]

/-- The reciprocal of the actual homogeneous product maps to its Laurent inverse. -/
theorem intersectionConeToLaurent_invSelf (I : Finset (Fin (n + 1))) :
    intersectionConeToLaurent R n I
        (IsLocalization.Away.invSelf (S := Localization.Away (intersectionMonomial R n I))
          (intersectionMonomial R n I)) =
      ((intersectionLaurentUnit R n I)⁻¹ :
        (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ) := by
  apply (intersectionLaurentUnit R n I).isUnit.mul_left_cancel
  have h := congrArg (intersectionConeToLaurent R n I)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (intersectionMonomial R n I))
      (intersectionMonomial R n I))
  simp only [map_mul, intersectionConeToLaurent_base,
    polynomialToLaurent_intersectionMonomial, map_one] at h
  exact h.trans (intersectionLaurentUnit R n I).val_inv.symm

/-- The original homogeneous localization embeds in the common Laurent ring. -/
def standardIntersectionToLaurent (I : Finset (Fin (n + 1))) :
    StandardIntersectionRing R n I →ₐ[R] CHK.LaurentRing (ι := Fin (n + 1)) R :=
  (intersectionConeToLaurent R n I).comp
    (complementConeInclusion R (intersectionMonomial R n I))

/-- The cone localization map is injective over every commutative coefficient ring. -/
theorem intersectionConeToLaurent_injective (I : Finset (Fin (n + 1))) :
    Function.Injective (intersectionConeToLaurent R n I) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (.powers (intersectionMonomial R n I))
    (intersectionConeToLaurent R n I).toRingHom).mpr
  intro b c
  constructor
  · exact congrArg (intersectionConeToLaurent R n I)
  · intro h
    change intersectionConeToLaurent R n I
        (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I)) b) =
      intersectionConeToLaurent R n I
        (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I)) c) at h
    rw [intersectionConeToLaurent_base, intersectionConeToLaurent_base] at h
    exact congrArg (algebraMap (Coordinates R n)
      (Localization.Away (intersectionMonomial R n I))) (CHK.polynomialToLaurent_injective R h)

/-- Distinct functions on an original standard intersection remain distinct Laurent functions. -/
theorem standardIntersectionToLaurent_injective (I : Finset (Fin (n + 1))) :
    Function.Injective (standardIntersectionToLaurent R n I) := by
  intro x y h
  apply HomogeneousLocalization.val_injective
  exact intersectionConeToLaurent_injective R n I h

/-- A homogeneous fraction is sent to its literal Laurent numerator and denominator. -/
theorem standardIntersectionToLaurent_mk (I : Finset (Fin (n + 1)))
    (m : Nat) (b : Coordinates R n) (hb : b ∈ grading R n (m • I.card)) :
    standardIntersectionToLaurent R n I
        (Away.mk (grading R n) (intersectionMonomial_homogeneous R n I) m b hb) =
      CHK.polynomialToLaurent R b *
        (((intersectionLaurentUnit R n I)⁻¹ :
          (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ) :
            CHK.LaurentRing (ι := Fin (n + 1)) R) ^ m := by
  have h := congrArg (intersectionConeToLaurent R n I)
    (complementConeInclusion_mk R (intersectionMonomial R n I)
      (intersectionMonomial_homogeneous R n I) m b (by simpa using hb))
  exact h.trans (by rw [map_mul, map_pow, intersectionConeToLaurent_base,
    intersectionConeToLaurent_invSelf])

/-- The product-unit identity retains the actual face denominator. -/
theorem intersectionLaurentUnit_sdiff {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    intersectionLaurentUnit R n J =
      intersectionLaurentUnit R n I * intersectionLaurentUnit R n (J \ I) := by
  simpa [intersectionLaurentUnit, mul_comm] using
    (Finset.prod_sdiff (f := fun i : Fin (n + 1) => CHK.laurentCoordinateUnit R i) hIJ).symm

/-- Restrictions of the original intersection rings agree in the common Laurent algebra. -/
theorem standardIntersectionToLaurent_restriction {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (x : StandardIntersectionRing R n I) :
    standardIntersectionToLaurent R n J (standardIntersectionMap R n hIJ x) =
      standardIntersectionToLaurent R n I x := by
  let hunit : IsUnit (algebraMap (Coordinates R n)
      (Localization.Away (intersectionMonomial R n J)) (intersectionMonomial R n I)) :=
    isUnit_of_dvd_unit (map_dvd _ ⟨intersectionMonomial R n (J \ I),
      intersectionMonomial_sdiff R n hIJ⟩) (IsLocalization.Away.algebraMap_isUnit _)
  let hmap := Localization.awayLift
    (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n J)))
    (intersectionMonomial R n I) hunit
  have hc : (intersectionConeToLaurent R n J).toRingHom.comp hmap =
      (intersectionConeToLaurent R n I).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (intersectionMonomial R n I))
    apply RingHom.ext
    intro b
    change intersectionConeToLaurent R n J
        (hmap (algebraMap (Coordinates R n)
          (Localization.Away (intersectionMonomial R n I)) b)) =
      intersectionConeToLaurent R n I
        (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I)) b)
    rw [show hmap (algebraMap (Coordinates R n)
        (Localization.Away (intersectionMonomial R n I)) b) =
      algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n J)) b from
        IsLocalization.Away.lift_eq _ hunit b]
    rw [intersectionConeToLaurent_base, intersectionConeToLaurent_base]
  change intersectionConeToLaurent R n J (standardIntersectionMap R n hIJ x).val =
    intersectionConeToLaurent R n I x.val
  have hv : (standardIntersectionMap R n hIJ x).val = hmap x.val :=
    val_awayMap (grading R n) (intersectionMonomial_homogeneous R n (J \ I))
      (intersectionMonomial_sdiff R n hIJ) x
  rw [hv]
  exact RingHom.congr_fun hc x.val

end Projective.Hypersurface
