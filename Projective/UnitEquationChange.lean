import PoleReduction.DifferentialForms.LogarithmicLocalizedForms

/-!
# Unit changes of the local divisor equation

Multiplying the equation by an ambient unit preserves every ordinary pole
stage and the actual geometric logarithmic modules. The numerator identity
keeps the same pole bound. The logarithmic generators differ by the restriction
of the regular form `u^-1 * (du wedge w)`.

These statements require only the existing algebra tower and principal
localization. They use no normal coordinates, smoothness, characteristic
assumption, or injectivity of regular-form restriction.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open KaehlerDifferential

namespace Projective.UnitEquationChange

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower

/-- A unit multiple of the equation gives the same principal localization. -/
theorem unitMulIsLocalization (P A : Type*) [CommRing P] [CommRing A]
    [Algebra P A] (t : P) [IsLocalization.Away t A] (u : Pˣ) :
    IsLocalization.Away ((u : P) * t) A :=
  IsLocalization.Away.mul_of_isUnit' (u : P) t (u.isUnit.map (algebraMap P A))

/-- The original equation is a localization equation whenever its unit multiple is. -/
theorem isLocalizationOfUnitMul (P A : Type*) [CommRing P] [CommRing A]
    [Algebra P A] (t : P) (u : Pˣ) [IsLocalization.Away ((u : P) * t) A] :
    IsLocalization.Away t A := by
  have h := unitMulIsLocalization P A ((u : P) * t) u⁻¹
  simpa only [Units.inv_mul_cancel_left] using h

attribute [local instance] unitMulIsLocalization

/-- The inverse of a unit multiple uses the ambient inverse of that unit. -/
theorem invSelf_unit_mul (P A : Type*) [CommRing P] [CommRing A]
    [Algebra P A] (t : P) [IsLocalization.Away t A] (u : Pˣ) :
    IsLocalization.Away.invSelf (S := A) ((u : P) * t) =
      algebraMap P A ((u⁻¹ : Pˣ) : P) * IsLocalization.Away.invSelf (S := A) t := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := A) ((u : P) * t)).mul_right_inj.mp
  rw [IsLocalization.Away.mul_invSelf, map_mul]
  symm
  calc
    algebraMap P A (u : P) * algebraMap P A t *
        (algebraMap P A ((u⁻¹ : Pˣ) : P) * IsLocalization.Away.invSelf (S := A) t) =
        (algebraMap P A (u : P) * algebraMap P A ((u⁻¹ : Pˣ) : P)) *
          (algebraMap P A t * IsLocalization.Away.invSelf (S := A) t) := by ring
    _ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one, IsLocalization.Away.mul_invSelf, one_mul]

universe uR uP
variable (R : Type uR) (P A : Type uP) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A] (u : Pˣ)

/-- Changing the equation multiplies the numerator by `u^-m` at the same pole bound. -/
theorem localizedPoleFormMap_unit_mul (q m : ℕ) (w : Forms R P q) :
    localizedPoleFormMap R P A ((u : P) * t) q m w =
      localizedPoleFormMap R P A t q m ((((u⁻¹ : Pˣ) : P) ^ m) • w) := by
  change IsLocalization.Away.invSelf (S := A) ((u : P) * t) ^ m •
      formMap R P A q w =
    IsLocalization.Away.invSelf (S := A) t ^ m •
      formMap R P A q ((((u⁻¹ : Pˣ) : P) ^ m) • w)
  rw [invSelf_unit_mul, mul_pow, formMap_smul, map_pow, smul_smul, mul_comm]

/-- Every ordinary pole stage is unchanged, including degree zero and pole zero. -/
theorem localizedPoleForms_unit_mul (q m : ℕ) :
    localizedPoleForms R P A ((u : P) * t) q m =
      localizedPoleForms R P A t q m := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    exact ⟨(((u⁻¹ : Pˣ) : P) ^ m) • v,
      (localizedPoleFormMap_unit_mul R P A t u q m v).symm⟩
  · rintro w ⟨v, rfl⟩
    refine ⟨((u : P) ^ m) • v, ?_⟩
    rw [localizedPoleFormMap_unit_mul, smul_smul, ← mul_pow,
      Units.inv_mul, one_pow, one_smul]

/-- The same numerator change holds in the actual quotient by regular forms. -/
theorem polePrincipalPartMap_unit_mul (q m : ℕ) (w : Forms R P q) :
    polePrincipalPartMap R P A ((u : P) * t) q m w =
      polePrincipalPartMap R P A t q m ((((u⁻¹ : Pˣ) : P) ^ m) • w) := by
  simp only [polePrincipalPartMap_apply, localizedPoleFormMap_unit_mul]

/-- Every bounded actual principal-part stage is unchanged by a unit multiple. -/
theorem polePrincipalParts_unit_mul (q m : ℕ) :
    polePrincipalParts R P A ((u : P) * t) q m =
      polePrincipalParts R P A t q m := by
  ext x
  simp only [mem_polePrincipalParts_iff, localizedPoleForms_unit_mul]

/-- The actual logarithmic generator changes by an explicitly regular form. -/
theorem logarithmicFormMap_unit_mul (q : ℕ) (w : Forms R P q) :
    logarithmicFormMap R P A ((u : P) * t) q w =
      logarithmicFormMap R P A t q w +
        formMap R P A (q + 1)
          (((u⁻¹ : Pˣ) : P) • wedgeLeft R P q (D R P (u : P)) w) := by
  have hn :
      ((u⁻¹ : Pˣ) : P) • wedgeLeft R P q (D R P ((u : P) * t)) w =
        wedgeLeft R P q (D R P t) w +
          t • (((u⁻¹ : Pˣ) : P) • wedgeLeft R P q (D R P (u : P)) w) := by
    rw [Derivation.leibniz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_smul, Units.inv_mul, one_smul]
    rw [mul_comm (((u⁻¹ : Pˣ) : P)) t]
  rw [logarithmicFormMap_apply, localizedPoleFormMap_unit_mul, pow_one, hn, map_add,
    localizedPoleFormMap_raise R P A t (q + 1) 0]
  change localizedPoleFormMap R P A t (q + 1) 1 (wedgeLeft R P q (D R P t) w) +
      IsLocalization.Away.invSelf (S := A) t ^ 0 •
        formMap R P A (q + 1)
          (((u⁻¹ : Pˣ) : P) • wedgeLeft R P q (D R P (u : P)) w) = _
  rw [pow_zero, one_smul]
  rfl

/-- The explicit regular error vanishes in the actual principal-part quotient. -/
theorem logarithmicMap_unit_mul (q : ℕ) (w : Forms R P q) :
    logarithmicMap R P A ((u : P) * t) q w = logarithmicMap R P A t q w := by
  have hregular : (regularLocalizedForms R P A (q + 1)).mkQ
      (formMap R P A (q + 1)
        (((u⁻¹ : Pˣ) : P) • wedgeLeft R P q (D R P (u : P)) w)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  have h := congrArg (regularLocalizedForms R P A (q + 1)).mkQ
    (logarithmicFormMap_unit_mul R P A t u q w)
  simpa only [map_add, mkQ_logarithmicFormMap, hregular, add_zero] using h

/-- The geometric logarithmic principal-part module is independent of a unit multiple. -/
theorem logarithmicPrincipalParts_unit_mul (q : ℕ) :
    logarithmicPrincipalParts R P A ((u : P) * t) q =
      logarithmicPrincipalParts R P A t q := by
  cases q with
  | zero => rfl
  | succ q =>
    ext x
    simp only [mem_logarithmicPrincipalParts_iff, logarithmicMap_unit_mul]

/-- The actual logarithmic form module is unchanged in every exterior degree. -/
theorem logarithmicForms_unit_mul (q : ℕ) :
    logarithmicForms R P A ((u : P) * t) q = logarithmicForms R P A t q := by
  unfold logarithmicForms
  rw [logarithmicPrincipalParts_unit_mul]

end Projective.UnitEquationChange
