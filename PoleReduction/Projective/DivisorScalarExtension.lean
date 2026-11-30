import PoleReduction.Projective.LocalParameterBaseChange

/-!
# The actual divisor quotient as a scalar-extension pushout

The quotient algebra map is the one induced by the original ambient algebra
map. The previously constructed tensor/quotient equivalence proves the
pushout property for that map. No fresh normal coordinates are chosen.
-/

noncomputable section

open scoped TensorProduct

namespace Projective.LocalParameterBaseChange

universe u
variable (R S P : Type u) [CommRing R] [CommRing S] [CommRing P]
  [Algebra R S] [Algebra R P]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The original divisor algebra acts through the induced map on actual quotients. -/
local instance divisorAlgebra (t : P) :
    Algebra (P ⧸ Ideal.span ({t} : Set P))
      ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P))) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    ((Ideal.map_le_iff_le_comap).mp (le_of_eq (parameterIdeal_map R S P t)))

/-- The induced divisor map retains the original quotient representatives. -/
@[simp]
theorem divisor_algebraMap_mk (t : P) (p : P) :
    algebraMap (P ⧸ Ideal.span ({t} : Set P))
        ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P)))
        (Ideal.Quotient.mk (Ideal.span {t}) p) =
      Ideal.Quotient.mk (Ideal.span {parameter R S P t}) ((1 : S) ⊗ₜ[R] p) := rfl

/-- The quotient divisor map is compatible with the original base-ring action. -/
local instance divisorScalarTower (t : P) :
    IsScalarTower R (P ⧸ Ideal.span ({t} : Set P))
      ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P))) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change Ideal.Quotient.mk (Ideal.span {parameter R S P t})
        (algebraMap R (S ⊗[R] P) r) =
      Ideal.Quotient.mk (Ideal.span {parameter R S P t})
        (algebraMap P (S ⊗[R] P) (algebraMap R P r))
    rw [← IsScalarTower.algebraMap_apply R P (S ⊗[R] P)]

/-- The tensor quotient equivalence extends the induced original-divisor map. -/
@[simp]
theorem divisorEquiv_one_tmul (t : P) (b : P ⧸ Ideal.span ({t} : Set P)) :
    divisorEquiv R S P t ((1 : S) ⊗ₜ[R] b) =
      algebraMap (P ⧸ Ideal.span ({t} : Set P))
        ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P))) b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact divisorEquiv_tmul_mk R S P t 1 p

/-- The actual divisor quotient has the required scalar-extension pushout structure. -/
theorem divisor_isPushout (t : P) :
    Algebra.IsPushout R S (P ⧸ Ideal.span ({t} : Set P))
      ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P))) := by
  apply Algebra.IsPushout.of_equiv (divisorEquiv R S P t)
  ext b
  exact divisorEquiv_one_tmul R S P t b

/-- The regular ambient-to-divisor square commutes after scalar extension. -/
theorem divisor_commutes (t : P) (p : P) :
    algebraMap (S ⊗[R] P)
        ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P)))
        (algebraMap P (S ⊗[R] P) p) =
      algebraMap (P ⧸ Ideal.span ({t} : Set P))
        ((S ⊗[R] P) ⧸ Ideal.span ({parameter R S P t} : Set (S ⊗[R] P)))
        (algebraMap P (P ⧸ Ideal.span ({t} : Set P)) p) := rfl

end Projective.LocalParameterBaseChange
