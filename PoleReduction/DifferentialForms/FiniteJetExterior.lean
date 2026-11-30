import PoleReduction.DifferentialForms.FiniteJetCotangent
import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.QuotientExterior

/-!
# Exterior-form comparison with one extra function-jet order

For every commutative `R`-algebra `A`, the actual form map to
`A/(t^(m+1))` induces an isomorphism after reduction modulo `t^m`, in every
exterior degree.  The proof retains the original coefficient-ring action
and includes degree zero and order zero.  No smoothness, regularity,
characteristic, finiteness, or invertibility hypothesis is imposed.
-/

noncomputable section

namespace Projective.FiniteJetExterior

open scoped Pointwise
open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Finite jets of the original exterior-form module. -/
abbrev RegularJet (t : A) (q m : Nat) := QuotSMulTop (t ^ m) (Forms R A q)

/-- Forms on the higher function jet, reduced at the lower module order. -/
abbrev ThickeningJet (t : A) (q m : Nat) :=
  QuotSMulTop (t ^ m) (Forms R (FiniteJetCotangent.Thickening A t m) q)

private theorem equationIdeal_le (t : A) (m : Nat) :
    (Ideal.span {t}) ^ (m + 1) ≤ Ideal.span {t ^ m} := by
  rw [← Ideal.span_singleton_pow]
  exact Ideal.pow_le_pow_right (Nat.le_succ m)

/-- The quotient-exterior construction uses exactly the actual relative form map. -/
theorem exteriorMap_eq_formMap (t : A) (q m : Nat) :
    QuotientExterior.exteriorMap A ((Ideal.span {t}) ^ (m + 1))
      (KaehlerDifferential.map R R A (FiniteJetCotangent.Thickening A t m)) q =
      formMapAlgebraLinear R A (FiniteJetCotangent.Thickening A t m) q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change QuotientExterior.exteriorMap A ((Ideal.span {t}) ^ (m + 1))
    (KaehlerDifferential.map R R A (FiniteJetCotangent.Thickening A t m)) q
      (exteriorPower.ιMulti A q v) =
    formMap R A (FiniteJetCotangent.Thickening A t m) q (exteriorPower.ιMulti A q v)
  rw [QuotientExterior.exteriorMap_ιMulti, formMap_ιMulti]

/-- Finite exterior comparison in all degrees, with no restriction on the base ring. -/
def equiv (t : A) (q m : Nat) : RegularJet R A t q m ≃ₗ[A] ThickeningJet R A t q m :=
  QuotientExterior.equiv A ((Ideal.span {t}) ^ (m + 1)) (t ^ m)
    (equationIdeal_le A t m)
    (KaehlerDifferential.map R R A (FiniteJetCotangent.Thickening A t m))
    (KaehlerDifferential.map_surjective_of_surjective R R A
      (FiniteJetCotangent.Thickening A t m) Ideal.Quotient.mk_surjective)
    (FiniteJetCotangent.kaehlerMap_ker_le R A t m) q

@[simp]
theorem equiv_mk (t : A) (q m : Nat) (w : Forms R A q) :
    equiv R A t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (formMap R A (FiniteJetCotangent.Thickening A t m) q w) := by
  change Submodule.Quotient.mk
    (QuotientExterior.exteriorMap A ((Ideal.span {t}) ^ (m + 1))
      (KaehlerDifferential.map R R A (FiniteJetCotangent.Thickening A t m)) q w) = _
  rw [exteriorMap_eq_formMap]
  rfl

/-- The comparison preserves wedges of arbitrary actual cotangent vectors. -/
theorem equiv_ιMulti (t : A) (q m : Nat) (v : Fin q → KaehlerDifferential R A) :
    equiv R A t q m (Submodule.Quotient.mk (exteriorPower.ιMulti A q v)) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti (FiniteJetCotangent.Thickening A t m) q
          (fun i => KaehlerDifferential.map R R A
            (FiniteJetCotangent.Thickening A t m) (v i))) := by
  rw [equiv_mk, formMap_ιMulti]

/-- On exact wedges the map is induced by the original function quotient. -/
theorem equiv_exact_wedge (t : A) (q m : Nat) (a : Fin q → A) :
    equiv R A t q m
      (Submodule.Quotient.mk
        (exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (a i)))) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti (FiniteJetCotangent.Thickening A t m) q
          (fun i => KaehlerDifferential.D R (FiniteJetCotangent.Thickening A t m)
            (Ideal.Quotient.mk _ (a i)))) := by
  rw [equiv_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl

/-- Weighted exact wedges retain the original coefficient as well as every differential. -/
theorem equiv_weighted_exact_wedge (t : A) (q m : Nat) (a : A) (v : Fin q → A) :
    equiv R A t q m
      (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (v i)))) =
      Submodule.Quotient.mk
        ((Ideal.Quotient.mk _ a : FiniteJetCotangent.Thickening A t m) •
          exteriorPower.ιMulti (FiniteJetCotangent.Thickening A t m) q
            (fun i => KaehlerDifferential.D R (FiniteJetCotangent.Thickening A t m)
              (Ideal.Quotient.mk _ (v i)))) := by
  rw [equiv_mk, formMap_smul, formMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl

/-- In degree zero the comparison is the function-quotient map on coefficients. -/
theorem equiv_degree_zero (t : A) (m : Nat) (a : A) :
    equiv R A t 0 m
      (Submodule.Quotient.mk ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm a)) =
      Submodule.Quotient.mk
        ((exteriorPower.zeroEquiv (FiniteJetCotangent.Thickening A t m)
          (KaehlerDifferential R (FiniteJetCotangent.Thickening A t m))).symm
            (Ideal.Quotient.mk _ a)) := by
  simp only [exteriorPower.zeroEquiv_symm_apply, equiv_mk, formMap_smul, formMap_ιMulti]
  congr 2

/-- Order zero is included: the receiving module quotient is zero. -/
theorem equiv_order_zero (t : A) (q : Nat) (w : RegularJet R A t q 0) :
    equiv R A t q 0 w = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [equiv_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simp only [pow_zero, one_smul, Submodule.mem_top]

end Projective.FiniteJetExterior
