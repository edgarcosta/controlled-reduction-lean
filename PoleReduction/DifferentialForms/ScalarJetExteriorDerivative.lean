import PoleReduction.DifferentialForms.JetExteriorDerivative
import PoleReduction.DifferentialForms.NormalJetExterior

/-!
# The actual exterior derivative on scalar-quotient jets

The existing base-linear jet quotient and the quotient by the scalar
submodule `t^m` give the same original exterior-form jets. This identification
transports the existing exterior differential without changing its formula
or its loss of one order. The construction applies to the existing finite
polynomial localizations and includes exterior degree zero and jet order zero.
-/

noncomputable section

open KaehlerDifferential MvPolynomial
open scoped Pointwise

namespace Projective.DifferentialForms

attribute [local instance 2100] jetFormsScalarTower

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The original base-linear jets agree with the original scalar module quotients. -/
def scalarJetFormsEquiv (t : A) (q m : Nat) :
    JetForms R A t q m ≃ₗ[R] FiniteJetExterior.RegularJet R A t q m := by
  let P : Submodule A (Forms R A q) := t ^ m • ⊤
  have h : JetDifferentials.multiples R A (Forms R A q) t m = P.restrictScalars R := by
    ext w
    change (∃ v : Forms R A q, t ^ m • v = w) ↔
      w ∈ t ^ m • (⊤ : Submodule A (Forms R A q))
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  exact (Submodule.quotEquivOfEq _ _ h).trans
    (Submodule.Quotient.restrictScalarsEquiv R P)

@[simp]
theorem scalarJetFormsEquiv_mk (t : A) (q m : Nat) (w : Forms R A q) :
    scalarJetFormsEquiv R A t q m
        ((JetDifferentials.multiples R A (Forms R A q) t m).mkQ w) =
      Submodule.Quotient.mk w := rfl

@[simp]
theorem scalarJetFormsEquiv_symm_mk (t : A) (q m : Nat) (w : Forms R A q) :
    (scalarJetFormsEquiv R A t q m).symm (Submodule.Quotient.mk w) =
      (JetDifferentials.multiples R A (Forms R A q) t m).mkQ w := rfl

/-- The two presentations of original form jets have the same truncation maps. -/
theorem scalarJetFormsEquiv_truncate (t : A) (q : Nat) {m n : Nat} (h : m ≤ n)
    (x : JetForms R A t q n) :
    NormalJetExterior.truncate R A t q h (scalarJetFormsEquiv R A t q n x) =
      scalarJetFormsEquiv R A t q m
        (JetDifferentials.truncate R A (Forms R A q) t h x) := by
  obtain ⟨w, rfl⟩ := (JetDifferentials.multiples R A (Forms R A q) t n).mkQ_surjective x
  rfl

theorem scalarJetFormsEquiv_symm_truncate (t : A) (q : Nat) {m n : Nat} (h : m ≤ n)
    (x : FiniteJetExterior.RegularJet R A t q n) :
    (scalarJetFormsEquiv R A t q m).symm (NormalJetExterior.truncate R A t q h x) =
      JetDifferentials.truncate R A (Forms R A q) t h
        ((scalarJetFormsEquiv R A t q n).symm x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- The existing exterior differential on scalar quotients of the original forms. -/
def scalarJetExteriorDerivative (t : A) (q m : Nat) :
    FiniteJetExterior.RegularJet R A t q (m + 1) →ₗ[R]
      FiniteJetExterior.RegularJet R A t (q + 1) m :=
  (scalarJetFormsEquiv R A t (q + 1) m).toLinearMap.comp
    ((jetExteriorDerivative R A f t q m).comp
      (scalarJetFormsEquiv R A t q (m + 1)).symm.toLinearMap)

@[simp]
theorem scalarJetExteriorDerivative_mk (t : A) (q m : Nat) (w : Forms R A q) :
    scalarJetExteriorDerivative R A f t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (exteriorDerivative R A f q w) := rfl

/-- Weighted exact wedges retain the actual exterior-derivative formula. -/
theorem scalarJetExteriorDerivative_weighted_exact_wedge (t : A) (q m : Nat)
    (a : A) (v : Fin q → A) :
    scalarJetExteriorDerivative R A f t q m
        (Submodule.Quotient.mk
          (a • exteriorPower.ιMulti A q (fun i => D R A (v i)))) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti A (q + 1)
          (Fin.cons (D R A a) (fun i => D R A (v i)))) := by
  rw [scalarJetExteriorDerivative_mk, exteriorDerivative_smul_exact_wedge]

/-- Exact wedges remain closed after the correct successive-order quotient. -/
theorem scalarJetExteriorDerivative_exact_wedge (t : A) (q m : Nat)
    (v : Fin q → A) :
    scalarJetExteriorDerivative R A f t q m
        (Submodule.Quotient.mk
          (exteriorPower.ιMulti A q (fun i => D R A (v i)))) = 0 := by
  rw [scalarJetExteriorDerivative_mk, exteriorDerivative_exact_wedge,
    Submodule.Quotient.mk_zero]

/-- All scalar-quotient exterior differentials commute with further truncation. -/
theorem truncate_comp_scalarJetExteriorDerivative (t : A) (q : Nat)
    {m n : Nat} (h : m ≤ n) :
    (NormalJetExterior.truncate R A t (q + 1) h).comp
        (scalarJetExteriorDerivative R A f t q n) =
      (scalarJetExteriorDerivative R A f t q m).comp
        (NormalJetExterior.truncate R A t q (Nat.add_le_add_right h 1)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Pointwise truncation compatibility, retaining the extra source order. -/
theorem scalarJetExteriorDerivative_truncate (t : A) (q : Nat)
    {m n : Nat} (h : m ≤ n) (x : FiniteJetExterior.RegularJet R A t q (n + 1)) :
    NormalJetExterior.truncate R A t (q + 1) h
        (scalarJetExteriorDerivative R A f t q n x) =
      scalarJetExteriorDerivative R A f t q m
        (NormalJetExterior.truncate R A t q (Nat.add_le_add_right h 1) x) :=
  LinearMap.congr_fun (truncate_comp_scalarJetExteriorDerivative R A f t q h) x

/-- The actual square-zero identity has the two required extra source orders. -/
theorem scalarJetExteriorDerivative_sq (t : A) (q m : Nat)
    (w : FiniteJetExterior.RegularJet R A t q (m + 2)) :
    scalarJetExteriorDerivative R A f t (q + 1) m
      (scalarJetExteriorDerivative R A f t q (m + 1) w) = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [scalarJetExteriorDerivative_mk, scalarJetExteriorDerivative_mk,
    exteriorDerivative_sq, Submodule.Quotient.mk_zero]

/-- Degree zero is the genuine universal differential under the standard
degree-zero and degree-one exterior identifications. -/
theorem scalarJetExteriorDerivative_zero (t : A) (m : Nat) (a : A) :
    scalarJetExteriorDerivative R A f t 0 m
        (Submodule.Quotient.mk
          ((exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm a)) =
      Submodule.Quotient.mk
        ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm (D R A a)) := by
  rw [scalarJetExteriorDerivative_mk, exteriorDerivative_zero]

/-- The regular polynomial specialization localizes at one, before the adic
parameter is inverted. -/
def polynomialScalarJetExteriorDerivative (t : MvPolynomial σ R) (q m : Nat) :
    FiniteJetExterior.RegularJet R (MvPolynomial σ R) t q (m + 1) →ₗ[R]
      FiniteJetExterior.RegularJet R (MvPolynomial σ R) t (q + 1) m := by
  letI : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact scalarJetExteriorDerivative R (MvPolynomial σ R) (1 : MvPolynomial σ R) t q m

/-- The regular polynomial maps preserve weighted exact wedges, including degree zero. -/
theorem polynomialScalarJetExteriorDerivative_weighted_exact_wedge
    (t : MvPolynomial σ R) (q m : Nat) (a : MvPolynomial σ R)
    (v : Fin q → MvPolynomial σ R) :
    polynomialScalarJetExteriorDerivative R t q m
        (Submodule.Quotient.mk
          (a • exteriorPower.ιMulti (MvPolynomial σ R) q
            (fun i => D R (MvPolynomial σ R) (v i)))) =
      Submodule.Quotient.mk
        (exteriorPower.ιMulti (MvPolynomial σ R) (q + 1)
          (Fin.cons (D R (MvPolynomial σ R) a)
            (fun i => D R (MvPolynomial σ R) (v i)))) := by
  let : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact scalarJetExteriorDerivative_weighted_exact_wedge R (MvPolynomial σ R)
    (1 : MvPolynomial σ R) t q m a v

/-- Square zero on regular polynomial scalar jets, with two extra source orders. -/
theorem polynomialScalarJetExteriorDerivative_sq (t : MvPolynomial σ R) (q m : Nat)
    (w : FiniteJetExterior.RegularJet R (MvPolynomial σ R) t q (m + 2)) :
    polynomialScalarJetExteriorDerivative R t (q + 1) m
      (polynomialScalarJetExteriorDerivative R t q (m + 1) w) = 0 := by
  let : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact scalarJetExteriorDerivative_sq R (MvPolynomial σ R)
    (1 : MvPolynomial σ R) t q m w

/-- The regular polynomial scalar-jet differential system is compatible in order. -/
theorem truncate_comp_polynomialScalarJetExteriorDerivative
    (t : MvPolynomial σ R) (q : Nat) {m n : Nat} (h : m ≤ n) :
    (NormalJetExterior.truncate R (MvPolynomial σ R) t (q + 1) h).comp
        (polynomialScalarJetExteriorDerivative R t q n) =
      (polynomialScalarJetExteriorDerivative R t q m).comp
        (NormalJetExterior.truncate R (MvPolynomial σ R) t q
          (Nat.add_le_add_right h 1)) := by
  let : IsLocalization.Away (1 : MvPolynomial σ R) (MvPolynomial σ R) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
  exact truncate_comp_scalarJetExteriorDerivative R (MvPolynomial σ R)
    (1 : MvPolynomial σ R) t q h

end Projective.DifferentialForms
