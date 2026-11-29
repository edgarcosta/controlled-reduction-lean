import PoleReduction.DifferentialForms.GeneralFormMaps

/-! # Actual relative forms under extension of the coefficient ring

These maps change both the base ring of differentials and the function algebra.
They preserve elementary exact forms and hence induce maps on exact quotients.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

/-- The alternating map induced by the base-changing map of Kaehler differentials. -/
def relativeFormMapAlternating (q : ℕ) :
    Ω[A⁄R] [⋀^Fin q]→ₗ[A] Forms S B q where
  toMultilinearMap :=
    ((exteriorPower.ιMulti B q (M := Ω[B⁄S])).toMultilinearMap.restrictScalars A).compLinearMap
      (fun _ => KaehlerDifferential.map R S A B)
  map_eq_zero_of_eq' _ _ _ hv hij :=
    (exteriorPower.ιMulti B q).map_eq_zero_of_eq _ (congrArg _ hv) hij

/-- Extension of relative forms, linear over the original coefficient ring. -/
def relativeFormMap (q : ℕ) : Forms R A q →ₗ[R] Forms S B q := by
  let F : Forms R A q →ₗ[A] Forms S B q :=
    exteriorPower.alternatingMapLinearEquiv (relativeFormMapAlternating R S A B q)
  exact
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun r w => by
        change F ((algebraMap R A r) • w) = (algebraMap R B r) • F w
        rw [map_smul]
        change (algebraMap A B (algebraMap R A r)) • F w = (algebraMap R B r) • F w
        rw [← IsScalarTower.algebraMap_apply R A B] }

theorem relativeFormMap_ιMulti (q : ℕ) (v : Fin q → Ω[A⁄R]) :
    relativeFormMap R S A B q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (fun i => KaehlerDifferential.map R S A B (v i)) := by
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem relativeFormMap_smul (q : ℕ) (a : A) (w : Forms R A q) :
    relativeFormMap R S A B q (a • w) =
      algebraMap A B a • relativeFormMap R S A B q w := by
  change exteriorPower.alternatingMapLinearEquiv (relativeFormMapAlternating R S A B q)
    (a • w) = _
  rw [map_smul]
  rfl

theorem relativeFormMap_exact_wedge (q : ℕ) (t : Fin q → A) :
    relativeFormMap R S A B q (exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      exteriorPower.ιMulti B q (fun i => D S B (algebraMap A B (t i))) := by
  rw [relativeFormMap_ιMulti]
  simp only [KaehlerDifferential.map_D]

/-- Base extension carries the base-ring span of exact wedges into the new exact span. -/
theorem relativeFormMap_exact {n : ℕ} {w : Forms R A (n + 1)}
    (hw : w ∈ exactDifferentialSpan R A n) :
    relativeFormMap R S A B (n + 1) w ∈ exactDifferentialSpan S B n := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    rw [relativeFormMap_exact_wedge]
    exact Submodule.subset_span ⟨fun i => algebraMap A B (t i), rfl⟩
  | zero => simpa only [map_zero] using (exactDifferentialSpan S B n).zero_mem
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (exactDifferentialSpan S B n).add_mem ha hb
  | smul a w _ h =>
    change relativeFormMap R S A B (n + 1) ((algebraMap R A a) • w) ∈ _
    rw [relativeFormMap_smul, ← IsScalarTower.algebraMap_apply R A B,
      IsScalarTower.algebraMap_apply R S B]
    exact (exactDifferentialSpan S B n).smul_mem (algebraMap R S a) h

local instance relativeExactQuotientModule (n : ℕ) : Module R (ExactQuotient S B n) :=
  Module.compHom _ (algebraMap R S)

local instance relativeExactQuotientTower (n : ℕ) : IsScalarTower R S (ExactQuotient S B n) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The new exact quotient projection viewed over the original coefficient ring. -/
def relativeExactQuotientProjection (n : ℕ) : Forms S B (n + 1) →ₗ[R] ExactQuotient S B n where
  toFun := (exactDifferentialSpan S B n).mkQ
  map_add' := (exactDifferentialSpan S B n).mkQ.map_add
  map_smul' r w := by
    change (exactDifferentialSpan S B n).mkQ ((algebraMap R B r) • w) =
      (algebraMap R S r) • (exactDifferentialSpan S B n).mkQ w
    rw [IsScalarTower.algebraMap_apply R S B]
    exact (exactDifferentialSpan S B n).mkQ.map_smul _ _

/-- The induced map between actual exact quotients, with the new target scalars restricted. -/
def relativeExactQuotientMap (n : ℕ) : ExactQuotient R A n →ₗ[R] ExactQuotient S B n := by
  exact (exactDifferentialSpan R A n).liftQ
    ((relativeExactQuotientProjection R S B n).comp
      (relativeFormMap R S A B (n + 1))) (by
        intro w hw
        exact (Submodule.Quotient.mk_eq_zero _).mpr (relativeFormMap_exact R S A B hw))

theorem relativeExactQuotientMap_mkQ (n : ℕ) (w : Forms R A (n + 1)) :
    relativeExactQuotientMap R S A B n ((exactDifferentialSpan R A n).mkQ w) =
      (exactDifferentialSpan S B n).mkQ (relativeFormMap R S A B (n + 1) w) := rfl

end Projective.DifferentialForms
