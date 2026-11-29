import PoleReduction.Projective.TwistedStandardCechExactness
import PoleReduction.Projective.StandardIntersectionPoleNumeratorEquivalence
import PoleReduction.Projective.AmbientStandardCechFunctionExactness
import PoleReduction.Projective.IntegralStandardCechBoundedElimination

/-!
# Integral bounded descent on the original hypersurface complement

The actual pole-m module identifies with regular numerators in Omega^q(dm).
Its positive Cech rows are exact by the proved positive-twist calculation.
The remaining degree-zero bounded row is the original ambient function row.
This discharges every geometric row hypothesis in bounded total elimination
and constructs a single integral global bounded representative.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul principalPartBaseChangeCoefficientTower
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Put back the original fixed pole denominator on each actual numerator component. -/
def integralStandardCechPoleFromNumerator (a q m : Nat) :
    AmbientStandardCechForms R n a q →ₗ[R] IntegralStandardCechForms R n f hf a q :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) q)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun I => localizedPoleFormMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) a

@[simp]
theorem integralStandardCechPoleFromNumerator_apply (a q m : Nat)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    integralStandardCechPoleFromNumerator R n f hf a q m x I =
      localizedPoleFormMap R (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val)
        (standardIntersectionEquation R n f hf I.val) q m (x I) := rfl

/-- The numerator construction retains the exact original pole witnesses. -/
theorem integralStandardCechPoleFromNumerator_mem_pole (a q m : Nat)
    (x : AmbientStandardCechForms R n a q) :
    integralStandardCechPoleFromNumerator R n f hf a q m x ∈
      integralStandardCechPoleForms R n f hf a q m := by
  intro I
  exact ⟨x I, rfl⟩

/-- Every original bounded cochain has actual integral numerator components. -/
theorem integralStandardCechPoleFromNumerator_surjective_on_pole (a q m : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (hx : x ∈ integralStandardCechPoleForms R n f hf a q m) :
    ∃ z : AmbientStandardCechForms R n a q,
      integralStandardCechPoleFromNumerator R n f hf a q m z = x := by
  choose z hz using hx
  exact ⟨z, funext hz⟩

/-- The numerator map is faithful for every nonzero homogeneous equation over a domain. -/
theorem integralStandardCechPoleFromNumerator_injective [IsDomain R] (hf0 : f ≠ 0)
    (a q m : Nat) :
    Function.Injective (integralStandardCechPoleFromNumerator R n f hf a q m) := by
  intro x y h
  funext I
  exact standardIntersectionPoleFormMap_injective R n f hf hf0 I.val q m (congrFun h I)

/-- The actual fixed-pole numerator comparison intertwines both alternating differentials. -/
theorem integralStandardCechPoleFromNumerator_delta [IsDomain R] (hf0 : f ≠ 0)
    (a q m : Nat) (x : AmbientStandardCechForms R n a q) :
    integralStandardCechDelta R n f hf a q
        (integralStandardCechPoleFromNumerator R n f hf a q m x) =
      integralStandardCechPoleFromNumerator R n f hf (a + 1) q m
        (twistedStandardCechDelta R n (d * m) a q x) := by
  apply LinearMap.congr_fun (FiniteOrderedCech.delta_map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) q)
    (fun hIJ => standardIntersectionTwistedFormRestriction R n (d * m) q hIJ)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun hIJ => integralStandardCechRestriction R n f hf q hIJ)
    (fun I => localizedPoleFormMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) ?_ a) x
  intro I J hIJ w
  exact congrArg Subtype.val
    (standardIntersectionPoleNumeratorEquiv_restriction R n f hf hf0 q m hIJ w)

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul principalPartBaseChangeCoefficientTower
variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- Every positive fixed-pole row has an actual integral bounded Cech primitive. -/
theorem integralStandardCechPoleRow_exact (hf0 : f ≠ 0) (hd : 0 < d)
    (a q m : Nat) (hm : 0 < m)
    (x : IntegralStandardCechForms R (n + 1) f hf (a + 1) q)
    (hx : x ∈ integralStandardCechPoleForms R (n + 1) f hf (a + 1) q m)
    (hclosed : integralStandardCechDelta R (n + 1) f hf (a + 1) q x = 0) :
    ∃ y : IntegralStandardCechForms R (n + 1) f hf a q,
      y ∈ integralStandardCechPoleForms R (n + 1) f hf a q m ∧
        integralStandardCechDelta R (n + 1) f hf a q y = x := by
  obtain ⟨z, hz⟩ :=
    integralStandardCechPoleFromNumerator_surjective_on_pole R (n + 1) f hf (a + 1) q m x hx
  have hzclosed : twistedStandardCechDelta R (n + 1) (d * m) (a + 1) q z = 0 := by
    apply integralStandardCechPoleFromNumerator_injective R (n + 1) f hf hf0 (a + 2) q m
    rw [← integralStandardCechPoleFromNumerator_delta, hz, hclosed, map_zero]
    exact hf0
  obtain ⟨v, hv⟩ :=
    twistedStandardCech_positive_exact R n (d * m) a q (Nat.mul_pos hd hm) z hzclosed
  refine ⟨integralStandardCechPoleFromNumerator R (n + 1) f hf a q m v,
    integralStandardCechPoleFromNumerator_mem_pole R (n + 1) f hf a q m v, ?_⟩
  rw [integralStandardCechPoleFromNumerator_delta R (n + 1) f hf hf0, hv, hz]

/-- The degree-zero bounded row is the actual integral ambient function row. -/
theorem integralStandardCechRegularFunctionRow_exact (hf0 : f ≠ 0)
    (a : Nat) (x : IntegralStandardCechForms R (n + 1) f hf (a + 1) 0)
    (hx : x ∈ integralStandardCechPoleForms R (n + 1) f hf (a + 1) 0 0)
    (hclosed : integralStandardCechDelta R (n + 1) f hf (a + 1) 0 x = 0) :
    ∃ y : IntegralStandardCechForms R (n + 1) f hf a 0,
      y ∈ integralStandardCechPoleForms R (n + 1) f hf a 0 0 ∧
        integralStandardCechDelta R (n + 1) f hf a 0 y = x := by
  obtain ⟨z, hz⟩ :=
    integralStandardCechPoleFromNumerator_surjective_on_pole R (n + 1) f hf (a + 1) 0 0 x hx
  have hzclosed : twistedStandardCechDelta R (n + 1) (d * 0) (a + 1) 0 z = 0 := by
    apply integralStandardCechPoleFromNumerator_injective R (n + 1) f hf hf0 (a + 2) 0 0
    rw [← integralStandardCechPoleFromNumerator_delta, hz, hclosed, map_zero]
    exact hf0
  have hzambient : ambientStandardCechDelta R (n + 1) (a + 1) 0 z = 0 := by
    simpa only [Nat.mul_zero, twistedStandardCechDelta_zero] using hzclosed
  obtain ⟨v, hv⟩ := ambientStandardCechFunctions_exact R (n + 1) a z hzambient
  refine ⟨integralStandardCechPoleFromNumerator R (n + 1) f hf a 0 0 v,
    integralStandardCechPoleFromNumerator_mem_pole R (n + 1) f hf a 0 0 v, ?_⟩
  rw [integralStandardCechPoleFromNumerator_delta R (n + 1) f hf hf0,
    Nat.mul_zero, twistedStandardCechDelta_zero, hv, hz]

/-- All specific degree-pole rows needed in integral bounded total descent are exact. -/
theorem integralStandardCechBoundedRow_exact (hf0 : f ≠ 0) (hd : 0 < d)
    (a b : Nat) (x : IntegralStandardCechForms R (n + 1) f hf (a + 1) b)
    (hx : x ∈ integralStandardCechPoleForms R (n + 1) f hf (a + 1) b b)
    (hclosed : integralStandardCechDelta R (n + 1) f hf (a + 1) b x = 0) :
    ∃ y : IntegralStandardCechForms R (n + 1) f hf a b,
      y ∈ integralStandardCechPoleForms R (n + 1) f hf a b b ∧
        integralStandardCechDelta R (n + 1) f hf a b y = x := by
  cases b with
  | zero => exact integralStandardCechRegularFunctionRow_exact R n f hf hf0 a x hx hclosed
  | succ b =>
      exact integralStandardCechPoleRow_exact R n f hf hf0 hd a (b + 1) (b + 1)
        (Nat.succ_pos b) x hx hclosed

/-- An actual bounded total cocycle has one global integral bounded representative. -/
theorem integralStandardCechBoundedTotal_glues (hf0 : f ≠ 0) (hd : 0 < d)
    (q : Nat) (x : IntegralStandardCechTotalForms R (n + 1) f hf 0 q)
    (hx : x ∈ integralStandardCechTotalPoleForms R (n + 1) f hf 0 q)
    (hclosed : integralStandardCechTotalDifferential R (n + 1) f hf 0 q x = 0) :
    ∃ omega : Forms R (ComplementRing R (n + 1) f) q,
      ∃ nu : IntegralStandardCechPrimitiveForms R (n + 1) f hf 0 q,
        omega ∈ complementGeometricPoleForms R f hf q q ∧
        IntegralStandardCechPrimitiveBounded R (n + 1) f hf 0 q nu ∧
        x = integralStandardCechTotalHead R (n + 1) f hf 0 q
            (fun I => standardGlobalFormRestriction R (n + 1) f hf I.val q omega) +
          integralStandardCechPrimitiveDifferential R (n + 1) f hf 0 q nu :=
  integralStandardCechBoundedTotal_glues_of_row_exact R f hf hd
    (integralStandardCechBoundedRow_exact R n f hf hf0 hd) q x hx hclosed

/-- An integral logarithmic cocycle descends to one global degree-pole form, integrally. -/
theorem integralStandardCechLogarithmicTotal_glues (hf0 : f ≠ 0) (hd : 0 < d)
    (q : Nat) (x : IntegralStandardCechTotalForms R (n + 1) f hf 0 q)
    (hx : IntegralStandardCechTotalLogarithmic R (n + 1) f hf 0 q x)
    (hclosed : integralStandardCechTotalDifferential R (n + 1) f hf 0 q x = 0) :
    ∃ omega : Forms R (ComplementRing R (n + 1) f) q,
      ∃ nu : IntegralStandardCechPrimitiveForms R (n + 1) f hf 0 q,
        omega ∈ complementGeometricPoleForms R f hf q q ∧
        IntegralStandardCechPrimitiveBounded R (n + 1) f hf 0 q nu ∧
        x = integralStandardCechTotalHead R (n + 1) f hf 0 q
            (fun I => standardGlobalFormRestriction R (n + 1) f hf I.val q omega) +
          integralStandardCechPrimitiveDifferential R (n + 1) f hf 0 q nu :=
  integralStandardCechBoundedTotal_glues R n f hf hf0 hd q x
    (integralStandardCechTotalLogarithmic_mem_pole R (n + 1) f hf 0 q x hx) hclosed

end Projective.Hypersurface
