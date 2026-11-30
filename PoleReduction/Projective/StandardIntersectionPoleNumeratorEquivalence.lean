import PoleReduction.Projective.StandardIntersectionTwistedLaurentForms
import PoleReduction.Projective.StandardIntersectionRestriction

/-!
# The actual pole module and its twisted regular numerator

For a nonzero equation over a domain the original pole-denominator map is
injective. Its image is exactly the archive's pole module. The resulting
equivalence intertwines actual complement restriction with the literal
O(d*m) numerator transition, without assuming a lattice comparison.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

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

/-- Restriction on the original fixed-pole submodules, with their actual witnesses. -/
def standardIntersectionPoleRestriction (q m : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    localizedPoleForms R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (standardIntersectionEquation R n f hf I) q m →ₗ[R]
      localizedPoleForms R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q m where
  toFun w := ⟨formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q w.val,
    standardComplementIntersectionMap_mem_pole R n f hf hIJ q m w.val w.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- A fixed original pole denominator has a unique actual regular numerator. -/
theorem standardIntersectionPoleFormMap_injective [IsDomain R] (hf0 : f ≠ 0)
    (I : StandardIntersectionIndex n) (q m : Nat) :
    Function.Injective (localizedPoleFormMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) := by
  intro w v h
  apply standardIntersectionRegularFormMap_injective R n f hf hf0 I q
  change formMap R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I) q w =
    formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q v
  have hs := congrArg (fun z : Forms R (StandardComplementIntersectionRing R n f hf I) q =>
    (algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I)) ^ m • z) h
  simpa only [localizedPoleFormMap, LinearMap.coe_mk, AddHom.coe_mk,
    smul_smul, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_smul] using hs

/-- The regular numerator is linearly equivalent to the original fixed-pole module. -/
def standardIntersectionPoleNumeratorEquiv [IsDomain R] (hf0 : f ≠ 0)
    (I : StandardIntersectionIndex n) (q m : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[R]
      localizedPoleForms R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (standardIntersectionEquation R n f hf I) q m :=
  LinearEquiv.ofInjective _ (standardIntersectionPoleFormMap_injective R n f hf hf0 I q m)

@[simp]
theorem standardIntersectionPoleNumeratorEquiv_apply [IsDomain R] (hf0 : f ≠ 0)
    (I : StandardIntersectionIndex n) (q m : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (standardIntersectionPoleNumeratorEquiv R n f hf hf0 I q m w :
      Forms R (StandardComplementIntersectionRing R n f hf I) q) =
      localizedPoleFormMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (standardIntersectionEquation R n f hf I) q m w := rfl

/-- The original fixed-pole transition is exactly the O(d*m) regular-numerator transition. -/
theorem standardIntersectionPoleNumeratorEquiv_restriction [IsDomain R] (hf0 : f ≠ 0)
    (q m : Nat) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionPoleRestriction R n f hf q m hIJ
        (standardIntersectionPoleNumeratorEquiv R n f hf hf0 I q m w) =
      standardIntersectionPoleNumeratorEquiv R n f hf hf0 J q m
        (standardIntersectionTwistedFormRestriction R n (d * m) q hIJ w) := by
  apply Subtype.ext
  change formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q
      (localizedPoleFormMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (standardIntersectionEquation R n f hf I) q m w) =
    localizedPoleFormMap R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q m _
  rw [standardComplementIntersectionMap_poleNumerator]
  congr 1
  simp only [standardIntersectionTwistedFormRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    standardIntersectionEquationUnit, Units.inv_pow_eq_pow_inv, pow_mul,
    ambientStandardCechRestriction]

set_option maxHeartbeats 1000000 in
-- Keep the original submodule coefficient actions through the two numerator equivalences.
/-- Recovering the regular numerator commutes with the actual fixed-pole restriction. -/
theorem standardIntersectionPoleNumeratorEquiv_symm_restriction [IsDomain R] (hf0 : f ≠ 0)
    (q m : Nat) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (w : localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) :
    (standardIntersectionPoleNumeratorEquiv R n f hf hf0 J q m).symm
        (standardIntersectionPoleRestriction R n f hf q m hIJ w) =
      standardIntersectionTwistedFormRestriction R n (d * m) q hIJ
        ((standardIntersectionPoleNumeratorEquiv R n f hf hf0 I q m).symm w) := by
  let eI := standardIntersectionPoleNumeratorEquiv R n f hf hf0 I q m
  let eJ := standardIntersectionPoleNumeratorEquiv R n f hf hf0 J q m
  let r := standardIntersectionPoleRestriction R n f hf q m hIJ
  let s := standardIntersectionTwistedFormRestriction R n (d * m) q hIJ
  have h : r w = eJ (s (eI.symm w)) :=
    (congrArg r (eI.apply_symm_apply w)).symm.trans
      (standardIntersectionPoleNumeratorEquiv_restriction R n f hf hf0 q m hIJ (eI.symm w))
  exact (congrArg eJ.symm h).trans (eJ.symm_apply_apply (s (eI.symm w)))

end Projective.Hypersurface
