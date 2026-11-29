import PoleReduction.Projective.IntegralStandardCechTotalComplex
import PoleReduction.Projective.LocalizedBoundedDeRham
import PoleReduction.Projective.StandardIntersectionRestriction

/-!
# The actual integral Cech complex with degree pole bounds

In exterior degree b the bound is ordinary pole at most b. Both pieces of
the total differential preserve this diagonal bound: restriction keeps the
pole bound and exterior differentiation raises it by at most one. This
constructs the bounded complex needed for integral descent; it does not
assert its higher Cech vanishing.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul numeratorCoefficientTower principalPartsIntermediateTower
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Actual integral logarithmic forms in one Cech bidegree. -/
def integralStandardCechLogarithmicForms (a b : Nat) :
    Submodule R (IntegralStandardCechForms R n f hf a b) where
  carrier := {x | ∀ I : StandardCechIndex n a,
    x I ∈ logarithmicForms R (StandardIntersectionRing R n I.val.val)
      (StandardComplementIntersectionRing R n f hf I.val)
      (standardIntersectionEquation R n f hf I.val) b}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' hx hy := fun I => Submodule.add_mem _ (hx I) (hy I)
  smul_mem' c _ hx := fun I =>
    ((logarithmicForms R (StandardIntersectionRing R n I.val.val)
      (StandardComplementIntersectionRing R n f hf I.val)
      (standardIntersectionEquation R n f hf I.val) b).restrictScalars R).smul_mem c (hx I)

/-- Integral degree-zero logarithmic cochains are actual ambient regular functions. -/
theorem integralStandardCechLogarithmicForms_zero (a : Nat)
    (x : IntegralStandardCechForms R n f hf a 0) :
    x ∈ integralStandardCechLogarithmicForms R n f hf a 0 ↔
      ∀ I : StandardCechIndex n a, x I ∈ regularLocalizedForms R
        (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val) 0 := by
  change (∀ I : StandardCechIndex n a, x I ∈ logarithmicForms R
    (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val) 0) ↔ _
  simp only [logarithmicForms_zero]

/-- Alternating restriction preserves integral logarithmic cochains. -/
theorem integralStandardCechDelta_mem_logarithmic (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b)
    (hx : x ∈ integralStandardCechLogarithmicForms R n f hf a b) :
    integralStandardCechDelta R n f hf a b x ∈
      integralStandardCechLogarithmicForms R n f hf (a + 1) b := by
  intro I
  rw [integralStandardCechDelta_apply]
  apply ((logarithmicForms R (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val) b).restrictScalars R).sum_mem
  intro i _
  apply ((logarithmicForms R (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val) b).restrictScalars R).smul_mem
  exact standardComplementIntersectionMap_mem_logarithmic R n f hf
    (I.face_subset i) b (x (I.face i)) (hx (I.face i))

/-- The actual exterior derivative preserves integral logarithmic cochains. -/
theorem integralStandardCechExteriorDerivative_mem_logarithmic (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b)
    (hx : x ∈ integralStandardCechLogarithmicForms R n f hf a b) :
    integralStandardCechExteriorDerivative R n f hf a b x ∈
      integralStandardCechLogarithmicForms R n f hf a (b + 1) := by
  intro I
  exact exteriorDerivative_mem_logarithmicForms R
    (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val)
    (standardIntersectionPolynomial R n I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val) b (x I) (hx I)

/-- The actual integral logarithmic total diagonal. -/
def integralStandardCechTotalLogarithmicForms (a q : Nat) :
    Submodule R (IntegralStandardCechTotalForms R n f hf a q) :=
  match q with
  | 0 => integralStandardCechLogarithmicForms R n f hf a 0
  | q + 1 => (integralStandardCechLogarithmicForms R n f hf a (q + 1)).prod
      (integralStandardCechTotalLogarithmicForms (a + 1) q)

/-- Integral logarithmicity of an actual total cochain; the terminal function is regular. -/
def IntegralStandardCechTotalLogarithmic (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q) : Prop :=
  x ∈ integralStandardCechTotalLogarithmicForms R n f hf a q

/-- A logarithmic head extends by zero to a logarithmic total cochain. -/
theorem integralStandardCechTotalHead_mem_logarithmic (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (hx : x ∈ integralStandardCechLogarithmicForms R n f hf a q) :
    IntegralStandardCechTotalLogarithmic R n f hf a q
      (integralStandardCechTotalHead R n f hf a q x) := by
  cases q with
  | zero => exact hx
  | succ q => exact ⟨hx, Submodule.zero_mem _⟩

/-- The actual total differential preserves integral logarithmicity. -/
theorem integralStandardCechTotalDifferential_mem_logarithmic (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : IntegralStandardCechTotalLogarithmic R n f hf a q x) :
    IntegralStandardCechTotalLogarithmic R n f hf a (q + 1)
      (integralStandardCechTotalDifferential R n f hf a q x) := by
  induction q generalizing a with
  | zero =>
      exact ⟨Submodule.smul_mem _ _
          (integralStandardCechExteriorDerivative_mem_logarithmic R n f hf a 0 x hx),
        integralStandardCechDelta_mem_logarithmic R n f hf a 0 x hx⟩
  | succ q ih =>
      change _ ∈ integralStandardCechLogarithmicForms R n f hf a (q + 2) ∧
        _ ∈ integralStandardCechTotalLogarithmicForms R n f hf (a + 1) (q + 1)
      refine ⟨Submodule.smul_mem _ _
        (integralStandardCechExteriorDerivative_mem_logarithmic R n f hf a (q + 1)
          x.1 hx.1), ?_⟩
      apply Submodule.add_mem
      · exact integralStandardCechTotalHead_mem_logarithmic R n f hf (a + 1) (q + 1) _
          (integralStandardCechDelta_mem_logarithmic R n f hf a (q + 1) x.1 hx.1)
      · exact ih (a + 1) x.2 hx.2

/-- A fixed ordinary pole bound on actual integral Cech cochains. -/
def integralStandardCechPoleForms (a b m : Nat) :
    Submodule R (IntegralStandardCechForms R n f hf a b) where
  carrier := {x | ∀ I : StandardCechIndex n a,
    x I ∈ localizedPoleForms R (StandardIntersectionRing R n I.val.val)
      (StandardComplementIntersectionRing R n f hf I.val)
      (standardIntersectionEquation R n f hf I.val) b m}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' hx hy := fun I => Submodule.add_mem _ (hx I) (hy I)
  smul_mem' c _ hx := fun I => Submodule.smul_mem _ c (hx I)

/-- Every actual restriction retains the fixed integral pole bound. -/
theorem integralStandardCechDelta_mem_pole (a b m : Nat)
    (x : IntegralStandardCechForms R n f hf a b)
    (hx : x ∈ integralStandardCechPoleForms R n f hf a b m) :
    integralStandardCechDelta R n f hf a b x ∈
      integralStandardCechPoleForms R n f hf (a + 1) b m := by
  intro I
  rw [integralStandardCechDelta_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact standardComplementIntersectionMap_mem_pole R n f hf (I.face_subset i)
    b m (x (I.face i)) (hx (I.face i))

/-- Exterior differentiation of actual integral cochains raises poles by at most one. -/
theorem integralStandardCechExteriorDerivative_mem_pole (a b m : Nat)
    (x : IntegralStandardCechForms R n f hf a b)
    (hx : x ∈ integralStandardCechPoleForms R n f hf a b m) :
    integralStandardCechExteriorDerivative R n f hf a b x ∈
      integralStandardCechPoleForms R n f hf a (b + 1) (m + 1) := by
  intro I
  exact exteriorDerivative_mem_localizedPoleForms R
    (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val)
    (standardIntersectionPolynomial R n I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val) b m (x I) (hx I)

/-- Pointwise logarithmicity supplies the required exterior-degree pole bound. -/
theorem integralStandardCechPoleForms_of_logarithmic (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b)
    (hx : ∀ I : StandardCechIndex n a,
      x I ∈ logarithmicForms R (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val)
        (standardIntersectionEquation R n f hf I.val) b) :
    x ∈ integralStandardCechPoleForms R n f hf a b b := by
  intro I
  exact logarithmicForms_mem_degreePole R (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionEquation R n f hf I.val) b (x I) (hx I)

/-- The integral total diagonal with pole at most the exterior degree on each component. -/
def integralStandardCechTotalPoleForms (a q : Nat) :
    Submodule R (IntegralStandardCechTotalForms R n f hf a q) :=
  match q with
  | 0 => integralStandardCechPoleForms R n f hf a 0 0
  | q + 1 => (integralStandardCechPoleForms R n f hf a (q + 1) (q + 1)).prod
      (integralStandardCechTotalPoleForms (a + 1) q)

/-- Integral logarithmic total cochains satisfy every component's degree pole bound. -/
theorem integralStandardCechTotalLogarithmic_mem_pole (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : IntegralStandardCechTotalLogarithmic R n f hf a q x) :
    x ∈ integralStandardCechTotalPoleForms R n f hf a q := by
  induction q generalizing a with
  | zero => exact integralStandardCechPoleForms_of_logarithmic R n f hf a 0 x hx
  | succ q ih =>
      exact ⟨integralStandardCechPoleForms_of_logarithmic R n f hf a (q + 1) x.1 hx.1,
        ih (a + 1) x.2 hx.2⟩

/-- Including a bounded head retains all degree pole bounds. -/
theorem integralStandardCechTotalHead_mem_pole (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (hx : x ∈ integralStandardCechPoleForms R n f hf a q q) :
    integralStandardCechTotalHead R n f hf a q x ∈
      integralStandardCechTotalPoleForms R n f hf a q := by
  cases q with
  | zero => exact hx
  | succ q => exact ⟨hx, Submodule.zero_mem _⟩

/-- The actual total differential preserves the integral degree pole bounds. -/
theorem integralStandardCechTotalDifferential_mem_pole (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : x ∈ integralStandardCechTotalPoleForms R n f hf a q) :
    integralStandardCechTotalDifferential R n f hf a q x ∈
      integralStandardCechTotalPoleForms R n f hf a (q + 1) := by
  induction q generalizing a with
  | zero =>
      exact ⟨Submodule.smul_mem _ _
          (integralStandardCechExteriorDerivative_mem_pole R n f hf a 0 0 x hx),
        integralStandardCechDelta_mem_pole R n f hf a 0 0 x hx⟩
  | succ q ih =>
      change _ ∈ integralStandardCechPoleForms R n f hf a (q + 2) (q + 2) ∧
        _ ∈ integralStandardCechTotalPoleForms R n f hf (a + 1) (q + 1)
      refine ⟨Submodule.smul_mem _ _
        (integralStandardCechExteriorDerivative_mem_pole R n f hf a (q + 1) (q + 1)
          x.1 hx.1), ?_⟩
      apply Submodule.add_mem
      · exact integralStandardCechTotalHead_mem_pole R n f hf (a + 1) (q + 1) _
          (integralStandardCechDelta_mem_pole R n f hf a (q + 1) (q + 1) x.1 hx.1)
      · exact ih (a + 1) x.2 hx.2

/-- The restriction of the actual total differential to bounded integral forms. -/
def integralStandardCechBoundedDifferential (a q : Nat) :
    integralStandardCechTotalPoleForms R n f hf a q →ₗ[R]
      integralStandardCechTotalPoleForms R n f hf a (q + 1) :=
  (integralStandardCechTotalDifferential R n f hf a q).restrict
    (integralStandardCechTotalDifferential_mem_pole R n f hf a q)

/-- The bounded integral total differential squares to zero. -/
theorem integralStandardCechBoundedDifferential_sq (a q : Nat)
    (x : integralStandardCechTotalPoleForms R n f hf a q) :
    integralStandardCechBoundedDifferential R n f hf a (q + 1)
      (integralStandardCechBoundedDifferential R n f hf a q x) = 0 := by
  apply Subtype.ext
  exact integralStandardCechTotalDifferential_sq_apply R n f hf a q x.val

/-- The actual degree-b pole bounds form an integral total cochain complex. -/
def integralStandardCechBoundedComplex (a : Nat) : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R
    (fun q => integralStandardCechTotalPoleForms R n f hf a q)
    (fun q => integralStandardCechBoundedDifferential R n f hf a q)
    (fun q x => integralStandardCechBoundedDifferential_sq R n f hf a q x)

end Projective.Hypersurface
