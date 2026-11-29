import PoleReduction.Projective.TensorAmbientStandardCechTotalComplex
import PoleReduction.Projective.StandardCechTotalComplex
import PoleReduction.Projective.TensorStandardIntersectionRestriction
import PoleReduction.DifferentialForms.ComplexDescent

/-!
# Actual generic ambient cochains inside the complement complex

Every summand is a differential form on the original coefficient-extended
ambient standard intersection. Restriction uses the existing algebra maps. The
square-zero and commutation identities use their proved composition and
differential naturality; no choices of local primitives enter these maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct BigOperators
open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Original ambient regular forms included into the actual complement forms. -/
def tensorAmbientStandardCechToComplement (a b : Nat) :
    TensorAmbientStandardCechForms R K n a b →ₗ[K] StandardCechForms R K n f hf a b :=
  FiniteOrderedCech.map K
    (fun I => Forms K (TensorStandardIntersectionRing R K n I) b)
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b)
    (fun I => formMap K (TensorStandardIntersectionRing R K n I)
      (TensorStandardComplementIntersectionRing R K n f hf I) b) a

@[simp]
theorem tensorAmbientStandardCechToComplement_apply (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) (I : StandardCechIndex n a) :
    tensorAmbientStandardCechToComplement R K n f hf a b x I =
      formMap K (TensorStandardIntersectionRing R K n I.val)
        (TensorStandardComplementIntersectionRing R K n f hf I.val) b (x I) := rfl

/-- Ambient inclusion commutes with alternating restriction. -/
theorem tensorAmbientStandardCechToComplement_delta (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) :
    tensorAmbientStandardCechToComplement R K n f hf (a + 1) b
        (tensorAmbientStandardCechDelta R K n a b x) =
      standardCechDelta R K n f hf a b
        (tensorAmbientStandardCechToComplement R K n f hf a b x) := by
  have h : (standardCechDelta R K n f hf a b).comp
      (tensorAmbientStandardCechToComplement R K n f hf a b) =
      (tensorAmbientStandardCechToComplement R K n f hf (a + 1) b).comp
        (tensorAmbientStandardCechDelta R K n a b) := by
    apply FiniteOrderedCech.delta_map
    intro I J hIJ w
    exact LocalizedFormRestriction.formMapOfHom_regular K
      (TensorStandardIntersectionRing R K n I) (TensorStandardComplementIntersectionRing R K n f
        hf I)
      (TensorStandardIntersectionRing R K n J) (TensorStandardComplementIntersectionRing R K n f
        hf J)
      (tensorStandardIntersectionMap R K n hIJ) (tensorStandardComplementIntersectionMap R K n f
        hf hIJ)
      (tensorStandardComplementIntersectionMap_regular R K n f hf hIJ) b w
  exact (LinearMap.congr_fun h x).symm

/-- Ambient inclusion commutes with the original exterior derivative. -/
theorem tensorAmbientStandardCechToComplement_derivative (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) :
    tensorAmbientStandardCechToComplement R K n f hf a (b + 1)
        (tensorAmbientStandardCechExteriorDerivative R K n a b x) =
      standardCechExteriorDerivative R K n f hf a b
        (tensorAmbientStandardCechToComplement R K n f hf a b x) := by
  funext I
  exact formMap_exteriorDerivative K (TensorStandardIntersectionRing R K n I.val)
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I.val))
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I.val))
      b (x I)

/-- Componentwise ambient regularity on the integral complement Cech diagram. -/
def StandardCechRegular (a b : Nat)
    (x : StandardCechForms R K n f hf a b) : Prop :=
  ∀ I : StandardCechIndex n a,
    x I ∈ regularLocalizedForms K (TensorStandardIntersectionRing R K n I.val)
      (TensorStandardComplementIntersectionRing R K n f hf I.val) b

/-- Actual ambient cochains have exactly the regular complement cochains as image. -/
theorem tensorAmbientStandardCechToComplement_range (a b : Nat)
    (x : StandardCechForms R K n f hf a b) :
    (∃ y, tensorAmbientStandardCechToComplement R K n f hf a b y = x) ↔
      StandardCechRegular R K n f hf a b x := by
  constructor
  · rintro ⟨y, rfl⟩ I
    exact ⟨y I, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

/-- Actual ambient cochain inclusion is injective for a nonzero equation. -/
theorem tensorAmbientStandardCechToComplement_injective [IsDomain R] [Module.Flat R K] (hf0 : f ≠ 0)
    (a b : Nat) : Function.Injective (tensorAmbientStandardCechToComplement R K n f hf a b) := by
  intro x y h
  funext I
  exact standardIntersectionTensorRegularFormMap_injective R K n f hf I.val hf0 b
    (congrFun h I)

/-- The integral ambient total diagonal included in the complement diagonal. -/
def tensorAmbientStandardCechTotalToComplement (a q : Nat) :
    TensorAmbientStandardCechTotalForms R K n a q →ₗ[K]
      StandardCechTotalForms R K n f hf a q :=
  match q with
  | 0 => tensorAmbientStandardCechToComplement R K n f hf a 0
  | q + 1 =>
      (tensorAmbientStandardCechToComplement R K n f hf a (q + 1)).prodMap
        (tensorAmbientStandardCechTotalToComplement (a + 1) q)

@[simp]
theorem tensorAmbientStandardCechTotalToComplement_zero (a : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a 0) :
    tensorAmbientStandardCechTotalToComplement R K n f hf a 0 x =
      tensorAmbientStandardCechToComplement R K n f hf a 0 x := rfl

@[simp]
theorem tensorAmbientStandardCechTotalToComplement_succ (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a (q + 1)) :
    tensorAmbientStandardCechTotalToComplement R K n f hf a (q + 1) x =
      (tensorAmbientStandardCechToComplement R K n f hf a (q + 1) x.1,
        tensorAmbientStandardCechTotalToComplement R K n f hf (a + 1) q x.2) := rfl

@[simp]
theorem tensorAmbientStandardCechTotalToComplement_head (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    tensorAmbientStandardCechTotalToComplement R K n f hf a q
        (tensorAmbientStandardCechTotalHead R K n a q x) =
      standardCechTotalHead R K n f hf a q
        (tensorAmbientStandardCechToComplement R K n f hf a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      change (tensorAmbientStandardCechToComplement R K n f hf a (q + 1) x,
        tensorAmbientStandardCechTotalToComplement R K n f hf (a + 1) q 0) =
          (tensorAmbientStandardCechToComplement R K n f hf a (q + 1) x, 0)
      rw [map_zero]

/-- The actual integral ambient inclusion commutes with the total differential. -/
theorem tensorAmbientStandardCechTotalToComplement_differential (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    tensorAmbientStandardCechTotalToComplement R K n f hf a (q + 1)
        (tensorAmbientStandardCechTotalDifferential R K n a q x) =
      standardCechTotalDifferential R K n f hf a q
        (tensorAmbientStandardCechTotalToComplement R K n f hf a q x) := by
  induction q generalizing a with
  | zero =>
      change (tensorAmbientStandardCechToComplement R K n f hf a 1
          ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0 x),
        tensorAmbientStandardCechToComplement R K n f hf (a + 1) 0
          (tensorAmbientStandardCechDelta R K n a 0 x)) = _
      rw [map_smul, tensorAmbientStandardCechToComplement_derivative,
        tensorAmbientStandardCechToComplement_delta]
      rfl
  | succ q ih =>
      change (tensorAmbientStandardCechToComplement R K n f hf a (q + 2)
          ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1),
        tensorAmbientStandardCechTotalToComplement R K n f hf (a + 1) (q + 1)
          (tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
            (tensorAmbientStandardCechDelta R K n a (q + 1) x.1) +
              tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2)) = _
      rw [map_smul, tensorAmbientStandardCechToComplement_derivative, map_add,
        tensorAmbientStandardCechTotalToComplement_head,
          tensorAmbientStandardCechToComplement_delta, ih]
      rfl

/-- Regularity on every component of the actual integral total diagonal. -/
def StandardCechTotalRegular (a q : Nat) :
    StandardCechTotalForms R K n f hf a q → Prop :=
  match q with
  | 0 => StandardCechRegular R K n f hf a 0
  | q + 1 => fun x => StandardCechRegular R K n f hf a (q + 1) x.1 ∧
      StandardCechTotalRegular (a + 1) q x.2

/-- Componentwise regularity constructs an actual ambient total cochain. -/
theorem tensorAmbientStandardCechTotalToComplement_range (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) :
    (∃ y, tensorAmbientStandardCechTotalToComplement R K n f hf a q y = x) ↔
      StandardCechTotalRegular R K n f hf a q x := by
  induction q generalizing a with
  | zero => exact tensorAmbientStandardCechToComplement_range R K n f hf a 0 x
  | succ q ih =>
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(tensorAmbientStandardCechToComplement_range R K n f hf a (q + 1) _).mp
          ⟨y.1, rfl⟩, (ih (a + 1) _).mp ⟨y.2, rfl⟩⟩
      · rintro ⟨hhead, htail⟩
        obtain ⟨y, hy⟩ := (tensorAmbientStandardCechToComplement_range R K n f hf a (q + 1) _).mpr
          hhead
        obtain ⟨z, hz⟩ := (ih (a + 1) _).mpr htail
        exact ⟨(y, z), Prod.ext hy hz⟩

/-- The actual total ambient inclusion is injective in all degrees. -/
theorem tensorAmbientStandardCechTotalToComplement_injective [IsDomain R] [Module.Flat R K] (hf0
  : f ≠ 0)
    (a q : Nat) : Function.Injective (tensorAmbientStandardCechTotalToComplement R K n f hf a q)
      := by
  induction q generalizing a with
  | zero => exact tensorAmbientStandardCechToComplement_injective R K n f hf hf0 a 0
  | succ q ih =>
      intro x y h
      exact Prod.ext
        (tensorAmbientStandardCechToComplement_injective R K n f hf hf0 a (q + 1)
          (congrArg Prod.fst h))
        (ih (a + 1) (congrArg Prod.snd h))

end Projective.Hypersurface
