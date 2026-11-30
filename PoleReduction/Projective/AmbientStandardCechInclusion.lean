import PoleReduction.Projective.AmbientStandardCechTotalComplex
import PoleReduction.Projective.IntegralStandardCechTotalComplex

/-!
# Actual ambient regular cochains inside complement cochains

The maps are the original ambient-to-complement form maps on each standard
intersection. Their image consists exactly of componentwise regular forms.
The total inclusion commutes with the signed differential and is injective
for a nonzero equation over a domain.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Original ambient regular forms included into the actual complement forms. -/
def ambientStandardCechToComplement (a b : Nat) :
    AmbientStandardCechForms R n a b →ₗ[R] IntegralStandardCechForms R n f hf a b :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) b)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) b)
    (fun I => formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) b) a

@[simp]
theorem ambientStandardCechToComplement_apply (a b : Nat)
    (x : AmbientStandardCechForms R n a b) (I : StandardCechIndex n a) :
    ambientStandardCechToComplement R n f hf a b x I =
      formMap R (StandardIntersectionRing R n I.val.val)
        (StandardComplementIntersectionRing R n f hf I.val) b (x I) := rfl

/-- Ambient inclusion commutes with alternating restriction. -/
theorem ambientStandardCechToComplement_delta (a b : Nat)
    (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechToComplement R n f hf (a + 1) b
        (ambientStandardCechDelta R n a b x) =
      integralStandardCechDelta R n f hf a b
        (ambientStandardCechToComplement R n f hf a b x) := by
  have h : (integralStandardCechDelta R n f hf a b).comp
      (ambientStandardCechToComplement R n f hf a b) =
      (ambientStandardCechToComplement R n f hf (a + 1) b).comp
        (ambientStandardCechDelta R n a b) := by
    apply FiniteOrderedCech.delta_map
    intro I J hIJ w
    exact LocalizedFormRestriction.formMapOfHom_regular R
      (StandardIntersectionRing R n I.val) (StandardComplementIntersectionRing R n f hf I)
      (StandardIntersectionRing R n J.val) (StandardComplementIntersectionRing R n f hf J)
      (standardIntersectionMap R n hIJ) (standardComplementIntersectionMap R n f hf hIJ)
      (standardComplementIntersectionMap_map R n f hf hIJ) b w
  exact (LinearMap.congr_fun h x).symm

/-- Ambient inclusion commutes with the original exterior derivative. -/
theorem ambientStandardCechToComplement_derivative (a b : Nat)
    (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechToComplement R n f hf a (b + 1)
        (ambientStandardCechExteriorDerivative R n a b x) =
      integralStandardCechExteriorDerivative R n f hf a b
        (ambientStandardCechToComplement R n f hf a b x) := by
  funext I
  exact formMap_exteriorDerivative R (StandardIntersectionRing R n I.val.val)
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardIntersectionPolynomial R n I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val) b (x I)

/-- Componentwise ambient regularity on the integral complement Cech diagram. -/
def IntegralStandardCechRegular (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) : Prop :=
  ∀ I : StandardCechIndex n a,
    x I ∈ regularLocalizedForms R (StandardIntersectionRing R n I.val.val)
      (StandardComplementIntersectionRing R n f hf I.val) b

/-- Actual ambient cochains have exactly the regular complement cochains as image. -/
theorem ambientStandardCechToComplement_range (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) :
    (∃ y, ambientStandardCechToComplement R n f hf a b y = x) ↔
      IntegralStandardCechRegular R n f hf a b x := by
  constructor
  · rintro ⟨y, rfl⟩ I
    exact ⟨y I, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

/-- Actual ambient cochain inclusion is injective for a nonzero equation. -/
theorem ambientStandardCechToComplement_injective [IsDomain R] (hf0 : f ≠ 0)
    (a b : Nat) : Function.Injective (ambientStandardCechToComplement R n f hf a b) := by
  intro x y h
  funext I
  exact standardIntersectionRegularFormMap_injective R n f hf hf0 I.val b
    (congrFun h I)

/-- The integral ambient total diagonal included in the complement diagonal. -/
def ambientStandardCechTotalToComplement (a q : Nat) :
    AmbientStandardCechTotalForms R n a q →ₗ[R]
      IntegralStandardCechTotalForms R n f hf a q :=
  match q with
  | 0 => ambientStandardCechToComplement R n f hf a 0
  | q + 1 =>
      (ambientStandardCechToComplement R n f hf a (q + 1)).prodMap
        (ambientStandardCechTotalToComplement (a + 1) q)

@[simp]
theorem ambientStandardCechTotalToComplement_zero (a : Nat)
    (x : AmbientStandardCechTotalForms R n a 0) :
    ambientStandardCechTotalToComplement R n f hf a 0 x =
      ambientStandardCechToComplement R n f hf a 0 x := rfl

@[simp]
theorem ambientStandardCechTotalToComplement_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    ambientStandardCechTotalToComplement R n f hf a (q + 1) x =
      (ambientStandardCechToComplement R n f hf a (q + 1) x.1,
        ambientStandardCechTotalToComplement R n f hf (a + 1) q x.2) := rfl

@[simp]
theorem ambientStandardCechTotalToComplement_head (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechTotalToComplement R n f hf a q
        (ambientStandardCechTotalHead R n a q x) =
      integralStandardCechTotalHead R n f hf a q
        (ambientStandardCechToComplement R n f hf a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      change (ambientStandardCechToComplement R n f hf a (q + 1) x,
        ambientStandardCechTotalToComplement R n f hf (a + 1) q 0) =
          (ambientStandardCechToComplement R n f hf a (q + 1) x, 0)
      rw [map_zero]

/-- The actual integral ambient inclusion commutes with the total differential. -/
theorem ambientStandardCechTotalToComplement_differential (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalToComplement R n f hf a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      integralStandardCechTotalDifferential R n f hf a q
        (ambientStandardCechTotalToComplement R n f hf a q x) := by
  induction q generalizing a with
  | zero =>
      change (ambientStandardCechToComplement R n f hf a 1
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x),
        ambientStandardCechToComplement R n f hf (a + 1) 0
          (ambientStandardCechDelta R n a 0 x)) = _
      rw [map_smul, ambientStandardCechToComplement_derivative,
        ambientStandardCechToComplement_delta]
      rfl
  | succ q ih =>
      change (ambientStandardCechToComplement R n f hf a (q + 2)
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1) x.1),
        ambientStandardCechTotalToComplement R n f hf (a + 1) (q + 1)
          (ambientStandardCechTotalHead R n (a + 1) (q + 1)
            (ambientStandardCechDelta R n a (q + 1) x.1) +
              ambientStandardCechTotalDifferential R n (a + 1) q x.2)) = _
      rw [map_smul, ambientStandardCechToComplement_derivative, map_add,
        ambientStandardCechTotalToComplement_head, ambientStandardCechToComplement_delta, ih]
      rfl

/-- Regularity on every component of the actual integral total diagonal. -/
def IntegralStandardCechTotalRegular (a q : Nat) :
    IntegralStandardCechTotalForms R n f hf a q → Prop :=
  match q with
  | 0 => IntegralStandardCechRegular R n f hf a 0
  | q + 1 => fun x => IntegralStandardCechRegular R n f hf a (q + 1) x.1 ∧
      IntegralStandardCechTotalRegular (a + 1) q x.2

/-- Componentwise regularity constructs an actual ambient total cochain. -/
theorem ambientStandardCechTotalToComplement_range (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    (∃ y, ambientStandardCechTotalToComplement R n f hf a q y = x) ↔
      IntegralStandardCechTotalRegular R n f hf a q x := by
  induction q generalizing a with
  | zero => exact ambientStandardCechToComplement_range R n f hf a 0 x
  | succ q ih =>
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(ambientStandardCechToComplement_range R n f hf a (q + 1) _).mp
          ⟨y.1, rfl⟩, (ih (a + 1) _).mp ⟨y.2, rfl⟩⟩
      · rintro ⟨hhead, htail⟩
        obtain ⟨y, hy⟩ := (ambientStandardCechToComplement_range R n f hf a (q + 1) _).mpr
          hhead
        obtain ⟨z, hz⟩ := (ih (a + 1) _).mpr htail
        exact ⟨(y, z), Prod.ext hy hz⟩

/-- The actual total ambient inclusion is injective in all degrees. -/
theorem ambientStandardCechTotalToComplement_injective [IsDomain R] (hf0 : f ≠ 0)
    (a q : Nat) : Function.Injective (ambientStandardCechTotalToComplement R n f hf a q) := by
  induction q generalizing a with
  | zero => exact ambientStandardCechToComplement_injective R n f hf hf0 a 0
  | succ q ih =>
      intro x y h
      exact Prod.ext
        (ambientStandardCechToComplement_injective R n f hf hf0 a (q + 1)
          (congrArg Prod.fst h))
        (ih (a + 1) (congrArg Prod.snd h))

end Projective.Hypersurface
