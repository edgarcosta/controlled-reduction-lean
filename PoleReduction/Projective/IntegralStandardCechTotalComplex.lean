import PoleReduction.Projective.IntegralStandardCechComplex

/-!
# The total differential on actual Cech diagonals

A finite diagonal is stored from its smallest Cech degree to its terminal
function component. This recursive product avoids arithmetic transports
between exterior degrees. The differential is literally alternating
restriction plus `(-1)^a` times the exterior derivative in Cech degree `a`.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace Projective.Hypersurface

attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower

universe u
variable (R : Type u) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual diagonal starting in bidegree `(a,q)` and ending in degree-zero forms. -/
def IntegralStandardCechTotalForms (a q : Nat) : Type u :=
  match q with
  | 0 => IntegralStandardCechForms R n f hf a 0
  | q + 1 => IntegralStandardCechForms R n f hf a (q + 1) ×
      IntegralStandardCechTotalForms (a + 1) q

instance integralStandardCechTotalFormsAddCommGroup (a q : Nat) :
    AddCommGroup (IntegralStandardCechTotalForms R n f hf a q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup (IntegralStandardCechForms R n f hf a 0))
  | q + 1 =>
      letI := integralStandardCechTotalFormsAddCommGroup (a + 1) q
      inferInstanceAs (AddCommGroup (IntegralStandardCechForms R n f hf a (q + 1) ×
        IntegralStandardCechTotalForms R n f hf (a + 1) q))

instance integralStandardCechTotalFormsModule (a q : Nat) :
    Module R (IntegralStandardCechTotalForms R n f hf a q) :=
  match q with
  | 0 => inferInstanceAs (Module R (IntegralStandardCechForms R n f hf a 0))
  | q + 1 =>
      letI := integralStandardCechTotalFormsModule (a + 1) q
      inferInstanceAs (Module R (IntegralStandardCechForms R n f hf a (q + 1) ×
        IntegralStandardCechTotalForms R n f hf (a + 1) q))

/-- Include one bidegree as the first component of its actual total diagonal. -/
def integralStandardCechTotalHead (a q : Nat) :
    IntegralStandardCechForms R n f hf a q →ₗ[R] IntegralStandardCechTotalForms R n f hf a q :=
  match q with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.prod LinearMap.id 0

@[simp]
theorem integralStandardCechTotalHead_zero (a : Nat) (x : IntegralStandardCechForms R n f hf a 0) :
    integralStandardCechTotalHead R n f hf a 0 x = x := rfl

@[simp]
theorem integralStandardCechTotalHead_succ (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a (q + 1)) :
    integralStandardCechTotalHead R n f hf a (q + 1) x = (x, 0) := rfl

/-- The actual total differential `delta + (-1)^a d`. -/
def integralStandardCechTotalDifferential (a q : Nat) :
    IntegralStandardCechTotalForms R n f hf a q →ₗ[R]
      IntegralStandardCechTotalForms R n f hf a (q + 1) :=
  match q with
  | 0 =>
      ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a 0).prod
        (integralStandardCechDelta R n f hf a 0)
  | q + 1 =>
      (((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a (q + 1)).comp
        (LinearMap.fst R _ _)).prod
        ((((integralStandardCechTotalHead R n f hf (a + 1) (q + 1)).comp
            (integralStandardCechDelta R n f hf a (q + 1))).comp (LinearMap.fst R _ _) +
          (integralStandardCechTotalDifferential (a + 1) q).comp
            (LinearMap.snd R _ _)))

@[simp]
theorem integralStandardCechTotalDifferential_zero (a : Nat)
    (x : IntegralStandardCechForms R n f hf a 0) :
    integralStandardCechTotalDifferential R n f hf a 0 x =
      ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a 0 x,
        integralStandardCechDelta R n f hf a 0 x) := rfl

@[simp]
theorem integralStandardCechTotalDifferential_succ (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a (q + 1)) :
    integralStandardCechTotalDifferential R n f hf a (q + 1) x =
      ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a (q + 1) x.1,
        integralStandardCechTotalHead R n f hf (a + 1) (q + 1)
          (integralStandardCechDelta R n f hf a (q + 1) x.1) +
        integralStandardCechTotalDifferential R n f hf (a + 1) q x.2) := rfl

/-- The horizontal and vertical parts on a single included bidegree. -/
theorem integralStandardCechTotalDifferential_head (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechTotalDifferential R n f hf a q
        (integralStandardCechTotalHead R n f hf a q x) =
      ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a q x,
        integralStandardCechTotalHead R n f hf (a + 1) q
          (integralStandardCechDelta R n f hf a q x)) := by
  cases q <;> simp

private theorem total_mixed_cancel (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    integralStandardCechTotalHead R n f hf (a + 1) (q + 1)
        (integralStandardCechDelta R n f hf a (q + 1)
          ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a q x)) +
      integralStandardCechTotalDifferential R n f hf (a + 1) q
        (integralStandardCechTotalHead R n f hf (a + 1) q
          (integralStandardCechDelta R n f hf a q x)) = 0 := by
  rw [integralStandardCechTotalDifferential_head]
  rw [integralStandardCechTotalHead_succ]
  apply Prod.ext
  · exact integralStandardCechTotal_mixed_terms R n f hf a q x
  · change 0 + integralStandardCechTotalHead R n f hf (a + 2) q
      (integralStandardCechDelta R n f hf (a + 1) q
        (integralStandardCechDelta R n f hf a q x)) = 0
    rw [integralStandardCechDelta_sq, map_zero, add_zero]

/-- The actual total differential squares to zero in every degree. -/
theorem integralStandardCechTotalDifferential_sq_apply (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q) :
    integralStandardCechTotalDifferential R n f hf a (q + 1)
      (integralStandardCechTotalDifferential R n f hf a q x) = 0 := by
  induction q generalizing a with
  | zero =>
      rw [integralStandardCechTotalDifferential_zero, integralStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [integralStandardCechExteriorDerivative_sq_apply]
      · change integralStandardCechTotalHead R n f hf (a + 1) 1
            (integralStandardCechDelta R n f hf a 1
              ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a 0 x)) +
          integralStandardCechTotalDifferential R n f hf (a + 1) 0
            (integralStandardCechDelta R n f hf a 0 x) = 0
        simpa only [integralStandardCechTotalHead_zero] using total_mixed_cancel R n f hf a 0 x
  | succ q ih =>
      rw [integralStandardCechTotalDifferential_succ, integralStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [integralStandardCechExteriorDerivative_sq_apply]
      · rw [map_add, ih (a + 1) x.2, add_zero]
        exact total_mixed_cancel R n f hf a (q + 1) x.1

/-- Square-zero as an equality of the actual total linear maps. -/
theorem integralStandardCechTotalDifferential_comp (a q : Nat) :
    (integralStandardCechTotalDifferential R n f hf a (q + 1)).comp
      (integralStandardCechTotalDifferential R n f hf a q) = 0 := by
  ext x
  exact integralStandardCechTotalDifferential_sq_apply R n f hf a q x

/-- The actual finite diagonals, bundled as an ordinary cochain complex. -/
def integralStandardCechTotalComplex (a : Nat) : CochainComplex (ModuleCat R) Nat :=
  DifferentialForms.linearCochainComplex R
    (fun q => IntegralStandardCechTotalForms R n f hf a q)
    (fun q => integralStandardCechTotalDifferential R n f hf a q)
    (fun q x => integralStandardCechTotalDifferential_sq_apply R n f hf a q x)

theorem integralStandardCechTotalComplex_d (a q : Nat) :
    (integralStandardCechTotalComplex R n f hf a).d q (q + 1) =
      ModuleCat.ofHom (integralStandardCechTotalDifferential R n f hf a q) :=
  DifferentialForms.linearCochainComplex_d R
    (fun q => IntegralStandardCechTotalForms R n f hf a q)
    (fun q => integralStandardCechTotalDifferential R n f hf a q)
    (fun q x => integralStandardCechTotalDifferential_sq_apply R n f hf a q x) q

/-- A primitive for a diagonal of exterior length zero has no components. -/
def IntegralStandardCechPrimitiveForms (a q : Nat) : Type u :=
  match q with
  | 0 => PUnit
  | q + 1 => IntegralStandardCechTotalForms R n f hf a q

/-- The boundary of a primitive; in terminal degree zero it is zero. -/
def integralStandardCechPrimitiveDifferential (a q : Nat) :
    IntegralStandardCechPrimitiveForms R n f hf a q → IntegralStandardCechTotalForms R n f hf a q :=
  match q with
  | 0 => fun _ => 0
  | q + 1 => integralStandardCechTotalDifferential R n f hf a q

/-- Prepend the actual local primitive to the remaining higher-intersection primitives. -/
def integralStandardCechPrimitiveCons (a q : Nat) (x : IntegralStandardCechForms R n f hf a q)
    (y : IntegralStandardCechPrimitiveForms R n f hf (a + 1) q) :
    IntegralStandardCechPrimitiveForms R n f hf a (q + 1) :=
  match q with
  | 0 => x
  | _ + 1 => (x, y)

/-- The boundary retains both the signed vertical part and the face defect. -/
theorem integralStandardCechPrimitiveDifferential_cons (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (y : IntegralStandardCechPrimitiveForms R n f hf (a + 1) q) :
    integralStandardCechPrimitiveDifferential R n f hf a (q + 1)
        (integralStandardCechPrimitiveCons R n f hf a q x y) =
      ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a q x,
        integralStandardCechTotalHead R n f hf (a + 1) q
          (integralStandardCechDelta R n f hf a q x) +
        integralStandardCechPrimitiveDifferential R n f hf (a + 1) q y) := by
  cases q <;> simp [integralStandardCechPrimitiveDifferential, integralStandardCechPrimitiveCons]

/-- Every chosen primitive has a closed total boundary, including the terminal case. -/
theorem integralStandardCechTotalDifferential_primitive (a q : Nat)
    (x : IntegralStandardCechPrimitiveForms R n f hf a q) :
    integralStandardCechTotalDifferential R n f hf a q
      (integralStandardCechPrimitiveDifferential R n f hf a q x) = 0 := by
  cases q with
  | zero =>
      change integralStandardCechTotalDifferential R n f hf a 0 0 = 0
      exact map_zero _
  | succ q => exact integralStandardCechTotalDifferential_sq_apply R n f hf a q x

end Projective.Hypersurface
