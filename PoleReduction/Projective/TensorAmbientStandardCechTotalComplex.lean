import PoleReduction.Projective.TensorAmbientStandardCechComplex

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
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

/-- The actual diagonal starting in bidegree `(a,q)` and ending in degree-zero forms. -/
def TensorAmbientStandardCechTotalForms (a q : Nat) : Type u :=
  match q with
  | 0 => TensorAmbientStandardCechForms R K n a 0
  | q + 1 => TensorAmbientStandardCechForms R K n a (q + 1) ×
      TensorAmbientStandardCechTotalForms (a + 1) q

instance tensorAmbientStandardCechTotalFormsAddCommGroup (a q : Nat) :
    AddCommGroup (TensorAmbientStandardCechTotalForms R K n a q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup (TensorAmbientStandardCechForms R K n a 0))
  | q + 1 =>
      letI := tensorAmbientStandardCechTotalFormsAddCommGroup (a + 1) q
      inferInstanceAs (AddCommGroup (TensorAmbientStandardCechForms R K n a (q + 1) ×
        TensorAmbientStandardCechTotalForms R K n (a + 1) q))

instance tensorAmbientStandardCechTotalFormsModule (a q : Nat) :
    Module K (TensorAmbientStandardCechTotalForms R K n a q) :=
  match q with
  | 0 => inferInstanceAs (Module K (TensorAmbientStandardCechForms R K n a 0))
  | q + 1 =>
      letI := tensorAmbientStandardCechTotalFormsModule (a + 1) q
      inferInstanceAs (Module K (TensorAmbientStandardCechForms R K n a (q + 1) ×
        TensorAmbientStandardCechTotalForms R K n (a + 1) q))

/-- Include one bidegree as the first component of its actual total diagonal. -/
def tensorAmbientStandardCechTotalHead (a q : Nat) :
    TensorAmbientStandardCechForms R K n a q →ₗ[K] TensorAmbientStandardCechTotalForms R K n a q :=
  match q with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.prod LinearMap.id 0

@[simp]
theorem tensorAmbientStandardCechTotalHead_zero (a : Nat) (x : TensorAmbientStandardCechForms R K
  n a 0) :
    tensorAmbientStandardCechTotalHead R K n a 0 x = x := rfl

@[simp]
theorem tensorAmbientStandardCechTotalHead_succ (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a (q + 1)) :
    tensorAmbientStandardCechTotalHead R K n a (q + 1) x = (x, 0) := rfl

/-- The actual total differential `delta + (-1)^a d`. -/
def tensorAmbientStandardCechTotalDifferential (a q : Nat) :
    TensorAmbientStandardCechTotalForms R K n a q →ₗ[K]
      TensorAmbientStandardCechTotalForms R K n a (q + 1) :=
  match q with
  | 0 =>
      ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0).prod
        (tensorAmbientStandardCechDelta R K n a 0)
  | q + 1 =>
      (((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a (q + 1)).comp
        (LinearMap.fst K _ _)).prod
        ((((tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)).comp
            (tensorAmbientStandardCechDelta R K n a (q + 1))).comp (LinearMap.fst K _ _) +
          (tensorAmbientStandardCechTotalDifferential (a + 1) q).comp
            (LinearMap.snd K _ _)))

@[simp]
theorem tensorAmbientStandardCechTotalDifferential_zero (a : Nat)
    (x : TensorAmbientStandardCechForms R K n a 0) :
    tensorAmbientStandardCechTotalDifferential R K n a 0 x =
      ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0 x,
        tensorAmbientStandardCechDelta R K n a 0 x) := rfl

@[simp]
theorem tensorAmbientStandardCechTotalDifferential_succ (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a (q + 1)) :
    tensorAmbientStandardCechTotalDifferential R K n a (q + 1) x =
      ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1,
        tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
          (tensorAmbientStandardCechDelta R K n a (q + 1) x.1) +
        tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2) := rfl

/-- The horizontal and vertical parts on a single included bidegree. -/
theorem tensorAmbientStandardCechTotalDifferential_head (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    tensorAmbientStandardCechTotalDifferential R K n a q
        (tensorAmbientStandardCechTotalHead R K n a q x) =
      ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a q x,
        tensorAmbientStandardCechTotalHead R K n (a + 1) q
          (tensorAmbientStandardCechDelta R K n a q x)) := by
  cases q <;> simp

private theorem total_mixed_cancel (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
        (tensorAmbientStandardCechDelta R K n a (q + 1)
          ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a q x)) +
      tensorAmbientStandardCechTotalDifferential R K n (a + 1) q
        (tensorAmbientStandardCechTotalHead R K n (a + 1) q
          (tensorAmbientStandardCechDelta R K n a q x)) = 0 := by
  rw [tensorAmbientStandardCechTotalDifferential_head]
  rw [tensorAmbientStandardCechTotalHead_succ]
  apply Prod.ext
  · exact tensorAmbientStandardCechTotal_mixed_terms R K n a q x
  · change 0 + tensorAmbientStandardCechTotalHead R K n (a + 2) q
      (tensorAmbientStandardCechDelta R K n (a + 1) q
        (tensorAmbientStandardCechDelta R K n a q x)) = 0
    rw [tensorAmbientStandardCechDelta_sq, map_zero, add_zero]

/-- The actual total differential squares to zero in every degree. -/
theorem tensorAmbientStandardCechTotalDifferential_sq_apply (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    tensorAmbientStandardCechTotalDifferential R K n a (q + 1)
      (tensorAmbientStandardCechTotalDifferential R K n a q x) = 0 := by
  induction q generalizing a with
  | zero =>
      rw [tensorAmbientStandardCechTotalDifferential_zero,
        tensorAmbientStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [tensorAmbientStandardCechExteriorDerivative_sq_apply]
      · change tensorAmbientStandardCechTotalHead R K n (a + 1) 1
            (tensorAmbientStandardCechDelta R K n a 1
              ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0 x)) +
          tensorAmbientStandardCechTotalDifferential R K n (a + 1) 0
            (tensorAmbientStandardCechDelta R K n a 0 x) = 0
        simpa only [tensorAmbientStandardCechTotalHead_zero] using total_mixed_cancel R K n a 0 x
  | succ q ih =>
      rw [tensorAmbientStandardCechTotalDifferential_succ,
        tensorAmbientStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [tensorAmbientStandardCechExteriorDerivative_sq_apply]
      · rw [map_add, ih (a + 1) x.2, add_zero]
        exact total_mixed_cancel R K n a (q + 1) x.1

/-- Square-zero as an equality of the actual total linear maps. -/
theorem tensorAmbientStandardCechTotalDifferential_comp (a q : Nat) :
    (tensorAmbientStandardCechTotalDifferential R K n a (q + 1)).comp
      (tensorAmbientStandardCechTotalDifferential R K n a q) = 0 := by
  ext x
  exact tensorAmbientStandardCechTotalDifferential_sq_apply R K n a q x

/-- The actual finite diagonals, bundled as an ordinary cochain complex. -/
def tensorAmbientStandardCechTotalComplex (a : Nat) : CochainComplex (ModuleCat K) Nat :=
  DifferentialForms.linearCochainComplex K
    (fun q => TensorAmbientStandardCechTotalForms R K n a q)
    (fun q => tensorAmbientStandardCechTotalDifferential R K n a q)
    (fun q x => tensorAmbientStandardCechTotalDifferential_sq_apply R K n a q x)

theorem tensorAmbientStandardCechTotalComplex_d (a q : Nat) :
    (tensorAmbientStandardCechTotalComplex R K n a).d q (q + 1) =
      ModuleCat.ofHom (tensorAmbientStandardCechTotalDifferential R K n a q) :=
  DifferentialForms.linearCochainComplex_d K
    (fun q => TensorAmbientStandardCechTotalForms R K n a q)
    (fun q => tensorAmbientStandardCechTotalDifferential R K n a q)
    (fun q x => tensorAmbientStandardCechTotalDifferential_sq_apply R K n a q x) q

/-- A primitive for a diagonal of exterior length zero has no components. -/
def TensorAmbientStandardCechPrimitiveForms (a q : Nat) : Type u :=
  match q with
  | 0 => PUnit
  | q + 1 => TensorAmbientStandardCechTotalForms R K n a q

/-- The boundary of a primitive; in terminal degree zero it is zero. -/
def tensorAmbientStandardCechPrimitiveDifferential (a q : Nat) :
    TensorAmbientStandardCechPrimitiveForms R K n a q → TensorAmbientStandardCechTotalForms R K n
      a q :=
  match q with
  | 0 => fun _ => 0
  | q + 1 => tensorAmbientStandardCechTotalDifferential R K n a q

/-- Prepend the actual local primitive to the remaining higher-intersection primitives. -/
def tensorAmbientStandardCechPrimitiveCons (a q : Nat) (x : TensorAmbientStandardCechForms R K n
  a q)
    (y : TensorAmbientStandardCechPrimitiveForms R K n (a + 1) q) :
    TensorAmbientStandardCechPrimitiveForms R K n a (q + 1) :=
  match q with
  | 0 => x
  | _ + 1 => (x, y)

/-- The boundary retains both the signed vertical part and the face defect. -/
theorem tensorAmbientStandardCechPrimitiveDifferential_cons (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q)
    (y : TensorAmbientStandardCechPrimitiveForms R K n (a + 1) q) :
    tensorAmbientStandardCechPrimitiveDifferential R K n a (q + 1)
        (tensorAmbientStandardCechPrimitiveCons R K n a q x y) =
      ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a q x,
        tensorAmbientStandardCechTotalHead R K n (a + 1) q
          (tensorAmbientStandardCechDelta R K n a q x) +
        tensorAmbientStandardCechPrimitiveDifferential R K n (a + 1) q y) := by
  cases q <;> simp [tensorAmbientStandardCechPrimitiveDifferential,
    tensorAmbientStandardCechPrimitiveCons]

/-- Every chosen primitive has a closed total boundary, including the terminal case. -/
theorem tensorAmbientStandardCechTotalDifferential_primitive (a q : Nat)
    (x : TensorAmbientStandardCechPrimitiveForms R K n a q) :
    tensorAmbientStandardCechTotalDifferential R K n a q
      (tensorAmbientStandardCechPrimitiveDifferential R K n a q x) = 0 := by
  cases q with
  | zero =>
      change tensorAmbientStandardCechTotalDifferential R K n a 0 0 = 0
      exact map_zero _
  | succ q => exact tensorAmbientStandardCechTotalDifferential_sq_apply R K n a q x

end Projective.Hypersurface
