import PoleReduction.Projective.AmbientStandardCechComplex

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

/-- The actual diagonal starting in bidegree `(a,q)` and ending in degree-zero forms. -/
def AmbientStandardCechTotalForms (a q : Nat) : Type u :=
  match q with
  | 0 => AmbientStandardCechForms R n a 0
  | q + 1 => AmbientStandardCechForms R n a (q + 1) ×
      AmbientStandardCechTotalForms (a + 1) q

instance ambientStandardCechTotalFormsAddCommGroup (a q : Nat) :
    AddCommGroup (AmbientStandardCechTotalForms R n a q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup (AmbientStandardCechForms R n a 0))
  | q + 1 =>
      letI := ambientStandardCechTotalFormsAddCommGroup (a + 1) q
      inferInstanceAs (AddCommGroup (AmbientStandardCechForms R n a (q + 1) ×
        AmbientStandardCechTotalForms R n (a + 1) q))

instance ambientStandardCechTotalFormsModule (a q : Nat) :
    Module R (AmbientStandardCechTotalForms R n a q) :=
  match q with
  | 0 => inferInstanceAs (Module R (AmbientStandardCechForms R n a 0))
  | q + 1 =>
      letI := ambientStandardCechTotalFormsModule (a + 1) q
      inferInstanceAs (Module R (AmbientStandardCechForms R n a (q + 1) ×
        AmbientStandardCechTotalForms R n (a + 1) q))

/-- Include one bidegree as the first component of its actual total diagonal. -/
def ambientStandardCechTotalHead (a q : Nat) :
    AmbientStandardCechForms R n a q →ₗ[R] AmbientStandardCechTotalForms R n a q :=
  match q with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.prod LinearMap.id 0

@[simp]
theorem ambientStandardCechTotalHead_zero (a : Nat) (x : AmbientStandardCechForms R n a 0) :
    ambientStandardCechTotalHead R n a 0 x = x := rfl

@[simp]
theorem ambientStandardCechTotalHead_succ (a q : Nat)
    (x : AmbientStandardCechForms R n a (q + 1)) :
    ambientStandardCechTotalHead R n a (q + 1) x = (x, 0) := rfl

/-- The actual total differential `delta + (-1)^a d`. -/
def ambientStandardCechTotalDifferential (a q : Nat) :
    AmbientStandardCechTotalForms R n a q →ₗ[R]
      AmbientStandardCechTotalForms R n a (q + 1) :=
  match q with
  | 0 =>
      ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0).prod
        (ambientStandardCechDelta R n a 0)
  | q + 1 =>
      (((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1)).comp
        (LinearMap.fst R _ _)).prod
        ((((ambientStandardCechTotalHead R n (a + 1) (q + 1)).comp
            (ambientStandardCechDelta R n a (q + 1))).comp (LinearMap.fst R _ _) +
          (ambientStandardCechTotalDifferential (a + 1) q).comp
            (LinearMap.snd R _ _)))

@[simp]
theorem ambientStandardCechTotalDifferential_zero (a : Nat)
    (x : AmbientStandardCechForms R n a 0) :
    ambientStandardCechTotalDifferential R n a 0 x =
      ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x,
        ambientStandardCechDelta R n a 0 x) := rfl

@[simp]
theorem ambientStandardCechTotalDifferential_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    ambientStandardCechTotalDifferential R n a (q + 1) x =
      ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1) x.1,
        ambientStandardCechTotalHead R n (a + 1) (q + 1)
          (ambientStandardCechDelta R n a (q + 1) x.1) +
        ambientStandardCechTotalDifferential R n (a + 1) q x.2) := rfl

/-- The horizontal and vertical parts on a single included bidegree. -/
theorem ambientStandardCechTotalDifferential_head (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechTotalDifferential R n a q
        (ambientStandardCechTotalHead R n a q x) =
      ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a q x,
        ambientStandardCechTotalHead R n (a + 1) q
          (ambientStandardCechDelta R n a q x)) := by
  cases q <;> simp

private theorem total_mixed_cancel (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientStandardCechTotalHead R n (a + 1) (q + 1)
        (ambientStandardCechDelta R n a (q + 1)
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a q x)) +
      ambientStandardCechTotalDifferential R n (a + 1) q
        (ambientStandardCechTotalHead R n (a + 1) q
          (ambientStandardCechDelta R n a q x)) = 0 := by
  rw [ambientStandardCechTotalDifferential_head]
  rw [ambientStandardCechTotalHead_succ]
  apply Prod.ext
  · exact ambientStandardCechTotal_mixed_terms R n a q x
  · change 0 + ambientStandardCechTotalHead R n (a + 2) q
      (ambientStandardCechDelta R n (a + 1) q
        (ambientStandardCechDelta R n a q x)) = 0
    rw [ambientStandardCechDelta_sq, map_zero, add_zero]

/-- The actual total differential squares to zero in every degree. -/
theorem ambientStandardCechTotalDifferential_sq_apply (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    ambientStandardCechTotalDifferential R n a (q + 1)
      (ambientStandardCechTotalDifferential R n a q x) = 0 := by
  induction q generalizing a with
  | zero =>
      rw [ambientStandardCechTotalDifferential_zero, ambientStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [ambientStandardCechExteriorDerivative_sq_apply]
      · change ambientStandardCechTotalHead R n (a + 1) 1
            (ambientStandardCechDelta R n a 1
              ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x)) +
          ambientStandardCechTotalDifferential R n (a + 1) 0
            (ambientStandardCechDelta R n a 0 x) = 0
        simpa only [ambientStandardCechTotalHead_zero] using total_mixed_cancel R n a 0 x
  | succ q ih =>
      rw [ambientStandardCechTotalDifferential_succ, ambientStandardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [ambientStandardCechExteriorDerivative_sq_apply]
      · rw [map_add, ih (a + 1) x.2, add_zero]
        exact total_mixed_cancel R n a (q + 1) x.1

/-- Square-zero as an equality of the actual total linear maps. -/
theorem ambientStandardCechTotalDifferential_comp (a q : Nat) :
    (ambientStandardCechTotalDifferential R n a (q + 1)).comp
      (ambientStandardCechTotalDifferential R n a q) = 0 := by
  ext x
  exact ambientStandardCechTotalDifferential_sq_apply R n a q x

/-- The actual finite diagonals, bundled as an ordinary cochain complex. -/
def ambientStandardCechTotalComplex (a : Nat) : CochainComplex (ModuleCat R) Nat :=
  DifferentialForms.linearCochainComplex R
    (fun q => AmbientStandardCechTotalForms R n a q)
    (fun q => ambientStandardCechTotalDifferential R n a q)
    (fun q x => ambientStandardCechTotalDifferential_sq_apply R n a q x)

theorem ambientStandardCechTotalComplex_d (a q : Nat) :
    (ambientStandardCechTotalComplex R n a).d q (q + 1) =
      ModuleCat.ofHom (ambientStandardCechTotalDifferential R n a q) :=
  DifferentialForms.linearCochainComplex_d R
    (fun q => AmbientStandardCechTotalForms R n a q)
    (fun q => ambientStandardCechTotalDifferential R n a q)
    (fun q x => ambientStandardCechTotalDifferential_sq_apply R n a q x) q

/-- A primitive for a diagonal of exterior length zero has no components. -/
def AmbientStandardCechPrimitiveForms (a q : Nat) : Type u :=
  match q with
  | 0 => PUnit
  | q + 1 => AmbientStandardCechTotalForms R n a q

/-- The boundary of a primitive; in terminal degree zero it is zero. -/
def ambientStandardCechPrimitiveDifferential (a q : Nat) :
    AmbientStandardCechPrimitiveForms R n a q → AmbientStandardCechTotalForms R n a q :=
  match q with
  | 0 => fun _ => 0
  | q + 1 => ambientStandardCechTotalDifferential R n a q

/-- Prepend the actual local primitive to the remaining higher-intersection primitives. -/
def ambientStandardCechPrimitiveCons (a q : Nat) (x : AmbientStandardCechForms R n a q)
    (y : AmbientStandardCechPrimitiveForms R n (a + 1) q) :
    AmbientStandardCechPrimitiveForms R n a (q + 1) :=
  match q with
  | 0 => x
  | _ + 1 => (x, y)

/-- The boundary retains both the signed vertical part and the face defect. -/
theorem ambientStandardCechPrimitiveDifferential_cons (a q : Nat)
    (x : AmbientStandardCechForms R n a q)
    (y : AmbientStandardCechPrimitiveForms R n (a + 1) q) :
    ambientStandardCechPrimitiveDifferential R n a (q + 1)
        (ambientStandardCechPrimitiveCons R n a q x y) =
      ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a q x,
        ambientStandardCechTotalHead R n (a + 1) q
          (ambientStandardCechDelta R n a q x) +
        ambientStandardCechPrimitiveDifferential R n (a + 1) q y) := by
  cases q <;> simp [ambientStandardCechPrimitiveDifferential, ambientStandardCechPrimitiveCons]

/-- Every chosen primitive has a closed total boundary, including the terminal case. -/
theorem ambientStandardCechTotalDifferential_primitive (a q : Nat)
    (x : AmbientStandardCechPrimitiveForms R n a q) :
    ambientStandardCechTotalDifferential R n a q
      (ambientStandardCechPrimitiveDifferential R n a q x) = 0 := by
  cases q with
  | zero =>
      change ambientStandardCechTotalDifferential R n a 0 0 = 0
      exact map_zero _
  | succ q => exact ambientStandardCechTotalDifferential_sq_apply R n a q x

end Projective.Hypersurface
