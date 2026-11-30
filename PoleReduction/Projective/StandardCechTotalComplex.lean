import PoleReduction.Projective.StandardCechComplex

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
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual diagonal starting in bidegree `(a,q)` and ending in degree-zero forms. -/
def StandardCechTotalForms (a q : Nat) : Type u :=
  match q with
  | 0 => StandardCechForms R K n f hf a 0
  | q + 1 => StandardCechForms R K n f hf a (q + 1) ×
      StandardCechTotalForms (a + 1) q

instance standardCechTotalFormsAddCommGroup (a q : Nat) :
    AddCommGroup (StandardCechTotalForms R K n f hf a q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup (StandardCechForms R K n f hf a 0))
  | q + 1 =>
      letI := standardCechTotalFormsAddCommGroup (a + 1) q
      inferInstanceAs (AddCommGroup (StandardCechForms R K n f hf a (q + 1) ×
        StandardCechTotalForms R K n f hf (a + 1) q))

instance standardCechTotalFormsModule (a q : Nat) :
    Module K (StandardCechTotalForms R K n f hf a q) :=
  match q with
  | 0 => inferInstanceAs (Module K (StandardCechForms R K n f hf a 0))
  | q + 1 =>
      letI := standardCechTotalFormsModule (a + 1) q
      inferInstanceAs (Module K (StandardCechForms R K n f hf a (q + 1) ×
        StandardCechTotalForms R K n f hf (a + 1) q))

/-- Include one bidegree as the first component of its actual total diagonal. -/
def standardCechTotalHead (a q : Nat) :
    StandardCechForms R K n f hf a q →ₗ[K] StandardCechTotalForms R K n f hf a q :=
  match q with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.prod LinearMap.id 0

@[simp]
theorem standardCechTotalHead_zero (a : Nat) (x : StandardCechForms R K n f hf a 0) :
    standardCechTotalHead R K n f hf a 0 x = x := rfl

@[simp]
theorem standardCechTotalHead_succ (a q : Nat)
    (x : StandardCechForms R K n f hf a (q + 1)) :
    standardCechTotalHead R K n f hf a (q + 1) x = (x, 0) := rfl

/-- The actual total differential `delta + (-1)^a d`. -/
def standardCechTotalDifferential (a q : Nat) :
    StandardCechTotalForms R K n f hf a q →ₗ[K]
      StandardCechTotalForms R K n f hf a (q + 1) :=
  match q with
  | 0 =>
      ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a 0).prod
        (standardCechDelta R K n f hf a 0)
  | q + 1 =>
      (((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a (q + 1)).comp
        (LinearMap.fst K _ _)).prod
        ((((standardCechTotalHead R K n f hf (a + 1) (q + 1)).comp
            (standardCechDelta R K n f hf a (q + 1))).comp (LinearMap.fst K _ _) +
          (standardCechTotalDifferential (a + 1) q).comp
            (LinearMap.snd K _ _)))

@[simp]
theorem standardCechTotalDifferential_zero (a : Nat)
    (x : StandardCechForms R K n f hf a 0) :
    standardCechTotalDifferential R K n f hf a 0 x =
      ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a 0 x,
        standardCechDelta R K n f hf a 0 x) := rfl

@[simp]
theorem standardCechTotalDifferential_succ (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a (q + 1)) :
    standardCechTotalDifferential R K n f hf a (q + 1) x =
      ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a (q + 1) x.1,
        standardCechTotalHead R K n f hf (a + 1) (q + 1)
          (standardCechDelta R K n f hf a (q + 1) x.1) +
        standardCechTotalDifferential R K n f hf (a + 1) q x.2) := rfl

/-- The horizontal and vertical parts on a single included bidegree. -/
theorem standardCechTotalDifferential_head (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    standardCechTotalDifferential R K n f hf a q
        (standardCechTotalHead R K n f hf a q x) =
      ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a q x,
        standardCechTotalHead R K n f hf (a + 1) q
          (standardCechDelta R K n f hf a q x)) := by
  cases q <;> simp

private theorem total_mixed_cancel (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    standardCechTotalHead R K n f hf (a + 1) (q + 1)
        (standardCechDelta R K n f hf a (q + 1)
          ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a q x)) +
      standardCechTotalDifferential R K n f hf (a + 1) q
        (standardCechTotalHead R K n f hf (a + 1) q
          (standardCechDelta R K n f hf a q x)) = 0 := by
  rw [standardCechTotalDifferential_head]
  rw [standardCechTotalHead_succ]
  apply Prod.ext
  · exact standardCechTotal_mixed_terms R K n f hf a q x
  · change 0 + standardCechTotalHead R K n f hf (a + 2) q
      (standardCechDelta R K n f hf (a + 1) q
        (standardCechDelta R K n f hf a q x)) = 0
    rw [standardCechDelta_sq, map_zero, add_zero]

/-- The actual total differential squares to zero in every degree. -/
theorem standardCechTotalDifferential_sq_apply (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) :
    standardCechTotalDifferential R K n f hf a (q + 1)
      (standardCechTotalDifferential R K n f hf a q x) = 0 := by
  induction q generalizing a with
  | zero =>
      rw [standardCechTotalDifferential_zero, standardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [standardCechExteriorDerivative_sq_apply]
      · change standardCechTotalHead R K n f hf (a + 1) 1
            (standardCechDelta R K n f hf a 1
              ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a 0 x)) +
          standardCechTotalDifferential R K n f hf (a + 1) 0
            (standardCechDelta R K n f hf a 0 x) = 0
        simpa only [standardCechTotalHead_zero] using total_mixed_cancel R K n f hf a 0 x
  | succ q ih =>
      rw [standardCechTotalDifferential_succ, standardCechTotalDifferential_succ]
      apply Prod.ext
      · simp [standardCechExteriorDerivative_sq_apply]
      · rw [map_add, ih (a + 1) x.2, add_zero]
        exact total_mixed_cancel R K n f hf a (q + 1) x.1

/-- Square-zero as an equality of the actual total linear maps. -/
theorem standardCechTotalDifferential_comp (a q : Nat) :
    (standardCechTotalDifferential R K n f hf a (q + 1)).comp
      (standardCechTotalDifferential R K n f hf a q) = 0 := by
  ext x
  exact standardCechTotalDifferential_sq_apply R K n f hf a q x

/-- The actual finite diagonals, bundled as an ordinary cochain complex. -/
def standardCechTotalComplex (a : Nat) : CochainComplex (ModuleCat K) Nat :=
  DifferentialForms.linearCochainComplex K
    (fun q => StandardCechTotalForms R K n f hf a q)
    (fun q => standardCechTotalDifferential R K n f hf a q)
    (fun q x => standardCechTotalDifferential_sq_apply R K n f hf a q x)

theorem standardCechTotalComplex_d (a q : Nat) :
    (standardCechTotalComplex R K n f hf a).d q (q + 1) =
      ModuleCat.ofHom (standardCechTotalDifferential R K n f hf a q) :=
  DifferentialForms.linearCochainComplex_d K
    (fun q => StandardCechTotalForms R K n f hf a q)
    (fun q => standardCechTotalDifferential R K n f hf a q)
    (fun q x => standardCechTotalDifferential_sq_apply R K n f hf a q x) q

/-- A primitive for a diagonal of exterior length zero has no components. -/
def StandardCechPrimitiveForms (a q : Nat) : Type u :=
  match q with
  | 0 => PUnit
  | q + 1 => StandardCechTotalForms R K n f hf a q

/-- The boundary of a primitive; in terminal degree zero it is zero. -/
def standardCechPrimitiveDifferential (a q : Nat) :
    StandardCechPrimitiveForms R K n f hf a q → StandardCechTotalForms R K n f hf a q :=
  match q with
  | 0 => fun _ => 0
  | q + 1 => standardCechTotalDifferential R K n f hf a q

/-- Prepend the actual local primitive to the remaining higher-intersection primitives. -/
def standardCechPrimitiveCons (a q : Nat) (x : StandardCechForms R K n f hf a q)
    (y : StandardCechPrimitiveForms R K n f hf (a + 1) q) :
    StandardCechPrimitiveForms R K n f hf a (q + 1) :=
  match q with
  | 0 => x
  | _ + 1 => (x, y)

/-- The boundary retains both the signed vertical part and the face defect. -/
theorem standardCechPrimitiveDifferential_cons (a q : Nat)
    (x : StandardCechForms R K n f hf a q)
    (y : StandardCechPrimitiveForms R K n f hf (a + 1) q) :
    standardCechPrimitiveDifferential R K n f hf a (q + 1)
        (standardCechPrimitiveCons R K n f hf a q x y) =
      ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a q x,
        standardCechTotalHead R K n f hf (a + 1) q
          (standardCechDelta R K n f hf a q x) +
        standardCechPrimitiveDifferential R K n f hf (a + 1) q y) := by
  cases q <;> simp [standardCechPrimitiveDifferential, standardCechPrimitiveCons]

/-- Every chosen primitive has a closed total boundary, including the terminal case. -/
theorem standardCechTotalDifferential_primitive (a q : Nat)
    (x : StandardCechPrimitiveForms R K n f hf a q) :
    standardCechTotalDifferential R K n f hf a q
      (standardCechPrimitiveDifferential R K n f hf a q x) = 0 := by
  cases q with
  | zero =>
      change standardCechTotalDifferential R K n f hf a 0 0 = 0
      exact map_zero _
  | succ q => exact standardCechTotalDifferential_sq_apply R K n f hf a q x

end Projective.Hypersurface
