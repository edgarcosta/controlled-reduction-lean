import PoleReduction.Projective.StandardCechTotalComplex

/-!
# Actual generic total elimination from horizontal exactness

The induction uses the original signed total differential. Exactness of
positive Cech rows is an explicit input, to be supplied by affine
localization descent. In particular a total primitive of a compatible
head can be replaced by a compatible primitive in Cech degree zero.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)
attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- All positive-Cech-degree components of the actual generic total derivative vanish. -/
def StandardCechHorizontalClosed (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) : Prop :=
  (standardCechTotalDifferential R K n f hf a q x).2 = 0

/-- Inclusion as a total head is injective on actual generic cochains. -/
theorem standardCechTotalHead_injective (a q : Nat) :
    Function.Injective (standardCechTotalHead R K n f hf a q) := by
  cases q with
  | zero => intro x y h; exact h
  | succ q => intro x y h; exact congrArg Prod.fst h

/-- The positive-degree total equations propagate to the remaining generic diagonal. -/
theorem standardCechHorizontalClosed_tail (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a (q + 1))
    (hx : StandardCechHorizontalClosed R K n f hf a (q + 1) x) :
    StandardCechHorizontalClosed R K n f hf (a + 1) q x.2 := by
  have h := congrArg Prod.snd hx
  change 0 + (standardCechTotalDifferential R K n f hf (a + 1) q x.2).2 = 0 at h
  exact (zero_add _).symm.trans h

/-- A total head obtained by subtracting a boundary satisfies the actual face compatibility. -/
theorem standardCechHorizontalClosed_head_of_boundary (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q)
    (hx : StandardCechHorizontalClosed R K n f hf a q x)
    (eta : StandardCechForms R K n f hf a q)
    (nu : StandardCechPrimitiveForms R K n f hf a q)
    (heq : x = standardCechTotalHead R K n f hf a q eta +
      standardCechPrimitiveDifferential R K n f hf a q nu) :
    standardCechDelta R K n f hf a q eta = 0 := by
  have ht : standardCechTotalDifferential R K n f hf a q x =
      standardCechTotalDifferential R K n f hf a q
        (standardCechTotalHead R K n f hf a q eta) := by
    rw [heq, map_add, standardCechTotalDifferential_primitive, add_zero]
  change (standardCechTotalDifferential R K n f hf a q x).2 = 0 at hx
  rw [ht, standardCechTotalDifferential_head] at hx
  exact standardCechTotalHead_injective R K n f hf (a + 1) q
    (hx.trans (map_zero _).symm)

/-- Actual row exactness removes all positive Cech degrees, with independent local choices. -/
theorem standardCechElimination_of_row_exact
    (hrows : ∀ (a b : Nat) (x : StandardCechForms R K n f hf (a + 1) b),
      standardCechDelta R K n f hf (a + 1) b x = 0 →
      ∃ y : StandardCechForms R K n f hf a b, standardCechDelta R K n f hf a b y = x)
    (a q : Nat) (x : StandardCechTotalForms R K n f hf a q)
    (hclosed : StandardCechHorizontalClosed R K n f hf a q x) :
    ∃ eta : StandardCechForms R K n f hf a q,
      ∃ nu : StandardCechPrimitiveForms R K n f hf a q,
        standardCechDelta R K n f hf a q eta = 0 ∧
        x = standardCechTotalHead R K n f hf a q eta +
          standardCechPrimitiveDifferential R K n f hf a q nu := by
  induction q generalizing a with
  | zero =>
      refine ⟨x, PUnit.unit, hclosed, ?_⟩
      change x = x + 0
      exact (add_zero x).symm
  | succ q ih =>
      obtain ⟨etaTail, nuTail, hDeltaTail, hTail⟩ :=
        ih (a + 1) x.2 (standardCechHorizontalClosed_tail R K n f hf a q x hclosed)
      obtain ⟨y, hdy⟩ := hrows a q etaTail hDeltaTail
      let eta := x.1 - (-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a q y
      let nu := standardCechPrimitiveCons R K n f hf a q y nuTail
      have heq : x = standardCechTotalHead R K n f hf a (q + 1) eta +
          standardCechPrimitiveDifferential R K n f hf a (q + 1) nu := by
        rw [standardCechTotalHead_succ, standardCechPrimitiveDifferential_cons]
        apply Prod.ext
        · change x.1 = (x.1 - (-1 : K) ^ a •
            standardCechExteriorDerivative R K n f hf a q y) +
              (-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a q y
          exact (sub_add_cancel _ _).symm
        · change x.2 = 0 + (standardCechTotalHead R K n f hf (a + 1) q
            (standardCechDelta R K n f hf a q y) +
              standardCechPrimitiveDifferential R K n f hf (a + 1) q nuTail)
          rw [zero_add, hdy]
          exact hTail
      exact ⟨eta, nu, standardCechHorizontalClosed_head_of_boundary
        R K n f hf a (q + 1) x hclosed eta nu heq, heq⟩

/-- An actual total boundary of a head has a compatible degree-zero primitive,
once the positive actual rows have been proved exact. -/
theorem standardCechHeadBoundary_compatiblePrimitive_of_row_exact
    (hrows : ∀ (a b : Nat) (x : StandardCechForms R K n f hf (a + 1) b),
      standardCechDelta R K n f hf (a + 1) b x = 0 →
      ∃ y : StandardCechForms R K n f hf a b, standardCechDelta R K n f hf a b y = x)
    (q : Nat) (x : StandardCechForms R K n f hf 0 (q + 1))
    (tau : StandardCechTotalForms R K n f hf 0 q)
    (htau : standardCechTotalDifferential R K n f hf 0 q tau =
      standardCechTotalHead R K n f hf 0 (q + 1) x) :
    ∃ eta : StandardCechForms R K n f hf 0 q,
      standardCechDelta R K n f hf 0 q eta = 0 ∧
        standardCechExteriorDerivative R K n f hf 0 q eta = x := by
  have hc : StandardCechHorizontalClosed R K n f hf 0 q tau := by
    change (standardCechTotalDifferential R K n f hf 0 q tau).2 = 0
    rw [htau, standardCechTotalHead_succ]
  obtain ⟨eta, nu, hdelta, heq⟩ :=
    standardCechElimination_of_row_exact R K n f hf hrows 0 q tau hc
  refine ⟨eta, hdelta, ?_⟩
  have h := congrArg (standardCechTotalDifferential R K n f hf 0 q) heq
  rw [htau, map_add, standardCechTotalDifferential_primitive, add_zero,
    standardCechTotalDifferential_head, standardCechTotalHead_succ] at h
  have hhead := congrArg Prod.fst h
  simpa only [pow_zero, one_smul] using hhead.symm

end Projective.Hypersurface
