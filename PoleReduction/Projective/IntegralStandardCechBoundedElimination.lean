import PoleReduction.Projective.IntegralStandardCechDescent

/-!
# Eliminating positive Cech degrees with the actual bounded differential

This finite induction consumes horizontal exactness of the specific bounded
rows. It produces the compatible top-form family before applying the
existing actual gluing theorem. Horizontal exactness is an explicit input
to these algebraic lemmas, not an asserted geometric vanishing result.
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
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- All positive-Cech-degree components of the total differential vanish. -/
def IntegralStandardCechHorizontalClosed (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q) : Prop :=
  (integralStandardCechTotalDifferential R n f hf a q x).2 = 0

/-- The remaining primitive satisfies its exterior-degree pole bounds. -/
def IntegralStandardCechPrimitiveBounded (a q : Nat) :
    IntegralStandardCechPrimitiveForms R n f hf a q → Prop :=
  match q with
  | 0 => fun _ => True
  | q + 1 => fun x => x ∈ integralStandardCechTotalPoleForms R n f hf a q

/-- A total head remembers its original cochain. -/
theorem integralStandardCechTotalHead_injective (a q : Nat) :
    Function.Injective (integralStandardCechTotalHead R n f hf a q) := by
  cases q with
  | zero => intro x y h; exact h
  | succ q => intro x y h; exact congrArg Prod.fst h

/-- The positive-degree cocycle equations propagate down the stored total diagonal. -/
theorem integralStandardCechHorizontalClosed_tail (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a (q + 1))
    (hx : IntegralStandardCechHorizontalClosed R n f hf a (q + 1) x) :
    IntegralStandardCechHorizontalClosed R n f hf (a + 1) q x.2 := by
  have h := congrArg Prod.snd hx
  change 0 + (integralStandardCechTotalDifferential R n f hf (a + 1) q x.2).2 = 0 at h
  exact (zero_add _).symm.trans h

/-- A representative supported in one Cech degree is compatible when its higher equations hold. -/
theorem integralStandardCechHorizontalClosed_head_of_boundary (a q : Nat)
    (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : IntegralStandardCechHorizontalClosed R n f hf a q x)
    (eta : IntegralStandardCechForms R n f hf a q)
    (nu : IntegralStandardCechPrimitiveForms R n f hf a q)
    (heq : x = integralStandardCechTotalHead R n f hf a q eta +
      integralStandardCechPrimitiveDifferential R n f hf a q nu) :
    integralStandardCechDelta R n f hf a q eta = 0 := by
  have ht : integralStandardCechTotalDifferential R n f hf a q x =
      integralStandardCechTotalDifferential R n f hf a q
        (integralStandardCechTotalHead R n f hf a q eta) := by
    rw [heq, map_add, integralStandardCechTotalDifferential_primitive, add_zero]
  change (integralStandardCechTotalDifferential R n f hf a q x).2 = 0 at hx
  rw [ht, integralStandardCechTotalDifferential_head] at hx
  exact integralStandardCechTotalHead_injective R n f hf (a + 1) q
    (hx.trans (map_zero _).symm)

/-- Prepending a bounded horizontal primitive preserves all the primitive's pole bounds. -/
theorem integralStandardCechPrimitiveCons_bounded (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q)
    (hx : x ∈ integralStandardCechPoleForms R n f hf a q q)
    (nu : IntegralStandardCechPrimitiveForms R n f hf (a + 1) q)
    (hnu : IntegralStandardCechPrimitiveBounded R n f hf (a + 1) q nu) :
    IntegralStandardCechPrimitiveBounded R n f hf a (q + 1)
      (integralStandardCechPrimitiveCons R n f hf a q x nu) := by
  cases q with
  | zero => exact hx
  | succ q => exact ⟨hx, hnu⟩

/-- The finite elimination constructs a compatible bounded head from exact bounded rows. -/
theorem integralStandardCechBoundedElimination_of_row_exact
    (hrows : ∀ (a b : Nat) (x : IntegralStandardCechForms R n f hf (a + 1) b),
      x ∈ integralStandardCechPoleForms R n f hf (a + 1) b b →
      integralStandardCechDelta R n f hf (a + 1) b x = 0 →
      ∃ y : IntegralStandardCechForms R n f hf a b,
        y ∈ integralStandardCechPoleForms R n f hf a b b ∧
        integralStandardCechDelta R n f hf a b y = x)
    (a q : Nat) (x : IntegralStandardCechTotalForms R n f hf a q)
    (hx : x ∈ integralStandardCechTotalPoleForms R n f hf a q)
    (hclosed : IntegralStandardCechHorizontalClosed R n f hf a q x) :
    ∃ eta : IntegralStandardCechForms R n f hf a q,
      ∃ nu : IntegralStandardCechPrimitiveForms R n f hf a q,
        eta ∈ integralStandardCechPoleForms R n f hf a q q ∧
        integralStandardCechDelta R n f hf a q eta = 0 ∧
        IntegralStandardCechPrimitiveBounded R n f hf a q nu ∧
        x = integralStandardCechTotalHead R n f hf a q eta +
          integralStandardCechPrimitiveDifferential R n f hf a q nu := by
  induction q generalizing a with
  | zero =>
      refine ⟨x, PUnit.unit, hx, hclosed, trivial, ?_⟩
      change x = x + 0
      exact (add_zero x).symm
  | succ q ih =>
      obtain ⟨etaTail, nuTail, hEtaTail, hDeltaTail, hNuTail, hTail⟩ :=
        ih (a + 1) x.2 hx.2 (integralStandardCechHorizontalClosed_tail R n f hf a q x hclosed)
      obtain ⟨y, hy, hdy⟩ := hrows a q etaTail hEtaTail hDeltaTail
      let eta := x.1 - (-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a q y
      let nu := integralStandardCechPrimitiveCons R n f hf a q y nuTail
      have heq : x = integralStandardCechTotalHead R n f hf a (q + 1) eta +
          integralStandardCechPrimitiveDifferential R n f hf a (q + 1) nu := by
        rw [integralStandardCechTotalHead_succ, integralStandardCechPrimitiveDifferential_cons]
        apply Prod.ext
        · change x.1 = (x.1 - (-1 : R) ^ a •
            integralStandardCechExteriorDerivative R n f hf a q y) +
              (-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a q y
          exact (sub_add_cancel _ _).symm
        · change x.2 = 0 + (integralStandardCechTotalHead R n f hf (a + 1) q
            (integralStandardCechDelta R n f hf a q y) +
              integralStandardCechPrimitiveDifferential R n f hf (a + 1) q nuTail)
          rw [zero_add, hdy]
          exact hTail
      refine ⟨eta, nu, ?_, ?_, ?_, heq⟩
      · exact Submodule.sub_mem _ hx.1 (Submodule.smul_mem _ _
          (integralStandardCechExteriorDerivative_mem_pole R n f hf a q q y hy))
      · exact integralStandardCechHorizontalClosed_head_of_boundary
          R n f hf a (q + 1) x hclosed eta nu heq
      · exact integralStandardCechPrimitiveCons_bounded R n f hf a q y hy nuTail hNuTail

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1000000 in
-- Compare actual global form actions with the componentwise total-diagonal actions.
/-- Exact bounded rows give a single global bounded representative and an actual total primitive. -/
theorem integralStandardCechBoundedTotal_glues_of_row_exact (hd : 0 < d)
    (hrows : ∀ (a b : Nat) (x : IntegralStandardCechForms R (n + 1) f hf (a + 1) b),
      x ∈ integralStandardCechPoleForms R (n + 1) f hf (a + 1) b b →
      integralStandardCechDelta R (n + 1) f hf (a + 1) b x = 0 →
      ∃ y : IntegralStandardCechForms R (n + 1) f hf a b,
        y ∈ integralStandardCechPoleForms R (n + 1) f hf a b b ∧
        integralStandardCechDelta R (n + 1) f hf a b y = x)
    (q : Nat) (x : IntegralStandardCechTotalForms R (n + 1) f hf 0 q)
    (hx : x ∈ integralStandardCechTotalPoleForms R (n + 1) f hf 0 q)
    (hclosed : integralStandardCechTotalDifferential R (n + 1) f hf 0 q x = 0) :
    ∃ omega : Forms R (ComplementRing R (n + 1) f) q,
      ∃ nu : IntegralStandardCechPrimitiveForms R (n + 1) f hf 0 q,
        omega ∈ complementGeometricPoleForms R f hf q q ∧
        IntegralStandardCechPrimitiveBounded R (n + 1) f hf 0 q nu ∧
        x = integralStandardCechTotalHead R (n + 1) f hf 0 q
            (fun I => standardGlobalFormRestriction R (n + 1) f hf I.val q omega) +
          integralStandardCechPrimitiveDifferential R (n + 1) f hf 0 q nu := by
  obtain ⟨eta, nu, heta, hdelta, hnu, heq⟩ :=
    integralStandardCechBoundedElimination_of_row_exact R (n + 1) f hf hrows 0 q x hx
      (congrArg Prod.snd hclosed)
  obtain ⟨omega, homega, hrestrict⟩ :=
    integralStandardCechBoundedZeroCocycle_glues R f hf hd q q eta hdelta heta
  refine ⟨omega, nu, homega, hnu, ?_⟩
  rw [funext hrestrict]
  exact heq

end Projective.Hypersurface
