import PoleReduction.Projective.IntegralStandardCechBoundedExactness
import PoleReduction.DifferentialForms.ComplexDescent

/-! # Complexes of projective forms with fixed pole order on the standard cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Projective.Hypersurface

open DifferentialForms

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] (n : Nat)
variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

private def integralPoleRowDelta (q m a : Nat) :
    integralStandardCechPoleForms R (n + 1) f hf a q m →ₗ[R]
      integralStandardCechPoleForms R (n + 1) f hf (a + 1) q m :=
  (integralStandardCechDelta R (n + 1) f hf a q).restrict
    (fun x hx => integralStandardCechDelta_mem_pole R (n + 1) f hf a q m x hx)

private theorem integralPoleRowDelta_sq (q m a : Nat)
    (x : integralStandardCechPoleForms R (n + 1) f hf a q m) :
    integralPoleRowDelta R n f hf q m (a + 1) (integralPoleRowDelta R n f hf q m a x) = 0 :=
  Subtype.ext (integralStandardCechDelta_sq R (n + 1) f hf a q x.val)

/-- The row consists of actual forms on the complement with the given pole order. -/
def integralStandardCechPoleRow (q m : Nat) : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R (fun a => integralStandardCechPoleForms R (n + 1) f hf a q m)
    (integralPoleRowDelta R n f hf q m) (integralPoleRowDelta_sq R n f hf q m)

def twistedStandardCechRow (t q : Nat) : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R (fun a => AmbientStandardCechForms R (n + 1) a q)
    (fun a => twistedStandardCechDelta R (n + 1) t a q)
    (fun a => twistedStandardCechDelta_sq R n t a q)

variable [IsDomain R]

private def poleRowNumerator (hf0 : f ≠ 0) (q m a : Nat) :
    AmbientStandardCechForms R (n + 1) a q ≃ₗ[R]
      integralStandardCechPoleForms R (n + 1) f hf a q m :=
  LinearEquiv.ofBijective
    ((integralStandardCechPoleFromNumerator R (n + 1) f hf a q m).codRestrict _
      (integralStandardCechPoleFromNumerator_mem_pole R (n + 1) f hf a q m))
    ⟨fun _ _ h => integralStandardCechPoleFromNumerator_injective R (n + 1) f hf hf0 a q m
      (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y, hy⟩ := integralStandardCechPoleFromNumerator_surjective_on_pole
          R (n + 1) f hf a q m x.val x.property
        exact ⟨y, Subtype.ext hy⟩⟩

/-- Dividing by the local equation to the specified power identifies the two rows. -/
def twistedStandardCechPoleRowIso (hf0 : f ≠ 0) (q m : Nat) :
    twistedStandardCechRow R n (d * m) q ≅ integralStandardCechPoleRow R n f hf q m :=
  linearCochainIso R _ _ _ _ _ _ (poleRowNumerator R n f hf hf0 q m)
    (fun a x => Subtype.ext (integralStandardCechPoleFromNumerator_delta R (n + 1)
      f hf hf0 a q m x).symm)

theorem integralStandardCechBoundedRow_homology_isZero (hf0 : f ≠ 0) (hd : 0 < d)
    (q a : Nat) (ha : 0 < a) :
    IsZero ((integralStandardCechPoleRow R n f hf q q).homology a) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ a (a + 1) (a + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    integralStandardCechPoleRow]
  simp only [linearCochainComplex_d]
  intro x hx
  obtain ⟨y, hy, hdy⟩ := integralStandardCechBoundedRow_exact R n f hf hf0 hd a q x.val
    x.property (congrArg Subtype.val hx)
  exact ⟨⟨y, hy⟩, Subtype.ext hdy⟩

end Projective.Hypersurface
