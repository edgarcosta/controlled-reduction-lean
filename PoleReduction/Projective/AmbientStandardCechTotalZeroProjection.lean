import PoleReduction.Projective.AmbientStandardCechWeightDifferential
import PoleReduction.Projective.AmbientStandardCechTotalComplex

/-!
# Literal zero-weight projection on actual ambient total diagonals

Every component is projected through its actual Laurent comparison.
Weight zero is recorded componentwise on the original intersection forms.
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
attribute [local instance 2000] Submodule.module

/-- Literal componentwise weight zero on the original actual total diagonal. -/
def AmbientStandardCechTotalWeightZero (a q : Nat) :
    AmbientStandardCechTotalForms R (n + 1) a q → Prop :=
  match q with
  | 0 => fun x : AmbientStandardCechForms R (n + 1) a 0 =>
      ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val 0 0
  | q + 1 => fun x : AmbientStandardCechTotalForms R (n + 1) a (q + 1) =>
      (∀ I, x.1 I ∈ standardIntersectionFormWeight R (n + 1) I.val (q + 1) 0) ∧
        AmbientStandardCechTotalWeightZero (a + 1) q x.2

/-- The actual recursive total projection retaining just Laurent weight zero. -/
def ambientStandardCechTotalZeroProjection (a q : Nat) :
    AmbientStandardCechTotalForms R (n + 1) a q →ₗ[R]
      AmbientStandardCechTotalForms R (n + 1) a q :=
  match q with
  | 0 => ambientStandardCechFormWeightProjection R n a 0 0
  | q + 1 => (ambientStandardCechFormWeightProjection R n a (q + 1) 0).prodMap
      (ambientStandardCechTotalZeroProjection (a + 1) q)

@[simp]
theorem ambientStandardCechTotalZeroProjection_zero (a : Nat)
    (x : AmbientStandardCechForms R (n + 1) a 0) :
    ambientStandardCechTotalZeroProjection R n a 0 x =
      ambientStandardCechFormWeightProjection R n a 0 0 x := rfl

@[simp]
theorem ambientStandardCechTotalZeroProjection_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a (q + 1)) :
    ambientStandardCechTotalZeroProjection R n a (q + 1) x =
      (ambientStandardCechFormWeightProjection R n a (q + 1) 0 x.1,
        ambientStandardCechTotalZeroProjection R n (a + 1) q x.2) := rfl

/-- Zero projection lands in actual weight-zero forms on every component. -/
theorem ambientStandardCechTotalZeroProjection_mem (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q) :
    AmbientStandardCechTotalWeightZero R n a q
      (ambientStandardCechTotalZeroProjection R n a q x) := by
  induction q generalizing a with
  | zero => exact fun I => standardIntersectionFormWeightProjection_mem R n I.val 0 0 (x I)
  | succ q ih =>
      exact ⟨fun I => standardIntersectionFormWeightProjection_mem R n I.val (q + 1) 0 (x.1 I),
        ih (a + 1) x.2⟩

/-- A literal Laurent coefficient projector is idempotent on the actual form module. -/
theorem standardLaurentFormWeightProjection_idempotent (q : Nat)
    (alpha : Fin (n + 1) → Int) (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    standardLaurentFormWeightProjection R n q alpha
        (standardLaurentFormWeightProjection R n q alpha w) =
      standardLaurentFormWeightProjection R n q alpha w := by
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro s
  simp only [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- An actual intersection form in the selected weight is fixed by its actual projection. -/
theorem standardIntersectionFormWeightProjection_eq_self
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) (alpha : Fin (n + 2) → Int)
    (w : Forms R (StandardIntersectionRing R (n + 1) I.val) q)
    (hw : w ∈ standardIntersectionFormWeight R (n + 1) I q alpha) :
    standardIntersectionFormWeightProjection R n I q alpha w = w := by
  apply standardIntersectionFormToLaurent_injective R n I q
  rw [standardIntersectionFormWeightProjection_toLaurent]
  obtain ⟨v, hv⟩ := hw
  rw [← hv, standardLaurentFormWeightProjection_idempotent]

/-- The actual total projection is the identity on the actual weight-zero subcomplex. -/
theorem ambientStandardCechTotalZeroProjection_eq_self (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q)
    (hx : AmbientStandardCechTotalWeightZero R n a q x) :
    ambientStandardCechTotalZeroProjection R n a q x = x := by
  induction q generalizing a with
  | zero =>
      exact funext fun I => standardIntersectionFormWeightProjection_eq_self R n I.val 0 0 (x I) (hx I)
  | succ q ih =>
      apply Prod.ext
      · funext I
        exact standardIntersectionFormWeightProjection_eq_self R n I.val (q + 1) 0
          (x.1 I) (hx.1 I)
      · exact ih (a + 1) x.2 hx.2

/-- The actual zero-weight total projection is idempotent. -/
theorem ambientStandardCechTotalZeroProjection_idempotent (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q) :
    ambientStandardCechTotalZeroProjection R n a q
        (ambientStandardCechTotalZeroProjection R n a q x) =
      ambientStandardCechTotalZeroProjection R n a q x :=
  ambientStandardCechTotalZeroProjection_eq_self R n a q _
    (ambientStandardCechTotalZeroProjection_mem R n a q x)

/-- Included actual heads retain the same zero-weight projection. -/
theorem ambientStandardCechTotalZeroProjection_head (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q) :
    ambientStandardCechTotalZeroProjection R n a q
        (ambientStandardCechTotalHead R (n + 1) a q x) =
      ambientStandardCechTotalHead R (n + 1) a q
        (ambientStandardCechFormWeightProjection R n a q 0 x) := by
  cases q <;> simp

/-- Actual zero-weight projection commutes with the signed total differential. -/
theorem ambientStandardCechTotalZeroProjection_differential (a q : Nat)
    (x : AmbientStandardCechTotalForms R (n + 1) a q) :
    ambientStandardCechTotalZeroProjection R n a (q + 1)
        (ambientStandardCechTotalDifferential R (n + 1) a q x) =
      ambientStandardCechTotalDifferential R (n + 1) a q
        (ambientStandardCechTotalZeroProjection R n a q x) := by
  induction q generalizing a with
  | zero =>
      apply Prod.ext
      · change ambientStandardCechFormWeightProjection R n a 1 0
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R (n + 1) a 0 x) = _
        rw [map_smul, ← ambientStandardCechFormWeightProjection_derivative]
        rfl
      · exact (ambientStandardCechFormWeightProjection_delta R n a 0 0 x).symm
  | succ q ih =>
      apply Prod.ext
      · change ambientStandardCechFormWeightProjection R n a (q + 2) 0
          ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R (n + 1) a (q + 1) x.1) = _
        rw [map_smul, ← ambientStandardCechFormWeightProjection_derivative]
        rfl
      · change ambientStandardCechTotalZeroProjection R n (a + 1) (q + 1)
          (ambientStandardCechTotalHead R (n + 1) (a + 1) (q + 1)
            (ambientStandardCechDelta R (n + 1) a (q + 1) x.1) +
            ambientStandardCechTotalDifferential R (n + 1) (a + 1) q x.2) = _
        rw [map_add, ambientStandardCechTotalZeroProjection_head,
          ← ambientStandardCechFormWeightProjection_delta, ih]
        rfl

/-- Weight-zero membership of a total head is exactly membership of its original components. -/
theorem ambientStandardCechTotalWeightZero_head (a q : Nat)
    (x : AmbientStandardCechForms R (n + 1) a q)
    (hx : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0) :
    AmbientStandardCechTotalWeightZero R n a q
      (ambientStandardCechTotalHead R (n + 1) a q x) := by
  cases q with
  | zero => exact hx
  | succ q =>
      refine ⟨hx, ?_⟩
      have h := ambientStandardCechTotalZeroProjection_mem R n (a + 1) q 0
      rw [map_zero] at h
      exact h

end Projective.Hypersurface
