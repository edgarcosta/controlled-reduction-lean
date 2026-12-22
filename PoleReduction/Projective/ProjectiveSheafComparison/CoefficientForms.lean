import PoleReduction.Projective.ProjectiveSheafComparison.LegacyTensor
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private projectiveChartSections_symm_literal
  from PoleReduction.Projective.ProjectiveSheafComparison.ComplementRestriction
open private projectiveAlgebraWedge projectiveAlgebraWedge_exact
  from PoleReduction.Projective.ProjectiveSheafComparison.LegacyTensor

open MvPolynomial
open scoped ZeroObject

/-!
## Arbitrary coefficient rings: forms, finite Cech rows and totals, and flat homology
-/


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct BigOperators ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section CoefficientForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

section TensorForms

variable (A B : Type) [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]

def coefficientTensorFormsEquiv (q : Nat) :
    S ⊗[R] Forms R A q ≃ₗ[S] Forms S B q :=
  formsBaseChangeEquiv R S A B q

theorem coefficientTensorFormsEquiv_tmul (q : Nat) (s : S) (w : Forms R A q) :
    coefficientTensorFormsEquiv R S A B q (s ⊗ₜ[R] w) =
      s • relativeFormMap R S A B q w :=
  formsBaseChangeEquiv_tmul R S A B q s w

theorem coefficientTensorFormsEquiv_relative (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A B q z =
      relativeFormsBaseChangeEquiv R S A B q
        ((@Algebra.IsPushout.cancelBaseChange R S _ _ _ A B _ _ _ _ _ _ _ _ _
          (Forms R A q) _ _ _ (formsScalarExtensionCoefficientTower R A q)).symm z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
      rw [coefficientTensorFormsEquiv_tmul,
        Algebra.IsPushout.cancelBaseChange_symm_tmul,
        relativeFormsBaseChangeEquiv_tmul_eq]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientTensorFormsEquiv_left_inverse (q : Nat)
    (z : S ⊗[R] Forms R A q) :
    (coefficientTensorFormsEquiv R S A B q).symm
      (coefficientTensorFormsEquiv R S A B q z) = z :=
  (coefficientTensorFormsEquiv R S A B q).symm_apply_apply z

theorem coefficientTensorFormsEquiv_right_inverse (q : Nat) (z : Forms S B q) :
    coefficientTensorFormsEquiv R S A B q
      ((coefficientTensorFormsEquiv R S A B q).symm z) = z :=
  (coefficientTensorFormsEquiv R S A B q).apply_symm_apply z

end TensorForms

private theorem coefficientTensorEquiv_square
    {M M' N N' : Type*}
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    [Module R M] [Module R M'] [Module S N] [Module S N']
    (e : S ⊗[R] M ≃ₗ[S] N) (e' : S ⊗[R] M' ≃ₗ[S] N')
    (u : M →ₗ[R] M') (v : N →ₗ[S] N')
    (h : ∀ s x, e' (s ⊗ₜ[R] u x) = v (e (s ⊗ₜ[R] x)))
    (z : S ⊗[R] M) : e' (u.baseChange S z) = v (e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      simpa only [LinearMap.baseChange_tmul] using h s x
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coefficientRelativeFormMap_generator
    (A : Type) [CommRing A] [Algebra R A] (q : Nat)
    (a : A) (t : Fin q → A) :
    relativeFormMap R S A (S ⊗[R] A) q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      ((1 : S) ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] A) q
        (fun i => D S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] t i)) := by
  rw [relativeFormMap_smul, relativeFormMap_exact_wedge]
  rfl

private theorem coefficientFormMap_generator
    (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (q : Nat) (a : A) (t : Fin q → A) :
    formMapOfHom k A B φ q
        (a • exteriorPower.ιMulti A q (fun i => D k A (t i))) =
      φ a • exteriorPower.ιMulti B q (fun i => D k B (φ (t i))) := by
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge]

private theorem coefficientGenerator_natural
    (A A' B B' : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra R A] [Algebra R A'] [Algebra S B] [Algebra S B']
    (φ : A →ₐ[R] A') (ψ : B →ₐ[S] B')
    (c : A →+* B) (c' : A' →+* B') (q : Nat)
    (F : Forms R A q →+ Forms S B q)
    (G : Forms R A' q →+ Forms S B' q)
    (hF : ∀ (a : A) (t : Fin q → A),
      F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        c a • exteriorPower.ιMulti B q (fun i => D S B (c (t i))))
    (hG : ∀ (a : A') (t : Fin q → A'),
      G (a • exteriorPower.ιMulti A' q (fun i => D R A' (t i))) =
        c' a • exteriorPower.ιMulti B' q (fun i => D S B' (c' (t i))))
    (hc : ∀ a : A, c' (φ a) = ψ (c a)) (w : Forms R A q) :
    G (formMapOfHom R A A' φ q w) = formMapOfHom S B B' ψ q (F w) := by
  have he : G.comp (formMapOfHom R A A' φ q).toAddMonoidHom =
      (formMapOfHom S B B' ψ q).toAddMonoidHom.comp F := by
    apply forms_addMonoidHom_ext R A q
    intro a t
    change G (formMapOfHom R A A' φ q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i)))) =
        formMapOfHom S B B' ψ q
          (F (a • exteriorPower.ιMulti A q (fun i => D R A (t i))))
    rw [coefficientFormMap_generator, hG, hF, coefficientFormMap_generator]
    simp only [hc]
  exact DFunLike.congr_fun he w

variable (n : Nat)

def projectiveChartCoefficientFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[S]
      Forms S (StandardIntersectionRing S n I.val) q :=
  (coefficientTensorFormsEquiv R S (StandardIntersectionRing R n I.val)
    (S ⊗[R] StandardIntersectionRing R n I.val) q).trans
      (projectiveTensorChartFormsEquiv R S n I q)

def projectiveChartCoefficientForm (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q →+
      Forms S (StandardIntersectionRing S n I.val) q :=
  (projectiveTensorChartFormsEquiv R S n I q).toLinearMap.toAddMonoidHom.comp
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q).toAddMonoidHom

theorem projectiveChartCoefficientForm_apply (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I q w =
      projectiveTensorChartFormsEquiv R S n I q
        (relativeFormMap R S (StandardIntersectionRing R n I.val)
          (S ⊗[R] StandardIntersectionRing R n I.val) q w) := by
  exact rfl

theorem projectiveChartCoefficientFormsEquiv_tmul (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n I q (s ⊗ₜ[R] w) =
      s • projectiveChartCoefficientForm R S n I q w := by
  change projectiveTensorChartFormsEquiv R S n I q
      (coefficientTensorFormsEquiv R S (StandardIntersectionRing R n I.val)
        (S ⊗[R] StandardIntersectionRing R n I.val) q (s ⊗ₜ[R] w)) = _
  exact (congrArg (projectiveTensorChartFormsEquiv R S n I q)
    (coefficientTensorFormsEquiv_tmul R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q s w)).trans
    ((projectiveTensorChartFormsEquiv R S n I q).map_smul s
      (relativeFormMap R S (StandardIntersectionRing R n I.val)
        (S ⊗[R] StandardIntersectionRing R n I.val) q w))

theorem projectiveChartCoefficientForm_smul (I : StandardIntersectionIndex n)
    (q : Nat) (r : R) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I q (r • w) =
      algebraMap R S r • projectiveChartCoefficientForm R S n I q w := by
  have hu (v : Forms R (StandardIntersectionRing R n I.val) q) :
      projectiveChartCoefficientForm R S n I q v =
        projectiveChartCoefficientFormsEquiv R S n I q ((1 : S) ⊗ₜ[R] v) := by
    simpa only [one_smul] using
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q 1 v).symm
  have ht : (1 : S) ⊗ₜ[R] (r • w) = algebraMap R S r ⊗ₜ[R] w := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  exact (hu (r • w)).trans ((congrArg
    (projectiveChartCoefficientFormsEquiv R S n I q) ht).trans
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q (algebraMap R S r) w))

theorem projectiveChartCoefficientForm_generator (I : StandardIntersectionIndex n)
    (q : Nat) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientForm R S n I q
        (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i))) =
      projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  have h₁ := projectiveChartCoefficientForm_apply R S n I q
    (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
      (fun i => D R (StandardIntersectionRing R n I.val) (t i)))
  have h₂ := congrArg (fun z : Forms S
      (S ⊗[R] StandardIntersectionRing R n I.val) q =>
        projectiveTensorChartFormsEquiv R S n I q z)
    (coefficientRelativeFormMap_generator R S
      (StandardIntersectionRing R n I.val) q a t)
  have h₃ := projectiveTensorChartFormsEquiv_generator R S n I q 1 a t
  have h₄ := homogeneousLocalization_coefficient_smul S (Coordinates S n) (grading S n)
    (Submonoid.powers (intersectionMonomial S n I.val)) (constants S n)
    (fun _ => rfl) 1 (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)
  simp only [map_one, one_mul] at h₄
  exact h₁.trans (h₂.trans (h₃.trans (congrArg
    (fun b : StandardIntersectionRing S n I.val =>
      b • exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
        (fun i => D S (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) h₄)))

theorem projectiveChartCoefficientForm_exact (I : StandardIntersectionIndex n)
    (q : Nat) (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientForm R S n I q
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i))) =
      exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
        (fun i => D S (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  simpa only [one_smul, map_one] using
    projectiveChartCoefficientForm_generator R S n I q 1 t

theorem projectiveChartCoefficientFormsEquiv_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientFormsEquiv R S n I q
        (s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i)))) =
      s • (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) := by
  rw [projectiveChartCoefficientFormsEquiv_tmul, projectiveChartCoefficientForm_generator]

theorem projectiveChartCoefficientFormsEquiv_symm_generator
    (I : StandardIntersectionIndex n) (q : Nat) (s : S)
    (a : StandardIntersectionRing R n I.val) (t : Fin q → StandardIntersectionRing R n I.val) :
    (projectiveChartCoefficientFormsEquiv R S n I q).symm
        (s • (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
          exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
            (fun i => D S (StandardIntersectionRing S n I.val)
              (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))))) =
      s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
        (fun i => D R (StandardIntersectionRing R n I.val) (t i))) := by
  apply (projectiveChartCoefficientFormsEquiv R S n I q).injective
  rw [LinearEquiv.apply_symm_apply, projectiveChartCoefficientFormsEquiv_generator]

theorem projectiveChartCoefficientForm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n J q
        (ambientStandardCechRestriction R n q hIJ w) =
      ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientForm R S n I q w) := by
  exact coefficientGenerator_natural R S
    (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
    (StandardIntersectionRing S n I.val) (StandardIntersectionRing S n J.val)
    (standardIntersectionMap R n hIJ) (standardIntersectionMap S n hIJ)
    (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)
    (projectiveIntersectionCoefficientMap R n (algebraMap R S) J) q
    (projectiveChartCoefficientForm R S n I q)
    (projectiveChartCoefficientForm R S n J q)
    (projectiveChartCoefficientForm_generator R S n I q)
    (projectiveChartCoefficientForm_generator R S n J q)
    (fun a => projectiveIntersectionCoefficientMap_restrict_apply R S n
      (algebraMap R S) hIJ a) w

theorem projectiveChartCoefficientFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n J q
        ((ambientStandardCechRestriction R n q hIJ).baseChange S z) =
      ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientFormsEquiv R S n I q z) := by
  apply coefficientTensorEquiv_square R S
    (projectiveChartCoefficientFormsEquiv R S n I q)
    (projectiveChartCoefficientFormsEquiv R S n J q)
    (ambientStandardCechRestriction R n q hIJ)
    (ambientStandardCechRestriction S n q hIJ) ?_ z
  intro s w
  calc
    _ = s • projectiveChartCoefficientForm R S n J q
        (ambientStandardCechRestriction R n q hIJ w) :=
      projectiveChartCoefficientFormsEquiv_tmul R S n J q s _
    _ = s • ambientStandardCechRestriction S n q hIJ
        (projectiveChartCoefficientForm R S n I q w) :=
      congrArg (fun z => s • z)
        (projectiveChartCoefficientForm_restrict R S n hIJ q w)
    _ = ambientStandardCechRestriction S n q hIJ
        (s • projectiveChartCoefficientForm R S n I q w) :=
      ((ambientStandardCechRestriction S n q hIJ).map_smul s _).symm
    _ = _ := congrArg (ambientStandardCechRestriction S n q hIJ)
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q s w).symm

theorem projectiveChartCoefficientForm_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) =
      exteriorDerivative S (StandardIntersectionRing S n I.val)
        (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientForm R S n I q w) := by
  let dR := exteriorDerivative R (StandardIntersectionRing R n I.val)
    (standardIntersectionPolynomial R n I) q
  let dS := exteriorDerivative S (StandardIntersectionRing S n I.val)
    (standardIntersectionPolynomial S n I) q
  have hh : (projectiveChartCoefficientForm R S n I (q + 1)).comp dR.toAddMonoidHom =
      dS.toAddMonoidHom.comp (projectiveChartCoefficientForm R S n I q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R _ (standardIntersectionPolynomial R n I) q _) =
      exteriorDerivative S _ (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientForm R S n I q _)
    rw [exteriorDerivative_smul_exact_wedge, projectiveChartCoefficientForm_generator,
      exteriorDerivative_smul_exact_wedge]
    have ht : Fin.cons (D R (StandardIntersectionRing R n I.val) a)
        (fun i => D R (StandardIntersectionRing R n I.val) (t i)) =
      (fun i => D R (StandardIntersectionRing R n I.val)
        ((Fin.cons a t : Fin (q + 1) → StandardIntersectionRing R n I.val) i)) := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    rw [ht, projectiveChartCoefficientForm_exact]
    apply congrArg (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) (q + 1))
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  exact DFunLike.congr_fun hh w

theorem projectiveChartCoefficientFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientFormsEquiv R S n I (q + 1)
        ((exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q).baseChange S z) =
      exteriorDerivative S (StandardIntersectionRing S n I.val)
        (standardIntersectionPolynomial S n I) q
        (projectiveChartCoefficientFormsEquiv R S n I q z) := by
  apply coefficientTensorEquiv_square R S
    (projectiveChartCoefficientFormsEquiv R S n I q)
    (projectiveChartCoefficientFormsEquiv R S n I (q + 1))
    (exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q)
    (exteriorDerivative S (StandardIntersectionRing S n I.val)
      (standardIntersectionPolynomial S n I) q) ?_ z
  intro s w
  let dS := exteriorDerivative S (StandardIntersectionRing S n I.val)
    (standardIntersectionPolynomial S n I) q
  calc
    _ = s • projectiveChartCoefficientForm R S n I (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) :=
      projectiveChartCoefficientFormsEquiv_tmul R S n I (q + 1) s _
    _ = s • dS (projectiveChartCoefficientForm R S n I q w) :=
      congrArg (fun z => s • z)
        (projectiveChartCoefficientForm_derivative R S n I q w)
    _ = dS (s • projectiveChartCoefficientForm R S n I q w) :=
      (dS.map_smul s _).symm
    _ = _ := congrArg dS
      (projectiveChartCoefficientFormsEquiv_tmul R S n I q s w).symm

def projectiveChartCoefficientSectionsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[S]
      SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange :=
  (projectiveChartCoefficientFormsEquiv R S n I q).trans
    (projectiveChartSections S n I q).symm

private theorem projectiveChartCoefficientSectionsEquiv_apply
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientSectionsEquiv R S n I q z =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientFormsEquiv R S n I q z) :=
  rfl

private theorem projectiveChartCoefficientSectionsEquiv_one
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientSectionsEquiv R S n I q ((1 : S) ⊗ₜ[R] w) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  have h := (projectiveChartCoefficientFormsEquiv_tmul R S n I q 1 w).trans
    (one_smul S (projectiveChartCoefficientForm R S n I q w))
  exact (projectiveChartCoefficientSectionsEquiv_apply R S n I q _).trans
    (congrArg (fun u : Forms S (StandardIntersectionRing S n I.val) q =>
      (projectiveChartSections S n I q).symm u) h)

theorem projectiveChartCoefficientSectionsEquiv_left_inverse
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveChartCoefficientSectionsEquiv R S n I q).symm
      (projectiveChartCoefficientSectionsEquiv R S n I q z) = z := by
  generalize projectiveChartCoefficientSectionsEquiv R S n I q = E
  exact E.left_inv z

theorem projectiveChartCoefficientSectionsEquiv_right_inverse
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : SecR (toBase S n) (omega (toBase S n) q)
      (projectiveAffineInclusion S n I).opensRange) :
    projectiveChartCoefficientSectionsEquiv R S n I q
      ((projectiveChartCoefficientSectionsEquiv R S n I q).symm z) = z := by
  generalize projectiveChartCoefficientSectionsEquiv R S n I q = E
  exact E.right_inv z

theorem projectiveChartCoefficientSectionsEquiv_generator
    (I : StandardIntersectionIndex n) (q : Nat) (s : S)
    (a : StandardIntersectionRing R n I.val) (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveChartCoefficientSectionsEquiv R S n I q
        (s ⊗ₜ[R] (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
          (fun i => D R (StandardIntersectionRing R n I.val) (t i)))) =
      s • (projectiveChartSections S n I q).symm
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a •
          exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
            (fun i => D S (StandardIntersectionRing S n I.val)
              (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) := by
  change (projectiveChartSections S n I q).symm
      (projectiveChartCoefficientFormsEquiv R S n I q _) = _
  rw [projectiveChartCoefficientFormsEquiv_generator, map_smul]

theorem projectiveChartCoefficientSectionsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (((baseLinear (toBase S n)).obj (omega (toBase S n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion S n I)
          (projectiveAffineInclusion S n J)
          (Spec.map (CommRingCat.ofHom (standardIntersectionMap S n hIJ).toRingHom))
          (projectiveAffineInclusion_restrict S n hIJ))).op)
      (projectiveChartCoefficientSectionsEquiv R S n I q z) =
    projectiveChartCoefficientSectionsEquiv R S n J q
      ((ambientStandardCechRestriction R n q hIJ).baseChange S z) := by
  let w := projectiveChartCoefficientFormsEquiv R S n I q z
  have hm (v : Forms S (StandardIntersectionRing S n I.val) q) :
      ambientStandardCechRestriction S n q hIJ v =
        formMapOfHom S (StandardIntersectionRing S n I.val)
          (StandardIntersectionRing S n J.val) (standardIntersectionMap S n hIJ) q v := by
    rfl
  have hI := (projectiveChartCoefficientSectionsEquiv_apply R S n I q z).trans
    (projectiveChartSections_symm_literal S n I q w)
  have hJA := projectiveChartCoefficientSectionsEquiv_apply R S n J q
    ((ambientStandardCechRestriction R n q hIJ).baseChange S z)
  have hJB := congrArg
    (fun v : Forms S (StandardIntersectionRing S n J.val) q =>
      (projectiveChartSections S n J q).symm v)
    (projectiveChartCoefficientFormsEquiv_restrict R S n hIJ q z)
  have hJC := projectiveChartSections_symm_literal S n J q
    (ambientStandardCechRestriction S n q hIJ w)
  have hJD := congrArg
    (fun v : Forms S (StandardIntersectionRing S n J.val) q =>
      (omegaChartSections (toBase S n) (projectiveAffineInclusion S n J)
        (projectiveAffineInclusion_toBase S n J) q).symm v) (hm w)
  let res := fun u => (((baseLinear (toBase S n)).obj (omega (toBase S n) q)).obj.map
    (homOfLE (omegaChartRange_le (projectiveAffineInclusion S n I)
      (projectiveAffineInclusion S n J)
      (Spec.map (CommRingCat.ofHom (standardIntersectionMap S n hIJ).toRingHom))
      (projectiveAffineInclusion_restrict S n hIJ))).op) u
  have hres := congrArg res hI
  have hr := projectiveChartSections_inv_restrict S n hIJ q w
  have hJ := hJA.trans (hJB.trans (hJC.trans hJD))
  exact hres.trans (hr.trans hJ.symm)

theorem projectiveChartCoefficientSectionsEquiv_derivative
    (I : StandardIntersectionIndex n) (q : Nat)
    (z : S ⊗[R] Forms R (StandardIntersectionRing R n I.val) q) :
    (omegaDifferential (toBase S n) q).hom.app
        (op (projectiveAffineInclusion S n I).opensRange)
        (projectiveChartCoefficientSectionsEquiv R S n I q z) =
      projectiveChartCoefficientSectionsEquiv R S n I (q + 1)
        ((exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q).baseChange S z) := by
  have h₁ := congrArg
    (fun w : SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange =>
      (omegaDifferential (toBase S n) q).hom.app
        (op (projectiveAffineInclusion S n I).opensRange) w)
    (projectiveChartCoefficientSectionsEquiv_apply R S n I q z)
  have h₂ := projectiveChartSections_inv_differential S n I q
    (projectiveChartCoefficientFormsEquiv R S n I q z)
  have h₃ := congrArg
    (fun w : Forms S (StandardIntersectionRing S n I.val) (q + 1) =>
      (projectiveChartSections S n I (q + 1)).symm w)
    (projectiveChartCoefficientFormsEquiv_derivative R S n I q z).symm
  have h₄ := projectiveChartCoefficientSectionsEquiv_apply R S n I (q + 1)
    ((exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q).baseChange S z)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

end CoefficientForms

section CoefficientCoherence

attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientTensorFormsEquiv_natural
    (A B A' B' : Type) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
    [Algebra.IsPushout R S A B]
    [Algebra R A'] [Algebra R B'] [Algebra S B'] [Algebra A' B']
    [IsScalarTower R A' B'] [IsScalarTower R S B'] [SMulCommClass S A' B']
    [Algebra.IsPushout R S A' B']
    (φ : A →ₐ[R] A') (ψ : B →ₐ[S] B')
    (h : ∀ a, ψ (algebraMap A B a) = algebraMap A' B' (φ a))
    (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A' B' q ((formMapOfHom R A A' φ q).baseChange S z) =
      formMapOfHom S B B' ψ q (coefficientTensorFormsEquiv R S A B q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
      rw [LinearMap.baseChange_tmul, coefficientTensorFormsEquiv_tmul,
        coefficientTensorFormsEquiv_tmul, map_smul,
        relativeFormMap_naturality R S A B A' B' φ ψ h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projectiveRelativeFormMap_wedge
    (A B : Type) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
    (q r : Nat) (x : Forms R A q) (y : Forms R A r) :
    relativeFormMap R S A B (q + r)
        (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
      GradedMonoid.GMul.mul (A := fun j => Forms S B j)
        (relativeFormMap R S A B q x) (relativeFormMap R S A B r y) := by
  change relativeFormMap R S A B (q + r) (projectiveAlgebraWedge R A q r x y) =
    projectiveAlgebraWedge S B q r
      (relativeFormMap R S A B q x) (relativeFormMap R S A B r y)
  have hx : x ∈ Submodule.span A (Set.range (fun t : Fin q → A =>
      exteriorPower.ιMulti A q (fun i => D R A (t i)))) := by
    rw [span_exactWedges R A q]
    trivial
  revert y
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      intro y
      have hy : y ∈ Submodule.span A (Set.range (fun u : Fin r → A =>
          exteriorPower.ιMulti A r (fun i => D R A (u i)))) := by
        rw [span_exactWedges R A r]
        trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨u, rfl⟩ := hy
          rw [projectiveAlgebraWedge_exact, relativeFormMap_exact_wedge,
            relativeFormMap_exact_wedge, relativeFormMap_exact_wedge,
            projectiveAlgebraWedge_exact]
          apply congrArg (exteriorPower.ιMulti B (q + r))
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp only [Fin.append_left, Fin.append_right]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx => simp only [map_smul, relativeFormMap_smul, hx]
  | zero => intro y; simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy =>
      intro z
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul a x _ hx =>
      intro y
      simp only [map_smul, LinearMap.smul_apply, relativeFormMap_smul, hx]

variable (n : Nat)

theorem projectiveChartCoefficientForm_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) r) :
    projectiveChartCoefficientForm R S n I (q + r)
        (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
      GradedMonoid.GMul.mul (A := fun j => Forms S (StandardIntersectionRing S n I.val) j)
        (projectiveChartCoefficientForm R S n I q x)
        (projectiveChartCoefficientForm R S n I r y) := by
  have h₁ := projectiveChartCoefficientForm_apply R S n I (q + r)
    (GradedMonoid.GMul.mul
      (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y)
  have h₂ := congrArg
    (fun w : Forms S (S ⊗[R] StandardIntersectionRing R n I.val) (q + r) =>
      projectiveTensorChartFormsEquiv R S n I (q + r) w)
    (projectiveRelativeFormMap_wedge R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q r x y)
  have h₃ := projectiveFormsCongr_wedge S
    (S ⊗[R] StandardIntersectionRing R n I.val)
    (StandardIntersectionRing S n I.val) (projectiveIntersectionTensorIso R S n I)
    q r
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) q x)
    (relativeFormMap R S (StandardIntersectionRing R n I.val)
      (S ⊗[R] StandardIntersectionRing R n I.val) r y)
  have h₄ := congrArg₂
    (fun u : Forms S (StandardIntersectionRing S n I.val) q =>
      fun v : Forms S (StandardIntersectionRing S n I.val) r =>
        GradedMonoid.GMul.mul
          (A := fun j => Forms S (StandardIntersectionRing S n I.val) j) u v)
    (projectiveChartCoefficientForm_apply R S n I q x).symm
    (projectiveChartCoefficientForm_apply R S n I r y).symm
  exact h₁.trans (h₂.trans (h₃.trans h₄))

theorem projectiveChartCoefficientForm_unit (I : StandardIntersectionIndex n) :
    projectiveChartCoefficientForm R S n I 0
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 (fun i => Fin.elim0 i)) =
      exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0 (fun i => Fin.elim0 i) := by
  have hR : (fun i : Fin 0 => (Fin.elim0 i :
      Ω[StandardIntersectionRing R n I.val⁄R])) =
      (fun i : Fin 0 => D R (StandardIntersectionRing R n I.val)
        (Fin.elim0 i)) := by
    funext i
    exact Fin.elim0 i
  have hS : (fun i : Fin 0 => D S (StandardIntersectionRing S n I.val)
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (Fin.elim0 i))) =
      (fun i : Fin 0 => (Fin.elim0 i :
        Ω[StandardIntersectionRing S n I.val⁄S])) := by
    funext i
    exact Fin.elim0 i
  exact (congrArg (fun w : Forms R (StandardIntersectionRing R n I.val) 0 =>
      projectiveChartCoefficientForm R S n I 0 w)
    (congrArg (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0) hR)).trans
      ((projectiveChartCoefficientForm_exact R S n I 0
        (fun i => Fin.elim0 i)).trans
          (congrArg (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0) hS))

theorem projectiveChartCoefficientSectionsEquiv_unit (I : StandardIntersectionIndex n) :
    projectiveChartCoefficientSectionsEquiv R S n I 0
        ((1 : S) ⊗ₜ[R]
          exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 (fun i => Fin.elim0 i)) =
      (projectiveChartSections S n I 0).symm
        (exteriorPower.ιMulti (StandardIntersectionRing S n I.val) 0 (fun i => Fin.elim0 i)) := by
  change (projectiveChartSections S n I 0).symm
      (projectiveChartCoefficientFormsEquiv R S n I 0 _) = _
  rw [projectiveChartCoefficientFormsEquiv_tmul, one_smul, projectiveChartCoefficientForm_unit]

set_option backward.isDefEq.respectTransparency false in
theorem projectiveChartCoefficientSectionsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) r) :
    projectiveChartCoefficientSectionsEquiv R S n I (q + r)
        ((1 : S) ⊗ₜ[R]
          GradedMonoid.GMul.mul
          (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q r
        (op (projectiveAffineInclusion S n I).opensRange)
        (projectiveChartCoefficientSectionsEquiv R S n I q ((1 : S) ⊗ₜ[R] x))
        (projectiveChartCoefficientSectionsEquiv R S n I r ((1 : S) ⊗ₜ[R] y)) := by
  have hOne := projectiveChartCoefficientSectionsEquiv_one R S n I (q + r)
    (GradedMonoid.GMul.mul
      (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y)
  have hLit := projectiveChartSections_symm_literal S n I (q + r)
    (projectiveChartCoefficientForm R S n I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y))
  have hTwo := congrArg
    (fun w : Forms S (StandardIntersectionRing S n I.val) (q + r) =>
      (omegaChartSections (toBase S n) (projectiveAffineInclusion S n I)
        (projectiveAffineInclusion_toBase S n I) (q + r)).symm w)
    (projectiveChartCoefficientForm_wedge R S n I q r x y)
  have hThree := projectiveChartSections_inv_wedge S n I q r
    (projectiveChartCoefficientForm R S n I q x)
    (projectiveChartCoefficientForm R S n I r y)
  have hx := (projectiveChartCoefficientSectionsEquiv_one R S n I q x).trans
    (projectiveChartSections_symm_literal S n I q
      (projectiveChartCoefficientForm R S n I q x))
  have hy := (projectiveChartCoefficientSectionsEquiv_one R S n I r y).trans
    (projectiveChartSections_symm_literal S n I r
      (projectiveChartCoefficientForm R S n I r y))
  have hFour := congrArg₂
    (fun u : SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange =>
      fun v : SecR (toBase S n) (omega (toBase S n) r)
        (projectiveAffineInclusion S n I).opensRange =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q r
        (op (projectiveAffineInclusion S n I).opensRange) u v) hx.symm hy.symm
  exact hOne.trans (hLit.trans (hTwo.trans (hThree.trans hFour)))

end CoefficientCoherence

section ScalarModuleNormalization

open scoped ChangeOfRings

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
set_option backward.isDefEq.respectTransparency false in
def projectiveScalarModuleEquiv :
    ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)) ≃ₗ[R] S where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    let t : S := s
    change algebraMap R S r * t = r • t
    exact (Algebra.smul_def r t).symm

set_option backward.isDefEq.respectTransparency false in
def projectiveExtendScalarsTensorEquiv (M : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≃ₗ[S] S ⊗[R] M := by
  let e := TensorProduct.congr (projectiveScalarModuleEquiv R S) (LinearEquiv.refl R M)
  exact { e.toAddEquiv with
    map_smul' := fun s z => by
      induction z using TensorProduct.inductionOn with
      | tmul t x =>
        let u : S := t
        change e ((s * u) ⊗ₜ[R, algebraMap R S] x) = s • e (u ⊗ₜ[R, algebraMap R S] x)
        rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.smul_tmul']
        rfl
      | add x y hx hy =>
        change e _ = s • e _ at hx hy ⊢
        simp only [smul_add, map_add, hx, hy] }

theorem projectiveExtendScalarsTensorEquiv_tmul (M : ModuleCat R) (s : S) (x : M) :
    projectiveExtendScalarsTensorEquiv R S M (s ⊗ₜ[R, algebraMap R S] x) = s ⊗ₜ[R] x := rfl

private def coefficientComplexAdjoint
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) :
    C ⟶ ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D :=
  (NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
      (ComplexShape.up Nat)).app C ≫
    ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).map f

private theorem coefficientComplexAdjoint_apply
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) (m : Nat) (x : C.X m) :
    (coefficientComplexAdjoint R S C D f).f m x =
      f.f m ((1 : S) ⊗ₜ[R, algebraMap R S] x) := rfl

end ScalarModuleNormalization

section CoefficientCech

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

def projectiveCechCoefficientForm (a q : Nat) :
    AmbientStandardCechForms R n a q →+ AmbientStandardCechForms S n a q where
  toFun x I := projectiveChartCoefficientForm R S n I.val q (x I)
  map_zero' := by funext I; exact map_zero _
  map_add' x y := by funext I; exact map_add _ _ _

@[simp]
theorem projectiveCechCoefficientForm_apply (a q : Nat)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    projectiveCechCoefficientForm R S n a q x I =
      projectiveChartCoefficientForm R S n I.val q (x I) := rfl

theorem projectiveCechCoefficientForm_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a q (r • x) =
      algebraMap R S r • projectiveCechCoefficientForm R S n a q x := by
  funext I
  exact projectiveChartCoefficientForm_smul R S n I.val q r (x I)

def projectiveCechCoefficientEquiv (a q : Nat) :
    S ⊗[R] AmbientStandardCechForms R n a q ≃ₗ[S] AmbientStandardCechForms S n a q := by
  classical
  exact (TensorProduct.piRight R S S
    (fun I : StandardCechIndex n a => Forms R (StandardIntersectionRing R n I.val.val) q)).trans
      (LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
        projectiveChartCoefficientFormsEquiv R S n I.val q)

theorem projectiveCechCoefficientEquiv_tmul_apply (a q : Nat) (s : S)
    (x : AmbientStandardCechForms R n a q) (I : StandardCechIndex n a) :
    projectiveCechCoefficientEquiv R S n a q (s ⊗ₜ[R] x) I =
      s • projectiveChartCoefficientForm R S n I.val q (x I) := by
  change projectiveChartCoefficientFormsEquiv R S n I.val q (s ⊗ₜ[R] x I) = _
  exact projectiveChartCoefficientFormsEquiv_tmul R S n I.val q s (x I)

theorem projectiveCechCoefficientEquiv_tmul (a q : Nat) (s : S)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientEquiv R S n a q (s ⊗ₜ[R] x) =
      s • projectiveCechCoefficientForm R S n a q x := by
  funext I
  exact projectiveCechCoefficientEquiv_tmul_apply R S n a q s x I

theorem projectiveCechCoefficientForm_delta (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n (a + 1) q (ambientStandardCechDelta R n a q x) =
      ambientStandardCechDelta S n a q (projectiveCechCoefficientForm R S n a q x) := by
  classical
  funext I
  let F := projectiveChartCoefficientForm R S n I.val q
  have hleft := congrArg (fun w : Forms R
      (StandardIntersectionRing R n I.val.val) q => F w)
    (ambientStandardCechDelta_apply R n a q x I)
  have hsum :
      F (∑ i : I.val.val, (-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i))) =
      ∑ i : I.val.val, F ((-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i))) :=
    map_sum F _ _
  have hterms :
      (∑ i : I.val.val, F ((-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))) =
      ∑ i : I.val.val, (-1 : S) ^ I.rank i •
        ambientStandardCechRestriction S n q (I.face_subset i)
          (projectiveCechCoefficientForm R S n a q x (I.face i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hsign : algebraMap R S ((-1 : R) ^ I.rank i) = (-1 : S) ^ I.rank i := by
      simp only [map_pow, map_neg, map_one]
    have h₁ := projectiveChartCoefficientForm_smul R S n I.val q
      ((-1 : R) ^ I.rank i)
      (ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))
    have h₂ := congrArg (fun s : S => s • F
      (ambientStandardCechRestriction R n q (I.face_subset i) (x (I.face i)))) hsign
    have h₃ := congrArg
      (fun w : Forms S (StandardIntersectionRing S n I.val.val) q =>
        (-1 : S) ^ I.rank i • w)
      (projectiveChartCoefficientForm_restrict R S n (I.face_subset i) q (x (I.face i)))
    exact h₁.trans (h₂.trans h₃)
  exact hleft.trans (hsum.trans (hterms.trans
    (ambientStandardCechDelta_apply S n a q (projectiveCechCoefficientForm R S n a q x) I).symm))

theorem projectiveCechCoefficientForm_derivative (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a (q + 1)
        (ambientStandardCechExteriorDerivative R n a q x) =
      ambientStandardCechExteriorDerivative S n a q
        (projectiveCechCoefficientForm R S n a q x) := by
  funext I
  exact projectiveChartCoefficientForm_derivative R S n I.val q (x I)

theorem projectiveCechCoefficientEquiv_delta (a q : Nat)
    (z : S ⊗[R] AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientEquiv R S n (a + 1) q
        ((ambientStandardCechDelta R n a q).baseChange S z) =
      ambientStandardCechDelta S n a q (projectiveCechCoefficientEquiv R S n a q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      rw [LinearMap.baseChange_tmul, projectiveCechCoefficientEquiv_tmul,
        projectiveCechCoefficientEquiv_tmul, map_smul, projectiveCechCoefficientForm_delta]
  | add x y hx hy => simp only [map_add, hx, hy]

def projectiveTotalCoefficientForm (a q : Nat) :
    AmbientStandardCechTotalForms R n a q →+ AmbientStandardCechTotalForms S n a q :=
  (Nat.rec (motive := fun q => ∀ a,
      AmbientStandardCechTotalForms R n a q →+ AmbientStandardCechTotalForms S n a q)
    (fun a => projectiveCechCoefficientForm R S n a 0)
    (fun q ih a => (projectiveCechCoefficientForm R S n a (q + 1)).prodMap (ih (a + 1))) q) a

@[simp]
theorem projectiveTotalCoefficientForm_zero (a : Nat)
    (x : AmbientStandardCechTotalForms R n a 0) :
    projectiveTotalCoefficientForm R S n a 0 x = projectiveCechCoefficientForm R S n a 0 x := rfl

@[simp]
theorem projectiveTotalCoefficientForm_succ (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a (q + 1)) :
    projectiveTotalCoefficientForm R S n a (q + 1) x =
      (projectiveCechCoefficientForm R S n a (q + 1) x.1,
        projectiveTotalCoefficientForm R S n (a + 1) q x.2) := rfl

theorem projectiveTotalCoefficientForm_smul (a q : Nat) (r : R)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R S n a q (r • x) =
      algebraMap R S r • projectiveTotalCoefficientForm R S n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_smul R S n a 0 r x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_smul R S n a (q + 1) r x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientForm_head (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveTotalCoefficientForm R S n a q (ambientStandardCechTotalHead R n a q x) =
      ambientStandardCechTotalHead S n a q (projectiveCechCoefficientForm R S n a q x) := by
  cases q with
  | zero => rfl
  | succ q =>
      erw [ambientStandardCechTotalHead_succ, projectiveTotalCoefficientForm_succ,
        ambientStandardCechTotalHead_succ, map_zero]

private theorem projectiveCechCoefficientForm_signedDerivative (a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R S n a (q + 1)
        ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a q x) =
      (-1 : S) ^ a • ambientStandardCechExteriorDerivative S n a q
        (projectiveCechCoefficientForm R S n a q x) := by
  have hsign : algebraMap R S ((-1 : R) ^ a) = (-1 : S) ^ a := by
    simp only [map_pow, map_neg, map_one]
  have h₁ := projectiveCechCoefficientForm_smul R S n a (q + 1) ((-1 : R) ^ a)
    (ambientStandardCechExteriorDerivative R n a q x)
  have h₂ := congrArg (fun s : S => s • projectiveCechCoefficientForm R S n a (q + 1)
    (ambientStandardCechExteriorDerivative R n a q x)) hsign
  have h₃ := congrArg (fun w : AmbientStandardCechForms S n a (q + 1) =>
    (-1 : S) ^ a • w) (projectiveCechCoefficientForm_derivative R S n a q x)
  exact h₁.trans (h₂.trans h₃)

theorem projectiveTotalCoefficientForm_differential (a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R S n a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientForm R S n a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : AmbientStandardCechTotalForms R n a q),
      projectiveTotalCoefficientForm R S n a (q + 1)
        (ambientStandardCechTotalDifferential R n a q x) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientForm R S n a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : AmbientStandardCechTotalForms R n a 1 =>
          projectiveTotalCoefficientForm R S n a 1 z)
          (ambientStandardCechTotalDifferential_zero R n a x)).trans
            (projectiveTotalCoefficientForm_succ R S n a 0
              ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a 0 x,
                ambientStandardCechDelta R n a 0 x))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms S n a 0 =>
          ambientStandardCechTotalDifferential S n a 0 z)
          (projectiveTotalCoefficientForm_zero R S n a x)).trans
            (ambientStandardCechTotalDifferential_zero S n a
              (projectiveCechCoefficientForm R S n a 0 x))
      have hfst := projectiveCechCoefficientForm_signedDerivative R S n a 0 x
      have hsnd :=
        (projectiveTotalCoefficientForm_zero R S n (a + 1)
          (ambientStandardCechDelta R n a 0 x)).trans
            (projectiveCechCoefficientForm_delta R S n a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : AmbientStandardCechTotalForms R n a (q + 1 + 1) =>
          projectiveTotalCoefficientForm R S n a (q + 1 + 1) z)
          (ambientStandardCechTotalDifferential_succ R n a q x)).trans
            (projectiveTotalCoefficientForm_succ R S n a (q + 1)
              ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a (q + 1) x.1,
                ambientStandardCechTotalHead R n (a + 1) (q + 1)
                    (ambientStandardCechDelta R n a (q + 1) x.1) +
                  ambientStandardCechTotalDifferential R n (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms S n a (q + 1) =>
          ambientStandardCechTotalDifferential S n a (q + 1) z)
          (projectiveTotalCoefficientForm_succ R S n a q x)).trans
            (ambientStandardCechTotalDifferential_succ S n a q
              (projectiveCechCoefficientForm R S n a (q + 1) x.1,
                projectiveTotalCoefficientForm R S n (a + 1) q x.2))
      have hfst := projectiveCechCoefficientForm_signedDerivative R S n a (q + 1) x.1
      have hhead :=
        (projectiveTotalCoefficientForm_head R S n (a + 1) (q + 1)
          (ambientStandardCechDelta R n a (q + 1) x.1)).trans
            (congrArg (fun z : AmbientStandardCechForms S n (a + 1) (q + 1) =>
              ambientStandardCechTotalHead S n (a + 1) (q + 1) z)
              (projectiveCechCoefficientForm_delta R S n a (q + 1) x.1))
      have hsnd :=
        (map_add (projectiveTotalCoefficientForm R S n (a + 1) (q + 1))
          (ambientStandardCechTotalHead R n (a + 1) (q + 1)
            (ambientStandardCechDelta R n a (q + 1) x.1))
          (ambientStandardCechTotalDifferential R n (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : AmbientStandardCechTotalForms S n (a + 1) (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x

def projectiveTotalCoefficientEquiv (a q : Nat) :
    S ⊗[R] AmbientStandardCechTotalForms R n a q ≃ₗ[S]
      AmbientStandardCechTotalForms S n a q :=
  (Nat.rec (motive := fun q => ∀ a,
      S ⊗[R] AmbientStandardCechTotalForms R n a q ≃ₗ[S]
        AmbientStandardCechTotalForms S n a q)
    (fun a => projectiveCechCoefficientEquiv R S n a 0)
    (fun q ih a =>
      (TensorProduct.prodRight R S S (AmbientStandardCechForms R n a (q + 1))
        (AmbientStandardCechTotalForms R n (a + 1) q)).trans
        ((projectiveCechCoefficientEquiv R S n a (q + 1)).prodCongr (ih (a + 1)))) q) a

theorem projectiveTotalCoefficientEquiv_tmul (a q : Nat) (s : S)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientEquiv R S n a q (s ⊗ₜ[R] x) =
      s • projectiveTotalCoefficientForm R S n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientEquiv_tmul R S n a 0 s x
  | succ q ih =>
      change (projectiveCechCoefficientEquiv R S n a (q + 1) (s ⊗ₜ[R] x.1),
        projectiveTotalCoefficientEquiv R S n (a + 1) q (s ⊗ₜ[R] x.2)) = _
      exact Prod.ext (projectiveCechCoefficientEquiv_tmul R S n a (q + 1) s x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientEquiv_differential (a q : Nat)
    (z : S ⊗[R] AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientEquiv R S n a (q + 1)
        ((ambientStandardCechTotalDifferential R n a q).baseChange S z) =
      ambientStandardCechTotalDifferential S n a q
        (projectiveTotalCoefficientEquiv R S n a q z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
      rw [LinearMap.baseChange_tmul, projectiveTotalCoefficientEquiv_tmul,
        projectiveTotalCoefficientEquiv_tmul, map_smul,
        projectiveTotalCoefficientForm_differential]
  | add x y hx hy => simp only [map_add, hx, hy]

private def coefficientTensorComplexIso
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ∀ a, S ⊗[R] C.X a ≃ₗ[S] D.X a)
    (h : ∀ (a : Nat) (x : C.X a),
      e (a + 1) ((1 : S) ⊗ₜ[R] (C.d a (a + 1) x)) =
        D.d a (a + 1) (e a ((1 : S) ⊗ₜ[R] x))) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => ((projectiveExtendScalarsTensorEquiv R S (C.X a)).trans (e a)).toModuleIso)
    (by
      intro a b hab
      obtain rfl : a + 1 = b := hab
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      change D.d a (a + 1)
          (e a (projectiveExtendScalarsTensorEquiv R S (C.X a)
            ((1 : S) ⊗ₜ[R, algebraMap R S] x))) =
        e (a + 1) (projectiveExtendScalarsTensorEquiv R S (C.X (a + 1))
          (((ModuleCat.extendScalars (algebraMap R S)).map (C.d a (a + 1)))
            ((1 : S) ⊗ₜ[R, algebraMap R S] x)))
      have hleft := congrArg
        (fun z : S ⊗[R] C.X a => D.d a (a + 1) (e a z))
        (projectiveExtendScalarsTensorEquiv_tmul R S (C.X a) 1 x)
      have hright := congrArg
        (fun z : (ModuleCat.extendScalars (algebraMap R S)).obj (C.X (a + 1)) =>
          e (a + 1) (projectiveExtendScalarsTensorEquiv R S (C.X (a + 1)) z))
        (ModuleCat.ExtendScalars.map_tmul (algebraMap R S) (C.d a (a + 1)) 1 x)
      have hnormal := congrArg (fun z : S ⊗[R] C.X (a + 1) => e (a + 1) z)
        (projectiveExtendScalarsTensorEquiv_tmul R S (C.X (a + 1))
          1 (C.d a (a + 1) x))
      exact hleft.trans ((h a x).symm.trans (hright.trans hnormal).symm))

private theorem coefficientTensorComplexIso_hom_apply
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ∀ a, S ⊗[R] C.X a ≃ₗ[S] D.X a)
    (h : ∀ (a : Nat) (x : C.X a),
      e (a + 1) ((1 : S) ⊗ₜ[R] (C.d a (a + 1) x)) =
        D.d a (a + 1) (e a ((1 : S) ⊗ₜ[R] x)))
    (a : Nat) (s : S) (x : C.X a) :
    (coefficientTensorComplexIso R S C D e h).hom.f a
        (s ⊗ₜ[R, algebraMap R S] x) = e a (s ⊗ₜ[R] x) := by
  change e a (projectiveExtendScalarsTensorEquiv R S (C.X a)
    (s ⊗ₜ[R, algebraMap R S] x)) = e a (s ⊗ₜ[R] x)
  exact congrArg (fun z : S ⊗[R] C.X a => e a z)
    (projectiveExtendScalarsTensorEquiv_tmul R S (C.X a) s x)

def projectiveCechCoefficientIso (q : Nat) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechComplex R n q) ≅
        ambientStandardCechComplex S n q :=
  coefficientTensorComplexIso R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (fun a => projectiveCechCoefficientEquiv R S n a q)
    (fun a x => by
      have hR := ConcreteCategory.congr_hom (ambientStandardCechComplex_d R n a q) x
      have hS := ConcreteCategory.congr_hom (ambientStandardCechComplex_d S n a q)
        (projectiveCechCoefficientEquiv R S n a q ((1 : S) ⊗ₜ[R] x))
      have h := projectiveCechCoefficientEquiv_delta R S n a q ((1 : S) ⊗ₜ[R] x)
      have ht := congrArg
        (fun z : S ⊗[R] AmbientStandardCechForms R n (a + 1) q =>
          projectiveCechCoefficientEquiv R S n (a + 1) q z)
        (LinearMap.baseChange_tmul (ambientStandardCechDelta R n a q) (1 : S) x)
      exact (congrArg (fun w : AmbientStandardCechForms R n (a + 1) q =>
        projectiveCechCoefficientEquiv R S n (a + 1) q ((1 : S) ⊗ₜ[R] w)) hR).trans
          (ht.symm.trans (h.trans hS.symm)))

def projectiveTotalCoefficientIso :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex R n 0) ≅
        ambientStandardCechTotalComplex S n 0 :=
  coefficientTensorComplexIso R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (fun a => projectiveTotalCoefficientEquiv R S n 0 a)
    (fun a x => by
      have hR := ConcreteCategory.congr_hom (ambientStandardCechTotalComplex_d R n 0 a) x
      have hS := ConcreteCategory.congr_hom (ambientStandardCechTotalComplex_d S n 0 a)
        (projectiveTotalCoefficientEquiv R S n 0 a ((1 : S) ⊗ₜ[R] x))
      have h := projectiveTotalCoefficientEquiv_differential R S n 0 a ((1 : S) ⊗ₜ[R] x)
      have ht := congrArg
        (fun z : S ⊗[R] AmbientStandardCechTotalForms R n 0 (a + 1) =>
          projectiveTotalCoefficientEquiv R S n 0 (a + 1) z)
        (LinearMap.baseChange_tmul (ambientStandardCechTotalDifferential R n 0 a) (1 : S) x)
      exact (congrArg (fun w : AmbientStandardCechTotalForms R n 0 (a + 1) =>
        projectiveTotalCoefficientEquiv R S n 0 (a + 1) ((1 : S) ⊗ₜ[R] w)) hR).trans
          (ht.symm.trans (h.trans hS.symm)))

def projectiveCechCoefficientMap (q : Nat) :
    ambientStandardCechComplex R n q ⟶
      ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj (ambientStandardCechComplex S n q) :=
  coefficientComplexAdjoint R S (ambientStandardCechComplex R n q)
    (ambientStandardCechComplex S n q) (projectiveCechCoefficientIso R S n q).hom

def projectiveTotalCoefficientMap :
    ambientStandardCechTotalComplex R n 0 ⟶
      ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj (ambientStandardCechTotalComplex S n 0) :=
  coefficientComplexAdjoint R S (ambientStandardCechTotalComplex R n 0)
    (ambientStandardCechTotalComplex S n 0) (projectiveTotalCoefficientIso R S n).hom

@[simp]
theorem projectiveCechCoefficientMap_f_apply (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    (projectiveCechCoefficientMap R S n q).f a x =
      projectiveCechCoefficientForm R S n a q x := by
  have ha := coefficientComplexAdjoint_apply R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientIso R S n q).hom a x
  have hb : (projectiveCechCoefficientIso R S n q).hom.f a
      ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      projectiveCechCoefficientEquiv R S n a q ((1 : S) ⊗ₜ[R] x) := by
    unfold projectiveCechCoefficientIso
    exact coefficientTensorComplexIso_hom_apply R S
      (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
      (fun b => projectiveCechCoefficientEquiv R S n b q) _ a 1 x
  exact ha.trans (hb.trans
    ((projectiveCechCoefficientEquiv_tmul R S n a q 1 x).trans (one_smul S _)))

@[simp]
theorem projectiveTotalCoefficientMap_f_apply (m : Nat)
    (x : AmbientStandardCechTotalForms R n 0 m) :
    (projectiveTotalCoefficientMap R S n).f m x =
      projectiveTotalCoefficientForm R S n 0 m x := by
  have ha := coefficientComplexAdjoint_apply R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientIso R S n).hom m x
  have hb : (projectiveTotalCoefficientIso R S n).hom.f m
      ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      projectiveTotalCoefficientEquiv R S n 0 m ((1 : S) ⊗ₜ[R] x) := by
    unfold projectiveTotalCoefficientIso
    exact coefficientTensorComplexIso_hom_apply R S
      (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
      (fun b => projectiveTotalCoefficientEquiv R S n 0 b) _ m 1 x
  exact ha.trans (hb.trans
    ((projectiveTotalCoefficientEquiv_tmul R S n 0 m 1 x).trans (one_smul S _)))

end CoefficientCech

section CoefficientIdentityComposition

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]

theorem projectiveIntersectionCoefficientMap_identity (n : Nat)
    (I : StandardIntersectionIndex n) :
    projectiveIntersectionCoefficientMap R n (RingHom.id R) I =
      RingHom.id (StandardIntersectionRing R n I.val) := by
  have h : projectiveCoefficientGradedMap R n (RingHom.id R) =
      GradedRingHom.id (grading R n) := by
    apply GradedRingHom.ext
    intro p
    exact MvPolynomial.map_id p
  change HomogeneousLocalization.map (projectiveCoefficientGradedMap R n (RingHom.id R)) _ = _
  simp only [h]
  exact HomogeneousLocalization.map_id (grading R n)
    (Submonoid.powers (intersectionMonomial R n I.val))

theorem projectiveIntersectionCoefficientMap_composition (n : Nat)
    (c : R →+* S) (e : S →+* T) (I : StandardIntersectionIndex n) :
    projectiveIntersectionCoefficientMap R n (e.comp c) I =
      (projectiveIntersectionCoefficientMap S n e I).comp
        (projectiveIntersectionCoefficientMap R n c I) := by
  have h : projectiveCoefficientGradedMap R n (e.comp c) =
      (projectiveCoefficientGradedMap S n e).comp (projectiveCoefficientGradedMap R n c) := by
    apply GradedRingHom.ext
    intro p
    exact (MvPolynomial.map_map c e p).symm
  change HomogeneousLocalization.map (projectiveCoefficientGradedMap R n (e.comp c)) _ = _
  simp only [h]
  exact HomogeneousLocalization.map_comp _ _

theorem projectiveChartCoefficientForm_identity (n : Nat)
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm R R n I q w = w := by
  have h : projectiveChartCoefficientForm R R n I q =
      AddMonoidHom.id (Forms R (StandardIntersectionRing R n I.val) q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    rw [projectiveChartCoefficientForm_generator, Algebra.algebraMap_self,
      projectiveIntersectionCoefficientMap_identity]
    rfl
  exact DFunLike.congr_fun h w

variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

theorem projectiveChartCoefficientForm_composition (n : Nat)
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveChartCoefficientForm S T n I q (projectiveChartCoefficientForm R S n I q w) =
      projectiveChartCoefficientForm R T n I q w := by
  have hc (a : StandardIntersectionRing R n I.val) :
      projectiveIntersectionCoefficientMap S n (algebraMap S T) I
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        projectiveIntersectionCoefficientMap R n (algebraMap R T) I a := by
    rw [← RingHom.comp_apply, ← projectiveIntersectionCoefficientMap_composition,
      ← IsScalarTower.algebraMap_eq R S T]
  have h : (projectiveChartCoefficientForm S T n I q).comp
      (projectiveChartCoefficientForm R S n I q) =
      projectiveChartCoefficientForm R T n I q := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveChartCoefficientForm S T n I q
        (projectiveChartCoefficientForm R S n I q _) = _
    rw [projectiveChartCoefficientForm_generator, projectiveChartCoefficientForm_generator,
      projectiveChartCoefficientForm_generator]
    simp only [hc]
  exact DFunLike.congr_fun h w

theorem projectiveCechCoefficientForm_identity (n a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm R R n a q x = x := by
  funext I
  exact projectiveChartCoefficientForm_identity R n I.val q (x I)

theorem projectiveCechCoefficientForm_composition (n a q : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveCechCoefficientForm S T n a q (projectiveCechCoefficientForm R S n a q x) =
      projectiveCechCoefficientForm R T n a q x := by
  funext I
  exact projectiveChartCoefficientForm_composition R S T n I.val q (x I)

theorem projectiveTotalCoefficientForm_identity (n a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm R R n a q x = x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_identity R n a 0 x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_identity R n a (q + 1) x.1)
        (ih (a + 1) x.2)

theorem projectiveTotalCoefficientForm_composition (n a q : Nat)
    (x : AmbientStandardCechTotalForms R n a q) :
    projectiveTotalCoefficientForm S T n a q (projectiveTotalCoefficientForm R S n a q x) =
      projectiveTotalCoefficientForm R T n a q x := by
  induction q generalizing a with
  | zero => exact projectiveCechCoefficientForm_composition R S T n a 0 x
  | succ q ih =>
      exact Prod.ext (projectiveCechCoefficientForm_composition R S T n a (q + 1) x.1)
        (ih (a + 1) x.2)

end CoefficientIdentityComposition

section CoefficientPrincipalRefinement

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] formsScalarExtensionCoefficientTower

variable (R S A B A' B' : Type)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]
  [Algebra.IsPushout R S A B]
  [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
  [Algebra R B'] [Algebra S B'] [Algebra A' B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower R A' B'] [IsScalarTower R S B'] [SMulCommClass S A' B']
  [IsScalarTower S B B'] [IsScalarTower A B B'] [IsScalarTower A A' B']
  [Algebra.IsPushout R S A' B']

theorem coefficientTensorFormsEquiv_principal (t : A)
    [IsLocalization.Away t A'] [IsLocalization.Away (algebraMap A B t) B']
    (q : Nat) (z : S ⊗[R] Forms R A q) :
    coefficientTensorFormsEquiv R S A' B' q ((formMap R A A' q).baseChange S z) =
      formMap S B B' q (coefficientTensorFormsEquiv R S A B q z) := by
  have h (a : A) :
      (IsScalarTower.toAlgHom S B B') (algebraMap A B a) =
        algebraMap A' B' ((IsScalarTower.toAlgHom R A A') a) := by
    change algebraMap B B' (algebraMap A B a) = algebraMap A' B' (algebraMap A A' a)
    rw [← IsScalarTower.algebraMap_apply A B B', ← IsScalarTower.algebraMap_apply A A' B']
  have hn := coefficientTensorFormsEquiv_natural R S A B A' B'
    (IsScalarTower.toAlgHom R A A') (IsScalarTower.toAlgHom S B B') h q z
  rw [localizationFormMapOfHom_eq R A A' (Submonoid.powers t),
    localizationFormMapOfHom_eq S B B' (Submonoid.powers (algebraMap A B t))] at hn
  exact hn

end CoefficientPrincipalRefinement

section FlatHomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S]

private theorem projectiveExtendScalars_exact
    (C : ShortComplex (ModuleCat R)) (hC : C.Exact) :
    (C.map (ModuleCat.extendScalars (algebraMap R S))).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
  have hflat : Module.Flat R S := inferInstance
  have hm : Module.compHom S (algebraMap R S) = (inferInstance : Module R S) := by
    ext r x
    exact (Algebra.smul_def r x).symm
  letI : Module R S := Module.compHom S (algebraMap R S)
  haveI : Module.Flat R S := by
    change @Module.Flat R S _ _ (Module.compHom S (algebraMap R S))
    rw [hm]
    exact hflat
  exact Module.Flat.lTensor_exact S hC

local instance projectiveExtendScalars_preservesHomology :
    (ModuleCat.extendScalars (algebraMap R S)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (projectiveExtendScalars_exact R S)

def projectiveFlatHomologyTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (C.homology m) ≅
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).homology m :=
  ((C.sc m).mapHomologyIso (ModuleCat.extendScalars (algebraMap R S))).symm

def projectiveFlatCyclesTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (C.cycles m) ≅
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).cycles m :=
  ((C.sc m).mapCyclesIso (ModuleCat.extendScalars (algebraMap R S))).symm

@[reassoc]
theorem projectiveFlatHomologyTensorIso_naturality
    {C D : CochainComplex (ModuleCat R) Nat} (f : C ⟶ D) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).map (HomologicalComplex.homologyMap f m) ≫
        (projectiveFlatHomologyTensorIso R S D m).hom =
      (projectiveFlatHomologyTensorIso R S C m).hom ≫
        HomologicalComplex.homologyMap
          (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).map f) m :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up Nat) m).map f)
    (ModuleCat.extendScalars (algebraMap R S))

@[reassoc]
theorem projectiveFlatCyclesTensorIso_iCycles
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (projectiveFlatCyclesTensorIso R S C m).hom ≫
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).iCycles m =
      (ModuleCat.extendScalars (algebraMap R S)).map (C.iCycles m) := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let T := C.sc m
  change (T.mapCyclesIso E).inv ≫ (T.map E).iCycles = E.map T.iCycles
  rw [← T.mapCyclesIso_hom_iCycles E, Iso.inv_hom_id_assoc]

private theorem projectiveExactFunctor_homologyπ
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : ShortComplex A) :
    F.map T.homologyπ ≫ (T.mapHomologyIso F).inv =
      (T.mapCyclesIso F).inv ≫ (T.map F).homologyπ := by
  rw [T.leftHomologyData.mapHomologyIso_eq F, T.leftHomologyData.mapCyclesIso_eq F]
  change F.map T.homologyπ ≫
      (F.map T.leftHomologyData.homologyIso.hom ≫
        (T.leftHomologyData.map F).homologyIso.inv) =
    (F.map T.leftHomologyData.cyclesIso.hom ≫
        (T.leftHomologyData.map F).cyclesIso.inv) ≫ (T.map F).homologyπ
  erw [Category.assoc (F.map T.leftHomologyData.cyclesIso.hom)]
  erw [← Category.assoc, ← F.map_comp,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    F.map_comp, Category.assoc]
  congr 1
  exact (T.leftHomologyData.map F).π_comp_homologyIso_inv

private theorem projectiveExactFunctor_homologyπ_forward
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : ShortComplex A) :
    (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
  apply (cancel_epi (T.mapCyclesIso F).inv).mp
  rw [← Category.assoc, ← projectiveExactFunctor_homologyπ,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

@[reassoc]
theorem projectiveFlatHomologyTensorIso_homologyπ
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).map (C.homologyπ m) ≫
        (projectiveFlatHomologyTensorIso R S C m).hom =
      (projectiveFlatCyclesTensorIso R S C m).hom ≫
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).homologyπ m :=
  projectiveExactFunctor_homologyπ (ModuleCat.extendScalars (algebraMap R S)) (C.sc m)

theorem projectiveFlatHomologyTensorIso_homologyπ_apply
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    (z : (ModuleCat.extendScalars (algebraMap R S)).obj (C.cycles m)) :
    (projectiveFlatHomologyTensorIso R S C m).hom
        ((ModuleCat.extendScalars (algebraMap R S)).map (C.homologyπ m) z) =
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).homologyπ m
        ((projectiveFlatCyclesTensorIso R S C m).hom z) :=
  ConcreteCategory.congr_hom (projectiveFlatHomologyTensorIso_homologyπ R S C m) z

theorem projectiveFlatHomologyTensorIso_unit
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveFlatHomologyTensorIso R S C m).hom =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
          (ComplexShape.up Nat)).app C) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).obj C) m).hom := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let F := ModuleCat.restrictScalars (algebraMap R S)
  let CE := (E.mapHomologicalComplex (ComplexShape.up Nat)).obj C
  let η := (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
  let u : C ⟶ (F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE :=
    (NatTrans.mapHomologicalComplex η (ComplexShape.up Nat)).app C
  let zE := projectiveFlatCyclesTensorIso R S C m
  let zF : ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).cycles m ≅
      F.obj (CE.cycles m) := (CE.sc m).mapCyclesIso F
  have hz : HomologicalComplex.cyclesMap u m ≫ zF.hom =
      η.app (C.cycles m) ≫ F.map zE.hom := by
    apply (cancel_mono (F.map (CE.iCycles m))).mp
    have hF : zF.hom ≫ F.map (CE.iCycles m) =
        ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).iCycles m :=
      (CE.sc m).mapCyclesIso_hom_iCycles F
    have hE : zE.hom ≫ CE.iCycles m = E.map (C.iCycles m) :=
      projectiveFlatCyclesTensorIso_iCycles R S C m
    rw [Category.assoc, hF, HomologicalComplex.cyclesMap_i,
      Category.assoc, ← F.map_comp, hE]
    exact η.naturality (C.iCycles m)
  apply (cancel_epi (C.homologyπ m)).mp
  change C.homologyπ m ≫ (η.app (C.homology m) ≫ F.map _) =
    C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫ _)
  calc
    C.homologyπ m ≫ (η.app (C.homology m) ≫
        F.map (projectiveFlatHomologyTensorIso R S C m).hom) =
        η.app (C.cycles m) ≫
          F.map (E.map (C.homologyπ m) ≫
            (projectiveFlatHomologyTensorIso R S C m).hom) := by
      rw [Functor.map_comp, ← Category.assoc]
      exact congrArg (fun k => k ≫ F.map (projectiveFlatHomologyTensorIso R S C m).hom)
        (η.naturality (C.homologyπ m))
    _ = (η.app (C.cycles m) ≫ F.map zE.hom) ≫ F.map (CE.homologyπ m) := by
      rw [projectiveFlatHomologyTensorIso_homologyπ, Functor.map_comp, Category.assoc]
    _ = (HomologicalComplex.cyclesMap u m ≫ zF.hom) ≫
        F.map (CE.homologyπ m) := by exact congrArg (fun k => k ≫ F.map (CE.homologyπ m)) hz.symm
    _ = HomologicalComplex.cyclesMap u m ≫
        (((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).homologyπ m ≫
          (CechCoefficients.homologyRestrictionIso (algebraMap R S) CE m).hom) := by
      rw [Category.assoc]
      exact congrArg (fun k => HomologicalComplex.cyclesMap u m ≫ k)
        (projectiveExactFunctor_homologyπ_forward F (CE.sc m)).symm
    _ = C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S) CE m).hom) := by
      rw [← Category.assoc, ← HomologicalComplex.homologyπ_naturality, Category.assoc]

theorem projectiveFlatHomologyTensorIso_adjunction
    (C : CochainComplex (ModuleCat R) Nat) (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          ((projectiveFlatHomologyTensorIso R S C m).hom ≫
            HomologicalComplex.homologyMap f m) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
            (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit
            (ComplexShape.up Nat)).app C ≫
          ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
            (ComplexShape.up Nat)).map f) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom := by
  rw [Functor.map_comp, ← Category.assoc, projectiveFlatHomologyTensorIso_unit,
    Category.assoc, ← CechCoefficients.homologyRestriction_naturality,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp]

private theorem coefficientComplexAdjoint_homologyIso
    (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (e : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app (C.homology m) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map
        ((projectiveFlatHomologyTensorIso R S C m ≪≫
          HomologicalComplex.homologyMapIso e m).hom) =
    HomologicalComplex.homologyMap (coefficientComplexAdjoint R S C D e.hom) m ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom :=
  projectiveFlatHomologyTensorIso_adjunction R S C D e.hom m

variable (n : Nat)

def betaDR_algIso (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ≅
      (ambientStandardCechTotalComplex S n 0).homology m :=
  projectiveFlatHomologyTensorIso R S (ambientStandardCechTotalComplex R n 0) m ≪≫
    HomologicalComplex.homologyMapIso (projectiveTotalCoefficientIso R S n) m

def betaH_algIso (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ≅
      (ambientStandardCechComplex S n q).homology a :=
  projectiveFlatHomologyTensorIso R S (ambientStandardCechComplex R n q) a ≪≫
    HomologicalComplex.homologyMapIso (projectiveCechCoefficientIso R S n q) a

end FlatHomology

section UniversalProjectiveCoefficientHomology

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

def betaDR_alg (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechTotalComplex R n 0).homology m) ⟶
      (ambientStandardCechTotalComplex S n 0).homology m :=
  ProjectiveUniversalCoefficientHomology.map (algebraMap R S)
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientMap R S n) m

def betaH_alg (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj
        ((ambientStandardCechComplex R n q).homology a) ⟶
      (ambientStandardCechComplex S n q).homology a :=
  ProjectiveUniversalCoefficientHomology.map (algebraMap R S)
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientMap R S n q) a

/-- The unrestricted map agrees with the original flat homology comparison. -/
theorem betaDR_alg_eq_flatIso [Module.Flat R S] (m : Nat) :
    betaDR_alg R S n m = (betaDR_algIso R S n m).hom := by
  apply ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction
  exact coefficientComplexAdjoint_homologyIso R S
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientIso R S n) m

/-- The unrestricted row map agrees with the original flat homology comparison. -/
theorem betaH_alg_eq_flatIso [Module.Flat R S] (q a : Nat) :
    betaH_alg R S n q a = (betaH_algIso R S n q a).hom := by
  apply ProjectiveUniversalCoefficientHomology.map_eq_of_adjunction
  exact coefficientComplexAdjoint_homologyIso R S
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientIso R S n q) a

private instance betaDR_alg_isIso_of_flat [Module.Flat R S] (m : Nat) :
    IsIso (betaDR_alg R S n m) := by
  rw [betaDR_alg_eq_flatIso R S n m]
  infer_instance

private instance betaH_alg_isIso_of_flat [Module.Flat R S] (q a : Nat) :
    IsIso (betaH_alg R S n q a) := by
  rw [betaH_alg_eq_flatIso R S n q a]
  infer_instance

theorem betaDR_alg_adjunction (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        ((ambientStandardCechTotalComplex R n 0).homology m) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map (betaDR_alg R S n m) =
    HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S)
        (ambientStandardCechTotalComplex S n 0) m).hom :=
  ProjectiveUniversalCoefficientHomology.adjunction (algebraMap R S)
    (ambientStandardCechTotalComplex R n 0) (ambientStandardCechTotalComplex S n 0)
    (projectiveTotalCoefficientMap R S n) m

theorem betaH_alg_adjunction (q a : Nat) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        ((ambientStandardCechComplex R n q).homology a) ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map (betaH_alg R S n q a) =
    HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
      (CechCoefficients.homologyRestrictionIso (algebraMap R S)
        (ambientStandardCechComplex S n q) a).hom :=
  ProjectiveUniversalCoefficientHomology.adjunction (algebraMap R S)
    (ambientStandardCechComplex R n q) (ambientStandardCechComplex S n q)
    (projectiveCechCoefficientMap R S n q) a

end UniversalProjectiveCoefficientHomology

end Projective.GeometricCohomology
