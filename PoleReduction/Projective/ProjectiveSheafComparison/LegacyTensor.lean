import PoleReduction.Projective.ProjectiveSheafComparison.TensorCharts
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private functionSquare_inverse comparisonSquare_paste_factors
  from PoleReduction.Projective.ProjectiveSheafComparison.ComplementRestriction

open CategoryTheory.Limits MvPolynomial
open scoped ZeroObject

/-!
## Legacy tensor comparison, its restriction square, and representatives
-/


noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct BigOperators
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section FormsFunctorialLaws

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (R A B C E : Type) [CommRing R] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra R E]

theorem projectiveFormsCongr_natural
    (eA : A ≃ₐ[R] C) (eB : B ≃ₐ[R] E)
    (φ : A →ₐ[R] B) (ψ : C →ₐ[R] E)
    (h : ∀ a, eB (φ a) = ψ (eA a)) (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R B E eB q (formMapOfHom R A B φ q w) =
      formMapOfHom R C E ψ q (projectiveFormsCongr R A C eA q w) := by
  have hs : eB.toAlgHom.comp φ = ψ.comp eA.toAlgHom := by
    apply AlgHom.ext
    exact h
  have h₁ := projectiveFormMapOfHom_comp R A B E φ eB.toAlgHom q
  have h₂ := projectiveFormMapOfHom_comp R A C E eA.toAlgHom ψ q
  have he : (formMapOfHom R B E eB.toAlgHom q).comp (formMapOfHom R A B φ q) =
      (formMapOfHom R C E ψ q).comp (formMapOfHom R A C eA.toAlgHom q) :=
    h₁.trans ((congrArg (fun u : A →ₐ[R] E => formMapOfHom R A E u q) hs).trans h₂.symm)
  exact LinearMap.congr_fun he w

private def projectiveAlgebraWedge (q r : Nat) :
    Forms R A q →ₗ[A] Forms R A r →ₗ[A] Forms R A (q + r) where
  toFun x :=
    { toFun := fun y => GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y
      map_add' := fun y z => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a y => Subtype.ext (by
        simp only [Submodule.coe_smul, RingHom.id_apply, SetLike.coe_gMul,
          Algebra.mul_smul_comm]) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul (x : ExteriorAlgebra A Ω[A⁄R]) y z)
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (Algebra.smul_mul_assoc a (x : ExteriorAlgebra A Ω[A⁄R]) y)

private theorem projectiveAlgebraWedge_exact (q r : Nat)
    (t : Fin q → A) (u : Fin r → A) :
    projectiveAlgebraWedge R A q r
      (exteriorPower.ιMulti A q (fun i => D R A (t i)))
      (exteriorPower.ιMulti A r (fun i => D R A (u i))) =
    exteriorPower.ιMulti A (q + r)
      (fun i => D R A (Fin.append t u i)) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A q (fun i => D R A (t i)) *
      ExteriorAlgebra.ιMulti A r (fun i => D R A (u i)) = _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply congrArg (ExteriorAlgebra.ιMulti A (q + r))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right]

theorem projectiveFormMapOfHom_wedge (φ : A →ₐ[R] B) (q r : Nat)
    (x : Forms R A q) (y : Forms R A r) :
    formMapOfHom R A B φ (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R B j)
      (formMapOfHom R A B φ q x) (formMapOfHom R A B φ r y) := by
  change formMapOfHom R A B φ (q + r) (projectiveAlgebraWedge R A q r x y) =
    projectiveAlgebraWedge R B q r
      (formMapOfHom R A B φ q x) (formMapOfHom R A B φ r y)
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
          rw [projectiveAlgebraWedge_exact, formMapOfHom_exact_wedge,
            formMapOfHom_exact_wedge, formMapOfHom_exact_wedge,
            projectiveAlgebraWedge_exact]
          apply congrArg (exteriorPower.ιMulti B (q + r))
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
            simp only [Fin.append_left, Fin.append_right]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx =>
          simp only [map_smul, formMapOfHom_smul, hx]
  | zero =>
      intro y
      simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy =>
      intro z
      simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul a x _ hx =>
      intro y
      simp only [map_smul, LinearMap.smul_apply, formMapOfHom_smul, hx]

theorem projectiveFormsCongr_wedge (e : A ≃ₐ[R] B) (q r : Nat)
    (x : Forms R A q) (y : Forms R A r) :
    projectiveFormsCongr R A B e (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms R A j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R B j)
      (projectiveFormsCongr R A B e q x) (projectiveFormsCongr R A B e r y) :=
  projectiveFormMapOfHom_wedge R A B e.toAlgHom q r x y

theorem projectiveFormsCongr_unit (e : A ≃ₐ[R] B) :
    projectiveFormsCongr R A B e 0 (exteriorPower.ιMulti A 0 (fun i => Fin.elim0 i)) =
      exteriorPower.ιMulti B 0 (fun i => Fin.elim0 i) := by
  have h := formMapOfHom_exact_wedge R A B e.toAlgHom 0
    (fun i => Fin.elim0 i)
  have hA : (fun i : Fin 0 => D R A (Fin.elim0 i)) =
      (fun i : Fin 0 => (Fin.elim0 i : Ω[A⁄R])) := funext fun i => Fin.elim0 i
  have hB : (fun i : Fin 0 => D R B (e.toAlgHom (Fin.elim0 i))) =
      (fun i : Fin 0 => (Fin.elim0 i : Ω[B⁄R])) := funext fun i => Fin.elim0 i
  rw [hA, hB] at h
  exact h

end FormsFunctorialLaws

section LegacyRestrictionLaws

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem legacyStandardIntersectionMap_smul
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (k : K) (z : StandardIntersectionRing K n I.val) :
    standardIntersectionMap K n hIJ (k • z) =
      k • standardIntersectionMap K n hIJ z := by
  have hI : k • z =
      algebraMap K (StandardIntersectionRing K n I.val) k * z :=
    homogeneousLocalization_coefficient_smul K (Coordinates K n) (grading K n)
      (Submonoid.powers (intersectionMonomial K n I.val)) (constants K n)
      (fun _ => rfl) k z
  have hJ : k • standardIntersectionMap K n hIJ z =
      algebraMap K (StandardIntersectionRing K n J.val) k *
        standardIntersectionMap K n hIJ z :=
    homogeneousLocalization_coefficient_smul K (Coordinates K n) (grading K n)
      (Submonoid.powers (intersectionMonomial K n J.val)) (constants K n)
      (fun _ => rfl) k (standardIntersectionMap K n hIJ z)
  exact (congrArg (standardIntersectionMap K n hIJ) hI).trans
    (((standardIntersectionMap K n hIJ).map_mul _ _).trans
      ((congrArg (fun c => c * standardIntersectionMap K n hIJ z)
        ((standardIntersectionMap K n hIJ).commutes k)).trans hJ.symm))

theorem projectiveIntersectionTensorIso_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (x : TensorStandardIntersectionRing R K n I) :
    projectiveIntersectionTensorIso R K n J (tensorStandardIntersectionMap R K n hIJ x) =
      standardIntersectionMap K n hIJ (projectiveIntersectionTensorIso R K n I x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
      rw [tensorStandardIntersectionMap_tmul, projectiveIntersectionTensorIso_tmul,
        projectiveIntersectionTensorIso_tmul, legacyStandardIntersectionMap_smul,
        projectiveIntersectionCoefficientMap_restrict_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem legacyComplementIntersectionTensorIso_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (x : TensorStandardComplementIntersectionRing R K n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf J
      (tensorStandardComplementIntersectionMap R K n f hf hIJ x) =
    standardComplementIntersectionMap K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hIJ
      (legacyComplementIntersectionTensorIso R K n f hf I x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
      rw [tensorStandardComplementIntersectionMap_tmul,
        legacyComplementIntersectionTensorIso_tmul,
        legacyComplementIntersectionTensorIso_tmul, map_smul,
        projectiveComplementIntersectionCoefficientMap_restrict_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projectiveTensorChartFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (TensorStandardIntersectionRing R K n I) q) :
    projectiveTensorChartFormsEquiv R K n J q
      (tensorAmbientStandardCechRestriction R K n q hIJ x) =
    ambientStandardCechRestriction K n q hIJ
      (projectiveTensorChartFormsEquiv R K n I q x) :=
  projectiveFormsCongr_natural K _ _ _ _
    (projectiveIntersectionTensorIso R K n I)
    (projectiveIntersectionTensorIso R K n J)
    (tensorStandardIntersectionMap R K n hIJ) (standardIntersectionMap K n hIJ)
    (projectiveIntersectionTensorIso_restrict R K n hIJ) q x

theorem legacyTensorComplementChartFormsEquiv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf J q
      (standardCechRestriction R K n f hf q hIJ x) =
    integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) q hIJ
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x) :=
  projectiveFormsCongr_natural K _ _ _ _
    (legacyComplementIntersectionTensorIso R K n f hf I)
    (legacyComplementIntersectionTensorIso R K n f hf J)
    (tensorStandardComplementIntersectionMap R K n f hf hIJ)
    (standardComplementIntersectionMap K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hIJ)
    (legacyComplementIntersectionTensorIso_restrict R K n f hf hIJ) q x

theorem projectiveTensorChartFormsEquiv_symm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (StandardIntersectionRing K n I.val) q) :
    (projectiveTensorChartFormsEquiv R K n J q).symm
      (ambientStandardCechRestriction K n q hIJ x) =
    tensorAmbientStandardCechRestriction R K n q hIJ
      ((projectiveTensorChartFormsEquiv R K n I q).symm x) := by
  exact (functionSquare_inverse
    (fun w : Forms K (TensorStandardIntersectionRing R K n I) q =>
      projectiveTensorChartFormsEquiv R K n I q w)
    (fun w => (projectiveTensorChartFormsEquiv R K n I q).symm w)
    (fun w : Forms K (TensorStandardIntersectionRing R K n J) q =>
      projectiveTensorChartFormsEquiv R K n J q w)
    (fun w => (projectiveTensorChartFormsEquiv R K n J q).symm w)
    (fun w => tensorAmbientStandardCechRestriction R K n q hIJ w)
    (fun w => ambientStandardCechRestriction K n q hIJ w)
    (fun w => (projectiveTensorChartFormsEquiv R K n I q).apply_symm_apply w)
    (fun w => (projectiveTensorChartFormsEquiv R K n J q).symm_apply_apply w)
    (projectiveTensorChartFormsEquiv_restrict R K n hIJ q) x).symm

theorem legacyTensorComplementChartFormsEquiv_symm_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : Forms K (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I) q) :
    (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm
      (integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) q hIJ x) =
    standardCechRestriction R K n f hf q hIJ
      ((legacyTensorComplementChartFormsEquiv R K n f hf I q).symm x) := by
  exact (functionSquare_inverse
    (fun w : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q =>
      legacyTensorComplementChartFormsEquiv R K n f hf I q w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf I q).symm w)
    (fun w : Forms K (TensorStandardComplementIntersectionRing R K n f hf J) q =>
      legacyTensorComplementChartFormsEquiv R K n f hf J q w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm w)
    (fun w => standardCechRestriction R K n f hf q hIJ w)
    (fun w => integralStandardCechRestriction K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) q hIJ w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf I q).apply_symm_apply w)
    (fun w => (legacyTensorComplementChartFormsEquiv R K n f hf J q).symm_apply_apply w)
    (legacyTensorComplementChartFormsEquiv_restrict R K n f hf hIJ q) x).symm

theorem legacyTensorAmbientRowEquiv_delta (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientRowEquiv R K n (a + 1) q
      (tensorAmbientStandardCechDelta R K n a q x) =
    ambientStandardCechDelta K n a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  classical
  funext I
  simp only [legacyTensorAmbientRowEquiv_apply, tensorAmbientStandardCechDelta_apply,
    ambientStandardCechDelta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((projectiveTensorChartFormsEquiv R K n I.val q).map_smul
    ((-1 : K) ^ I.rank i)
    (tensorAmbientStandardCechRestriction R K n q (I.face_subset i) (x (I.face i)))).trans
      (congrArg (fun z => (-1 : K) ^ I.rank i • z)
        (projectiveTensorChartFormsEquiv_restrict R K n (I.face_subset i) q (x (I.face i))))

theorem legacyTensorComplementRowEquiv_delta (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementRowEquiv R K n f hf (a + 1) q
      (standardCechDelta R K n f hf a q x) =
    integralStandardCechDelta K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  classical
  funext I
  simp only [legacyTensorComplementRowEquiv_apply, standardCechDelta_apply,
    integralStandardCechDelta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((legacyTensorComplementChartFormsEquiv R K n f hf I.val q).map_smul
    ((-1 : K) ^ I.rank i)
    (standardCechRestriction R K n f hf q (I.face_subset i) (x (I.face i)))).trans
      (congrArg (fun z => (-1 : K) ^ I.rank i • z)
        (legacyTensorComplementChartFormsEquiv_restrict R K n f hf
          (I.face_subset i) q (x (I.face i))))

theorem legacyTensorAmbientRowEquiv_derivative (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientRowEquiv R K n a (q + 1)
      (tensorAmbientStandardCechExteriorDerivative R K n a q x) =
    ambientStandardCechExteriorDerivative K n a q
      (legacyTensorAmbientRowEquiv R K n a q x) := by
  funext I
  exact projectiveTensorChartFormsEquiv_derivative R K n I.val q (x I)

theorem legacyTensorComplementRowEquiv_derivative (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementRowEquiv R K n f hf a (q + 1)
      (standardCechExteriorDerivative R K n f hf a q x) =
    integralStandardCechExteriorDerivative K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  funext I
  exact legacyTensorComplementChartFormsEquiv_derivative R K n f hf I.val q (x I)

theorem legacyTensorAmbientTotalEquiv_head (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorAmbientTotalEquiv R K n a q
      (tensorAmbientStandardCechTotalHead R K n a q x) =
    ambientStandardCechTotalHead K n a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  cases q with
  | zero =>
      exact (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a 0 =>
        legacyTensorAmbientTotalEquiv R K n a 0 z)
        (tensorAmbientStandardCechTotalHead_zero R K n a x)).trans
          ((legacyTensorAmbientTotalEquiv_zero R K n a x).trans
            (ambientStandardCechTotalHead_zero K n a
              (legacyTensorAmbientRowEquiv R K n a 0 x)).symm)
  | succ q =>
      have hz : legacyTensorAmbientTotalEquiv R K n (a + 1) q 0 = 0 :=
        map_zero (legacyTensorAmbientTotalEquiv R K n (a + 1) q)
      exact (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a (q + 1) =>
        legacyTensorAmbientTotalEquiv R K n a (q + 1) z)
        (tensorAmbientStandardCechTotalHead_succ R K n a q x)).trans
          ((legacyTensorAmbientTotalEquiv_succ R K n a q (x, 0)).trans
            ((congrArg (fun z => (legacyTensorAmbientRowEquiv R K n a (q + 1) x, z)) hz).trans
              (ambientStandardCechTotalHead_succ K n a q
                (legacyTensorAmbientRowEquiv R K n a (q + 1) x)).symm))

theorem legacyTensorComplementTotalEquiv_head (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    legacyTensorComplementTotalEquiv R K n f hf a q
      (standardCechTotalHead R K n f hf a q x) =
    integralStandardCechTotalHead K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementRowEquiv R K n f hf a q x) := by
  cases q with
  | zero =>
      exact (congrArg (fun z : StandardCechTotalForms R K n f hf a 0 =>
        legacyTensorComplementTotalEquiv R K n f hf a 0 z)
        (standardCechTotalHead_zero R K n f hf a x)).trans
          ((legacyTensorComplementTotalEquiv_zero R K n f hf a x).trans
            (integralStandardCechTotalHead_zero K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) a
              (legacyTensorComplementRowEquiv R K n f hf a 0 x)).symm)
  | succ q =>
      have hz : legacyTensorComplementTotalEquiv R K n f hf (a + 1) q 0 = 0 :=
        map_zero (legacyTensorComplementTotalEquiv R K n f hf (a + 1) q)
      exact (congrArg (fun z : StandardCechTotalForms R K n f hf a (q + 1) =>
        legacyTensorComplementTotalEquiv R K n f hf a (q + 1) z)
        (standardCechTotalHead_succ R K n f hf a q x)).trans
          ((legacyTensorComplementTotalEquiv_succ R K n f hf a q (x, 0)).trans
            ((congrArg (fun z => (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x, z))
              hz).trans
                (integralStandardCechTotalHead_succ K n (MvPolynomial.map (algebraMap R K) f)
                  (hf.map (algebraMap R K)) a q
                  (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x)).symm))

theorem legacyTensorAmbientTotalEquiv_differential (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    legacyTensorAmbientTotalEquiv R K n a (q + 1)
      (tensorAmbientStandardCechTotalDifferential R K n a q x) =
    ambientStandardCechTotalDifferential K n a q
      (legacyTensorAmbientTotalEquiv R K n a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : TensorAmbientStandardCechTotalForms R K n a q),
      legacyTensorAmbientTotalEquiv R K n a (q + 1)
        (tensorAmbientStandardCechTotalDifferential R K n a q x) =
      ambientStandardCechTotalDifferential K n a q
        (legacyTensorAmbientTotalEquiv R K n a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a 1 =>
          legacyTensorAmbientTotalEquiv R K n a 1 z)
          (tensorAmbientStandardCechTotalDifferential_zero R K n a x)).trans
            (legacyTensorAmbientTotalEquiv_succ R K n a 0
              ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a 0 x,
                tensorAmbientStandardCechDelta R K n a 0 x))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms K n a 0 =>
          ambientStandardCechTotalDifferential K n a 0 z)
          (legacyTensorAmbientTotalEquiv_zero R K n a x)).trans
            (ambientStandardCechTotalDifferential_zero K n a
              (legacyTensorAmbientRowEquiv R K n a 0 x))
      have hfst :=
        ((legacyTensorAmbientRowEquiv R K n a 1).map_smul ((-1 : K) ^ a)
          (tensorAmbientStandardCechExteriorDerivative R K n a 0 x)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorAmbientRowEquiv_derivative R K n a 0 x))
      have hsnd :=
        (legacyTensorAmbientTotalEquiv_zero R K n (a + 1)
          (tensorAmbientStandardCechDelta R K n a 0 x)).trans
            (legacyTensorAmbientRowEquiv_delta R K n a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : TensorAmbientStandardCechTotalForms R K n a (q + 1 + 1) =>
          legacyTensorAmbientTotalEquiv R K n a (q + 1 + 1) z)
          (tensorAmbientStandardCechTotalDifferential_succ R K n a q x)).trans
            (legacyTensorAmbientTotalEquiv_succ R K n a (q + 1)
              ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1,
                tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
                    (tensorAmbientStandardCechDelta R K n a (q + 1) x.1) +
                  tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : AmbientStandardCechTotalForms K n a (q + 1) =>
          ambientStandardCechTotalDifferential K n a (q + 1) z)
          (legacyTensorAmbientTotalEquiv_succ R K n a q x)).trans
            (ambientStandardCechTotalDifferential_succ K n a q
              (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1,
                legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2))
      have hfst :=
        ((legacyTensorAmbientRowEquiv R K n a (q + 1 + 1)).map_smul ((-1 : K) ^ a)
          (tensorAmbientStandardCechExteriorDerivative R K n a (q + 1) x.1)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorAmbientRowEquiv_derivative R K n a (q + 1) x.1))
      have hhead :=
        (legacyTensorAmbientTotalEquiv_head R K n (a + 1) (q + 1)
          (tensorAmbientStandardCechDelta R K n a (q + 1) x.1)).trans
            (congrArg (fun z : AmbientStandardCechForms K n (a + 1) (q + 1) =>
              ambientStandardCechTotalHead K n (a + 1) (q + 1) z)
              (legacyTensorAmbientRowEquiv_delta R K n a (q + 1) x.1))
      have hsnd :=
        (map_add (legacyTensorAmbientTotalEquiv R K n (a + 1) (q + 1))
          (tensorAmbientStandardCechTotalHead R K n (a + 1) (q + 1)
            (tensorAmbientStandardCechDelta R K n a (q + 1) x.1))
          (tensorAmbientStandardCechTotalDifferential R K n (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : AmbientStandardCechTotalForms K n (a + 1) (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x


theorem legacyTensorComplementTotalEquiv_differential (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a q) :
    legacyTensorComplementTotalEquiv R K n f hf a (q + 1)
      (standardCechTotalDifferential R K n f hf a q x) =
    integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) a q
      (legacyTensorComplementTotalEquiv R K n f hf a q x) := by
  exact Nat.rec
    (motive := fun q => ∀ (a : Nat) (x : StandardCechTotalForms R K n f hf a q),
      legacyTensorComplementTotalEquiv R K n f hf a (q + 1)
        (standardCechTotalDifferential R K n f hf a q x) =
      integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q
        (legacyTensorComplementTotalEquiv R K n f hf a q x))
    (fun a x => by
      have hleft :=
        (congrArg (fun z : StandardCechTotalForms R K n f hf a 1 =>
          legacyTensorComplementTotalEquiv R K n f hf a 1 z)
          (standardCechTotalDifferential_zero R K n f hf a x)).trans
            (legacyTensorComplementTotalEquiv_succ R K n f hf a 0
              ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a 0 x,
                standardCechDelta R K n f hf a 0 x))
      have hright :=
        (congrArg (fun z : IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) a 0 =>
          integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) a 0 z)
          (legacyTensorComplementTotalEquiv_zero R K n f hf a x)).trans
            (integralStandardCechTotalDifferential_zero K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) a
              (legacyTensorComplementRowEquiv R K n f hf a 0 x))
      have hfst :=
        ((legacyTensorComplementRowEquiv R K n f hf a 1).map_smul ((-1 : K) ^ a)
          (standardCechExteriorDerivative R K n f hf a 0 x)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorComplementRowEquiv_derivative R K n f hf a 0 x))
      have hsnd :=
        (legacyTensorComplementTotalEquiv_zero R K n f hf (a + 1)
          (standardCechDelta R K n f hf a 0 x)).trans
            (legacyTensorComplementRowEquiv_delta R K n f hf a 0 x)
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm))
    (fun q ih a x => by
      have hleft :=
        (congrArg (fun z : StandardCechTotalForms R K n f hf a (q + 1 + 1) =>
          legacyTensorComplementTotalEquiv R K n f hf a (q + 1 + 1) z)
          (standardCechTotalDifferential_succ R K n f hf a q x)).trans
            (legacyTensorComplementTotalEquiv_succ R K n f hf a (q + 1)
              ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a (q + 1) x.1,
                standardCechTotalHead R K n f hf (a + 1) (q + 1)
                    (standardCechDelta R K n f hf a (q + 1) x.1) +
                  standardCechTotalDifferential R K n f hf (a + 1) q x.2))
      have hright :=
        (congrArg (fun z : IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) a (q + 1) =>
          integralStandardCechTotalDifferential K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) a (q + 1) z)
          (legacyTensorComplementTotalEquiv_succ R K n f hf a q x)).trans
            (integralStandardCechTotalDifferential_succ K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) a q
              (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x.1,
                legacyTensorComplementTotalEquiv R K n f hf (a + 1) q x.2))
      have hfst :=
        ((legacyTensorComplementRowEquiv R K n f hf a (q + 1 + 1)).map_smul ((-1 : K) ^ a)
          (standardCechExteriorDerivative R K n f hf a (q + 1) x.1)).trans
            (congrArg (fun z => (-1 : K) ^ a • z)
              (legacyTensorComplementRowEquiv_derivative R K n f hf a (q + 1) x.1))
      have hhead :=
        (legacyTensorComplementTotalEquiv_head R K n f hf (a + 1) (q + 1)
          (standardCechDelta R K n f hf a (q + 1) x.1)).trans
            (congrArg (fun z : IntegralStandardCechForms K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) (a + 1) (q + 1) =>
              integralStandardCechTotalHead K n (MvPolynomial.map (algebraMap R K) f)
              (hf.map (algebraMap R K)) (a + 1) (q + 1) z)
              (legacyTensorComplementRowEquiv_delta R K n f hf a (q + 1) x.1))
      have hsnd :=
        (map_add (legacyTensorComplementTotalEquiv R K n f hf (a + 1) (q + 1))
          (standardCechTotalHead R K n f hf (a + 1) (q + 1)
            (standardCechDelta R K n f hf a (q + 1) x.1))
          (standardCechTotalDifferential R K n f hf (a + 1) q x.2)).trans
            (congrArg₂ (fun u v : IntegralStandardCechTotalForms K n
              (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) (a + 1)
              (q + 1) => u + v)
              hhead (ih (a + 1) x.2))
      exact hleft.trans ((Prod.ext hfst hsnd).trans hright.symm)) q a x


end LegacyRestrictionLaws

section LegacyChainIsomorphisms

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def legacyTensorAmbientRowIso (q : Nat) :
    tensorAmbientStandardCechComplex R K n q ≅ ambientStandardCechComplex K n q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (legacyTensorAmbientRowEquiv R K n a q).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [tensorAmbientStandardCechComplex_d, ambientStandardCechComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorAmbientRowEquiv_delta R K n a q x).symm)

def legacyTensorComplementRowIso (q : Nat) :
    standardCechComplex R K n f hf q ≅
      integralStandardCechComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a => (legacyTensorComplementRowEquiv R K n f hf a q).toModuleIso)
    (by
      intro a b h
      obtain rfl : a + 1 = b := h
      rw [standardCechComplex_d, integralStandardCechComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorComplementRowEquiv_delta R K n f hf a q x).symm)

def legacyTensorAmbientTotalIso (a : Nat) :
    tensorAmbientStandardCechTotalComplex R K n a ≅ ambientStandardCechTotalComplex K n a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (legacyTensorAmbientTotalEquiv R K n a m).toModuleIso)
    (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [tensorAmbientStandardCechTotalComplex_d, ambientStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorAmbientTotalEquiv_differential R K n a i x).symm)

def legacyTensorComplementTotalIso (a : Nat) :
    standardCechTotalComplex R K n f hf a ≅
      integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (legacyTensorComplementTotalEquiv R K n f hf a m).toModuleIso)
    (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [standardCechTotalComplex_d, integralStandardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (legacyTensorComplementTotalEquiv_differential R K n f hf a i x).symm)

@[simp]
theorem legacyTensorAmbientTotalIso_hom_f (a m : Nat) :
    (legacyTensorAmbientTotalIso R K n a).hom.f m =
      ModuleCat.ofHom (legacyTensorAmbientTotalEquiv R K n a m).toLinearMap := rfl

@[simp]
theorem legacyTensorComplementTotalIso_hom_f (a m : Nat) :
    (legacyTensorComplementTotalIso R K n f hf a).hom.f m =
      ModuleCat.ofHom (legacyTensorComplementTotalEquiv R K n f hf a m).toLinearMap := rfl

@[simp]
theorem legacyTensorAmbientTotalIso_inv_f (a m : Nat) :
    (legacyTensorAmbientTotalIso R K n a).inv.f m =
      ModuleCat.ofHom (legacyTensorAmbientTotalEquiv R K n a m).symm.toLinearMap := rfl

@[simp]
theorem legacyTensorComplementTotalIso_inv_f (a m : Nat) :
    (legacyTensorComplementTotalIso R K n f hf a).inv.f m =
      ModuleCat.ofHom (legacyTensorComplementTotalEquiv R K n f hf a m).symm.toLinearMap := rfl

theorem legacyTensorComparison_chain_square :
    tensorAmbientComplementMap R K n f hf 0 ≫
      (legacyTensorComplementTotalIso R K n f hf 0).hom =
    (legacyTensorAmbientTotalIso R K n 0).hom ≫
      ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact legacyTensorTotalEquiv_toComplement R K n f hf 0 m x

def PsiP (m : Nat) :
    (tensorAmbientStandardCechTotalComplex R K n 0).homology m ≅ HdR (toBase K n) m :=
  HomologicalComplex.homologyMapIso (legacyTensorAmbientTotalIso R K n 0) m ≪≫
    projectiveDeRhamComparison K n m

def PsiU (hd : 0 < d) (m : Nat) :
    (standardCechTotalComplex R K n f hf 0).homology m ≅
      HdR (complementToBase K n (MvPolynomial.map (algebraMap R K) f)) m :=
  HomologicalComplex.homologyMapIso (legacyTensorComplementTotalIso R K n f hf 0) m ≪≫
    complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m

theorem PsiP_hom (m : Nat) :
    (PsiP R K n m).hom =
      HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m ≫
        (projectiveDeRhamComparison K n m).hom := rfl

theorem PsiU_hom (hd : 0 < d) (m : Nat) :
    (PsiU R K n f hf hd m).hom =
      HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m ≫
        (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) hd m).hom := rfl

theorem legacyTensorComparison_square (hd : 0 < d) (m : Nat) :
    HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m ≫
      (PsiU R K n f hf hd m).hom =
    (PsiP R K n m).hom ≫
      ModuleCat.ofHom (deRhamPullback
        (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m) := by
  have hc :
      HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m ≫
        HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m =
      HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m ≫
        HomologicalComplex.homologyMap
          (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K))) m :=
    (HomologicalComplex.homologyMap_comp
      (tensorAmbientComplementMap R K n f hf 0)
      (legacyTensorComplementTotalIso R K n f hf 0).hom m).symm.trans
      ((congrArg (fun F => HomologicalComplex.homologyMap F m)
        (legacyTensorComparison_chain_square R K n f hf)).trans
        (HomologicalComplex.homologyMap_comp
          (legacyTensorAmbientTotalIso R K n 0).hom
          (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K))) m))
  exact comparisonSquare_paste_factors
    (C := ModuleCat K)
    (A := (tensorAmbientStandardCechTotalComplex R K n 0).homology m)
    (B := (standardCechTotalComplex R K n f hf 0).homology m)
    (C₀ := (ambientStandardCechTotalComplex K n 0).homology m)
    (D := (integralStandardCechTotalComplex K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) 0).homology m)
    (E := HdR (toBase K n) m)
    (F := HdR (complementToBase K n (MvPolynomial.map (algebraMap R K) f)) m)
    (HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf 0) m)
    (HomologicalComplex.homologyMap (legacyTensorComplementTotalIso R K n f hf 0).hom m)
    (HomologicalComplex.homologyMap (legacyTensorAmbientTotalIso R K n 0).hom m)
    (HomologicalComplex.homologyMap
      (ambientComplementMap K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K))) m)
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
    (projectiveDeRhamComparison K n m).hom
    (ModuleCat.ofHom (deRhamPullback
      (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m))
    (PsiU R K n f hf hd m).hom (PsiP R K n m).hom
    (PsiU_hom R K n f hf hd m) (PsiP_hom R K n m)
    hc (ambientComplementMap_homology K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m)


theorem PsiP_homologyπ (m : Nat)
    (z : (tensorAmbientStandardCechTotalComplex R K n 0).cycles m) :
    (PsiP R K n m).hom
      ((tensorAmbientStandardCechTotalComplex R K n 0).homologyπ m z) =
    (projectiveDeRhamComparison K n m).hom
      ((ambientStandardCechTotalComplex K n 0).homologyπ m
        (HomologicalComplex.cyclesMap (legacyTensorAmbientTotalIso R K n 0).hom m z)) := by
  rw [PsiP_hom]
  exact congrArg (projectiveDeRhamComparison K n m).hom
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (legacyTensorAmbientTotalIso R K n 0).hom m) z)

theorem PsiU_homologyπ (hd : 0 < d) (m : Nat)
    (z : (standardCechTotalComplex R K n f hf 0).cycles m) :
    (PsiU R K n f hf hd m).hom
      ((standardCechTotalComplex R K n f hf 0).homologyπ m z) =
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
      ((integralStandardCechTotalComplex K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) 0).homologyπ m
        (HomologicalComplex.cyclesMap
          (legacyTensorComplementTotalIso R K n f hf 0).hom m z)) := by
  rw [PsiU_hom]
  exact congrArg (complementDeRhamComparison K n
    (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) hd m).hom
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (legacyTensorComplementTotalIso R K n f hf 0).hom m) z)

theorem PsiP_literalCochainClass (m : Nat)
    (x : literalCochainCycles (tensorAmbientStandardCechTotalComplex R K n 0) m) :
    (PsiP R K n m).hom
      (literalCochainClass (tensorAmbientStandardCechTotalComplex R K n 0) m x) =
    (projectiveDeRhamComparison K n m).hom
      (literalCochainClass (ambientStandardCechTotalComplex K n 0) m
        (literalCochainCyclesMap (legacyTensorAmbientTotalIso R K n 0).hom m x)) := by
  rw [PsiP_hom]
  exact congrArg (fun z => (projectiveDeRhamComparison K n m).hom z)
    (literalCochainClass_naturality (legacyTensorAmbientTotalIso R K n 0).hom m x)

theorem PsiU_literalCochainClass (hd : 0 < d) (m : Nat)
    (x : literalCochainCycles (standardCechTotalComplex R K n f hf 0) m) :
    (PsiU R K n f hf hd m).hom
      (literalCochainClass (standardCechTotalComplex R K n f hf 0) m x) =
    (complementDeRhamComparison K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) hd m).hom
      (literalCochainClass (integralStandardCechTotalComplex K n
        (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) 0) m
        (literalCochainCyclesMap (legacyTensorComplementTotalIso R K n f hf 0).hom m x)) := by
  rw [PsiU_hom]
  exact congrArg (fun z => (complementDeRhamComparison K n
    (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) hd m).hom z)
    (literalCochainClass_naturality (legacyTensorComplementTotalIso R K n f hf 0).hom m x)

theorem legacyTensorComparison_square_class (hd : 0 < d) (m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n 0 m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n 0 m x = 0) :
    (PsiU R K n f hf hd m).hom
      (legacyComplementCechClass R K n f hf 0 m
        (tensorAmbientStandardCechTotalToComplement R K n f hf 0 m x)
        (tensorAmbientComplementMap_closed R K n f hf 0 m x hx)) =
    deRhamPullback (complementOpen K n (MvPolynomial.map (algebraMap R K) f)).ι rfl m
      ((PsiP R K n m).hom (tensorAmbientCechClass R K n 0 m x hx)) := by
  have h := ConcreteCategory.congr_hom (legacyTensorComparison_square R K n f hf hd m)
    (tensorAmbientCechClass R K n 0 m x hx)
  change (PsiU R K n f hf hd m).hom
      (tensorAmbientComplementHomologyMap R K n f hf 0 m
        (tensorAmbientCechClass R K n 0 m x hx)) = _ at h
  rw [tensorAmbientComplementHomologyMap_class] at h
  exact h

end LegacyChainIsomorphisms

section PrincipalRefinementCoherence

variable (k A B C E : Type) [CommRing k] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra k E] [Algebra A C] [Algebra B E]
  [IsScalarTower k A C] [IsScalarTower k B E]
  (e : A ≃ₐ[k] B) (t : A) [IsLocalization.Away t C]
  [IsLocalization.Away (e t) E]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def projectivePrincipalRingIso : C ≃ₐ[k] E :=
  IsLocalization.algEquivOfAlgEquiv C E e
    (show (Submonoid.powers t).map e = Submonoid.powers (e t) by
      rw [Submonoid.map_powers])

theorem projectivePrincipalRingIso_regular (a : A) :
    projectivePrincipalRingIso k A B C E e t (algebraMap A C a) =
      algebraMap B E (e a) :=
  IsLocalization.algEquivOfAlgEquiv_eq
    (show (Submonoid.powers t).map e = Submonoid.powers (e t) by
      rw [Submonoid.map_powers]) a

def projectivePrincipalFormsEquiv (q : Nat) : Forms k C q ≃ₗ[k] Forms k E q :=
  projectiveFormsCongr k C E (projectivePrincipalRingIso k A B C E e t) q

theorem projectivePrincipalFormsEquiv_restrict (q : Nat) (x : Forms k A q) :
    projectivePrincipalFormsEquiv k A B C E e t q (formMap k A C q x) =
      formMap k B E q (projectiveFormsCongr k A B e q x) :=
  projectiveFormsCongr_localization k A C B E
    (Submonoid.powers t) (Submonoid.powers (e t)) e
    (projectivePrincipalRingIso k A B C E e t)
    (projectivePrincipalRingIso_regular k A B C E e t) q x

theorem projectivePrincipalFormsEquiv_symm_restrict (q : Nat) (x : Forms k B q) :
    (projectivePrincipalFormsEquiv k A B C E e t q).symm (formMap k B E q x) =
      formMap k A C q ((projectiveFormsCongr k A B e q).symm x) := by
  apply (projectivePrincipalFormsEquiv k A B C E e t q).injective
  rw [LinearEquiv.apply_symm_apply, projectivePrincipalFormsEquiv_restrict,
    LinearEquiv.apply_symm_apply]

theorem projectivePrincipalFormsEquiv_generalDifferential (q : Nat) (x : Forms k C q) :
    projectivePrincipalFormsEquiv k A B C E e t (q + 1)
      (generalExteriorDerivative k C q x) =
    generalExteriorDerivative k E q (projectivePrincipalFormsEquiv k A B C E e t q x) :=
  projectiveFormsCongr_generalDifferential k C E
    (projectivePrincipalRingIso k A B C E e t) q x

theorem projectivePrincipalFormsEquiv_wedge (q r : Nat)
    (x : Forms k C q) (y : Forms k C r) :
    projectivePrincipalFormsEquiv k A B C E e t (q + r)
      (GradedMonoid.GMul.mul (A := fun j => Forms k C j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms k E j)
      (projectivePrincipalFormsEquiv k A B C E e t q x)
      (projectivePrincipalFormsEquiv k A B C E e t r y) :=
  projectiveFormsCongr_wedge k C E (projectivePrincipalRingIso k A B C E e t) q r x y

theorem projectivePrincipalFormsEquiv_unit :
    projectivePrincipalFormsEquiv k A B C E e t 0
      (exteriorPower.ιMulti C 0 (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti E 0 (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit k C E (projectivePrincipalRingIso k A B C E e t)

end PrincipalRefinementCoherence

section LegacyMultiplicativeLaws

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem projectiveTensorChartFormsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms K (TensorStandardIntersectionRing R K n I) q)
    (y : Forms K (TensorStandardIntersectionRing R K n I) r) :
    projectiveTensorChartFormsEquiv R K n I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms K (TensorStandardIntersectionRing R K n I) j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms K (StandardIntersectionRing K n I.val) j)
      (projectiveTensorChartFormsEquiv R K n I q x)
      (projectiveTensorChartFormsEquiv R K n I r y) :=
  projectiveFormsCongr_wedge K _ _ (projectiveIntersectionTensorIso R K n I) q r x y

theorem legacyTensorComplementChartFormsEquiv_wedge (I : StandardIntersectionIndex n)
    (q r : Nat) (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q)
    (y : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) r) :
    legacyTensorComplementChartFormsEquiv R K n f hf I (q + r)
      (GradedMonoid.GMul.mul
        (A := fun j => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) j) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms K
      (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) j)
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x)
      (legacyTensorComplementChartFormsEquiv R K n f hf I r y) :=
  projectiveFormsCongr_wedge K _ _ (legacyComplementIntersectionTensorIso R K n f hf I)
    q r x y

theorem projectiveTensorChartFormsEquiv_unit (I : StandardIntersectionIndex n) :
    projectiveTensorChartFormsEquiv R K n I 0
      (exteriorPower.ιMulti (TensorStandardIntersectionRing R K n I) 0
        (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti (StandardIntersectionRing K n I.val) 0 (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit K _ _ (projectiveIntersectionTensorIso R K n I)

theorem legacyTensorComplementChartFormsEquiv_unit (I : StandardIntersectionIndex n) :
    legacyTensorComplementChartFormsEquiv R K n f hf I 0
      (exteriorPower.ιMulti (TensorStandardComplementIntersectionRing R K n f hf I) 0
        (fun i => Fin.elim0 i)) =
    exteriorPower.ιMulti (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I) 0
      (fun i => Fin.elim0 i) :=
  projectiveFormsCongr_unit K _ _ (legacyComplementIntersectionTensorIso R K n f hf I)

end LegacyMultiplicativeLaws

section LegacyPrincipalChartRefinement

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def legacyTensorAmbientPrincipalFormsEquiv (I : StandardIntersectionIndex n)
    (t : TensorStandardIntersectionRing R K n I) (q : Nat) :
    Forms K (Localization.Away t) q ≃ₗ[K]
      Forms K (Localization.Away (projectiveIntersectionTensorIso R K n I t)) q :=
  projectivePrincipalFormsEquiv K _ _ _ _ (projectiveIntersectionTensorIso R K n I) t q

def legacyTensorComplementPrincipalFormsEquiv (I : StandardIntersectionIndex n)
    (t : TensorStandardComplementIntersectionRing R K n f hf I) (q : Nat) :
    Forms K (Localization.Away t) q ≃ₗ[K]
      Forms K (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t)) q :=
  projectivePrincipalFormsEquiv K _ _ _ _
    (legacyComplementIntersectionTensorIso R K n f hf I) t q

theorem legacyTensorAmbientPrincipalFormsEquiv_restrict (I : StandardIntersectionIndex n)
    (t : TensorStandardIntersectionRing R K n I) (q : Nat)
    (x : Forms K (TensorStandardIntersectionRing R K n I) q) :
    legacyTensorAmbientPrincipalFormsEquiv R K n I t q
      (formMap K (TensorStandardIntersectionRing R K n I) (Localization.Away t) q x) =
    formMap K (StandardIntersectionRing K n I.val)
      (Localization.Away (projectiveIntersectionTensorIso R K n I t)) q
      (projectiveTensorChartFormsEquiv R K n I q x) :=
  projectivePrincipalFormsEquiv_restrict K _ _ _ _
    (projectiveIntersectionTensorIso R K n I) t q x

theorem legacyTensorComplementPrincipalFormsEquiv_restrict (I : StandardIntersectionIndex n)
    (t : TensorStandardComplementIntersectionRing R K n f hf I) (q : Nat)
    (x : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementPrincipalFormsEquiv R K n f hf I t q
      (formMap K (TensorStandardComplementIntersectionRing R K n f hf I)
        (Localization.Away t) q x) =
    formMap K (StandardComplementIntersectionRing K n
      (MvPolynomial.map (algebraMap R K) f) (hf.map (algebraMap R K)) I)
      (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t)) q
      (legacyTensorComplementChartFormsEquiv R K n f hf I q x) :=
by
  have h := projectivePrincipalFormsEquiv_restrict K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (Localization.Away t)
    (Localization.Away (legacyComplementIntersectionTensorIso R K n f hf I t))
    (legacyComplementIntersectionTensorIso R K n f hf I) t q x
  set_option maxRecDepth 2000 in
    exact h

end LegacyPrincipalChartRefinement

end Projective.GeometricCohomology
