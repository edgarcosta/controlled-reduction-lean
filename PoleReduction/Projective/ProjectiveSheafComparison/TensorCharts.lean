import PoleReduction.Projective.ProjectiveSheafComparison.ComplementRestriction
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private intersectionEquation_constant
  from PoleReduction.Projective.ProjectiveSheafComparison.ComplementForms

open scoped ZeroObject
open MvPolynomial

set_option backward.isDefEq.respectTransparency true








noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms
open KaehlerDifferential

namespace Projective.GeometricCohomology

section FormCongruence

variable (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower


theorem projectiveFormMapOfHom_comp (phi : A →ₐ[R] B) (psi : B →ₐ[R] C) (q : Nat) :
    (formMapOfHom R B C psi q).comp (formMapOfHom R A B phi q) =
      formMapOfHom R A C (psi.comp phi) q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [LinearMap.comp_apply, formMapOfHom_smul,
    formMapOfHom_exact_wedge, AlgHom.comp_apply]


theorem projectiveFormMapOfHom_id (q : Nat) :
    formMapOfHom R A A (AlgHom.id R A) q = LinearMap.id := by
  apply forms_linearMap_ext_general R A q
  intro a t
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge,
    AlgHom.id_apply, LinearMap.id_apply]



def projectiveFormsCongr (e : A ≃ₐ[R] B) (q : Nat) : Forms R A q ≃ₗ[R] Forms R B q where
  toFun := formMapOfHom R A B e.toAlgHom q
  invFun := formMapOfHom R B A e.symm.toAlgHom q
  left_inv w := by
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by
      ext a
      exact e.symm_apply_apply a
    have h := projectiveFormMapOfHom_comp R A B A e.toAlgHom e.symm.toAlgHom q
    rw [he, projectiveFormMapOfHom_id] at h
    exact LinearMap.congr_fun h w
  right_inv w := by
    have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by
      ext b
      exact e.apply_symm_apply b
    have h := projectiveFormMapOfHom_comp R B A B e.symm.toAlgHom e.toAlgHom q
    rw [he, projectiveFormMapOfHom_id] at h
    exact LinearMap.congr_fun h w
  map_add' := (formMapOfHom R A B e.toAlgHom q).map_add
  map_smul' := (formMapOfHom R A B e.toAlgHom q).map_smul

theorem projectiveFormsCongr_apply (e : A ≃ₐ[R] B) (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R A B e q w = formMapOfHom R A B e.toAlgHom q w := rfl

theorem projectiveFormsCongr_symm_apply (e : A ≃ₐ[R] B) (q : Nat) (w : Forms R B q) :
    (projectiveFormsCongr R A B e q).symm w =
      formMapOfHom R B A e.symm.toAlgHom q w := rfl


theorem projectiveFormsCongr_generator (e : A ≃ₐ[R] B) (q : Nat)
    (a : A) (t : Fin q → A) :
    projectiveFormsCongr R A B e q
      (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
        e a • exteriorPower.ιMulti B q (fun i => D R B (e (t i))) := by
  change formMapOfHom R A B e.toAlgHom q _ = _
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl


theorem projectiveFormsCongr_symm_generator (e : A ≃ₐ[R] B) (q : Nat)
    (b : B) (t : Fin q → B) :
    (projectiveFormsCongr R A B e q).symm
      (b • exteriorPower.ιMulti B q (fun i => D R B (t i))) =
        e.symm b • exteriorPower.ιMulti A q (fun i => D R A (e.symm (t i))) := by
  change formMapOfHom R B A e.symm.toAlgHom q _ = _
  simp only [formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl

end FormCongruence

section HomogeneousScalarAction

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (G : Nat -> Submodule R A) [GradedAlgebra G] (M : Submonoid A)
variable (c : R →+* G 0) (hc : ∀ r, (c r : A) = algebraMap R A r)

include hc in
theorem homogeneousLocalization_coefficient_smul (r : R) (z : HomogeneousLocalization G M) :
    r • z = HomogeneousLocalization.fromZeroRingHom G M (c r) * z := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_smul, HomogeneousLocalization.val_mul]
  change r • z.val = (Localization.mk (c r : A) 1) * z.val
  rw [hc r, Localization.mk_algebraMap, Algebra.smul_def]

end HomogeneousScalarAction

section ActualTensorChart

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


theorem projectiveIntersectionCoefficientMap_algebraMap
    (I : StandardIntersectionIndex n) (r : R) :
    projectiveIntersectionCoefficientMap R n (algebraMap R S) I
      (algebraMap R (StandardIntersectionRing R n I.val) r) =
        algebraMap S (StandardIntersectionRing S n I.val) (algebraMap R S r) := by
  rw [← intersectionEquation_constant R n I r,
    projectiveIntersectionCoefficientMap_equation]
  simpa only [MvPolynomial.map_C] using
    intersectionEquation_constant S n I (algebraMap R S r)


theorem projectiveIntersectionTensorIso_tmul (I : StandardIntersectionIndex n)
    (s : S) (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionTensorIso R S n I (s ⊗ₜ[R] a) =
      s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a := by
  calc
    projectiveIntersectionTensorIso R S n I (s ⊗ₜ[R] a) =
        projectiveIntersectionTensorIso R S n I
          (algebraMap S (S ⊗[R] StandardIntersectionRing R n I.val) s *
            ((1 : S) ⊗ₜ[R] a)) := by
      congr 1
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = algebraMap S (StandardIntersectionRing S n I.val) s *
        projectiveIntersectionCoefficientMap R n (algebraMap R S) I a := by
      rw [map_mul, AlgEquiv.commutes, projectiveIntersectionTensorIso_right]
    _ = _ :=
      (homogeneousLocalization_coefficient_smul S (Coordinates S n) (grading S n)
        (Submonoid.powers (intersectionMonomial S n I.val)) (constants S n)
        (fun _ => rfl) s
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)).symm


theorem projectiveIntersectionTensorIso_symm_coefficient (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    (projectiveIntersectionTensorIso R S n I).symm
      (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        (1 : S) ⊗ₜ[R] a := by
  apply (projectiveIntersectionTensorIso R S n I).injective
  rw [AlgEquiv.apply_symm_apply, projectiveIntersectionTensorIso_right]


theorem projectiveIntersectionTensorIso_symm_smul_coefficient
    (I : StandardIntersectionIndex n) (s : S) (a : StandardIntersectionRing R n I.val) :
    (projectiveIntersectionTensorIso R S n I).symm
      (s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) =
        s ⊗ₜ[R] a := by
  apply (projectiveIntersectionTensorIso R S n I).injective
  rw [AlgEquiv.apply_symm_apply, projectiveIntersectionTensorIso_tmul]


def projectiveTensorChartFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    Forms S (S ⊗[R] StandardIntersectionRing R n I.val) q ≃ₗ[S]
      Forms S (StandardIntersectionRing S n I.val) q :=
  projectiveFormsCongr S _ _ (projectiveIntersectionTensorIso R S n I) q

theorem projectiveTensorChartFormsEquiv_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    projectiveTensorChartFormsEquiv R S n I q
      ((s ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] StandardIntersectionRing R n I.val) q
        (fun i => D S (S ⊗[R] StandardIntersectionRing R n I.val) ((1 : S) ⊗ₜ[R] t i))) =
      (s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i))) := by
  rw [projectiveTensorChartFormsEquiv, projectiveFormsCongr_generator,
    projectiveIntersectionTensorIso_tmul]
  simp only [projectiveIntersectionTensorIso_right]

theorem projectiveTensorChartFormsEquiv_symm_generator (I : StandardIntersectionIndex n)
    (q : Nat) (s : S) (a : StandardIntersectionRing R n I.val)
    (t : Fin q → StandardIntersectionRing R n I.val) :
    (projectiveTensorChartFormsEquiv R S n I q).symm
      ((s • projectiveIntersectionCoefficientMap R n (algebraMap R S) I a) •
        exteriorPower.ιMulti (StandardIntersectionRing S n I.val) q
          (fun i => D S (StandardIntersectionRing S n I.val)
            (projectiveIntersectionCoefficientMap R n (algebraMap R S) I (t i)))) =
      (s ⊗ₜ[R] a) • exteriorPower.ιMulti (S ⊗[R] StandardIntersectionRing R n I.val) q
        (fun i => D S (S ⊗[R] StandardIntersectionRing R n I.val) ((1 : S) ⊗ₜ[R] t i)) := by
  apply (projectiveTensorChartFormsEquiv R S n I q).injective
  rw [LinearEquiv.apply_symm_apply, projectiveTensorChartFormsEquiv_generator]

end ActualTensorChart

end Projective.GeometricCohomology







noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology



theorem projectiveRingHom_ext_of_specMap {A B : Type} [CommRing A] [CommRing B]
    (F G : A →+* B)
    (h : Spec.map (CommRingCat.ofHom F) = Spec.map (CommRingCat.ofHom G)) : F = G := by
  apply RingHom.ext
  intro a
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).injective
  calc
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv (F a) =
        (Spec.map (CommRingCat.ofHom F)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom F)) a
    _ = (Spec.map (CommRingCat.ofHom G)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by rw [h]
    _ = (Scheme.ΓSpecIso (CommRingCat.of B)).inv (G a) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom G)) a).symm

section CoefficientRestriction

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] (n : Nat) (c : R →+* S)


@[reassoc]
theorem projectiveAffineInclusion_coefficientRingHom (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n c I)) ≫
        projectiveAffineInclusion R n I =
      projectiveAffineInclusion S n I ≫ projectiveCoefficientMap R n c := by
  simp only [projectiveAffineInclusion, projectiveIntersectionIso_inv_ι]
  exact (projectiveIntersectionCoefficientMap_awayι R n c I).symm


theorem projectiveIntersectionCoefficientMap_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveIntersectionCoefficientMap R n c J).comp
        (standardIntersectionMap R n hIJ).toRingHom =
      (standardIntersectionMap S n hIJ).toRingHom.comp
        (projectiveIntersectionCoefficientMap R n c I) := by
  apply projectiveRingHom_ext_of_specMap
  simp only [CommRingCat.ofHom_comp, Spec.map_comp]
  apply (cancel_mono (projectiveAffineInclusion R n I)).1
  simp only [Category.assoc, projectiveAffineInclusion_restrict,
    projectiveAffineInclusion_coefficientRingHom]
  rw [← Category.assoc, projectiveAffineInclusion_restrict]

theorem projectiveIntersectionCoefficientMap_restrict_apply
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (a : StandardIntersectionRing R n I.val) :
    projectiveIntersectionCoefficientMap R n c J (standardIntersectionMap R n hIJ a) =
      standardIntersectionMap S n hIJ (projectiveIntersectionCoefficientMap R n c I a) :=
  RingHom.congr_fun (projectiveIntersectionCoefficientMap_restrict R S n c hIJ) a



theorem projectiveComplementIntersectionCoefficientMap_restrict
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (projectiveComplementIntersectionCoefficientMap R n c f hf J).comp
        (standardComplementIntersectionMap R n f hf hIJ).toRingHom =
      (standardComplementIntersectionMap S n (MvPolynomial.map c f) (hf.map c) hIJ).toRingHom.comp
        (projectiveComplementIntersectionCoefficientMap R n c f hf I) := by
  apply projectiveRingHom_ext_of_specMap
  simp only [CommRingCat.ofHom_comp, Spec.map_comp]
  apply (cancel_mono (projectiveComplementIntersectionι R n f hf I)).1
  simp only [Category.assoc, standardComplementIntersectionMap_ι,
    ← projectiveComplementIntersectionCoefficientMap_ι]
  rw [← Category.assoc, standardComplementIntersectionMap_ι]

theorem projectiveComplementIntersectionCoefficientMap_restrict_apply
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (a : StandardComplementIntersectionRing R n f hf I) :
    projectiveComplementIntersectionCoefficientMap R n c f hf J
        (standardComplementIntersectionMap R n f hf hIJ a) =
      standardComplementIntersectionMap S n (MvPolynomial.map c f) (hf.map c) hIJ
        (projectiveComplementIntersectionCoefficientMap R n c f hf I a) :=
  RingHom.congr_fun
    (projectiveComplementIntersectionCoefficientMap_restrict R S n c f hf hIJ) a

end CoefficientRestriction

end Projective.GeometricCohomology






noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

section GeneralDerivativeGenerators

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]



theorem projectiveGeneralDerivative_generator (q : Nat) (a : A) (t : Fin q → A) :
    generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))) =
      exteriorPower.ιMulti A (q + 1)
        (fun i => KaehlerDifferential.D R A ((Fin.cons a t : Fin (q + 1) → A) i)) := by
  let p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A))
  let e (r : Nat) := omegaChartSections p (𝟙 (Spec (CommRingCat.of A)))
    (Category.id_comp p) r
  let w : Forms R A q :=
    a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))
  let dw : Forms R A (q + 1) :=
    exteriorPower.ιMulti A (q + 1)
      (fun i => KaehlerDifferential.D R A ((Fin.cons a t : Fin (q + 1) → A) i))
  have hd := ConcreteCategory.congr_hom
    (omegaDifferential_affine_map p (𝟙 (Spec (CommRingCat.of A)))
      (Category.id_comp p) q) ((e q).symm w)
  change e (q + 1)
      ((omegaDifferential p q).hom.app
        (op (Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))))) ((e q).symm w)) =
    generalExteriorDerivative R A q (e q ((e q).symm w)) at hd
  have hg := omegaDifferential_affine_generator p
    (𝟙 (Spec (CommRingCat.of A))) (Category.id_comp p) q a t
  change (omegaDifferential p q).hom.app
    (op (Scheme.Hom.opensRange (𝟙 (Spec (CommRingCat.of A))))) ((e q).symm w) =
      (e (q + 1)).symm dw at hg
  rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hd
  exact hd.symm

variable (B : Type) [CommRing B] [Algebra R B]



theorem projectiveFormMapOfHom_generalDifferential (φ : A →ₐ[R] B) (q : Nat)
    (w : Forms R A q) :
    formMapOfHom R A B φ (q + 1) (generalExteriorDerivative R A q w) =
      generalExteriorDerivative R B q (formMapOfHom R A B φ q w) := by
  have h : (formMapOfHom R A B φ (q + 1)).comp (generalExteriorDerivative R A q) =
      (generalExteriorDerivative R B q).comp (formMapOfHom R A B φ q) := by
    apply forms_linearMap_ext_general R A q
    intro a t
    change formMapOfHom R A B φ (q + 1)
        (generalExteriorDerivative R A q
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i)))) =
      generalExteriorDerivative R B q
        (formMapOfHom R A B φ q
          (a • exteriorPower.ιMulti A q (fun i => KaehlerDifferential.D R A (t i))))
    rw [projectiveGeneralDerivative_generator, formMapOfHom_exact_wedge,
      formMapOfHom_smul, formMapOfHom_exact_wedge, projectiveGeneralDerivative_generator]
    apply congrArg (exteriorPower.ιMulti B (q + 1))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact LinearMap.congr_fun h w


theorem projectiveFormMapOfHom_generalDifferential_map (φ : A →ₐ[R] B) (q : Nat) :
    (formMapOfHom R A B φ (q + 1)).comp (generalExteriorDerivative R A q) =
      (generalExteriorDerivative R B q).comp (formMapOfHom R A B φ q) := by
  apply LinearMap.ext
  intro w
  exact projectiveFormMapOfHom_generalDifferential R A B φ q w

end GeneralDerivativeGenerators

end Projective.GeometricCohomology











noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section LegacyPrincipalLocalization

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
  Algebra.TensorProduct.rightAlgebra
  LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization



theorem legacyTensorIntersectionEquation (I : StandardIntersectionIndex n) :
    projectiveIntersectionTensorIso R K n I
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I)) =
      standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I := by
  change projectiveIntersectionTensorIso R K n I
    ((1 : K) ⊗ₜ[R] standardIntersectionEquation R n f hf I) = _
  rw [projectiveIntersectionTensorIso_right,
    projectiveIntersectionCoefficientMap_equation]




def legacyComplementIntersectionTensorIso (I : StandardIntersectionIndex n) :
    TensorStandardComplementIntersectionRing R K n f hf I ≃ₐ[K]
      StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I :=
  IsLocalization.algEquivOfAlgEquiv
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (projectiveIntersectionTensorIso R K n I)
    (show (Submonoid.powers
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I))).map
        (projectiveIntersectionTensorIso R K n I) =
      Submonoid.powers
        (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) by
      rw [Submonoid.map_powers, legacyTensorIntersectionEquation])


theorem legacyComplementIntersectionTensorIso_regular (I : StandardIntersectionIndex n)
    (a : TensorStandardIntersectionRing R K n I) :
    legacyComplementIntersectionTensorIso R K n f hf I
        (algebraMap (TensorStandardIntersectionRing R K n I)
          (TensorStandardComplementIntersectionRing R K n f hf I) a) =
      algebraMap (StandardIntersectionRing K n I.val)
        (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I)
        (projectiveIntersectionTensorIso R K n I a) := by
  exact IsLocalization.algEquivOfAlgEquiv_eq
    (show (Submonoid.powers
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I))).map
        (projectiveIntersectionTensorIso R K n I) =
      Submonoid.powers
        (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) by
      rw [Submonoid.map_powers, legacyTensorIntersectionEquation]) a


theorem legacyComplementIntersectionTensorIso_inv_regular
    (I : StandardIntersectionIndex n) (a : StandardIntersectionRing K n I.val) :
    (legacyComplementIntersectionTensorIso R K n f hf I).symm
        (algebraMap (StandardIntersectionRing K n I.val)
          (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) I) a) =
      algebraMap (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I)
        ((projectiveIntersectionTensorIso R K n I).symm a) := by
  apply (legacyComplementIntersectionTensorIso R K n f hf I).injective
  rw [AlgEquiv.apply_symm_apply, legacyComplementIntersectionTensorIso_regular,
    AlgEquiv.apply_symm_apply]



theorem legacyComplementIntersectionTensorIso_right (I : StandardIntersectionIndex n)
    (a : StandardComplementIntersectionRing R n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf I ((1 : K) ⊗ₜ[R] a) =
      projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a := by
  let F : StandardComplementIntersectionRing R n f hf I →+*
      StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I :=
    (legacyComplementIntersectionTensorIso R K n f hf I).toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        StandardComplementIntersectionRing R n f hf I →ₐ[R]
          TensorStandardComplementIntersectionRing R K n f hf I).toRingHom
  have hF : F =
      projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (standardIntersectionEquation R n f hf I))
    apply RingHom.ext
    intro b
    change legacyComplementIntersectionTensorIso R K n f hf I
      ((1 : K) ⊗ₜ[R] algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) b) = _
    change legacyComplementIntersectionTensorIso R K n f hf I
      (algebraMap (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) ((1 : K) ⊗ₜ[R] b)) = _
    rw [legacyComplementIntersectionTensorIso_regular, projectiveIntersectionTensorIso_right]
    exact (projectiveComplementIntersectionCoefficientMap_map R n
      (algebraMap R K) f hf I b).symm
  exact RingHom.congr_fun hF a


theorem legacyComplementIntersectionTensorIso_tmul (I : StandardIntersectionIndex n)
    (s : K) (a : StandardComplementIntersectionRing R n f hf I) :
    legacyComplementIntersectionTensorIso R K n f hf I (s ⊗ₜ[R] a) =
      s • projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a := by
  calc
    legacyComplementIntersectionTensorIso R K n f hf I (s ⊗ₜ[R] a) =
        legacyComplementIntersectionTensorIso R K n f hf I (s • ((1 : K) ⊗ₜ[R] a)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = s • legacyComplementIntersectionTensorIso R K n f hf I ((1 : K) ⊗ₜ[R] a) :=
      (legacyComplementIntersectionTensorIso R K n f hf I).toLinearEquiv.map_smul s _
    _ = _ := by rw [legacyComplementIntersectionTensorIso_right]


theorem legacyComplementIntersectionTensorIso_symm_smul_coefficient
    (I : StandardIntersectionIndex n) (s : K)
    (a : StandardComplementIntersectionRing R n f hf I) :
    (legacyComplementIntersectionTensorIso R K n f hf I).symm
      (s • projectiveComplementIntersectionCoefficientMap R n (algebraMap R K) f hf I a) =
        s ⊗ₜ[R] a := by
  apply (legacyComplementIntersectionTensorIso R K n f hf I).injective
  rw [AlgEquiv.apply_symm_apply, legacyComplementIntersectionTensorIso_tmul]

end LegacyPrincipalLocalization

section LiteralCochainClasses

variable {k : Type} [CommRing k]


abbrev literalCochainCycles (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :=
  LinearMap.ker (C.d m (m + 1)).hom


def literalCochainCyclesLift (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    ModuleCat.of k (literalCochainCycles C m) ⟶ C.cycles m :=
  C.liftCycles (ModuleCat.ofHom (literalCochainCycles C m).subtype) (m + 1)
    (by simp) (by
      apply ModuleCat.hom_ext
      ext x
      exact x.property)

@[reassoc (attr := simp)]
theorem literalCochainCyclesLift_i (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    literalCochainCyclesLift C m ≫ C.iCycles m =
      ModuleCat.ofHom (literalCochainCycles C m).subtype := by
  simp [literalCochainCyclesLift]


def literalCochainClass (C : CochainComplex (ModuleCat k) Nat) (m : Nat)
    (x : literalCochainCycles C m) : C.homology m :=
  C.homologyπ m (literalCochainCyclesLift C m x)


def literalCochainCyclesMap {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) : literalCochainCycles C m →ₗ[k] literalCochainCycles D m :=
  ((F.f m).hom.comp (literalCochainCycles C m).subtype).codRestrict
    (literalCochainCycles D m) (by
      intro x
      have h := ConcreteCategory.congr_hom (F.comm m (m + 1)) x.val
      change D.d m (m + 1) (F.f m x.val) = F.f (m + 1) (C.d m (m + 1) x.val) at h
      rw [x.property, map_zero] at h
      exact h)

@[simp]
theorem literalCochainCyclesMap_val {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) (x : literalCochainCycles C m) :
    (literalCochainCyclesMap F m x).val = F.f m x.val := rfl

@[reassoc]
theorem literalCochainCyclesLift_naturality {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) :
    literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m =
      ModuleCat.ofHom (literalCochainCyclesMap F m) ≫ literalCochainCyclesLift D m := by
  apply (cancel_mono (D.iCycles m)).1
  simp [Category.assoc, literalCochainCyclesMap] <;> rfl


theorem literalCochainClass_naturality {C D : CochainComplex (ModuleCat k) Nat}
    (F : C ⟶ D) (m : Nat) (x : literalCochainCycles C m) :
    HomologicalComplex.homologyMap F m (literalCochainClass C m x) =
      literalCochainClass D m (literalCochainCyclesMap F m x) := by
  have h : literalCochainCyclesLift C m ≫ C.homologyπ m ≫
      HomologicalComplex.homologyMap F m =
      ModuleCat.ofHom (literalCochainCyclesMap F m) ≫
        literalCochainCyclesLift D m ≫ D.homologyπ m := by
    calc
      literalCochainCyclesLift C m ≫ C.homologyπ m ≫
          HomologicalComplex.homologyMap F m =
          literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m ≫
            D.homologyπ m := by rw [HomologicalComplex.homologyπ_naturality]
      _ = (literalCochainCyclesLift C m ≫ HomologicalComplex.cyclesMap F m) ≫
            D.homologyπ m := (Category.assoc _ _ _).symm
      _ = (ModuleCat.ofHom (literalCochainCyclesMap F m) ≫
            literalCochainCyclesLift D m) ≫ D.homologyπ m := by
              rw [literalCochainCyclesLift_naturality]
      _ = _ := Category.assoc _ _ _
  exact ConcreteCategory.congr_hom h x

end LiteralCochainClasses

section LegacyChainMap

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)


def tensorAmbientComplementMap (a : Nat) :
    tensorAmbientStandardCechTotalComplex R K n a ⟶
      standardCechTotalComplex R K n f hf a :=
  CochainComplex.ofHom
    (fun m => ModuleCat.ofHom
      (tensorAmbientStandardCechTotalToComplement R K n f hf a m))
    (fun m => by
      rw [tensorAmbientStandardCechTotalComplex_d, standardCechTotalComplex_d]
      apply ModuleCat.hom_ext
      ext x
      exact (tensorAmbientStandardCechTotalToComplement_differential R K n f hf a m x).symm)

@[simp]
theorem tensorAmbientComplementMap_f (a m : Nat) :
    (tensorAmbientComplementMap R K n f hf a).f m =
      ModuleCat.ofHom (tensorAmbientStandardCechTotalToComplement R K n f hf a m) := rfl


def tensorAmbientComplementHomologyMap (a m : Nat) :
    (tensorAmbientStandardCechTotalComplex R K n a).homology m ⟶
      (standardCechTotalComplex R K n f hf a).homology m :=
  HomologicalComplex.homologyMap (tensorAmbientComplementMap R K n f hf a) m


theorem tensorAmbientComplementMap_closed (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    standardCechTotalDifferential R K n f hf a m
      (tensorAmbientStandardCechTotalToComplement R K n f hf a m x) = 0 := by
  rw [← tensorAmbientStandardCechTotalToComplement_differential, hx, map_zero]


def tensorAmbientComplementCycleMap (a m : Nat) :
    LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m) →ₗ[K]
      LinearMap.ker (standardCechTotalDifferential R K n f hf a m) :=
  ((tensorAmbientStandardCechTotalToComplement R K n f hf a m).comp
    (LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m)).subtype).codRestrict
    (LinearMap.ker (standardCechTotalDifferential R K n f hf a m))
    (fun x => tensorAmbientComplementMap_closed R K n f hf a m x.val x.property)

@[simp]
theorem tensorAmbientComplementCycleMap_val (a m : Nat)
    (x : LinearMap.ker (tensorAmbientStandardCechTotalDifferential R K n a m)) :
    (tensorAmbientComplementCycleMap R K n f hf a m x).val =
      tensorAmbientStandardCechTotalToComplement R K n f hf a m x.val := rfl


theorem tensorAmbientComplementMap_primitive (a m : Nat)
    (y : TensorAmbientStandardCechPrimitiveForms R K n a m) :
    ∃ z : StandardCechPrimitiveForms R K n f hf a m,
      tensorAmbientStandardCechTotalToComplement R K n f hf a m
          (tensorAmbientStandardCechPrimitiveDifferential R K n a m y) =
        standardCechPrimitiveDifferential R K n f hf a m z := by
  cases m with
  | zero =>
      refine ⟨PUnit.unit, ?_⟩
      exact map_zero _
  | succ m =>
      refine ⟨tensorAmbientStandardCechTotalToComplement R K n f hf a m y, ?_⟩
      exact tensorAmbientStandardCechTotalToComplement_differential R K n f hf a m y


def tensorAmbientCechClass (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    (tensorAmbientStandardCechTotalComplex R K n a).homology m :=
  literalCochainClass (tensorAmbientStandardCechTotalComplex R K n a) m
    ⟨x, by
      change (tensorAmbientStandardCechTotalComplex R K n a).d m (m + 1) x = 0
      rw [tensorAmbientStandardCechTotalComplex_d]
      exact hx⟩


def legacyComplementCechClass (a m : Nat)
    (x : StandardCechTotalForms R K n f hf a m)
    (hx : standardCechTotalDifferential R K n f hf a m x = 0) :
    (standardCechTotalComplex R K n f hf a).homology m :=
  literalCochainClass (standardCechTotalComplex R K n f hf a) m
    ⟨x, by
      change (standardCechTotalComplex R K n f hf a).d m (m + 1) x = 0
      rw [standardCechTotalComplex_d]
      exact hx⟩


theorem tensorAmbientComplementHomologyMap_class (a m : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a m)
    (hx : tensorAmbientStandardCechTotalDifferential R K n a m x = 0) :
    tensorAmbientComplementHomologyMap R K n f hf a m
        (tensorAmbientCechClass R K n a m x hx) =
      legacyComplementCechClass R K n f hf a m
        (tensorAmbientStandardCechTotalToComplement R K n f hf a m x)
        (tensorAmbientComplementMap_closed R K n f hf a m x hx) := by
  exact literalCochainClass_naturality (tensorAmbientComplementMap R K n f hf a) m _

end LegacyChainMap

end Projective.GeometricCohomology











noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section FormCongruenceLocalization

variable (R A B C E : Type) [CommRing R] [CommRing A] [CommRing B]
  [CommRing C] [CommRing E] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra R E] [Algebra A B] [Algebra C E]
  [IsScalarTower R A B] [IsScalarTower R C E]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem projectiveFormsCongr_localization
    (T : Submonoid A) (T' : Submonoid C) [IsLocalization T B] [IsLocalization T' E]
    (e : A ≃ₐ[R] C) (e' : B ≃ₐ[R] E)
    (h : ∀ a, e' (algebraMap A B a) = algebraMap C E (e a))
    (q : Nat) (w : Forms R A q) :
    projectiveFormsCongr R B E e' q (formMap R A B q w) =
      formMap R C E q (projectiveFormsCongr R A C e q w) := by
  have hh : e'.toAlgHom.comp (IsScalarTower.toAlgHom R A B) =
      (IsScalarTower.toAlgHom R C E).comp e.toAlgHom := by
    ext a
    exact h a
  have hm :
      (formMapOfHom R B E e'.toAlgHom q).comp
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q) =
      (formMapOfHom R C E (IsScalarTower.toAlgHom R C E) q).comp
        (formMapOfHom R A C e.toAlgHom q) := by
    rw [projectiveFormMapOfHom_comp, projectiveFormMapOfHom_comp, hh]
  rw [localizationFormMapOfHom_eq R A B T q,
    localizationFormMapOfHom_eq R C E T' q] at hm
  exact LinearMap.congr_fun hm w


theorem projectiveFormsCongr_generalDifferential (e : A ≃ₐ[R] C) (q : Nat)
    (w : Forms R A q) :
    projectiveFormsCongr R A C e (q + 1) (generalExteriorDerivative R A q w) =
      generalExteriorDerivative R C q (projectiveFormsCongr R A C e q w) :=
  projectiveFormMapOfHom_generalDifferential R A C e.toAlgHom q w


theorem projectiveFormsCongr_symm_generalDifferential (e : A ≃ₐ[R] C) (q : Nat)
    (w : Forms R C q) :
    (projectiveFormsCongr R A C e (q + 1)).symm (generalExteriorDerivative R C q w) =
      generalExteriorDerivative R A q ((projectiveFormsCongr R A C e q).symm w) :=
  projectiveFormMapOfHom_generalDifferential R C A e.symm.toAlgHom q w

end FormCongruenceLocalization

-- Replace the complete section LegacyFormComponents with this section.

section LegacyFormComponents

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


def legacyTensorComplementChartFormsEquiv (I : StandardIntersectionIndex n) (q : Nat) :
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q ≃ₗ[K]
      Forms K (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) q :=
  projectiveFormsCongr K _ _ (legacyComplementIntersectionTensorIso R K n f hf I) q



theorem projectiveTensorChartFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardIntersectionRing R K n I) q) :
    projectiveTensorChartFormsEquiv R K n I (q + 1)
      (exteriorDerivative K (TensorStandardIntersectionRing R K n I)
        (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)) q w) =
      exteriorDerivative K (StandardIntersectionRing K n I.val)
        (standardIntersectionPolynomial K n I) q
        (projectiveTensorChartFormsEquiv R K n I q w) := by
  exact formMapOfHom_exteriorDerivative K
    (TensorStandardIntersectionRing R K n I) (StandardIntersectionRing K n I.val)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I))
    (standardIntersectionPolynomial K n I)
    (projectiveIntersectionTensorIso R K n I).toAlgHom q w



theorem legacyTensorComplementChartFormsEquiv_derivative (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf I (q + 1)
      (exteriorDerivative K (TensorStandardComplementIntersectionRing R K n f hf I)
        (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
        q w) =
      exteriorDerivative K
        (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I)
        (standardComplementIntersectionPolynomial K n (MvPolynomial.map (algebraMap R K) f)
          (hf.map (algebraMap R K)) I) q
        (legacyTensorComplementChartFormsEquiv R K n f hf I q w) := by
  exact formMapOfHom_exteriorDerivative K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I))
    (standardComplementIntersectionPolynomial K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I)
    (legacyComplementIntersectionTensorIso R K n f hf I).toAlgHom q w


theorem legacyTensorChartFormsEquiv_toComplement (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms K (TensorStandardIntersectionRing R K n I) q) :
    legacyTensorComplementChartFormsEquiv R K n f hf I q
      (formMap K (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I) q w) =
    formMap K (StandardIntersectionRing K n I.val)
      (StandardComplementIntersectionRing K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) I) q
      (projectiveTensorChartFormsEquiv R K n I q w) :=
  projectiveFormsCongr_localization K _ _ _ _
    (Submonoid.powers (algebraMap (StandardIntersectionRing R n I.val)
      (TensorStandardIntersectionRing R K n I) (standardIntersectionEquation R n f hf I)))
    (Submonoid.powers (standardIntersectionEquation K n (MvPolynomial.map (algebraMap R K) f)
      (hf.map (algebraMap R K)) I))
    (projectiveIntersectionTensorIso R K n I)
    (legacyComplementIntersectionTensorIso R K n f hf I)
    (legacyComplementIntersectionTensorIso_regular R K n f hf I) q w


def legacyTensorAmbientRowEquiv (a q : Nat) :
    TensorAmbientStandardCechForms R K n a q ≃ₗ[K] AmbientStandardCechForms K n a q :=
  LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
    projectiveTensorChartFormsEquiv R K n I.val q


def legacyTensorComplementRowEquiv (a q : Nat) :
    StandardCechForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q :=
  LinearEquiv.piCongrRight fun I : StandardCechIndex n a =>
    legacyTensorComplementChartFormsEquiv R K n f hf I.val q

theorem legacyTensorAmbientRowEquiv_apply (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) (I : StandardCechIndex n a) :
    legacyTensorAmbientRowEquiv R K n a q x I =
      projectiveTensorChartFormsEquiv R K n I.val q (x I) := rfl

theorem legacyTensorComplementRowEquiv_apply (a q : Nat)
    (x : StandardCechForms R K n f hf a q) (I : StandardCechIndex n a) :
    legacyTensorComplementRowEquiv R K n f hf a q x I =
      legacyTensorComplementChartFormsEquiv R K n f hf I.val q (x I) := rfl


theorem legacyTensorRowEquiv_toComplement (a q : Nat)
    (x : TensorAmbientStandardCechForms R K n a q) :
    legacyTensorComplementRowEquiv R K n f hf a q
      (tensorAmbientStandardCechToComplement R K n f hf a q x) =
      ambientStandardCechToComplement K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q (legacyTensorAmbientRowEquiv R K n a q x) := by
  funext I
  exact legacyTensorChartFormsEquiv_toComplement R K n f hf I.val q (x I)


def legacyTensorAmbientTotalEquiv (a q : Nat) :
    TensorAmbientStandardCechTotalForms R K n a q ≃ₗ[K]
      AmbientStandardCechTotalForms K n a q :=
  Nat.rec
    (motive := fun q => ∀ a, TensorAmbientStandardCechTotalForms R K n a q ≃ₗ[K]
      AmbientStandardCechTotalForms K n a q)
    (fun a => legacyTensorAmbientRowEquiv R K n a 0)
    (fun q ih a => (legacyTensorAmbientRowEquiv R K n a (q + 1)).prodCongr (ih (a + 1)))
    q a


def legacyTensorComplementTotalEquiv (a q : Nat) :
    StandardCechTotalForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q :=
  Nat.rec
    (motive := fun q => ∀ a, StandardCechTotalForms R K n f hf a q ≃ₗ[K]
      IntegralStandardCechTotalForms K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q)
    (fun a => legacyTensorComplementRowEquiv R K n f hf a 0)
    (fun q ih a =>
      (legacyTensorComplementRowEquiv R K n f hf a (q + 1)).prodCongr (ih (a + 1)))
    q a

theorem legacyTensorAmbientTotalEquiv_zero (a : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a 0) :
    legacyTensorAmbientTotalEquiv R K n a 0 x = legacyTensorAmbientRowEquiv R K n a 0 x := rfl

theorem legacyTensorAmbientTotalEquiv_succ (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a (q + 1)) :
    legacyTensorAmbientTotalEquiv R K n a (q + 1) x =
      (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1,
        legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2) := rfl

theorem legacyTensorComplementTotalEquiv_zero (a : Nat)
    (x : StandardCechTotalForms R K n f hf a 0) :
    legacyTensorComplementTotalEquiv R K n f hf a 0 x =
      legacyTensorComplementRowEquiv R K n f hf a 0 x := rfl

theorem legacyTensorComplementTotalEquiv_succ (a q : Nat)
    (x : StandardCechTotalForms R K n f hf a (q + 1)) :
    legacyTensorComplementTotalEquiv R K n f hf a (q + 1) x =
      (legacyTensorComplementRowEquiv R K n f hf a (q + 1) x.1,
        legacyTensorComplementTotalEquiv R K n f hf (a + 1) q x.2) := rfl



theorem legacyTensorTotalEquiv_toComplement (a q : Nat)
    (x : TensorAmbientStandardCechTotalForms R K n a q) :
    legacyTensorComplementTotalEquiv R K n f hf a q
      (tensorAmbientStandardCechTotalToComplement R K n f hf a q x) =
      ambientStandardCechTotalToComplement K n (MvPolynomial.map (algebraMap R K) f)
        (hf.map (algebraMap R K)) a q (legacyTensorAmbientTotalEquiv R K n a q x) := by
  induction q generalizing a with
  | zero => exact legacyTensorRowEquiv_toComplement R K n f hf a 0 x
  | succ q ih =>
      change
        (legacyTensorComplementRowEquiv R K n f hf a (q + 1)
            (tensorAmbientStandardCechToComplement R K n f hf a (q + 1) x.1),
          legacyTensorComplementTotalEquiv R K n f hf (a + 1) q
            (tensorAmbientStandardCechTotalToComplement R K n f hf (a + 1) q x.2)) =
        (ambientStandardCechToComplement K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) a (q + 1)
            (legacyTensorAmbientRowEquiv R K n a (q + 1) x.1),
          ambientStandardCechTotalToComplement K n (MvPolynomial.map (algebraMap R K) f)
            (hf.map (algebraMap R K)) (a + 1) q
            (legacyTensorAmbientTotalEquiv R K n (a + 1) q x.2))
      exact Prod.ext (legacyTensorRowEquiv_toComplement R K n f hf a (q + 1) x.1)
        (ih (a + 1) x.2)

end LegacyFormComponents

end Projective.GeometricCohomology
