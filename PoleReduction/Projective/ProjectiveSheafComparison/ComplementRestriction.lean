import PoleReduction.Projective.ProjectiveSheafComparison.ComplementForms
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private projectiveAffineAppTop projectiveChartRingIsoInv affineChartInverseRestriction
  projectiveTotalTermMap projectiveTotalForward projectiveTotalForward_zero
  projectiveTotalForward_succ projectiveTotalTermMap_apply
  from PoleReduction.Projective.ProjectiveSheafComparison.ProjectiveForms
open private complementTotalTermMap complementTotalForward complementTotalForward_zero
  complementTotalForward_succ complementTotalTermMap_apply openFormsIso openForms_factor
  from PoleReduction.Projective.ProjectiveSheafComparison.ComplementForms

open scoped ZeroObject TensorProduct
open MvPolynomial

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective Projective.Hypersurface Projective.DifferentialForms

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

private theorem functionSquare_forward
    {M N P Q : Sort*}
    (e : M → N) (ei : N → M) (e' : P → Q) (ei' : Q → P)
    (f : M → P) (g : N → Q)
    (he : ∀ x, ei (e x) = x) (he' : ∀ y, e' (ei' y) = y)
    (h : ∀ y, f (ei y) = ei' (g y)) (x : M) :
    e' (f x) = g (e x) :=
  (congrArg (fun z => e' (f z)) (he x).symm).trans
    ((congrArg e' (h (e x))).trans (he' (g (e x))))

private theorem functionSquare_inverse
    {M N P Q : Sort*}
    (e : M → N) (ei : N → M) (e' : P → Q) (ei' : Q → P)
    (f : M → P) (g : N → Q)
    (he : ∀ y, e (ei y) = y) (he' : ∀ x, ei' (e' x) = x)
    (h : ∀ x, e' (f x) = g (e x)) (y : N) :
    f (ei y) = ei' (g y) :=
  (he' (f (ei y))).symm.trans
    ((congrArg ei' (h (ei y))).trans
      (congrArg (fun z => ei' (g z)) (he y)))


/- These helpers keep the proofs below at the level of named maps and equivalences. -/

private theorem linearEquivSquare_forward
    {R : Type*} [Semiring R]
    {M N P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (e : M ≃ₗ[R] N) (e' : P ≃ₗ[R] Q)
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q)
    (h : ∀ y, f (e.symm y) = e'.symm (g y)) (x : M) :
    e' (f x) = g (e x) := by
  apply e'.eq_symm_apply.mp
  exact (congrArg f (e.symm_apply_apply x)).symm.trans (h (e x))

private theorem linearEquivSquare_forward_map
    {R : Type*} [Semiring R]
    {M N P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (e : M ≃ₗ[R] N) (e' : P ≃ₗ[R] Q)
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q)
    (h : f.comp e.symm.toLinearMap = e'.symm.toLinearMap.comp g) :
    e'.toLinearMap.comp f = g.comp e.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h (e x)
  change f (e.symm (e x)) = e'.symm (g (e x)) at hx
  rw [e.symm_apply_apply] at hx
  have hy := congrArg (fun y : P => e' y) hx
  rw [e'.apply_symm_apply] at hy
  exact hy

private theorem linearEquivSquare_transport_inverse
    {R : Type*} [Semiring R]
    {M M' N N' P Q : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (u : M ≃ₗ[R] M') (v : N ≃ₗ[R] N')
    (e : M' ≃ₗ[R] P) (e' : N' ≃ₗ[R] Q)
    (f : M' →ₗ[R] N') (g : P →ₗ[R] Q)
    (h : ∀ y, f (e.symm y) = e'.symm (g y)) (x : P) :
    (v.symm.toLinearMap.comp (f.comp u.toLinearMap)) ((u.trans e).symm x) =
      (v.trans e').symm (g x) := by
  change v.symm (f (u (u.symm (e.symm x)))) = v.symm (e'.symm (g x))
  exact congrArg v.symm
    ((congrArg f (u.apply_symm_apply (e.symm x))).trans (h x))

private theorem comparisonSquare_paste
    {C : Type*} [Category C] {A B C₀ D E F : C}
    (u : A ⟶ B) (b : B ⟶ D) (a : A ⟶ C₀) (v : C₀ ⟶ D)
    (d : D ⟶ F) (c : C₀ ⟶ E) (w : E ⟶ F)
    (h : u ≫ b = a ≫ v) (h' : v ≫ d = c ≫ w) :
    u ≫ (b ≫ d) = (a ≫ c) ≫ w :=
  (Category.assoc u b d).symm.trans
    ((congrArg (fun k => k ≫ d) h).trans
      ((Category.assoc a v d).trans
        ((congrArg (fun k => a ≫ k) h').trans (Category.assoc a c w).symm)))

private theorem comparisonSquare_paste_factors
    {C : Type*} [Category C] {A B C₀ D E F : C}
    (u : A ⟶ B) (b : B ⟶ D) (a : A ⟶ C₀) (v : C₀ ⟶ D)
    (d : D ⟶ F) (c : C₀ ⟶ E) (w : E ⟶ F)
    (jB : B ⟶ F) (jA : A ⟶ E)
    (hb : jB = b ≫ d) (ha : jA = a ≫ c)
    (h : u ≫ b = a ≫ v) (h' : v ≫ d = c ≫ w) :
    u ≫ jB = jA ≫ w :=
  (congrArg (fun k => u ≫ k) hb).trans
    ((comparisonSquare_paste u b a v d c w h h').trans
      (congrArg (fun k => k ≫ w) ha.symm))

section LiteralLocalizationComponent

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem localizationFormMapOfHom_eq (T : Submonoid A) [IsLocalization T B]
    (q : Nat) :
    formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q = formMap R A B q := by
  apply forms_linearMap_ext_general R A q
  intro a t
  rw [formMapOfHom_smul, formMapOfHom_exact_wedge, formMap_smul, formMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  rfl


theorem localizationDeRhamPullbackComplex_inv_sections
    (T : Submonoid A) [IsLocalization T B] (q : Nat) (w : Forms R A q) :
    (((deRhamPullbackComplex
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom
      ((omega_affine_sections R A q).symm w) =
        (omega_affine_sections R B q).symm (formMap R A B q w) := by
  calc
    _ = (omega_affine_sections R B q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      deRhamPullbackComplex_affine (R := R) A B
        (IsScalarTower.toAlgHom R A B) (omega_affine_structure R A B) q w
    _ = _ := congrArg (omega_affine_sections R B q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)


theorem localizationDeRhamPullbackComplex_inv_sections_map
    (T : Submonoid A) [IsLocalization T B] (q : Nat) :
    ((((deRhamPullbackComplex
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom).comp
      (omega_affine_sections R A q).symm.toLinearMap =
        (omega_affine_sections R B q).symm.toLinearMap.comp (formMap R A B q) := by
  ext w
  exact localizationDeRhamPullbackComplex_inv_sections R A B T q w


theorem localizationDeRhamPullbackComplex_sections
    (T : Submonoid A) [IsLocalization T B] (q : Nat)
    (s : SecR (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q) ⊤) :
    omega_affine_sections R B q
      ((((deRhamPullbackComplex
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom s) =
        formMap R A B q (omega_affine_sections R A q s) := by
  exact linearEquivSquare_forward
    (omega_affine_sections R A q) (omega_affine_sections R B q)
    ((((deRhamPullbackComplex
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (omega_affine_structure R A B)).f q).hom.app (op ⊤)).hom)
    (formMap R A B q)
    (localizationDeRhamPullbackComplex_inv_sections R A B T q) s



private theorem localizationChartSections_inverse
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) (w : Forms R A q) :
    (((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op)
      ((omegaChartSections pX i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMap R A B q w) := by
  calc
    _ = (omegaChartSections pX j hj q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      affineChartInverseRestriction R A B pX i j hi hj
        (IsScalarTower.toAlgHom R A B) h q w
    _ = _ := congrArg (omegaChartSections pX j hj q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)

private theorem localizationChartSections_inverse_map
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) :
    ((((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op).hom).comp
        (omegaChartSections pX i hi q).symm.toLinearMap =
      (omegaChartSections pX j hj q).symm.toLinearMap.comp (formMap R A B q) := by
  apply LinearMap.ext
  intro w
  exact localizationChartSections_inverse R A B T pX i j hi hj h q w

private theorem localizationChartSections_forward_map
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) :
    (omegaChartSections pX j hj q).toLinearMap.comp
      (((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ h)).op).hom =
      (formMap R A B q).comp (omegaChartSections pX i hi q).toLinearMap :=
  linearEquivSquare_forward_map
    (omegaChartSections pX i hi q) (omegaChartSections pX j hj q)
    (((baseLinear pX).obj (omega pX q)).obj.map
      (homOfLE (omegaChartRange_le i j _ h)).op).hom
    (formMap R A B q)
    (localizationChartSections_inverse_map R A B T pX i j hi hj h q)

private theorem localizationChartSections_forward
    (T : Submonoid A) [IsLocalization T B] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j)
    (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX j hj q
      ((((baseLinear pX).obj (omega pX q)).obj.map
        (homOfLE (omegaChartRange_le i j _ h)).op) s) =
      formMap R A B q (omegaChartSections pX i hi q s) := by
  have he : (IsScalarTower.toAlgHom R A B).toRingHom = algebraMap A B :=
    IsScalarTower.coe_toAlgHom R A B
  have hφ : Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A B).toRingHom) ≫ i = j := by
    rw [he]
    exact h
  have hn := omegaChartSections_natural R A B pX i j hi hj
    (IsScalarTower.toAlgHom R A B) hφ q s
  have hρ :
      homOfLE (omegaChartRange_le i j
        (Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom R A B).toRingHom)) hφ) =
      homOfLE (omegaChartRange_le i j
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) h) :=
    Subsingleton.elim _ _
  have hres := congrArg (fun t : j.opensRange ⟶ i.opensRange =>
    (((baseLinear pX).obj (omega pX q)).obj.map t.op) s) hρ
  exact (congrArg (fun z : SecR pX (omega pX q) j.opensRange =>
    omegaChartSections pX j hj q z) hres).symm.trans
      (hn.trans (congrArg (fun F : Forms R A q →ₗ[R] Forms R B q =>
        F (omegaChartSections pX i hi q s)) (localizationFormMapOfHom_eq R A B T q)))

end LiteralLocalizationComponent

section ProjectiveLocalizationComponent

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower



theorem ambientComplementChart_localization (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) ≫
      projectiveAffineInclusion R n I =
        projectiveComplementIntersectionι R n f hf I := by
  unfold projectiveAffineInclusion
  rw [projectiveIntersectionIso_inv_ι]
  rfl



theorem ambientComplementChart_open (hd : 0 < d) (I : StandardIntersectionIndex n) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))) ≫
      projectiveAffineInclusion R n I =
        complementAffineInclusion R n f hf hd I ≫ (complementOpen R n f).ι := by
  rw [complementAffineInclusion_ι]
  exact ambientComplementChart_localization R n f hf I



theorem ambientComplementChartRange_le (I : StandardIntersectionIndex n) :
    (projectiveComplementIntersectionι R n f hf I).opensRange ≤
      (projectiveAffineInclusion R n I).opensRange :=
  omegaChartRange_le (projectiveAffineInclusion R n I)
    (projectiveComplementIntersectionι R n f hf I) _
    (ambientComplementChart_localization R n f hf I)



abbrev complementAmbientChartSections (I : StandardIntersectionIndex n) (q : Nat) :=
  omegaChartSections (toBase R n) (projectiveComplementIntersectionι R n f hf I)
    (projectiveComplementIntersectionι_toBase R n f hf I) q


def ambientComplementChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →ₗ[R]
      SecR (toBase R n) (omega (toBase R n) q)
        (projectiveComplementIntersectionι R n f hf I).opensRange :=
  ((((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
    (homOfLE (ambientComplementChartRange_le R n f hf I)).op)).hom


private theorem projectiveChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveChartSections R n I q).symm w =
      (omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) q).symm w := by
  have he : projectiveChartSections R n I q =
      omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) q := by
    delta projectiveChartSections
    exact Eq.refl _
  exact congrArg
    (fun e : SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange ≃ₗ[R]
          Forms R (StandardIntersectionRing R n I.val) q => e.symm w) he

private theorem complementAmbientChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (complementAmbientChartSections R n f hf I q).symm w =
      (omegaChartSections (toBase R n) (projectiveComplementIntersectionι R n f hf I)
        (projectiveComplementIntersectionι_toBase R n f hf I) q).symm w := rfl

private theorem ambientComplementChartSectionMap_apply_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    ambientComplementChartSectionMap R n f hf I q s =
      (((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj.map
        (homOfLE (omegaChartRange_le (projectiveAffineInclusion R n I)
          (projectiveComplementIntersectionι R n f hf I) _
          (ambientComplementChart_localization R n f hf I))).op) s := rfl

theorem ambientComplementChartSections_inv_restrict
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementChartSectionMap R n f hf I q
      ((projectiveChartSections R n I q).symm w) =
        (complementAmbientChartSections R n f hf I q).symm
          (formMap R (StandardIntersectionRing R n I.val)
            (StandardComplementIntersectionRing R n f hf I) q w) := by
  have h₁ := congrArg (fun x => ambientComplementChartSectionMap R n f hf I q x)
    (projectiveChartSections_symm_literal R n I q w)
  have h₂ := ambientComplementChartSectionMap_apply_literal R n f hf I q
    ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q).symm w)
  have h₃ := localizationChartSections_inverse R
    (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
    (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveComplementIntersectionι R n f hf I)
    (projectiveAffineInclusion_toBase R n I)
    (projectiveComplementIntersectionι_toBase R n f hf I)
    (ambientComplementChart_localization R n f hf I) q w
  have h₄ := complementAmbientChartSections_symm_literal R n f hf I q
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q w)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementChartSections_inv_restrict_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (ambientComplementChartSectionMap R n f hf I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap =
      (complementAmbientChartSections R n f hf I q).symm.toLinearMap.comp
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q) := by
  ext w
  exact ambientComplementChartSections_inv_restrict R n f hf I q w

private theorem ambientComplementChartSections_restrict_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (complementAmbientChartSections R n f hf I q).toLinearMap.comp
        (ambientComplementChartSectionMap R n f hf I q) =
      (formMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) q).comp
        (projectiveChartSections R n I q).toLinearMap :=
  linearEquivSquare_forward_map
    (projectiveChartSections R n I q) (complementAmbientChartSections R n f hf I q)
    (ambientComplementChartSectionMap R n f hf I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementChartSections_inv_restrict_map R n f hf I q)

theorem ambientComplementChartSections_restrict
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    complementAmbientChartSections R n f hf I q
      (ambientComplementChartSectionMap R n f hf I q s) =
        formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q
          (projectiveChartSections R n I q s) := by
  exact LinearMap.congr_fun
    (ambientComplementChartSections_restrict_map R n f hf I q) s

end ProjectiveLocalizationComponent

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section CrossSpaceChartComponent

attribute [local instance] projectiveSectionModule deRhamSectionModule

private theorem omegaSection_restrict_generator
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    (U W : X.Opens) (h : W ≤ U)
    (a : X.presheaf.obj (op U)) (t : Fin q → X.presheaf.obj (op U)) :
    ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom)
      (show SecR pX (omega pX q) U from
        a • sheafExteriorSection (cotangentSheaf pX) q (op U)
          (fun l => (cotangentDerivation pX).d (t l))) =
    (show SecR pX (omega pX q) W from
      (X.presheaf.map (homOfLE h).op a) •
        sheafExteriorSection (cotangentSheaf pX) q (op W)
          (fun l => (cotangentDerivation pX).d
            (X.presheaf.map (homOfLE h).op (t l)))) := by
  change (omega pX q).val.map (homOfLE h).op _ = _
  erw [((omega pX q).val.map (homOfLE h).op).hom.map_smul,
    sheafExteriorSection_restrict]
  apply congrArg (fun z : (omega pX q).val.obj (op W) =>
    (X.presheaf.map (homOfLE h).op a) • z)
  apply congrArg (sheafExteriorSection (cotangentSheaf pX) q (op W))
  funext l
  exact ((cotangentDerivation pX).d_map (homOfLE h).op (t l)).symm

private theorem deRhamPullback_restrict_generator
    {R : Type} [CommRing R] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (hg : g ≫ pY = pX) (q : Nat)
    (U : Y.Opens) (W : X.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (a : Y.presheaf.obj (op U)) (t : Fin q → Y.presheaf.obj (op U)) :
    ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom)
      (((((deRhamPullbackComplex g hg).f q).hom.app (op U)).hom)
        (show SecR pY (omega pY q) U from
          a • sheafExteriorSection (cotangentSheaf pY) q (op U)
            (fun l => (cotangentDerivation pY).d (t l)))) =
    (show SecR pX (omega pX q) W from
      g.appLE U W h a • sheafExteriorSection (cotangentSheaf pX) q (op W)
        (fun l => (cotangentDerivation pX).d (g.appLE U W h (t l)))) := by
  let res : SecR pX (omega pX q) (g ⁻¹ᵁ U) →ₗ[R]
      SecR pX (omega pX q) W :=
    (((baseLinear pX).obj (omega pX q)).obj.map (homOfLE h).op).hom
  exact (congrArg res (deRhamPullbackComplex_generator g hg q U a t)).trans
    (omegaSection_restrict_generator pX q (g ⁻¹ᵁ U) W h
      (g.app U a) (fun l => g.app U (t l)))


variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
  (g : X ⟶ Y) (hg : g ≫ pY = pX)
  (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i]
  (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
  (hi : i ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
  (φ : A →ₐ[R] B)
  (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i = j ≫ g)

attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction



include hφ in
theorem affineChartPullbackRange_le : j.opensRange ≤ g ⁻¹ᵁ i.opensRange := by
  rintro x ⟨z, rfl⟩
  refine ⟨(Spec.map (CommRingCat.ofHom φ.toRingHom)).base z, ?_⟩
  exact congrArg (fun t : Spec (CommRingCat.of B) ⟶ Y => t.base z) hφ


private theorem projectiveAppLE_hom_congr
    {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  cases h
  rfl

private theorem affineChartPullbackRing
    (a : (Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) :
    g.appLE i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ)
      ((IsOpenImmersion.ΓIsoTop i).hom a) =
        (IsOpenImmersion.ΓIsoTop j).hom
          ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop a) := by
  have hs :
      g.appLE i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ) ≫
        (IsOpenImmersion.ΓIsoTop j).inv =
      (IsOpenImmersion.ΓIsoTop i).inv ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop := by
    rw [projectiveChartRingIsoInv, projectiveChartRingIsoInv]
    change g.appLE i.opensRange j.opensRange _ ≫ j.appLE j.opensRange ⊤ _ =
      i.appLE i.opensRange ⊤ _ ≫ (Spec.map (CommRingCat.ofHom φ.toRingHom)).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    change (j ≫ g).appLE i.opensRange ⊤ _ =
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i).appLE i.opensRange ⊤ _
    exact projectiveAppLE_hom_congr hφ.symm i.opensRange ⊤ _ _
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  change (IsOpenImmersion.ΓIsoTop j).inv _ = (IsOpenImmersion.ΓIsoTop j).inv _
  rw [← CommRingCat.comp_apply, hs]
  change (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
      ((IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a)) = _
  rw [show (IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom a) = a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id a]
  exact (ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _).symm



def affineChartPullbackSections (q : Nat) :
    SecR pY (omega pY q) i.opensRange →ₗ[R]
      SecR pX (omega pX q) j.opensRange :=
  (((((baseLinear pX).obj (omega pX q)).obj.map
    (homOfLE (affineChartPullbackRange_le R A B g i j φ hφ)).op)).hom).comp
      ((((deRhamPullbackComplex g hg).f q).hom.app (op i.opensRange)).hom)



theorem affineChartPullbackSections_inv_map (q : Nat) :
    (affineChartPullbackSections R A B pY pX g hg i j φ hφ q).comp
        (omegaChartSections pY i hi q).symm.toLinearMap =
      (omegaChartSections pX j hj q).symm.toLinearMap.comp (formMapOfHom R A B φ q) := by
  apply forms_linearMap_ext_general R A q
  intro a t
  let cA (b : A) : Y.presheaf.obj (op i.opensRange) :=
    (IsOpenImmersion.ΓIsoTop i).hom
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) b)
  let cB (b : B) : X.presheaf.obj (op j.opensRange) :=
    (IsOpenImmersion.ΓIsoTop j).hom
      (algebraMap B ((Spec (CommRingCat.of B)).presheaf.obj (op ⊤)) b)
  let r : SecR pY (omega pY q) i.opensRange →ₗ[R]
      SecR pX (omega pX q) j.opensRange :=
    affineChartPullbackSections R A B pY pX g hg i j φ hφ q
  let u : Forms R A q := a • exteriorPower.ιMulti A q
    (fun l => KaehlerDifferential.D R A (t l))
  let v : Forms R B q := φ a • exteriorPower.ιMulti B q
    (fun l => KaehlerDifferential.D R B (φ (t l)))
  let sA : SecR pY (omega pY q) i.opensRange :=
    cA a • sheafExteriorSection (cotangentSheaf pY) q (op i.opensRange)
      (fun l => (cotangentDerivation pY).d (cA (t l)))
  let sB : SecR pX (omega pX q) j.opensRange :=
    cB (φ a) • sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange)
      (fun l => (cotangentDerivation pX).d (cB (φ (t l))))
  have hsA : (omegaChartSections pY i hi q).symm u = sA :=
    omegaChartSections_symm_generator pY i hi q a t
  have hsB : (omegaChartSections pX j hj q).symm v = sB :=
    omegaChartSections_symm_generator pX j hj q (φ a) (fun l => φ (t l))
  have huv : formMapOfHom R A B φ q u = v :=
    (formMapOfHom_smul R A B φ q a _).trans
      (congrArg (fun z : Forms R B q => φ a • z)
        (formMapOfHom_exact_wedge R A B φ q t))
  have hc (b : A) :
      g.appLE i.opensRange j.opensRange
        (affineChartPullbackRange_le R A B g i j φ hφ) (cA b) = cB (φ b) :=
    (affineChartPullbackRing R A B g i j φ hφ
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) b)).trans
      (congrArg (IsOpenImmersion.ΓIsoTop j).hom (projectiveAffineAppTop R A B φ b))
  have hrs : r sA = sB := by
    have hgen := deRhamPullback_restrict_generator pY pX g hg q
      i.opensRange j.opensRange (affineChartPullbackRange_le R A B g i j φ hφ)
      (cA a) (fun l => cA (t l))
    refine hgen.trans ?_
    exact congrArg₂
      (fun (b : X.presheaf.obj (op j.opensRange))
        (z : (omega pX q).val.obj (op j.opensRange)) => b • z)
      (hc a)
      (congrArg (sheafExteriorSection (cotangentSheaf pX) q (op j.opensRange))
        (funext fun l => congrArg
          (fun b : X.presheaf.obj (op j.opensRange) => (cotangentDerivation pX).d b)
          (hc (t l))))
  change r ((omegaChartSections pY i hi q).symm u) =
    (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q u)
  exact (congrArg r hsA).trans
    (hrs.trans (hsB.symm.trans (congrArg (omegaChartSections pX j hj q).symm huv.symm)))


theorem affineChartPullbackSections_inv (q : Nat) (w : Forms R A q) :
    affineChartPullbackSections R A B pY pX g hg i j φ hφ q
        ((omegaChartSections pY i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMapOfHom R A B φ q w) :=
  LinearMap.congr_fun
    (affineChartPullbackSections_inv_map R A B pY pX g hg i j hi hj φ hφ q) w


theorem affineChartPullbackSections_forward (q : Nat)
    (s : SecR pY (omega pY q) i.opensRange) :
    omegaChartSections pX j hj q
      (affineChartPullbackSections R A B pY pX g hg i j φ hφ q s) =
        formMapOfHom R A B φ q (omegaChartSections pY i hi q s) := by
  exact linearEquivSquare_forward
    (omegaChartSections pY i hi q) (omegaChartSections pX j hj q)
    (affineChartPullbackSections R A B pY pX g hg i j φ hφ q)
    (formMapOfHom R A B φ q)
    (affineChartPullbackSections_inv R A B pY pX g hg i j hi hj φ hφ q) s


end CrossSpaceChartComponent

section AffineLocalizationChartPullback

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem affineLocalizationChartPullback_inverse
    (T : Submonoid A) [IsLocalization T B] {X Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of R)) (pX : X ⟶ Spec (CommRingCat.of R))
    (g : X ⟶ Y) (hg : g ≫ pY = pX)
    (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ i = j ≫ g)
    (q : Nat) (w : Forms R A q) :
    affineChartPullbackSections R A B pY pX g hg i j
      (IsScalarTower.toAlgHom R A B) h q
        ((omegaChartSections pY i hi q).symm w) =
      (omegaChartSections pX j hj q).symm (formMap R A B q w) := by
  calc
    _ = (omegaChartSections pX j hj q).symm
        (formMapOfHom R A B (IsScalarTower.toAlgHom R A B) q w) :=
      affineChartPullbackSections_inv R A B pY pX g hg i j hi hj
        (IsScalarTower.toAlgHom R A B) h q w
    _ = _ := congrArg (omegaChartSections pX j hj q).symm
      (LinearMap.congr_fun (localizationFormMapOfHom_eq R A B T q) w)

end AffineLocalizationChartPullback


end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section ActualComplementChartComponent

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower


def ambientComplementOpenChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →ₗ[R]
      SecR (complementToBase R n f) (omega (complementToBase R n f) q)
        (complementAffineInclusion R n f hf hd I).opensRange :=
  affineChartPullbackSections R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
    (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
    (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I))
    (ambientComplementChart_open R n f hf hd I) q


private theorem complementChartSections_symm_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    (complementChartSections R n f hf hd I q).symm w =
      (omegaChartSections (complementToBase R n f)
        (complementAffineInclusion R n f hf hd I)
        (complementAffineInclusion_toBase R n f hf hd I) q).symm w := rfl

private theorem ambientComplementOpenChartSectionMap_apply_literal
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    ambientComplementOpenChartSectionMap R n f hf hd I q s =
      affineChartPullbackSections R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
        (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
        (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I))
        (ambientComplementChart_open R n f hf hd I) q s := rfl

theorem ambientComplementOpenChartSections_inv
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementOpenChartSectionMap R n f hf hd I q
        ((projectiveChartSections R n I q).symm w) =
      (complementChartSections R n f hf hd I q).symm
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q w) := by
  have h₁ := congrArg (fun x => ambientComplementOpenChartSectionMap R n f hf hd I q x)
    (projectiveChartSections_symm_literal R n I q w)
  have h₂ := ambientComplementOpenChartSectionMap_apply_literal R n f hf hd I q
    ((omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
      (projectiveAffineInclusion_toBase R n I) q).symm w)
  have h₃ := affineLocalizationChartPullback_inverse R
    (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I)
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
    (toBase R n) (complementToBase R n f) (complementOpen R n f).ι rfl
    (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
    (projectiveAffineInclusion_toBase R n I)
    (complementAffineInclusion_toBase R n f hf hd I)
    (ambientComplementChart_open R n f hf hd I) q w
  have h₄ := complementChartSections_symm_literal R n f hf hd I q
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q w)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementOpenChartSections_inv_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (ambientComplementOpenChartSectionMap R n f hf hd I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap =
      (complementChartSections R n f hf hd I q).symm.toLinearMap.comp
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q) := by
  ext w
  exact ambientComplementOpenChartSections_inv R n f hf hd I q w


private theorem ambientComplementOpenChartSections_forward_map
    (I : StandardIntersectionIndex n) (q : Nat) :
    (complementChartSections R n f hf hd I q).toLinearMap.comp
        (ambientComplementOpenChartSectionMap R n f hf hd I q) =
      (formMap R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) q).comp
        (projectiveChartSections R n I q).toLinearMap :=
  linearEquivSquare_forward_map
    (projectiveChartSections R n I q) (complementChartSections R n f hf hd I q)
    (ambientComplementOpenChartSectionMap R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementOpenChartSections_inv_map R n f hf hd I q)

theorem ambientComplementOpenChartSections_forward
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange) :
    complementChartSections R n f hf hd I q
      (ambientComplementOpenChartSectionMap R n f hf hd I q s) =
        formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q
          (projectiveChartSections R n I q s) := by
  have hleft := congrArg
    (fun t : SecR (toBase R n) (omega (toBase R n) q)
      (projectiveAffineInclusion R n I).opensRange =>
      complementChartSections R n f hf hd I q
        (ambientComplementOpenChartSectionMap R n f hf hd I q t))
    (ComparisonEvaluation.leftInverse (projectiveChartSections R n I q) s)
  have hmiddle := congrArg
    (fun t : SecR (complementToBase R n f) (omega (complementToBase R n f) q)
      (complementAffineInclusion R n f hf hd I).opensRange =>
      complementChartSections R n f hf hd I q t)
    (ambientComplementOpenChartSections_inv R n f hf hd I q
      (projectiveChartSections R n I q s))
  have hright := ComparisonEvaluation.rightInverse
    (complementChartSections R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q
      (projectiveChartSections R n I q s))
  exact hleft.symm.trans (hmiddle.trans hright)



theorem complementAffineInclusion_preimage_range (I : StandardIntersectionIndex n) :
    (complementAffineInclusion R n f hf hd I).opensRange =
      (complementOpen R n f).ι ⁻¹ᵁ (projectiveAffineInclusion R n I).opensRange := by
  rw [complementAffineInclusion_range, projectiveAffineInclusion_range]
  exact (map_finset_inf (CechOpenResolution.inclusion (complementOpen R n f)).frameHom
    I.val (projectiveCover R n)).symm.trans
      (congrArg (fun U => (TopologicalSpace.Opens.map
        (CechOpenResolution.inclusion (complementOpen R n f))).obj U)
          (Finset.inf_eq_iInf I.val (projectiveCover R n)))



def ambientComplementOrderedSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I →ₗ[R]
      OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)) I :=
  (complementOrderedTransport R n f hf hd I q).symm.toLinearMap.comp
    ((ambientComplementOpenChartSectionMap R n f hf hd I q).comp
      (projectiveOrderedTransport R n I q).toLinearMap)


theorem ambientComplementOrderedSections_inv
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    ambientComplementOrderedSectionMap R n f hf hd I q
        ((projectiveOrderedSections R n I q).symm w) =
      (complementOrderedSections R n f hf hd I q).symm
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) q w) := by
  exact linearEquivSquare_transport_inverse
    (projectiveOrderedTransport R n I q)
    (complementOrderedTransport R n f hf hd I q)
    (projectiveChartSections R n I q)
    (complementChartSections R n f hf hd I q)
    (ambientComplementOpenChartSectionMap R n f hf hd I q)
    (formMap R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q)
    (ambientComplementOpenChartSections_inv R n f hf hd I q) w


def ambientComplementGeometricRowMap (q a : Nat) :
    OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a →ₗ[R]
      OrderedSections.cochains (R := R) (complementOrderedCover R n f)
        ((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)) a :=
  FiniteOrderedCech.map R
    (OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
    (OrderedSections.coefficients (R := R) (complementOrderedCover R n f)
      ((baseLinear (complementToBase R n f)).obj
        (omega (complementToBase R n f) q)))
    (fun I => ambientComplementOrderedSectionMap R n f hf hd I q) a



theorem ambientComplementGeometricRowMap_comparison (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    ambientComplementGeometricRowMap R n f hf hd q a
      (projectiveRowComponents R n q a x) =
        complementRowComponents R n f hf hd q a
          (ambientStandardCechToComplement R n f hf a q x) := by
  funext I
  exact ambientComplementOrderedSections_inv R n f hf hd I.val q (x I)


theorem ambientComplementGeometricRowMap_comparison_map (q a : Nat) :
    (ambientComplementGeometricRowMap R n f hf hd q a).comp
        (projectiveRowComponents R n q a).toLinearMap =
      (complementRowComponents R n f hf hd q a).toLinearMap.comp
        (ambientStandardCechToComplement R n f hf a q) := by
  apply LinearMap.ext
  intro x
  exact ambientComplementGeometricRowMap_comparison R n f hf hd q a x

end ActualComplementChartComponent

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology


private theorem openRestriction_factor_apply
    {R : Type} [CommRing R] {T : TopCat.{0}} (V : TopologicalSpace.Opens T)
    (F : RSheaf R T) (G : RSheaf R (TopCat.of V))
    (alpha : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat R)
      (CechOpenResolution.inclusion V)).obj G)
    (beta : (V.sheafRestrict (C := ModuleCat R)).obj F ⟶ G)
    (hfactor : alpha = CechOpenResolution.restrictionUnit V F ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).map beta)
    (U : TopologicalSpace.Opens T) (W : TopologicalSpace.Opens (TopCat.of V))
    (hle : W ≤ (TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj U)
    (x : F.obj.obj (op U)) :
    G.obj.map (homOfLE hle).op (alpha.hom.app (op U) x) =
      beta.hom.app (op W)
        (F.obj.map (homOfLE (show V.isOpenEmbedding.functor.obj W ≤ U from by
          rintro z ⟨w, hw, rfl⟩
          exact hle hw)).op x) := by
  let Uv := (TopologicalSpace.Opens.map (CechOpenResolution.inclusion V)).obj U
  let t := (CechOpenResolution.restrictionUnit V F).hom.app (op U) x
  have hf : alpha.hom.app (op U) x = beta.hom.app (op Uv) t :=
    ConcreteCategory.congr_hom
      (congrArg (fun k : F ⟶
        (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj G =>
          k.hom.app (op U)) hfactor) x
  have hn := ConcreteCategory.congr_hom
    (beta.hom.naturality (homOfLE hle).op) t
  have hr :
      (((V.sheafRestrict (C := ModuleCat R)).obj F).obj.map (homOfLE hle).op) t =
        F.obj.map (homOfLE (show V.isOpenEmbedding.functor.obj W ≤ U from by
          rintro z ⟨w, hw, rfl⟩
          exact hle hw)).op x := by
    change F.obj.map _ (F.obj.map _ x) = F.obj.map _ x
    rw [← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  exact (congrArg (G.obj.map (homOfLE hle).op) hf).trans
    (hn.symm.trans (congrArg (beta.hom.app (op W)) hr))

section SectionTransportForPullback

variable {R : Type} [CommRing R]



private theorem crossSpaceSectionTransport
    {T S : TopCat.{0}} (g : S ⟶ T) (F : RSheaf R T) (G : RSheaf R S)
    (α : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj G)
    {U U' : TopologicalSpace.Opens T} {W W' : TopologicalSpace.Opens S}
    (hU : U = U') (hW : W = W')
    (hle : W ≤ (TopologicalSpace.Opens.map g).obj U)
    (hle' : W' ≤ (TopologicalSpace.Opens.map g).obj U')
    (x : F.obj.obj (op U')) :
    (G.obj.mapIso (eqToIso hW).op).toLinearEquiv.symm
      (G.obj.map (homOfLE hle).op
        (α.hom.app (op U) ((F.obj.mapIso (eqToIso hU).op).toLinearEquiv x))) =
      G.obj.map (homOfLE hle').op (α.hom.app (op U') x) := by
  subst U'
  subst W'
  change G.obj.map (𝟙 (op W))
      (G.obj.map (homOfLE hle).op
        (α.hom.app (op U) (F.obj.map (𝟙 (op U)) x))) = _
  rw [G.obj.map_id, F.obj.map_id]
  rfl

variable {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens)

private theorem imageSectionRestriction_le
    (U : X.Opens) (W : V.toScheme.Opens) (h : W ≤ V.ι ⁻¹ᵁ U) :
    V.isOpenEmbedding.functor.obj W ≤ U := by
  rintro x ⟨y, hy, rfl⟩
  exact h hy



private theorem openForms_restrict_section (q : Nat) (U : X.Opens)
    (W : V.toScheme.Opens) (hle : W ≤ V.ι ⁻¹ᵁ U)
    (x : SecR pX (omega pX q) U) :
    (((baseLinear (V.ι ≫ pX)).obj (omega (V.ι ≫ pX) q)).obj.map
      (homOfLE hle).op)
      ((((deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q).hom.app
        (op U)) x) =
      (openFormsIso pX V q).hom.hom.app (op W)
        ((((baseLinear pX).obj (omega pX q)).obj.map
          (homOfLE (imageSectionRestriction_le V U W hle)).op) x) := by
  exact openRestriction_factor_apply V
    ((baseLinear pX).obj (omega pX q))
    ((baseLinear (V.ι ≫ pX)).obj (omega (V.ι ≫ pX) q))
    ((deRhamPullbackComplex V.ι (rfl : V.ι ≫ pX = V.ι ≫ pX)).f q)
    (openFormsIso pX V q).hom (openForms_factor pX V q) U W hle x


end SectionTransportForPullback

section ActualComplementOrderedGeometricMap

variable (R : Type) [CommRing R] (n : Nat)
  {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem complementOrderedSection_le (I : StandardIntersectionIndex n) :
    I.val.inf (complementOrderedCover R n f).opens ≤
      (complementOpen R n f).ι ⁻¹ᵁ I.val.inf (projectiveOrderedCover R n).opens := by
  have h := (map_finset_inf
    (CechOpenResolution.inclusion (complementOpen R n f)).frameHom I.val
      (projectiveCover R n)).symm
  exact h.le



private theorem ambientComplementOrderedSectionMap_actual
    (I : StandardIntersectionIndex n) (q : Nat)
    (x : OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    ambientComplementOrderedSectionMap R n f hf hd I q x =
      (((baseLinear (complementToBase R n f)).obj
          (omega (complementToBase R n f) q)).obj.map
        (homOfLE (complementOrderedSection_le R n f I)).op)
        ((((deRhamPullbackComplex (complementOpen R n f).ι rfl).f q).hom.app
          (op (I.val.inf (projectiveOrderedCover R n).opens))) x) := by
  exact crossSpaceSectionTransport (complementOpen R n f).ι.base
    ((baseLinear (toBase R n)).obj (omega (toBase R n) q))
    ((baseLinear (complementToBase R n f)).obj (omega (complementToBase R n f) q))
    ((deRhamPullbackComplex (complementOpen R n f).ι rfl).f q)
    ((projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm)
    (complementAffineInclusion_range R n f hf hd I)
    (affineChartPullbackRange_le R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) (complementOpen R n f).ι
      (projectiveAffineInclusion R n I) (complementAffineInclusion R n f hf hd I)
      (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I))
      (ambientComplementChart_open R n f hf hd I))
    (complementOrderedSection_le R n f I) x



theorem ambientComplementGeometricRowMap_open (q a : Nat)
    (x : OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) :
    ambientComplementGeometricRowMap R n f hf hd q a x =
      OrderedSections.map (complementOrderedCover R n f)
        (openFormsIso (toBase R n) (complementOpen R n f) q).hom a
        (CechProducts.restrictionTerm (projectiveOrderedCover R n)
          (complementOpen R n f) ((deRham (toBase R n)).X q) a x) := by
  funext I
  change ambientComplementOrderedSectionMap R n f hf hd I.val q (x I) = _
  rw [ambientComplementOrderedSectionMap_actual]
  exact openForms_restrict_section (toBase R n) (complementOpen R n f) q
    (I.val.val.inf (projectiveOrderedCover R n).opens)
    (I.val.val.inf (complementOrderedCover R n f).opens)
    (complementOrderedSection_le R n f I.val) (x I)

end ActualComplementOrderedGeometricMap

end Projective.GeometricCohomology

namespace Projective.GeometricCohomology

section LiteralAmbientTotalSquare

variable {R : Type} [CommRing R]


private theorem cechMap_inject_apply
    {T : TopCat.{0}} {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T J) {K L : RSheafComplex R T} (α : K ⟶ L)
    (a q m : Nat) (h : a + q = m) (x : doubleTerm U K a q) :
    (cechMap U α).f m (cechInject U K a q m h x) =
      cechInject U L a q m h (OrderedSections.map U (α.f q) a x) := by
  exact ConcreteCategory.congr_hom (cechInject_map U α a q m h) x


private theorem openCechDeRhamMap_inject
    {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens)
    {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover (TopCat.of X) J)
    (a q m : Nat) (h : a + q = m) (x : doubleTerm U (deRham pX) a q) :
    (openCechDeRhamMap pX V U).f m (cechInject U (deRham pX) a q m h x) =
      cechInject (U.restrict V) (deRham (V.ι ≫ pX)) a q m h
        (OrderedSections.map (U.restrict V) (openFormsIso pX V q).hom a
          (CechProducts.restrictionTerm U V ((deRham pX).X q) a x)) := by
  let F := (cechMap (U.restrict V) (openDeRhamIso pX V).hom).f m
  have hr := CechProducts.restriction_inject U V (deRham pX) a q m h x
  have hm := cechMap_inject_apply (U.restrict V) (openDeRhamIso pX V).hom
    a q m h (CechProducts.restrictionTerm U V ((deRham pX).X q) a x)
  exact (congrArg F hr).trans hm

variable (R) (n : Nat) {d : Nat} (f : Coordinates R n)
  (hf : f.IsHomogeneous d) (hd : 0 < d)

attribute [local instance] MvPolynomial.gradedAlgebra




theorem ambientComplementTotalTermMap (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
        (projectiveTotalTermMap R n a q m h x) =
      complementTotalTermMap R n f hf hd a q m h
        (ambientStandardCechToComplement R n f hf a q x) := by
  let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
      (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
    ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m).hom
  let z : OrderedSections.cochains (R := R) (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a :=
    projectiveRowComponents R n q a x
  have hrow :
      OrderedSections.map (complementOrderedCover R n f)
        (openFormsIso (toBase R n) (complementOpen R n f) q).hom a
        (CechProducts.restrictionTerm (projectiveOrderedCover R n)
          (complementOpen R n f) ((deRham (toBase R n)).X q) a z) =
      complementRowComponents R n f hf hd q a
        (ambientStandardCechToComplement R n f hf a q x) :=
    (ambientComplementGeometricRowMap_open R n f hf hd q a z).symm.trans
      (ambientComplementGeometricRowMap_comparison R n f hf hd q a x)
  have h₁ := congrArg (fun v => F v)
    (projectiveTotalTermMap_apply R n a q m h x)
  have h₂ := openCechDeRhamMap_inject (toBase R n) (complementOpen R n f)
    (projectiveOrderedCover R n) a q m h z
  have h₃ := congrArg
    (fun v => (cechInject (complementOrderedCover R n f)
      (deRham (complementToBase R n f)) a q m h).hom v) hrow
  have h₄ := complementTotalTermMap_apply R n f hf hd a q m h
    (ambientStandardCechToComplement R n f hf a q x)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))


theorem ambientComplementTotalForward (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechTotalForms R n a q) :
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
        (projectiveTotalForward R n a q m h x) =
      complementTotalForward R n f hf hd a q m h
        (ambientStandardCechTotalToComplement R n f hf a q x) := by
  exact (Nat.rec
    (motive := fun q => ∀ (a m : Nat) (h : a + q = m)
      (x : AmbientStandardCechTotalForms R n a q),
      (openCechDeRhamMap (toBase R n) (complementOpen R n f)
        (projectiveOrderedCover R n)).f m
          (projectiveTotalForward R n a q m h x) =
        complementTotalForward R n f hf hd a q m h
          (ambientStandardCechTotalToComplement R n f hf a q x))
    (fun a m h x => by
      let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
          (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
        ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n)).f m).hom
      have h₁ := congrArg (fun v => F v) (projectiveTotalForward_zero R n a m h x)
      have h₂ := ambientComplementTotalTermMap R n f hf hd a 0 m h x
      have h₃ := congrArg
        (fun v => (complementTotalTermMap R n f hf hd a 0 m h).hom v)
        (ambientStandardCechTotalToComplement_zero R n f hf a x).symm
      have h₄ := complementTotalForward_zero R n f hf hd a m h
        (ambientStandardCechTotalToComplement R n f hf a 0 x)
      exact h₁.trans (h₂.trans (h₃.trans h₄.symm)))
    (fun q ih a m h x => by
      let F : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m →ₗ[R]
          (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).X m :=
        ((openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n)).f m).hom
      have htail : (a + 1) + q = m := by omega
      let y : IntegralStandardCechTotalForms R n f hf a (q + 1) :=
        (ambientStandardCechToComplement R n f hf a (q + 1) x.1,
          ambientStandardCechTotalToComplement R n f hf (a + 1) q x.2)
      have h₁ := congrArg (fun v => F v)
        (projectiveTotalForward_succ R n a q m h x)
      have h₂ := F.map_add
        ((projectiveTotalTermMap R n a (q + 1) m h).hom x.1)
        (projectiveTotalForward R n (a + 1) q m htail x.2)
      have h₃ := congrArg₂
        (fun (u v : (cech (complementOrderedCover R n f)
          (deRham (complementToBase R n f))).X m) => u + v)
        (ambientComplementTotalTermMap R n f hf hd a (q + 1) m h x.1)
        (ih (a + 1) m htail x.2)
      have h₄ := complementTotalForward_succ R n f hf hd a q m h y
      have h₅ := congrArg
        (fun v => complementTotalForward R n f hf hd a (q + 1) m h v)
        (ambientStandardCechTotalToComplement_succ R n f hf a q x).symm
      exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅))))
    q) a m h x


theorem ambientComplementMap_cech :
    ambientComplementMap R n f hf ≫ (complementDeRhamCechIso R n f hf hd).hom =
      (projectiveDeRhamCechIso R n).hom ≫
        openCechDeRhamMap (toBase R n) (complementOpen R n f)
          (projectiveOrderedCover R n) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  ext x
  change complementTotalForward R n f hf hd 0 m m (by omega)
      (ambientStandardCechTotalToComplement R n f hf 0 m x) =
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)).f m
      (projectiveTotalForward R n 0 m m (by omega) x)
  exact (ambientComplementTotalForward R n f hf hd 0 m m (by omega) x).symm



private theorem projectiveDeRhamComparison_hom_factor (m : Nat) :
    (projectiveDeRhamComparison R n m).hom =
      HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m ≫
        (projectiveCechDeRhamComparison R n m).hom := by
  rfl

private theorem complementDeRhamComparison_hom_factor (m : Nat) :
    (complementDeRhamComparison R n f hf hd m).hom =
      HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m ≫
        (complementCechDeRhamComparison R n f hf hd m).hom := by
  rfl

set_option maxHeartbeats 600000 in
-- Inferring the structural maps in the literal pullback statement needs extra reduction.
set_option backward.isDefEq.respectTransparency true in
theorem ambientComplementMap_homology (m : Nat) :
    HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m ≫
      (complementDeRhamComparison R n f hf hd m).hom =
    (projectiveDeRhamComparison R n m).hom ≫
      ModuleCat.ofHom (deRhamPullback (complementOpen R n f).ι rfl m) := by
  have hc :
      HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m ≫
        HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m =
      HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m ≫
        HomologicalComplex.homologyMap
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m := by
    exact (HomologicalComplex.homologyMap_comp (ambientComplementMap R n f hf)
      (complementDeRhamCechIso R n f hf hd).hom m).symm.trans
      ((congrArg (fun k => HomologicalComplex.homologyMap k m)
        (ambientComplementMap_cech R n f hf hd)).trans
        (HomologicalComplex.homologyMap_comp (projectiveDeRhamCechIso R n).hom
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m))
  have ho :
      HomologicalComplex.homologyMap
          (openCechDeRhamMap (toBase R n) (complementOpen R n f)
            (projectiveOrderedCover R n)) m ≫
        (complementCechDeRhamComparison R n f hf hd m).hom =
      (projectiveCechDeRhamComparison R n m).hom ≫
        ModuleCat.ofHom (deRhamPullback (complementOpen R n f).ι rfl m) := by
    exact openCechDeRhamComparison (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n) (projectiveDeRham_acyclic R n)
      (complementDeRham_acyclic R n f hf hd) m
  let A : ModuleCat R := (ambientStandardCechTotalComplex R n 0).homology m
  let B : ModuleCat R := (integralStandardCechTotalComplex R n f hf 0).homology m
  let C : ModuleCat R :=
    (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology m
  let D : ModuleCat R :=
    (cech (complementOrderedCover R n f) (deRham (complementToBase R n f))).homology m
  let E : ModuleCat R := HdR (toBase R n) m
  let F : ModuleCat R := HdR (complementToBase R n f) m
  let u : A ⟶ B := HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m
  let b : B ⟶ D :=
    HomologicalComplex.homologyMap (complementDeRhamCechIso R n f hf hd).hom m
  let a : A ⟶ C := HomologicalComplex.homologyMap (projectiveDeRhamCechIso R n).hom m
  let v : C ⟶ D := HomologicalComplex.homologyMap
    (openCechDeRhamMap (toBase R n) (complementOpen R n f)
      (projectiveOrderedCover R n)) m
  let dC : D ⟶ F := (complementCechDeRhamComparison R n f hf hd m).hom
  let c : C ⟶ E := (projectiveCechDeRhamComparison R n m).hom
  let w : E ⟶ F := ModuleCat.ofHom
    (deRhamPullback (pY := toBase R n) (pX := complementToBase R n f)
      (complementOpen R n f).ι rfl m)
  have hU := congrArg (fun z : B ⟶ F => u ≫ z)
    (complementDeRhamComparison_hom_factor R n f hf hd m)
  have hC := congrArg (fun z : A ⟶ D => z ≫ dC) hc
  have hO := congrArg (fun z : C ⟶ F => a ≫ z) ho
  have hP := congrArg (fun z : A ⟶ E => z ≫ w)
    (projectiveDeRhamComparison_hom_factor R n m)
  exact hU.trans ((Category.assoc u b dC).symm.trans
    (hC.trans ((Category.assoc a v dC).trans
      (hO.trans ((Category.assoc a c w).symm.trans hP.symm)))))


theorem ambientComplementMap_homology_apply (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    (complementDeRhamComparison R n f hf hd m).hom
      (HomologicalComplex.homologyMap (ambientComplementMap R n f hf) m x) =
    deRhamPullback (complementOpen R n f).ι rfl m
      ((projectiveDeRhamComparison R n m).hom x) :=
  ConcreteCategory.congr_hom (ambientComplementMap_homology R n f hf hd m) x

end LiteralAmbientTotalSquare

end Projective.GeometricCohomology
