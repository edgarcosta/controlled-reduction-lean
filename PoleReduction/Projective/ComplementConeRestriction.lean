import PoleReduction.Projective.ComplementConeForms
import PoleReduction.DifferentialForms.ComplementChartPrimitive
import PoleReduction.DifferentialForms.ComplementGlobalDeRham

/-! # Cone pullback and the original projective chart restrictions

Normalizing X_i to one identifies the literal cone inclusion with restriction
to the original i-th projective chart. Consequently the cone pullback is
injective on actual global differential forms in every degree.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial HomogeneousLocalization

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Normalization also extends across localization at X_i*f. -/
def complementProductConeMap (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
    (i : Fin (n + 2)) :
    Localization.Away (X i * f) →ₐ[R] ComplementChartRing R (n + 1) f hf i :=
  IsLocalization.Away.liftAlgHom (X i * f)
    (f := complementChartSpecialization R f hf i) (by
    simpa only [map_mul, complementChartSpecialization_self, one_mul] using
      complementChartSpecialization_f_isUnit R f hf i)

/-- The reciprocal of the original chart equation inverts the normalized product. -/
theorem complementProductConeMap_denominator (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementChartSpecialization R f hf i (X i * f) *
      IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i) = 1 := by
  rw [map_mul, complementChartSpecialization_self, one_mul]
  simp only [complementChartSpecialization, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    chartSpecialization_homogeneous R n f hf i]
  exact IsLocalization.Away.mul_invSelf (chartEquation R (n + 1) f hf i)

/-- Evaluation of an actual ordinary localization fraction under normalization. -/
theorem complementProductConeMap_mk (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (b : Coordinates R (n + 1)) (m : ℕ) :
    complementProductConeMap R f hf i
        (Localization.mk b ⟨(X i * f) ^ m, by use m⟩) =
      complementChartSpecialization R f hf i b *
        IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
          (chartEquation R (n + 1) f hf i) ^ m := by
  exact Localization.awayLift_mk (complementChartSpecialization R f hf i).toRingHom
    (X i * f) b _ (complementProductConeMap_denominator R f hf i) m

/-- The homogeneous intersection ring normalized to its original chart coordinates. -/
def complementHomogeneousChartNormalize (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    ComplementHomogeneousChart R (n + 1) f hf i →ₐ[R]
      ComplementChartRing R (n + 1) f hf i :=
  (complementProductConeMap R f hf i).comp (complementConeInclusion R (X i * f))

/-- Normalization agrees with the original inclusion of each unlocalized chart. -/
theorem complementHomogeneousChartNormalize_map (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (a : ChartRing R (n + 1) i) :
    complementHomogeneousChartNormalize R f hf i
        (awayMap (grading R (n + 1)) hf rfl a) =
      algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i) a := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R (n + 1))
    (isHomogeneous_X R i) a
  have hb' : b.IsHomogeneous m := by simpa using hb
  have hs : complementChartSpecialization R f hf i b =
      algebraMap (ChartRing R (n + 1) i) (ComplementChartRing R (n + 1) f hf i)
        (Away.mk (grading R (n + 1)) (isHomogeneous_X R i) m b hb) := by
    simp only [complementChartSpecialization, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom', chartSpecialization_homogeneous R n b hb' i]
    rfl
  change complementProductConeMap R f hf i
    (awayMap (grading R (n + 1)) hf rfl
      (Away.mk (grading R (n + 1)) (isHomogeneous_X R i) m b hb)).val = _
  rw [awayMap_mk]
  change complementProductConeMap R f hf i
    (Localization.mk (b * f ^ m) ⟨(X i * f) ^ m, by use m⟩) = _
  rw [complementProductConeMap_mk, map_mul, map_pow]
  have hu : complementChartSpecialization R f hf i f *
      IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (chartEquation R (n + 1) f hf i) = 1 := by
    simpa only [map_mul, complementChartSpecialization_self, one_mul] using
      complementProductConeMap_denominator R f hf i
  rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one, hs]

/-- The normalizing map is exactly the inverse of the original chart equivalence. -/
theorem complementHomogeneousChartNormalize_eq (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    complementHomogeneousChartNormalize R f hf i =
      (complementChartHomogeneousEquiv R (n + 1) f hf i).symm.toAlgHom := by
  apply AlgHom.ext
  intro z
  suffices h : (complementHomogeneousChartNormalize R f hf i).toRingHom =
      (complementChartHomogeneousEquiv R (n + 1) f hf i).symm.toRingHom from
    RingHom.congr_fun h z
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartEquation R (n + 1) f hf i))
  apply RingHom.ext
  intro a
  change complementHomogeneousChartNormalize R f hf i
      (awayMap (grading R (n + 1)) hf rfl a) =
    (complementChartHomogeneousEquiv R (n + 1) f hf i).symm
      (awayMap (grading R (n + 1)) hf rfl a)
  rw [complementHomogeneousChartNormalize_map]
  simpa only [AlgEquiv.symm_apply_apply] using congrArg
    (complementChartHomogeneousEquiv R (n + 1) f hf i).symm
    (complementChartHomogeneousEquiv_map R (n + 1) f hf i a)

/-- The normalization of the homogeneous restriction is the literal normalized cone map. -/
theorem complementHomogeneousChartNormalize_restriction (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (a : ComplementRing R (n + 1) f) :
    complementHomogeneousChartNormalize R f hf i
        (complementToHomogeneousChart R (n + 1) f hf i a) =
      complementChartConeMap R f hf i (complementConeInclusion R f a) := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R (n + 1)) hf a
  have hb' : b.IsHomogeneous (m * d) := by simpa using hb
  rw [complementConeInclusion_mk R f hf m b hb', map_mul, map_pow,
    complementChartConeMap_map, complementChartConeMap_invSelf]
  change complementProductConeMap R f hf i
    (awayMap (grading R (n + 1)) (isHomogeneous_X R i) (mul_comm (X i) f)
      (Away.mk (grading R (n + 1)) hf m b hb)).val = _
  rw [awayMap_mk]
  change complementProductConeMap R f hf i
    (Localization.mk (b * X i ^ m) ⟨(X i * f) ^ m, by use m⟩) = _
  rw [complementProductConeMap_mk, map_mul, map_pow,
    complementChartSpecialization_self, one_pow, mul_one]

/-- Cone normalization recovers precisely the original projective chart restriction. -/
theorem complementChartConeMap_comp_inclusion (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) :
    (complementChartConeMap R f hf i).comp (complementConeInclusion R f) =
      complementRestriction R (n + 1) f hf i := by
  ext a
  change complementChartConeMap R f hf i (complementConeInclusion R f a) = _
  rw [← complementHomogeneousChartNormalize_restriction,
    complementHomogeneousChartNormalize_eq]
  rfl

/-- Actual relative forms respect the equality of the cone and chart restriction maps. -/
theorem complementChartConeForm_comp (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (q : ℕ) :
    (formMapOfHom R (Localization.Away f) (ComplementChartRing R (n + 1) f hf i)
      (complementChartConeMap R f hf i) q).comp (complementConeForm R f q) =
      formMapOfHom R (ComplementRing R (n + 1) f) (ComplementChartRing R (n + 1) f hf i)
        (complementRestriction R (n + 1) f hf i) q := by
  rw [complementConeForm, formMapOfHom_comp_general, complementChartConeMap_comp_inclusion]

/-- Pullback to the actual cone is injective on global forms in every degree. -/
theorem complementConeForm_injective (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ) :
    Function.Injective (complementConeForm R f q) := by
  intro x y h
  apply complementGlobalToCompatible_injective R f hf hd q
  apply Subtype.ext
  funext i
  change formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q x =
    formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q y
  rw [← complementChartConeForm_comp R f hf i q]
  exact congrArg (formMapOfHom R (Localization.Away f)
    (ComplementChartRing R (n + 1) f hf i) (complementChartConeMap R f hf i) q) h

/-- The literal cone pullback commutes with the intrinsic global differential. -/
theorem complementConeForm_derivative (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementConeForm R f (q + 1) (complementGlobalDerivative R f hf hd q w) =
      exteriorDerivative R (Localization.Away f) f q (complementConeForm R f q w) := by
  have he : (complementConeForm R f (q + 1)).comp (complementGlobalDerivative R f hf hd q) =
      (exteriorDerivative R (Localization.Away f) f q).comp (complementConeForm R f q) := by
    apply forms_linearMap_ext_general R (ComplementRing R (n + 1) f) q
    intro a t
    simp only [LinearMap.comp_apply, complementGlobalDerivative_smul_exact_wedge,
      complementConeForm, formMapOfHom_smul, formMapOfHom_exact_wedge,
      exteriorDerivative_smul_exact_wedge]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  exact LinearMap.congr_fun he w

end Projective.DifferentialForms
