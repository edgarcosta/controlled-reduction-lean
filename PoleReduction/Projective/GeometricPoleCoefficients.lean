import PoleReduction.DifferentialForms.TopVolumeCoefficient
import PoleReduction.Projective.ComplementGeometricPoleFiltration

/-! # Actual polynomial coefficients of geometrically bounded top forms

The independent geometric extension condition is equivalent to an ordinary
polynomial numerator on each original chart. Compatibility of actual forms
forces the expected scalar transition, using faithfulness of the coordinate
volume. No torus cohomology injectivity is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

section ScalarComparison

universe uK uC
variable (K : Type uK) (A B C : Type uC)
  [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

/-- Faithfulness of one volume and its transition recovers a scalar identity
from equality of the corresponding pulled-back forms. -/
theorem formMapOfHom_coefficients_eq (F : A →ₐ[K] C) (G : B →ₐ[K] C)
    {q : ℕ} (a : A) (b : B) (s : C) (z t : ℤ)
    (alpha : Forms K A q) (beta : Forms K B q)
    (hv : formMapOfHom K A C F q (z • alpha) =
      s • formMapOfHom K B C G q (t • beta))
    (hinj : Function.Injective (fun c : C => c • formMapOfHom K A C F q (z • alpha)))
    (hc : formMapOfHom K A C F q (z • (a • alpha)) =
      formMapOfHom K B C G q (t • (b • beta))) : F a * s = G b := by
  let x := formMapOfHom K A C F q (z • alpha)
  let y := formMapOfHom K B C G q (t • beta)
  have hy : Function.Injective (fun c : C => c • y) := by
    intro c e he
    change c • y = e • y at he
    apply hinj
    change c • x = e • x
    change x = s • y at hv
    rw [hv, smul_comm c s, smul_comm e s, he]
  have hF : formMapOfHom K A C F q (z • (a • alpha)) = F a • x :=
    (congrArg (formMapOfHom K A C F q) (smul_comm z a alpha)).trans
      (formMapOfHom_smul K A C F q a (z • alpha))
  have hG : formMapOfHom K B C G q (t • (b • beta)) = G b • y :=
    (congrArg (formMapOfHom K B C G q) (smul_comm t b beta)).trans
      (formMapOfHom_smul K B C G q b (t • beta))
  apply hy
  change (F a * s) • y = G b • y
  rw [mul_smul, ← hv]
  exact hF.symm.trans (hc.trans hG)

end ScalarComparison

open Hypersurface
universe u
variable (R : Type u) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1600000 in
/-- Geometric top-form regularity is exactly existence of an affine polynomial numerator. -/
theorem mem_complementChartPoleForms_iff_polynomial (i : Fin (n + 2)) (m : ℕ)
    (w : Forms R (ComplementChartRing R (n + 1) f hf i) (n + 1)) :
    w ∈ complementChartPoleForms R f hf i (n + 1) m ↔
      ∃ b : MvPolynomial (Fin (n + 1)) R,
        (algebraMap (MvPolynomial (Fin (n + 1)) R)
            (ComplementChartRing R (n + 1) f hf i) b *
          IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
            (dehomogenize R i f) ^ m) • complementChartVolume R f hf i = w := by
  constructor
  · rintro ⟨v, hv⟩
    let b := (polynomialTopVolumeEquiv R n).symm v
    have hb : b • volumeForm R (MvPolynomial (Fin (n + 1)) R) = v := by
      simpa only [polynomialTopVolumeEquiv_apply] using
        (polynomialTopVolumeEquiv R n).apply_symm_apply v
    refine ⟨b, ?_⟩
    change IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (dehomogenize R i f) ^ m •
      formMap R (MvPolynomial (Fin (n + 1)) R)
        (ComplementChartRing R (n + 1) f hf i) (n + 1) v = w at hv
    rw [← hb, formMap_smul, formMap_polynomialVolume, smul_smul] at hv
    rw [complementChartVolume_eq_volumeForm, mul_comm]
    exact hv
  · rintro ⟨b, hb⟩
    refine ⟨b • volumeForm R (MvPolynomial (Fin (n + 1)) R), ?_⟩
    change IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
        (dehomogenize R i f) ^ m • formMap R (MvPolynomial (Fin (n + 1)) R)
      (ComplementChartRing R (n + 1) f hf i) (n + 1)
      (b • volumeForm R (MvPolynomial (Fin (n + 1)) R)) = w
    rw [formMap_smul, formMap_polynomialVolume, smul_smul, mul_comm,
      ← complementChartVolume_eq_volumeForm]
    exact hb

/-- The left overlap restriction preserves the volume of its polynomial coordinates. -/
theorem complementOverlapLeft_volumeForm (i j : Fin (n + 2)) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) (n + 1)
        (complementChartVolume R f hf i) =
      volumeForm R (ComplementOverlapRing R (n + 1) f hf i j) := by
  simp only [complementChartVolume, formMapOfHom_exact_wedge,
    complementOverlapLeft_map, volumeForm, polynomialCoordinates]
  congr 1
  funext a
  congr 1
  rw [← complementOverlap_map R (n + 1) f hf i j, chartAlgEquivFin_coordinate]

/-- The oriented volume on the common overlap has faithful scalar coefficients. -/
theorem complementOverlap_orientedVolume_injective (i j : Fin (n + 2)) :
    Function.Injective (fun a : ComplementOverlapRing R (n + 1) f hf i j =>
      a • formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) (n + 1)
        ((-1 : ℤ) ^ (i : ℕ) • complementChartVolume R f hf i)) := by
  intro a b h
  let O := ComplementOverlapRing R (n + 1) f hf i j
  have hu : IsUnit ((((-1 : ℤ) ^ (i : ℕ)) : ℤ) : O) := by
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact (isUnit_one.neg).pow _
  apply hu.mul_right_cancel
  apply volumeForm_smul_injective R O (complementOverlapPolynomial R (n + 1) f hf i j)
  simpa only [map_zsmul, complementOverlapLeft_volumeForm,
    ← Int.cast_smul_eq_zsmul O, smul_smul] using h

set_option maxHeartbeats 1600000 in
/-- Compatibility of actual top forms forces the scalar Jacobian transition. -/
theorem complementCompatibleVolumeCoefficients_transition
    (w : complementCompatibleForms R f hf (n + 1))
    (a : ∀ i : Fin (n + 2), ComplementChartRing R (n + 1) f hf i)
    (ha : ∀ i, w.val i = (-1 : ℤ) ^ (i : ℕ) •
      (a i • complementChartVolume R f hf i)) (i j : Fin (n + 2)) :
    complementOverlapLeft R (n + 1) f hf i j (a i) *
        complementOverlapScale R (n + 1) f hf i j ^ (n + 2) =
      complementOverlapRight R (n + 1) f hf i j (a j) := by
  let O := ComplementOverlapRing R (n + 1) f hf i j
  let L := complementOverlapLeft R (n + 1) f hf i j
  let M := complementOverlapRight R (n + 1) f hf i j
  apply formMapOfHom_coefficients_eq R _ _ O L M (a i) (a j)
    (complementOverlapScale R (n + 1) f hf i j ^ (n + 2))
    ((-1 : ℤ) ^ (i : ℕ)) ((-1 : ℤ) ^ (j : ℕ))
    (complementChartVolume R f hf i) (complementChartVolume R f hf j)
    (complementOverlap_volume R f hf i j)
    (complementOverlap_orientedVolume_injective R f hf i j)
  exact (congrArg (formMapOfHom R _ O L (n + 1)) (ha i)).symm.trans
    ((w.property i j).trans (congrArg (formMapOfHom R _ O M (n + 1)) (ha j)))

end Projective.DifferentialForms
