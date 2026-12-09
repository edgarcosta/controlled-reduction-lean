import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.Toric.ToricLogRestrictedSums
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Integer logarithmic combinations on an affine chart

Linearity is proved with the chart component as a parameter, before inserting
the inverse of the intrinsic affine comparison.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.CommonResidue
open scoped BigOperators

namespace Projective.ToricLogAffineCombinationTransport

/-- Pointwise logarithmic generator identities imply their integer linear
combinations on the chosen image open. -/
theorem inverse_combination
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {X : Scheme} (j : Spec (CommRingCat.of A) ⟶ X) [hj : IsOpenImmersion j]
    (M : X.Modules) {I : Type} (y : I → A)
    (φ : (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))).val.obj
        (op ⊤) ⟶ (M.restrict j).val.obj (op ⊤))
    (V : X.Opens) (hV : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) = V)
    {ι : Type} [Fintype ι] (a : ι → ℤ) (k : ι → I)
    (m : LogCotangent R A y)
    (hm : m = ∑ i, a i • LogCotangent.dlog R A y (k i))
    (w : ι → M.val.obj (op V))
    (h : ∀ i, HEq
      (φ ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A y))).hom (LogCotangent.dlog R A y (k i))))
      (w i)) :
    HEq (φ ((tilde.isoTop (R := CommRingCat.of A)
      (ModuleCat.of A (LogCotangent R A y))).hom m)) (∑ i, a i • w i) := by
  rw [hm]
  generalize hτ : (tilde.isoTop (R := CommRingCat.of A)
    (ModuleCat.of A (LogCotangent R A y))).hom = τ at h ⊢
  change HEq (φ.hom (τ.hom (∑ i, a i • LogCotangent.dlog R A y (k i)))) _
  simp only [map_sum, map_zsmul]
  exact ToricLogRestrictedSums.sum_zsmul_heq j M ⊤ V hV a
    (fun i => φ.hom (τ.hom (LogCotangent.dlog R A y (k i)))) w h

#print axioms inverse_combination

/-- The homogeneous version keeps the carrier used by the common affine
generator law until the restriction has been normalized. -/
theorem inverse_combination_on_image
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {X : Scheme} (j : Spec (CommRingCat.of A) ⟶ X) [hj : IsOpenImmersion j]
    (M : X.Modules) {I : Type} (y : I → A)
    (φ : (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))).val.obj
        (op ⊤) ⟶ (M.restrict j).val.obj (op ⊤))
    {ι : Type} [Fintype ι] (a : ι → ℤ) (k : ι → I)
    (m : LogCotangent R A y)
    (hm : m = ∑ i, a i • LogCotangent.dlog R A y (k i))
    (w : ι → M.val.obj (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens))))
    (h : ∀ i,
      φ ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A y))).hom (LogCotangent.dlog R A y (k i))) =
      w i) :
    HEq (φ ((tilde.isoTop (R := CommRingCat.of A)
      (ModuleCat.of A (LogCotangent R A y))).hom m)) (∑ i, a i • w i) := by
  exact inverse_combination R A j M y φ _ rfl a k m hm w
    (fun i => heq_of_eq (h i))

#print axioms inverse_combination_on_image

/-- Reindex the generator laws before specializing the affine comparison.
The label map is retained as a function in the pointwise premise. -/
theorem inverse_combination_reindex
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {X : Scheme} (j : Spec (CommRingCat.of A) ⟶ X) [hj : IsOpenImmersion j]
    (M : X.Modules) {I : Type} (y : I → A)
    (φ : (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))).val.obj
        (op ⊤) ⟶ (M.restrict j).val.obj (op ⊤))
    {L : Type} (e : L → I)
    (w : L → M.val.obj (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens))))
    (h : ∀ r,
      φ ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogCotangent R A y))).hom (LogCotangent.dlog R A y (e r))) =
      w r)
    {ι : Type} [Fintype ι] (a : ι → ℤ) (k : ι → L)
    (m : LogCotangent R A y)
    (hm : m = ∑ i, a i • LogCotangent.dlog R A y (e (k i))) :
    HEq (φ ((tilde.isoTop (R := CommRingCat.of A)
      (ModuleCat.of A (LogCotangent R A y))).hom m)) (∑ i, a i • w (k i)) := by
  exact inverse_combination_on_image R A j M y φ a (fun i => e (k i)) m hm
    (fun i => w (k i)) (fun i => h (k i))

#print axioms inverse_combination_reindex

end Projective.ToricLogAffineCombinationTransport
