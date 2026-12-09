import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Additive sums in restricted module sheaves

The underlying additive groups of restriction agree with the groups of
sections on the image open.  This identity is checked before specializing
the sheaf or its open immersion.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators

namespace Projective.ToricLogRestrictedSums

/-- Integer linear combinations have the same underlying section before
and after identifying restriction with sections on the image open. -/
theorem sum_zsmul {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (U : Y.Opens) {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (w : ι → (M.restrict j).val.obj (op U)) :
    (show M.val.obj (op (j ''ᵁ U)) from ∑ i, a i • w i) =
      ∑ i, a i • (show M.val.obj (op (j ''ᵁ U)) from w i) := by
  rfl

/-- Transport an integer linear combination to an equal image open, using
pointwise equality of the underlying sections. -/
theorem sum_zsmul_heq {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (U : Y.Opens) (V : X.Opens) (hV : j ''ᵁ U = V)
    {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (w : ι → (M.restrict j).val.obj (op U)) (v : ι → M.val.obj (op V))
    (h : ∀ i, HEq (w i) (v i)) :
    HEq (∑ i, a i • w i) (∑ i, a i • v i) := by
  subst V
  have hw : (fun i => (show M.val.obj (op (j ''ᵁ U)) from w i)) = v :=
    funext fun i => eq_of_heq (h i)
  rw [← hw]
  exact heq_of_eq (sum_zsmul j M U a w)

#print axioms sum_zsmul
#print axioms sum_zsmul_heq

end Projective.ToricLogRestrictedSums
