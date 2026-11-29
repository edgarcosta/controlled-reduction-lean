import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Order.Fin.Basic

/-! # Literal cofactor coordinates on the exterior power of codimension one

The standard exterior basis is reindexed by its one omitted coordinate. This
identifies every form with a sum of the literal ordered coordinate cofactors,
and supplies the signed version used by projective Euler primitives.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

/-- Index an n-element subset of n+1 coordinates by its omitted coordinate. -/
def cofactorIndexEquiv (n : ℕ) : Fin (n + 1) ≃ Set.powersetCard (Fin (n + 1)) n :=
  Set.powersetCard.ofSingleton.trans (Set.powersetCard.compl (by simp))

theorem cofactorIndexEquiv_eq_orderEmbedding (n : ℕ) (i : Fin (n + 1)) :
    cofactorIndexEquiv n i =
      Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb i) := by
  apply SetLike.ext
  intro j
  simp only [cofactorIndexEquiv, Equiv.trans_apply, Set.powersetCard.mem_compl,
    Set.powersetCard.ofSingleton, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Fin.range_succAboveOrderEmb, Set.mem_compl_iff, Set.mem_singleton_iff]
  change (j ∉ ({i} : Finset (Fin (n + 1)))) ↔ j ≠ i
  simp only [Finset.mem_singleton]

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
variable {n : ℕ} (b : Module.Basis (Fin (n + 1)) A M)

/-- The actual cofactor basis, ordered by the missing coordinate. -/
def cofactorExteriorBasis : Module.Basis (Fin (n + 1)) A (⋀[A]^n M) :=
  (b.exteriorPower n).reindex (cofactorIndexEquiv n).symm

@[simp]
theorem cofactorExteriorBasis_apply (i : Fin (n + 1)) :
    cofactorExteriorBasis b i = exteriorPower.ιMulti A n (fun j => b (i.succAbove j)) := by
  rw [cofactorExteriorBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    cofactorIndexEquiv_eq_orderEmbedding, Equiv.symm_apply_apply]
  rfl

/-- Every codimension-one exterior form has unique literal ordered cofactor coefficients. -/
theorem cofactorExteriorBasis_sum_repr (w : ⋀[A]^n M) :
    ∑ i, (cofactorExteriorBasis b).repr w i •
      exteriorPower.ιMulti A n (fun j => b (i.succAbove j)) = w := by
  simpa only [cofactorExteriorBasis_apply] using (cofactorExteriorBasis b).sum_repr w

/-- The signed cofactor expansion used before Euler contraction. -/
theorem exists_signed_cofactor_coefficients (w : ⋀[A]^n M) :
    ∃ a : Fin (n + 1) → A,
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (a i • exteriorPower.ιMulti A n (fun j => b (i.succAbove j))) = w := by
  refine ⟨fun i => (-1 : ℤ) ^ (i : ℕ) • (cofactorExteriorBasis b).repr w i, ?_⟩
  apply Eq.trans _ (cofactorExteriorBasis_sum_repr b w)
  apply Finset.sum_congr rfl
  intro i _
  have hs : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (i : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← smul_assoc, smul_smul, hs, one_smul]

end Projective.DifferentialForms
