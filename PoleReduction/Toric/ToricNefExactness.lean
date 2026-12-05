import PoleReduction.Toric.ToricLineSheafSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Positive homology of toric numerator cochains

The complete fan gives supported primitives for arbitrary compatible support data.
The coefficient equivalence preserves the alternating differential, so these
primitives prove exactness of the literal numerator complex over any commutative ring.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech ToricVanishing ConvexNerve

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Q : Finset (s → ℤ)} (a : F.CartierSupportData Q) [LinearOrder F.Cone]

private lemma numeratorCoefficients_delta (d : ℕ)
    (x : Cochains (fun I => F.Numerators a I) d) :
    commonDelta R ((s → ℤ) →₀ R) d (fun I => (x I).val.coeff) =
      fun I => (F.numeratorDelta a d x I).val.coeff := by
  exact LinearMap.congr_fun (delta_map R (fun I => F.Numerators a I)
    (fun h => F.numeratorRestriction a h) (fun _ => (s → ℤ) →₀ R)
    (fun _ => LinearMap.id)
    (fun I => (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
      (F.Numerators a I).subtype) (fun _ _ => rfl) d) x

private lemma numeratorDelta_primitive (d : ℕ)
    (x : Cochains (fun I => F.Numerators a I) (d + 1))
    (hx : F.numeratorDelta a (d + 1) x = 0) :
    ∃ y : Cochains (fun I => F.Numerators a I) d, F.numeratorDelta a d y = x := by
  have hc : commonDelta R ((s → ℤ) →₀ R) (d + 1)
      (fun I => (x I).val.coeff) = 0 := by
    rw [numeratorCoefficients_delta, hx]
    rfl
  obtain ⟨y, hy, hyQ⟩ := exists_primitive R R (dualFunctional F.basis)
    (complete_of_lattice F.basis F.complete) Q d (fun I => (x I).val.coeff) hc
    (fun I => (x I).property)
  let z : Cochains (fun I => F.Numerators a I) d :=
    fun I => ⟨AddMonoidAlgebra.ofCoeff (y I), hyQ I⟩
  refine ⟨z, ?_⟩
  funext I
  apply Subtype.ext
  apply (AddMonoidAlgebra.coeffLinearEquiv R).injective
  exact (congrFun (numeratorCoefficients_delta F a d z) I).symm.trans (congrFun hy I)

private lemma numeratorCech_exactAt (d : ℕ) : (F.numeratorCech a).ExactAt (d + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ d (d + 1) (d + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    numeratorCech, DifferentialForms.linearCochainComplex]
  rw [show d + 2 = (d + 1) + 1 from rfl]
  simp only [CochainComplex.of_d]
  intro x hx
  exact numeratorDelta_primitive F a d x hx

/-- The numerator complex has zero homology in every positive degree. -/
theorem numeratorCech_homology_isZero (r : ℕ) (hr : 0 < r) :
    IsZero ((F.numeratorCech a).homology r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact (numeratorCech_exactAt F a d).isZero_homology

end Projective.ToricChart.SmoothFan
