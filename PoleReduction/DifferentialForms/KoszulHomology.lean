import PoleReduction.DifferentialForms.KoszulCoordinatePowers
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The Koszul exactness statements in mathlib's homology API -/

noncomputable section
open CategoryTheory MvPolynomial

namespace Projective.Koszul

universe u v
variable {R : Type u} [CommRing R]

theorem exactAt_of_functionExact (M : ModuleCat.{v} R) (xs : List R) (k : ℤ)
    (h : Function.Exact (((complex M xs).d (k + 1) k).hom)
      (((complex M xs).d k (k - 1)).hom)) :
    (complex M xs).ExactAt k := by
  rw [(complex M xs).exactAt_iff' (k + 1) k (k - 1) (by simp) (by simp)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr h

theorem homology_isZero_above_of_regular_in_ideal (M : ModuleCat.{v} R) (xs us : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (k : ℤ)
    (hk : (xs.length : ℤ) - (us.length : ℤ) < k) :
    Limits.IsZero ((complex M xs).homology k) :=
  (exactAt_of_functionExact M xs k
    (complex_exact_above_of_regular_in_ideal M xs us hreg hmem k hk)).isZero_homology

/-- Positive Koszul homology vanishes for n polynomials in n variables whenever
their ideal contains a power of every coordinate. -/
theorem homology_isZero_positive_of_coordinate_powers {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (k : ℤ) (hk : 0 < k) :
    Limits.IsZero
      ((complex (ModuleCat.of _ (MvPolynomial (Fin n) R)) (List.ofFn g)).homology k) :=
  (exactAt_of_functionExact _ _ k
    (complex_exact_positive_of_coordinate_powers_fin g hpowers k hk)).isZero_homology

theorem jacobian_homology_isZero_positive_of_coordinate_powers {n : ℕ}
    (f : MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (k : ℤ) (hk : 0 < k) :
    Limits.IsZero
      ((complex (ModuleCat.of _ (MvPolynomial (Fin n) R))
        (List.ofFn fun j => pderiv j f)).homology k) :=
  homology_isZero_positive_of_coordinate_powers (fun j => pderiv j f) hpowers k hk

end Projective.Koszul
