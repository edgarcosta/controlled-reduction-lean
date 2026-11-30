import PoleReduction.DifferentialForms.KoszulHilbertSeries
import PoleReduction.DifferentialForms.KoszulHomogeneousReduction

/-! # Homogeneous quotient pieces and their sum -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

variable {R σ ι : Type*} [CommRing R]

/-- A homogeneous component of an element of a homogeneously generated ideal
belongs to the same ideal. -/
theorem weightedComponent_mem_ideal [Finite ι]
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span (Set.range g)) (q : ℤ) :
    weightedHomogeneousComponent (1 : σ → ℤ) q p ∈ Ideal.span (Set.range g) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).mp hp
  rw [← hc, map_sum]
  apply Submodule.sum_mem
  intro i _
  have he := weighted_component_mul (homogeneous_int_of_nat (hg i)) (c i) (q - d)
  have he' : weightedHomogeneousComponent (1 : σ → ℤ) q (c i • g i) =
      weightedHomogeneousComponent (1 : σ → ℤ) (q - d) (c i) * g i := by
    simpa only [sub_add_cancel, smul_eq_mul, mul_comm] using he
  rw [he']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- Sum the quotient classes in degrees zero through B. -/
def sumQuotientPieces (I : Ideal (MvPolynomial σ R)) (B : ℕ) :
    ((q : Fin (B + 1)) → quotientPiece I (q.val : ℤ)) →ₗ[R] MvPolynomial σ R ⧸ I where
  toFun x := ∑ q, (x q).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

/-- Distinct homogeneous quotient pieces are independent. -/
theorem sumQuotientPieces_injective [Finite ι]
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (B : ℕ) :
    Function.Injective (sumQuotientPieces (Ideal.span (Set.range g)) B) := by
  classical
  let I := Ideal.span (Set.range g)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  choose p hp using fun q => (x q).property
  have hsum : I.mkQ (∑ q, (p q).val) = 0 := by
    rw [map_sum]
    convert hx using 1
    exact Finset.sum_congr rfl (fun q _ => hp q)
  have hmem := (Submodule.Quotient.mk_eq_zero I).mp hsum
  funext q
  apply Subtype.ext
  have he : weightedHomogeneousComponent (1 : σ → ℤ) (q.val : ℤ)
      (∑ j, (p j).val) = (p q).val := by
    rw [map_sum, Finset.sum_eq_single q]
    · exact (p q).property.weightedHomogeneousComponent_same
    · intro j _ hj
      exact (p j).property.weightedHomogeneousComponent_ne _
        (by
          intro h
          apply hj
          apply Fin.ext
          exact_mod_cast h.symm)
    · simp
  have hq := weightedComponent_mem_ideal g d hg hmem (q.val : ℤ)
  rw [he] at hq
  change (x q).val = 0
  rw [← hp q]
  exact (Submodule.Quotient.mk_eq_zero I).mpr hq

end Projective.Koszul
