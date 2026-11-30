import PoleReduction.DifferentialForms.KoszulHilbertSeries
import PoleReduction.DifferentialForms.KoszulHomogeneousReduction

/-! # The full quotient as the sum of its homogeneous pieces -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

variable {R σ ι : Type*} [CommRing R]

/-- A homogeneous component of an element of a homogeneously generated ideal
belongs to the same ideal. -/
theorem weightedComponent_mem_ideal_mixed [Finite ι]
    (g : ι → MvPolynomial σ R) (d : ι → ℕ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span (Set.range g)) (q : ℤ) :
    weightedHomogeneousComponent (1 : σ → ℤ) q p ∈ Ideal.span (Set.range g) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ R)).mp hp
  rw [← hc, map_sum]
  apply Submodule.sum_mem
  intro i _
  have he := weighted_component_mul (homogeneous_int_of_nat (hg i)) (c i) (q - d i)
  have he' : weightedHomogeneousComponent (1 : σ → ℤ) q (c i • g i) =
      weightedHomogeneousComponent (1 : σ → ℤ) (q - d i) (c i) * g i := by
    simpa only [sub_add_cancel, smul_eq_mul, mul_comm] using he
  rw [he']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- A degree projection preserves an ideal generated in one degree. -/
theorem weightedComponent_mem_ideal [Finite ι]
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span (Set.range g)) (q : ℤ) :
    weightedHomogeneousComponent (1 : σ → ℤ) q p ∈ Ideal.span (Set.range g) :=
  weightedComponent_mem_ideal_mixed g (fun _ => d) hg hp q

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

variable {K : Type*} [Field K] {n : ℕ}

/-- The sharp cutoff makes the finite sum of homogeneous pieces surjective. -/
theorem sumQuotientPieces_surjective
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) :
    Function.Surjective (sumQuotientPieces (Ideal.span (Set.range g)) (n * (d - 1))) := by
  classical
  let I := Ideal.span (Set.range g)
  let B := n * (d - 1)
  let L := sumQuotientPieces I B
  intro z
  change z ∈ LinearMap.range L
  refine Submodule.Quotient.induction_on I z ?_
  intro p
  change I.mkQ p ∈ LinearMap.range L
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simpa only [map_add] using (LinearMap.range L).add_mem hp hr
  | monomial u a =>
    by_cases hu : u.degree ≤ B
    · let q : Fin (B + 1) := ⟨u.degree, by omega⟩
      let y : quotientPiece I (q.val : ℤ) :=
        ⟨I.mkQ (monomial u a),
          ⟨⟨monomial u a, homogeneous_int_of_nat (isHomogeneous_monomial a rfl)⟩, rfl⟩⟩
      let x : (j : Fin (B + 1)) → quotientPiece I (j.val : ℤ) := Pi.single q y
      refine ⟨x, ?_⟩
      change (∑ j, (x j).val) = I.mkQ (monomial u a)
      rw [Finset.sum_eq_single q]
      · simp [x, y]
      · intro j _ hj
        simp [x, Pi.single_eq_of_ne hj]
      · simp
    · have hm := homogeneous_mem_ideal_above g hpowers d hg (monomial u a) u.degree
        (isHomogeneous_monomial a rfl) (by omega)
      have hz : I.mkQ (monomial u a) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hm
      rw [hz]
      exact (LinearMap.range L).zero_mem

/-- The entire quotient is linearly equivalent to its finite family of graded pieces. -/
def quotientGradedEquiv
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) :
    ((q : Fin (n * (d - 1) + 1)) →
      quotientPiece (Ideal.span (Set.range g)) (q.val : ℤ)) ≃ₗ[K]
        MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range g) :=
  LinearEquiv.ofBijective _ ⟨sumQuotientPieces_injective g d hg _,
    sumQuotientPieces_surjective g hpowers d hg⟩

/-- Finiteness of the full polynomial quotient. -/
theorem quotient_finite_of_coordinate_powers
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) :
    Module.Finite K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range g)) :=
  Module.Finite.of_surjective _ (sumQuotientPieces_surjective g hpowers d hg)

/-- Dimension of the entire quotient, including all homogeneous degrees. -/
theorem finrank_quotient_of_coordinate_powers
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range g)) = d ^ n := by
  rw [← (quotientGradedEquiv g hpowers d hg).finrank_eq, Module.finrank_pi_fintype]
  exact (Fin.sum_univ_eq_sum_range
    (fun q => hilbertFunction (Ideal.span (Set.range g)) (q : ℤ)) _).trans
      (sum_hilbertFunction g hpowers d hg)

/-- The full Jacobian quotient has dimension (D-1)^n. -/
theorem finrank_jacobian_quotient {D : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f)) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸
      Ideal.span (Set.range fun j => pderiv j f)) = (D - 1) ^ n :=
  finrank_quotient_of_coordinate_powers (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv)

end Projective.Koszul
