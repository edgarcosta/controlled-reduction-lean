import PoleReduction.DifferentialForms.KoszulGradedComplex
import PoleReduction.DifferentialForms.KoszulMonomialQuotient

/-! # Hilbert functions computed by the homogeneous Koszul complex -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

/-- The dimension cancellation in a finite exact augmented complex. -/
theorem alternating_sum_dimensions (a b : ℕ → ℕ) (h n : ℕ)
    (hzero : a 0 = h + b 0) (hstep : ∀ k, a (k + 1) = b k + b (k + 1)) (htop : b n = 0) :
    (h : ℤ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (a k : ℤ) := by
  have hsum (j : ℕ) :
      (∑ k ∈ Finset.range (j + 1), (-1 : ℤ) ^ k * (a k : ℤ)) =
        h + (-1 : ℤ) ^ j * (b j : ℤ) := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, hstep, Nat.cast_add, pow_succ]
      ring
  simpa [htop] using (hsum n).symm

variable {K σ : Type*} [Field K] [Finite σ]

/-- Dimension of the degree-m image in the actual polynomial quotient. -/
def hilbertFunction (I : Ideal (MvPolynomial σ K)) (m : ℤ) : ℕ :=
  Module.finrank K (quotientPiece I m)

/-- Euler's dimension formula for the exact homogeneous Koszul resolution. -/
theorem hilbertFunction_eq_alternating_sum_of_regular_in_ideal
    (xs us : List (MvPolynomial σ K))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (hlen : us.length = xs.length)
    (d : ℤ) (hxs : ∀ f ∈ xs, f.IsWeightedHomogeneous (1 : σ → ℤ) d) (m : ℤ) :
    (hilbertFunction (Ideal.ofList xs) m : ℤ) =
      ∑ k ∈ Finset.range (xs.length + 1), (-1 : ℤ) ^ k *
        (xs.length.choose k : ℤ) *
          (Module.finrank K (coefficientSpace K σ (m - (k : ℤ) * d)) : ℤ) := by
  let a (k : ℕ) := Module.finrank K (weightedTerm xs d m k)
  let b (k : ℕ) := Module.finrank K (LinearMap.range (weightedDifferential xs d hxs m k))
  have hzero : a 0 = hilbertFunction (Ideal.ofList xs) m + b 0 := by
    have hr := (weightedAugmentation xs d m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (weightedAugmentation_surjective xs d m),
      finrank_top,
      LinearMap.exact_iff.mp (weightedAugmentation_exact xs d hxs m)] at hr
    exact hr.symm
  have hstep (k : ℕ) : a (k + 1) = b k + b (k + 1) := by
    have hex := weighted_exact_above_of_regular_in_ideal xs us hreg hmem d hxs m k
      (by rw [hlen]; omega)
    have hr := (weightedDifferential xs d hxs m k).finrank_range_add_finrank_ker
    rw [LinearMap.exact_iff.mp hex] at hr
    exact hr.symm
  have htop : b xs.length = 0 := by
    have hd : Module.finrank K (weightedTerm xs d m (xs.length + 1)) = 0 := by
      have : Subsingleton (weightedTerm xs d m (xs.length + 1)) := ⟨fun z w => by
        apply Subtype.ext
        exact (eq_zero_of_degree_gt _ _ _ z.val z.property.1 (by omega)).trans
          (eq_zero_of_degree_gt _ _ _ w.val w.property.1 (by omega)).symm⟩
      exact Module.finrank_zero_of_subsingleton
    exact Nat.eq_zero_of_le_zero (hd ▸ (weightedDifferential xs d hxs m xs.length).finrank_range_le)
  have h := alternating_sum_dimensions a b (hilbertFunction (Ideal.ofList xs) m)
    xs.length hzero hstep htop
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [a, weightedTerm]
  rw [finrank_gradedPiece, Nat.cast_mul]
  ring

/-- The Hilbert function under coordinate-power containment, with all generators
of the same homogeneous degree. -/
theorem hilbertFunction_eq_alternating_sum_of_coordinate_powers {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℤ) :
    (hilbertFunction (Ideal.span (Set.range g)) m : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) *
        (Module.finrank K (coefficientSpace K (Fin n) (m - (k : ℤ) * (d : ℤ))) : ℤ) := by
  classical
  choose e he using hpowers
  have h := hilbertFunction_eq_alternating_sum_of_regular_in_ideal (List.ofFn g)
    ((List.finRange n).map fun i => X i ^ e i)
    (coordinate_powers_isWeaklyRegular _ (List.nodup_finRange n) e)
    (by
      rintro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      simpa only [ofList_ofFn_eq_span_range] using he i)
    (by simp) (d : ℤ)
    (by
      rintro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact homogeneous_int_of_nat (hg i)) m
  simpa only [ofList_ofFn_eq_span_range, List.length_ofFn] using h

/-- Equal numbers and degrees of generators give the same Hilbert function. -/
theorem hilbertFunction_eq_of_coordinate_powers {n : ℕ}
    (g h : Fin n → MvPolynomial (Fin n) K)
    (hgpow : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (hhpow : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range h))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (hh : ∀ i, (h i).IsHomogeneous d) (m : ℤ) :
    hilbertFunction (Ideal.span (Set.range g)) m =
      hilbertFunction (Ideal.span (Set.range h)) m := by
  have he := (hilbertFunction_eq_alternating_sum_of_coordinate_powers g hgpow d hg m).trans
    (hilbertFunction_eq_alternating_sum_of_coordinate_powers h hhpow d hh m).symm
  exact_mod_cast he

/-- Comparison with the coordinate-power ideal. -/
theorem hilbertFunction_eq_coordinate_power_ideal {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℤ) :
    hilbertFunction (Ideal.span (Set.range g)) m =
      hilbertFunction
        (Ideal.span (Set.range fun i : Fin n => (X i ^ d : MvPolynomial (Fin n) K))) m :=
  hilbertFunction_eq_of_coordinate_powers g (fun i => X i ^ d) hpowers
    (fun i => ⟨d, Ideal.subset_span (Set.mem_range_self i)⟩)
    d hg (fun i => isHomogeneous_X_pow i d) m

/-- The Hilbert function is the number of degree-m monomials with every exponent below d. -/
theorem hilbertFunction_eq_card_boundedMonomials {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℤ) :
    hilbertFunction (Ideal.span (Set.range g)) m = Nat.card (boundedMonomials (Fin n) d m) := by
  rw [hilbertFunction_eq_coordinate_power_ideal g hpowers d hg m]
  exact finrank_quotientPiece_coordinatePowerIdeal d m

/-- The degree-m quotient vanishes above n(d-1). -/
theorem hilbertFunction_eq_zero_above {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℤ)
    (hm : (n * (d - 1) : ℕ) < m) : hilbertFunction (Ideal.span (Set.range g)) m = 0 := by
  rw [hilbertFunction_eq_card_boundedMonomials g hpowers d hg m,
    boundedMonomials_eq_empty_of_gt d m (by simpa using hm)]
  simp

/-- The highest possibly nonzero homogeneous quotient piece is one-dimensional. -/
theorem hilbertFunction_top_eq_one {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d) :
    hilbertFunction (Ideal.span (Set.range g)) (n * (d - 1) : ℕ) = 1 := by
  rw [hilbertFunction_eq_card_boundedMonomials g hpowers d hg]
  have ht := boundedMonomials_top (σ := Fin n) d hd
  simp only [Fintype.card_fin] at ht
  rw [ht]
  simp

/-- Every homogeneous polynomial above the cutoff lies in the generated ideal. -/
theorem homogeneous_mem_ideal_above {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (p : MvPolynomial (Fin n) K) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (d - 1) < m) : p ∈ Ideal.span (Set.range g) := by
  let I := Ideal.span (Set.range g)
  have hzero : Module.finrank K (quotientPiece I (m : ℤ)) = 0 :=
    hilbertFunction_eq_zero_above g hpowers d hg m (by exact_mod_cast hm)
  have : Subsingleton (quotientPiece I (m : ℤ)) := Module.finrank_zero_iff.mp hzero
  let z : quotientPiece I (m : ℤ) := ⟨I.mkQ p, ⟨⟨p, homogeneous_int_of_nat hp⟩, rfl⟩⟩
  have hz := congrArg Subtype.val (Subsingleton.elim z 0)
  change I.mkQ p = 0 at hz
  exact (Submodule.Quotient.mk_eq_zero I).mp hz

/-- Hilbert-function formula for the homogeneous Jacobian quotient. -/
theorem jacobian_hilbertFunction_eq_card {n D : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (m : ℤ) :
    hilbertFunction (Ideal.span (Set.range fun j => pderiv j f)) m =
      Nat.card (boundedMonomials (Fin n) (D - 1) m) :=
  hilbertFunction_eq_card_boundedMonomials (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv) m

/-- The sharp algebraic degree cutoff for the Jacobian ideal. -/
theorem homogeneous_mem_jacobian_above {n D : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f))
    (p : MvPolynomial (Fin n) K) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (D - 2) < m) : p ∈ Ideal.span (Set.range fun j => pderiv j f) := by
  apply homogeneous_mem_ideal_above (fun j => pderiv j f) hpowers
    (D - 1) (fun _ => hf.pderiv) p m hp
  simpa only [Nat.sub_sub, Nat.reduceAdd] using hm

theorem jacobian_hilbertFunction_top_eq_one {n D : ℕ} (f : MvPolynomial (Fin n) K)
    (hD : 1 < D) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j f)) :
    hilbertFunction (Ideal.span (Set.range fun j => pderiv j f)) (n * (D - 2) : ℕ) = 1 := by
  simpa only [Nat.sub_sub, Nat.reduceAdd] using
    hilbertFunction_top_eq_one (fun j => pderiv j f) hpowers (D - 1) (by omega)
      (fun _ => hf.pderiv)

end Projective.Koszul
