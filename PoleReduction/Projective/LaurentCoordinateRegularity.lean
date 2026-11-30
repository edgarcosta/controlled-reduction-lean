import PoleReduction.Projective.HomogeneousLaurentReconstruction

/-! # Coordinate localization and Laurent regularity

The exponent criterion for regularity is exactly the image of the actual
localization at a homogeneous coordinate. Hence the homogeneous Laurent
reconstruction theorem applies to simultaneous regularity in those actual
coordinate localizations, not just to a formal coefficient condition.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

/-- Ordinary polynomial images have no negative Laurent exponents. -/
theorem polynomialToLaurent_nonnegative (b : MvPolynomial ι R) :
    ∀ v : ι → ℤ, (CHK.polynomialToLaurent R b).coeff v ≠ 0 → ∀ i : ι, 0 ≤ v i := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc =>
    intro v hv i
    have hv' : (CHK.polynomialToLaurent R b).coeff v +
        (CHK.polynomialToLaurent R c).coeff v ≠ 0 := by simpa using hv
    by_cases h : (CHK.polynomialToLaurent R b).coeff v = 0
    · exact hc v (by simpa only [h, zero_add] using hv') i
    · exact hb v h i
  | monomial e c =>
    intro v hv i
    rw [CHK.polynomialToLaurent_monomial] at hv
    by_cases he : (fun j => (e j : ℤ)) = v
    · rw [← he]
      exact Int.natCast_nonneg _
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right he] at hv
      exact (hv rfl).elim

/-- The polynomial embedding preserves integer homogeneous degree. -/
theorem polynomialToLaurent_homogeneous (b : MvPolynomial ι R) (q : ℤ)
    (hb : b.IsWeightedHomogeneous (1 : ι → ℤ) q) :
    LaurentHomogeneous R (CHK.polynomialToLaurent R b) q := by
  intro v hv
  let e : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (v i).toNat)
  have he : (fun i => (e i : ℤ)) = v := by
    funext i
    exact Int.toNat_of_nonneg (polynomialToLaurent_nonnegative R b v hv i)
  rw [← he, CHK.polynomialToLaurent_coeff] at hv
  have hh := hb hv
  rw [Koszul.weight_one_int, Finsupp.degree_eq_sum, Nat.cast_sum] at hh
  rw [← he]
  exact hh

/-- Polynomial images are regular in every homogeneous coordinate chart. -/
theorem polynomialToLaurent_chartRegular (b : MvPolynomial ι R) (i : ι) :
    LaurentChartRegular R (CHK.polynomialToLaurent R b) i :=
  fun v hv j _ => polynomialToLaurent_nonnegative R b v hv j

/-- A homogeneous polynomial image is characterized by homogeneous degree
and simultaneous regularity in the coordinate charts. -/
theorem exists_homogeneous_polynomial_iff_chart_regular [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R) (q : ℤ) :
    (∃ b : MvPolynomial ι R,
      b.IsWeightedHomogeneous (1 : ι → ℤ) q ∧ CHK.polynomialToLaurent R b = h) ↔
      LaurentHomogeneous R h q ∧ ∀ i, LaurentChartRegular R h i := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨polynomialToLaurent_homogeneous R b q hb,
      polynomialToLaurent_chartRegular R b⟩
  · rintro ⟨hhom, hreg⟩
    exact (existsUnique_homogeneous_polynomial_of_chart_regular R h q hhom hreg).exists

/-- A coordinate power maps to its literal Laurent monomial. -/
theorem polynomialToLaurent_coordinate_pow (i : ι) (m : ℕ) :
    CHK.polynomialToLaurent R ((X i : MvPolynomial ι R) ^ m) =
      AddMonoidAlgebra.single (Pi.single i (m : ℤ)) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, CHK.polynomialToLaurent_monomial]
  congr 1
  funext j
  by_cases h : i = j
  · subst j
    simp
  · simp [Ne.symm h]

/-- Clearing a power of the selected coordinate guarantees regularity on its chart. -/
theorem laurentChartRegular_of_coordinate_clearing
    (h : CHK.LaurentRing (ι := ι) R) (i : ι) (m : ℕ) (b : MvPolynomial ι R)
    (hb : AddMonoidAlgebra.single (Pi.single i (m : ℤ)) 1 * h =
      CHK.polynomialToLaurent R b) : LaurentChartRegular R h i := by
  intro v hv j hji
  have hc : (CHK.polynomialToLaurent R b).coeff (Pi.single i (m : ℤ) + v) ≠ 0 := by
    rw [← hb, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    exact hv
  have hp := polynomialToLaurent_nonnegative R b _ hc j
  simpa only [Pi.add_apply, Pi.single_eq_of_ne hji, zero_add] using hp

/-- A Laurent expression regular on one chart has a denominator involving only its coordinate. -/
theorem exists_coordinate_clearing_of_laurentChartRegular
    (h : CHK.LaurentRing (ι := ι) R) (i : ι) (hr : LaurentChartRegular R h i) :
    ∃ (m : ℕ) (b : MvPolynomial ι R),
      AddMonoidAlgebra.single (Pi.single i (m : ℤ)) 1 * h =
        CHK.polynomialToLaurent R b := by
  classical
  let m : ℕ := ∑ v ∈ h.coeff.support, (-v i).toNat
  let t : ι → ℤ := Pi.single i (m : ℤ)
  let h' : CHK.LaurentRing (ι := ι) R := AddMonoidAlgebra.single t 1 * h
  have hp : ∀ v : ι → ℤ, h'.coeff v ≠ 0 → ∀ j : ι, 0 ≤ v j := by
    intro v hv j
    have he : h.coeff (-t + v) ≠ 0 := by
      simpa only [h', AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using hv
    by_cases hji : j = i
    · subst j
      have hi := CHK.clearingShift_nonnegative R h (-t + v)
        (Finsupp.mem_support_iff.mpr he) i
      change (m : ℤ) + (-t + v) i ≥ 0 at hi
      simpa only [Pi.add_apply, Pi.neg_apply, t, Pi.single_eq_same, add_neg_cancel_left] using hi
    · have hj := hr (-t + v) he j hji
      simpa only [Pi.add_apply, Pi.neg_apply, t, Pi.single_eq_of_ne hji, neg_zero,
        zero_add] using hj
  exact ⟨m, CHK.clearedPolynomial R h',
    (polynomialToLaurent_clearedPolynomial_of_nonnegative R h' hp).symm⟩

/-- The actual localization at one homogeneous coordinate embeds into Laurent functions. -/
def coordinateLocalizationToLaurent (i : ι) :
    Localization.Away (X i : MvPolynomial ι R) →ₐ[R] CHK.LaurentRing (ι := ι) R :=
  IsLocalization.Away.liftAlgHom (X i) (f := CHK.polynomialToLaurent R)
    (by
      simpa only [CHK.polynomialToLaurent, aeval_X] using
        (CHK.laurentCoordinateUnit R i).isUnit)

omit [Fintype ι] in
@[simp]
theorem coordinateLocalizationToLaurent_base (i : ι) (b : MvPolynomial ι R) :
    coordinateLocalizationToLaurent R i
        (algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) b) =
      CHK.polynomialToLaurent R b := by
  simp [coordinateLocalizationToLaurent]

/-- The actual coordinate-localization map is injective over any commutative base. -/
theorem coordinateLocalizationToLaurent_injective (i : ι) :
    Function.Injective (coordinateLocalizationToLaurent R i) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (.powers (X i : MvPolynomial ι R))
    (coordinateLocalizationToLaurent R i).toRingHom).mpr
  intro b c
  constructor
  · exact congrArg (coordinateLocalizationToLaurent R i)
  · intro h
    change coordinateLocalizationToLaurent R i
        (algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) b) =
      coordinateLocalizationToLaurent R i
        (algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) c) at h
    rw [coordinateLocalizationToLaurent_base, coordinateLocalizationToLaurent_base] at h
    exact congrArg (algebraMap (MvPolynomial ι R)
      (Localization.Away (X i : MvPolynomial ι R))) (CHK.polynomialToLaurent_injective R h)

/-- The image of the actual coordinate localization is exactly the chart-regular Laurent ring. -/
theorem mem_range_coordinateLocalizationToLaurent_iff
    (h : CHK.LaurentRing (ι := ι) R) (i : ι) :
    h ∈ Set.range (coordinateLocalizationToLaurent R i) ↔ LaurentChartRegular R h i := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (X i : MvPolynomial ι R) z
    have he := congrArg (coordinateLocalizationToLaurent R i) hb
    simp only [map_mul, map_pow, coordinateLocalizationToLaurent_base] at he
    rw [← map_pow, polynomialToLaurent_coordinate_pow] at he
    apply laurentChartRegular_of_coordinate_clearing R _ i m b
    exact (mul_comm _ _).trans he
  · intro hr
    obtain ⟨m, b, hb⟩ := exists_coordinate_clearing_of_laurentChartRegular R h i hr
    let s : Submonoid.powers (X i : MvPolynomial ι R) := ⟨X i ^ m, m, rfl⟩
    let z := IsLocalization.mk' (Localization.Away (X i : MvPolynomial ι R)) b s
    refine ⟨z, ?_⟩
    have hz := congrArg (coordinateLocalizationToLaurent R i)
      (IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial ι R)) b s)
    simp only [map_mul, coordinateLocalizationToLaurent_base] at hz
    change coordinateLocalizationToLaurent R i z *
      CHK.polynomialToLaurent R ((X i : MvPolynomial ι R) ^ m) =
        CHK.polynomialToLaurent R b at hz
    rw [polynomialToLaurent_coordinate_pow] at hz
    apply (CHK.latticeUnit R (Pi.single i (m : ℤ))).isUnit.mul_left_cancel
    change AddMonoidAlgebra.single (Pi.single i (m : ℤ)) 1 *
        coordinateLocalizationToLaurent R i z =
      AddMonoidAlgebra.single (Pi.single i (m : ℤ)) 1 * h
    exact (mul_comm _ _).trans (hz.trans hb.symm)

/-- The intersection of all coordinate localizations inside Laurent functions
is the ordinary polynomial ring; at least two coordinates are necessary. -/
theorem mem_all_coordinate_localizations_iff_polynomial [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R) :
    (∀ i, h ∈ Set.range (coordinateLocalizationToLaurent R i)) ↔
      h ∈ Set.range (CHK.polynomialToLaurent R) := by
  constructor
  · intro hr
    have hp := laurent_nonnegative_of_chart_regular R h
      (fun i => (mem_range_coordinateLocalizationToLaurent_iff R h i).mp (hr i))
    exact ⟨CHK.clearedPolynomial R h,
      polynomialToLaurent_clearedPolynomial_of_nonnegative R h hp⟩
  · rintro ⟨b, rfl⟩ i
    exact ⟨algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) b,
      coordinateLocalizationToLaurent_base R i b⟩

/-- The projective Laurent reconstruction uses actual coordinate-localization images. -/
theorem existsUnique_homogeneous_polynomial_of_coordinate_localizations [Nontrivial ι]
    (h : CHK.LaurentRing (ι := ι) R) (q : ℤ)
    (hhom : LaurentHomogeneous R h q)
    (hreg : ∀ i, h ∈ Set.range (coordinateLocalizationToLaurent R i)) :
    ∃! b : MvPolynomial ι R,
      b.IsWeightedHomogeneous (1 : ι → ℤ) q ∧ CHK.polynomialToLaurent R b = h :=
  existsUnique_homogeneous_polynomial_of_chart_regular R h q hhom
    (fun i => (mem_range_coordinateLocalizationToLaurent_iff R h i).mp (hreg i))

end Projective
