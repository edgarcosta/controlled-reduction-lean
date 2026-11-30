import PoleReduction.Projective.HomogeneousCoordinateSections
import PoleReduction.DifferentialForms.DehomogenizedPoleReduction
import PoleReduction.DifferentialForms.ChartCoordinates

/-! # Homogeneous Laurent transport of actual affine chart polynomials

An affine polynomial on chart `i` is evaluated at the actual ratios `X_j / X_i`
and multiplied by `X_i^q`. This transport is injective, has total degree `q`,
and belongs to the actual coordinate localization. On the dehomogenization of
a homogeneous polynomial it recovers the original polynomial exactly.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The exponent of an affine monomial transported with homogeneous degree `q`. -/
def chartLaurentExponent (i : Fin (n + 2)) (q : ℤ) (e : Fin (n + 1) →₀ ℕ) :
    Fin (n + 2) → ℤ :=
  Pi.single i q + ∑ j, (e j : ℤ) •
    (Pi.single (i.succAbove j) 1 - Pi.single i 1)

@[simp]
theorem chartLaurentExponent_self (i : Fin (n + 2)) (q : ℤ)
    (e : Fin (n + 1) →₀ ℕ) :
    chartLaurentExponent i q e i = q - ∑ j, (e j : ℤ) := by
  simp [chartLaurentExponent]
  ring

@[simp]
theorem chartLaurentExponent_succAbove (i : Fin (n + 2)) (q : ℤ)
    (e : Fin (n + 1) →₀ ℕ) (j : Fin (n + 1)) :
    chartLaurentExponent i q e (i.succAbove j) = e j := by
  simp [chartLaurentExponent, Pi.single_apply, Fin.succAbove_ne,
    Fin.succAbove_right_injective.eq_iff]

theorem chartLaurentExponent_sum (i : Fin (n + 2)) (q : ℤ)
    (e : Fin (n + 1) →₀ ℕ) : ∑ j, chartLaurentExponent i q e j = q := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem chartLaurentExponent_injective (i : Fin (n + 2)) (q : ℤ) :
    Function.Injective (chartLaurentExponent i q) := by
  intro e e' h
  apply Finsupp.ext
  intro j
  have hj := congrFun h (i.succAbove j)
  simpa only [chartLaurentExponent_succAbove, Int.natCast_inj] using hj

/-- Evaluate affine coordinates at the actual Laurent ratios on chart `i`. -/
def chartPolynomialToLaurent (i : Fin (n + 2)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] CHK.LaurentRing (ι := Fin (n + 2)) R :=
  aeval (fun j => (CHK.latticeUnit R
    (Pi.single (i.succAbove j) 1 - Pi.single i 1) :
      CHK.LaurentRing (ι := Fin (n + 2)) R))

/-- Homogeneous transport uses the literal unit `X_i^q`, including negative degrees. -/
def normalizeLaurent (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 1)) R) : CHK.LaurentRing (ι := Fin (n + 2)) R :=
  (CHK.latticeUnit R (Pi.single i q) : CHK.LaurentRing (ι := Fin (n + 2)) R) *
    chartPolynomialToLaurent R i b

@[simp]
theorem normalizeLaurent_zero (i : Fin (n + 2)) (q : ℤ) :
    normalizeLaurent R i q 0 = 0 := by simp [normalizeLaurent]

@[simp]
theorem normalizeLaurent_add (i : Fin (n + 2)) (q : ℤ)
    (b c : MvPolynomial (Fin (n + 1)) R) :
    normalizeLaurent R i q (b + c) = normalizeLaurent R i q b + normalizeLaurent R i q c := by
  simp [normalizeLaurent, mul_add]

theorem normalizeLaurent_monomial (i : Fin (n + 2)) (q : ℤ)
    (e : Fin (n + 1) →₀ ℕ) (c : R) :
    normalizeLaurent R i q (monomial e c) =
      AddMonoidAlgebra.single (chartLaurentExponent i q e) c := by
  rw [normalizeLaurent, chartPolynomialToLaurent, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hp : (∏ j, (CHK.latticeUnit R
      (Pi.single (i.succAbove j) 1 - Pi.single i 1) :
        CHK.LaurentRing (ι := Fin (n + 2)) R) ^ e j) =
      (CHK.latticeUnit R (∑ j, (e j : ℤ) •
        (Pi.single (i.succAbove j) 1 - Pi.single i 1)) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) := by
    rw [CHK.latticeUnit_sum, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [CHK.latticeUnit_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hp]
  change (AddMonoidAlgebra.single (Pi.single i q) (1 : R) :
      CHK.LaurentRing (ι := Fin (n + 2)) R) *
      (AddMonoidAlgebra.single (0 : Fin (n + 2) → ℤ) c *
        AddMonoidAlgebra.single (∑ j, (e j : ℤ) •
          (Pi.single (i.succAbove j) 1 - Pi.single i 1)) (1 : R)) = _
  simp [chartLaurentExponent]

/-- Every transported polynomial has exactly the prescribed homogeneous degree. -/
theorem normalizeLaurent_homogeneous (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 1)) R) : LaurentHomogeneous R (normalizeLaurent R i q b) q := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc =>
    rw [← mem_homogeneousLaurentSubmodule_iff] at hb hc ⊢
    rw [normalizeLaurent_add]
    exact (homogeneousLaurentSubmodule R q).add_mem hb hc
  | monomial e c =>
    intro v hv
    rw [normalizeLaurent_monomial] at hv
    by_cases h : chartLaurentExponent i q e = v
    · rw [← h]
      exact chartLaurentExponent_sum i q e
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right h] at hv
      exact (hv rfl).elim

/-- No coordinate other than the chosen chart coordinate acquires a negative exponent. -/
theorem normalizeLaurent_chartRegular (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 1)) R) : LaurentChartRegular R (normalizeLaurent R i q b) i := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc =>
    intro v hv j hji
    have hv' : (normalizeLaurent R i q b).coeff v +
        (normalizeLaurent R i q c).coeff v ≠ 0 := by simpa using hv
    by_cases h : (normalizeLaurent R i q b).coeff v = 0
    · exact hc v (by simpa only [h, zero_add] using hv') j hji
    · exact hb v h j hji
  | monomial e c =>
    intro v hv j hji
    rw [normalizeLaurent_monomial] at hv
    by_cases h : chartLaurentExponent i q e = v
    · rw [← h]
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [chartLaurentExponent_succAbove]
      exact Int.natCast_nonneg _
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right h] at hv
      exact (hv rfl).elim

/-- The transported polynomial lies in the image of the actual coordinate localization. -/
theorem normalizeLaurent_mem_coordinateLocalization (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 1)) R) :
    normalizeLaurent R i q b ∈ Set.range (coordinateLocalizationToLaurent R i) :=
  (mem_range_coordinateLocalizationToLaurent_iff R _ i).mpr
    (normalizeLaurent_chartRegular R i q b)

/-- Transport preserves each affine polynomial coefficient at its explicit Laurent exponent. -/
theorem normalizeLaurent_coeff (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 1)) R) (e : Fin (n + 1) →₀ ℕ) :
    (normalizeLaurent R i q b).coeff (chartLaurentExponent i q e) = b.coeff e := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc => simp [hb, hc]
  | monomial e' c =>
    rw [normalizeLaurent_monomial]
    simp [Finsupp.single_apply, (chartLaurentExponent_injective i q).eq_iff]

/-- Affine polynomials remain distinct after homogeneous Laurent transport. -/
theorem normalizeLaurent_injective (i : Fin (n + 2)) (q : ℤ) :
    Function.Injective (normalizeLaurent R i q) := by
  intro b c h
  apply MvPolynomial.ext
  intro e
  rw [← normalizeLaurent_coeff R i q b e, ← normalizeLaurent_coeff R i q c e, h]

@[simp]
theorem chartPolynomialToLaurent_X (i : Fin (n + 2)) (j : Fin (n + 1)) :
    chartPolynomialToLaurent R i (X j) =
      ((CHK.laurentCoordinateUnit R i)⁻¹ :
        (CHK.LaurentRing (ι := Fin (n + 2)) R)ˣ) *
        (CHK.laurentCoordinateUnit R (i.succAbove j) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) := by
  simp [chartPolynomialToLaurent, CHK.laurentCoordinateUnit, CHK.latticeUnit,
    sub_eq_add_neg, add_comm]

/-- Dehomogenization followed by chart transport is scaling all homogeneous coordinates. -/
theorem chartPolynomialToLaurent_comp_dehomogenize (i : Fin (n + 2)) :
    (chartPolynomialToLaurent R i).comp (DifferentialForms.dehomogenize R i) =
      aeval (fun j =>
        ((CHK.laurentCoordinateUnit R i)⁻¹ :
          (CHK.LaurentRing (ι := Fin (n + 2)) R)ˣ) *
          (CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 2)) R)) := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · simp [AlgHom.comp_apply, DifferentialForms.dehomogenize_X_self]
  · simp [AlgHom.comp_apply, DifferentialForms.dehomogenize_X_succAbove]

theorem latticeUnit_coordinate_natPower (i : Fin (n + 2)) (q : ℕ) :
    (CHK.latticeUnit R (Pi.single i (q : ℤ)) : CHK.LaurentRing (ι := Fin (n + 2)) R) =
      (CHK.laurentCoordinateUnit R i : CHK.LaurentRing (ι := Fin (n + 2)) R) ^ q := by
  have he : (Pi.single i (q : ℤ) : Fin (n + 2) → ℤ) =
      (q : ℤ) • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [he, CHK.latticeUnit_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Homogenizing the actual dehomogenization recovers a homogeneous polynomial. -/
theorem normalizeLaurent_dehomogenize_nat (i : Fin (n + 2)) (q : ℕ)
    (b : MvPolynomial (Fin (n + 2)) R) (hb : b.IsHomogeneous q) :
    normalizeLaurent R i (q : ℤ) (DifferentialForms.dehomogenize R i b) =
      CHK.polynomialToLaurent R b := by
  have he := AlgHom.congr_fun (chartPolynomialToLaurent_comp_dehomogenize R i) b
  change chartPolynomialToLaurent R i (DifferentialForms.dehomogenize R i b) = _ at he
  rw [Hypersurface.aeval_mul_of_isHomogeneous R hb] at he
  rw [normalizeLaurent, he, latticeUnit_coordinate_natPower, ← mul_assoc, ← mul_pow,
    Units.mul_inv, one_pow, one_mul]
  rfl

/-- The recovery theorem allows arbitrary integer degrees, including the zero negative pieces. -/
theorem normalizeLaurent_dehomogenize (i : Fin (n + 2)) (q : ℤ)
    (b : MvPolynomial (Fin (n + 2)) R)
    (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q) :
    normalizeLaurent R i q (DifferentialForms.dehomogenize R i b) =
      CHK.polynomialToLaurent R b := by
  by_cases hzero : b = 0
  · simp [hzero]
  obtain ⟨e, he⟩ := MvPolynomial.exists_coeff_ne_zero hzero
  have hq : (e.degree : ℤ) = q := by
    simpa only [Koszul.weight_one_int] using hb he
  rw [← hq]
  apply normalizeLaurent_dehomogenize_nat
  intro e' he'
  have hh := hb he'
  rw [Koszul.weight_one_int, ← hq] at hh
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using Int.ofNat_inj.mp hh

/-- Clearing a natural-power transition gives the corresponding integer-weight equality. -/
theorem unit_weighted_transition (a b : Rˣ) (x y : R) (N M : ℕ)
    (h : x * (b / a : Rˣ) ^ N = y * (b / a : Rˣ) ^ M) :
    ((a ^ ((M : ℤ) - N) : Rˣ) : R) * x =
      ((b ^ ((M : ℤ) - N) : Rˣ) : R) * y := by
  let u : Rˣ := b / a
  change x * (u : R) ^ N = y * (u : R) ^ M at h
  have hp : (u : R) ^ M * ((u⁻¹ : Rˣ) : R) ^ N =
      ((u ^ ((M : ℤ) - N) : Rˣ) : R) := by
    simp only [zpow_sub, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.inv_pow_eq_pow_inv]
  have hxy : x = ((u ^ ((M : ℤ) - N) : Rˣ) : R) * y := by
    calc
      x = (x * (u : R) ^ N) * ((u⁻¹ : Rˣ) : R) ^ N := by
        rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
      _ = (y * (u : R) ^ M) * ((u⁻¹ : Rˣ) : R) ^ N := by rw [h]
      _ = _ := by rw [← hp]; ring
  rw [hxy, ← mul_assoc, ← Units.val_mul, ← mul_zpow]
  have hab : a * u = b := by simp [u, div_eq_mul_inv]
  rw [hab]

/-- Actual Laurent numerator transitions determine one common homogeneous expression. -/
theorem normalizeLaurent_eq_of_transition (i j : Fin (n + 2)) (M N : ℕ)
    (b c : MvPolynomial (Fin (n + 1)) R)
    (h : chartPolynomialToLaurent R i b *
        (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) ^ N =
      chartPolynomialToLaurent R j c *
        (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
          CHK.LaurentRing (ι := Fin (n + 2)) R) ^ M) :
    normalizeLaurent R i ((M : ℤ) - N) b =
      normalizeLaurent R j ((M : ℤ) - N) c := by
  have hunit : CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) =
      CHK.laurentCoordinateUnit R j / CHK.laurentCoordinateUnit R i := by
    apply Units.ext
    simp [CHK.latticeUnit, CHK.laurentCoordinateUnit, div_eq_mul_inv, sub_eq_add_neg]
  rw [hunit] at h
  have he := unit_weighted_transition (CHK.LaurentRing (ι := Fin (n + 2)) R)
    (CHK.laurentCoordinateUnit R i) (CHK.laurentCoordinateUnit R j)
    (chartPolynomialToLaurent R i b) (chartPolynomialToLaurent R j c) N M h
  have hpower (l : Fin (n + 2)) :
      CHK.laurentCoordinateUnit R l ^ ((M : ℤ) - N) =
        CHK.latticeUnit R (Pi.single l ((M : ℤ) - N)) := by
    rw [CHK.laurentCoordinateUnit, ← CHK.latticeUnit_zsmul]
    congr 1
    funext k
    simp [Pi.single_apply]
  simpa only [hpower, normalizeLaurent] using he

/-- A tuple satisfying the actual Laurent transition comes from one unique
homogeneous polynomial, with each original affine polynomial as its dehomogenization. -/
theorem existsUnique_homogeneous_polynomial_of_laurent_chart_transitions (M N : ℕ)
    (b : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R)
    (h : ∀ i j,
      chartPolynomialToLaurent R i (b i) *
          (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
            CHK.LaurentRing (ι := Fin (n + 2)) R) ^ N =
        chartPolynomialToLaurent R j (b j) *
          (CHK.latticeUnit R (Pi.single j 1 - Pi.single i 1) :
            CHK.LaurentRing (ι := Fin (n + 2)) R) ^ M) :
    ∃! B : MvPolynomial (Fin (n + 2)) R,
      B.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) ((M : ℤ) - N) ∧
        ∀ i, DifferentialForms.dehomogenize R i B = b i := by
  let q : ℤ := (M : ℤ) - N
  let t := normalizeLaurent R (0 : Fin (n + 2)) q (b 0)
  have ht (i : Fin (n + 2)) : t = normalizeLaurent R i q (b i) :=
    normalizeLaurent_eq_of_transition R 0 i M N (b 0) (b i) (h 0 i)
  have hhom : LaurentHomogeneous R t q := normalizeLaurent_homogeneous R 0 q (b 0)
  have hreg (i : Fin (n + 2)) : t ∈ Set.range (coordinateLocalizationToLaurent R i) := by
    rw [ht i]
    exact normalizeLaurent_mem_coordinateLocalization R i q (b i)
  obtain ⟨B, hB, huniq⟩ :=
    existsUnique_homogeneous_polynomial_of_coordinate_localizations R t q hhom hreg
  refine ⟨B, ⟨hB.1, ?_⟩, ?_⟩
  · intro i
    apply normalizeLaurent_injective R i q
    rw [normalizeLaurent_dehomogenize R i q B hB.1, hB.2, ht i]
  · intro C hC
    apply huniq C
    refine ⟨hC.1, ?_⟩
    rw [← normalizeLaurent_dehomogenize R (0 : Fin (n + 2)) q C hC.1, hC.2]

end Projective
