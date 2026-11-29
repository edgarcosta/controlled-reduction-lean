import PoleReduction.DifferentialForms.LaurentDenominatorClearing

/-! # Faithfulness of the polynomial-to-Laurent embedding

The canonical algebra map preserves every ordinary polynomial coefficient.
This proves injectivity over any commutative coefficient ring, without a domain
or field hypothesis.
-/

noncomputable section

namespace CHK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]

omit [Fintype ι] [DecidableEq ι] in
/-- Natural monomial exponents embed faithfully in the integer exponent lattice. -/
theorem naturalExponent_injective :
    Function.Injective (fun d : ι →₀ ℕ => (fun i => (d i : ℤ))) := by
  intro d e h
  apply Finsupp.ext
  intro i
  exact Int.ofNat_inj.mp (congrFun h i)

/-- The canonical Laurent map preserves each ordinary polynomial coefficient. -/
theorem polynomialToLaurent_coeff (f : MvPolynomial ι R) (d : ι →₀ ℕ) :
    (polynomialToLaurent R f).coeff (fun i => (d i : ℤ)) = f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial e c =>
    rw [polynomialToLaurent_monomial]
    simp [Finsupp.single_apply, naturalExponent_injective.eq_iff]

/-- The polynomial map into the actual Laurent group algebra is an embedding. -/
theorem polynomialToLaurent_injective : Function.Injective (polynomialToLaurent (ι := ι) R) := by
  intro f g h
  apply MvPolynomial.ext
  intro d
  rw [← polynomialToLaurent_coeff R f d, ← polynomialToLaurent_coeff R g d, h]

end CHK
