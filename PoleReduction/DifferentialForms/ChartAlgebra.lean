import PoleReduction.DifferentialForms.Hypersurface

/-!
# Polynomial dehomogenization on projective charts

The slice x_i = 1 has one variable for every index other than i. Evaluating the
homogeneous localization on this slice sends the chart equation f/x_i^d to the
usual dehomogenization of f. The induced quotient map respects the actual
principal equation ideals.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev SliceRing (i : Fin (n + 1)) := MvPolynomial {j : Fin (n + 1) // j ≠ i} R

/-- Substitution x_i = 1 into a polynomial ring in the remaining variables. -/
def dehomogenize (i : Fin (n + 1)) : Coordinates R n →+* SliceRing R n i :=
  eval₂Hom C (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)

@[simp]
theorem dehomogenize_self (i : Fin (n + 1)) :
    dehomogenize R n i (X i) = 1 := by
  simp [dehomogenize]

@[simp]
theorem dehomogenize_other (i : Fin (n + 1)) (j : {j : Fin (n + 1) // j ≠ i}) :
    dehomogenize R n i (X j.1) = X j := by
  simp [dehomogenize, j.2]

/-- The slice evaluation on the degree-zero homogeneous localization. -/
def dehomChart (i : Fin (n + 1)) : ChartRing R n i →+* SliceRing R n i :=
  (Localization.awayLift (dehomogenize R n i) (X i) (by simp)).comp
    (algebraMap (ChartRing R n i) (Localization.Away (X i : Coordinates R n)))

theorem dehomChart_mk (i : Fin (n + 1)) (k : ℕ) (g : Coordinates R n)
    (hg : g.IsHomogeneous k) :
    dehomChart R n i (Away.mk _ (isHomogeneous_X R i) k g (by simpa using hg)) =
      dehomogenize R n i g := by
  change Localization.awayLift (dehomogenize R n i) (X i) (by simp)
    (Localization.mk g ⟨X i ^ k, k, rfl⟩) = _
  rw [Localization.awayLift_mk (dehomogenize R n i) (X i) g 1 (by simp) k]
  simp

@[simp]
theorem dehomChart_equation {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) :
    dehomChart R n i (chartEquation R n f hf i) = dehomogenize R n i f :=
  dehomChart_mk R n i d f hf

abbrev SliceDivisorRing (f : Coordinates R n) (i : Fin (n + 1)) :=
  SliceRing R n i ⧸ Ideal.span {dehomogenize R n i f}

/-- The class map induced by evaluating the projective chart on x_i = 1. -/
def dehomDivisorChart {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : DivisorChartRing R n f hf i →+* SliceDivisorRing R n f i :=
  Ideal.quotientMap _ (dehomChart R n i) (by
    rw [Ideal.span_le]
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.subset_span (by simp))

@[simp]
theorem dehomDivisorChart_mk {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (g : ChartRing R n i) :
    dehomDivisorChart R n f hf i (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (dehomChart R n i g) := rfl

/-- Scaling all variables by r multiplies a homogeneous polynomial by r ^ k. -/
theorem aeval_mul_of_isHomogeneous {σ S : Type*} [CommRing S] [Algebra R S]
    {φ : MvPolynomial σ R} {k : ℕ} (hφ : φ.IsHomogeneous k) (r : S) (v : σ → S) :
    aeval (fun l ↦ r * v l) φ = r ^ k * aeval v φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hk : ∑ i ∈ s.support, s i = k := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

/-- The coordinate x_l / x_i of degree zero. -/
def chartCoordinate (i l : Fin (n + 1)) : ChartRing R n i :=
  Away.mk _ (isHomogeneous_X R i) 1 (X l) (by simpa using isHomogeneous_X R l)

/-- The inverse of slice evaluation: y_l goes to x_l / x_i. -/
def sliceToChart (i : Fin (n + 1)) : SliceRing R n i →+* ChartRing R n i :=
  eval₂Hom ((fromZeroRingHom _ _).comp (constants R n)) fun l ↦ chartCoordinate R n i l.1

set_option backward.isDefEq.respectTransparency false in
theorem val_sliceToChart_dehomogenize (i : Fin (n + 1)) {k : ℕ} (g : Coordinates R n)
    (hg : g.IsHomogeneous k) :
    (sliceToChart R n i (dehomogenize R n i g)).val =
      Localization.mk g ⟨X i ^ k, by use k⟩ := by
  set u : Fin (n + 1) → Localization.Away (X i : Coordinates R n) :=
    fun l ↦ Localization.mk (X l) ⟨X i, 1, pow_one _⟩
  have hcomp : (algebraMap (ChartRing R n i) (Localization.Away (X i : Coordinates R n))).comp
      ((sliceToChart R n i).comp (dehomogenize R n i)) =
      (eval₂Hom (algebraMap R _) u : Coordinates R n →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, sliceToChart, dehomogenize, coe_eval₂Hom, eval₂_C,
        HomogeneousLocalization.algebraMap_apply]
      exact (Localization.mk_one_eq_algebraMap _).trans
        (IsScalarTower.algebraMap_apply R (Coordinates R n) _ r).symm
    · intro l
      by_cases h : l = i
      · subst l
        simpa [u] using (Localization.mk_self (⟨X i, 1, pow_one _⟩ :
          Submonoid.powers (X i : Coordinates R n))).symm
      · simp only [RingHom.comp_apply, dehomogenize_other R n i ⟨l, h⟩, sliceToChart,
          coe_eval₂Hom, eval₂_X, chartCoordinate, HomogeneousLocalization.algebraMap_apply,
          Away.val_mk, u]
        simp only [pow_one]
  have hg' : (sliceToChart R n i (dehomogenize R n i g)).val = aeval u g := by
    simpa [MvPolynomial.aeval_def] using congr($hcomp g)
  rw [hg']
  have hscale : algebraMap (Coordinates R n) (Localization.Away (X i : Coordinates R n)) g =
      algebraMap (Coordinates R n) (Localization.Away (X i : Coordinates R n))
        (X i ^ k) * aeval u g := by
    rw [map_pow, ← aeval_mul_of_isHomogeneous R hg]
    conv_lhs => rw [show g = aeval X g by simp]
    change (IsScalarTower.toAlgHom R (Coordinates R n)
      (Localization.Away (X i : Coordinates R n))) (aeval X g) = _
    rw [comp_aeval_apply]
    apply congrArg (fun v : Fin (n + 1) → Localization.Away (X i : Coordinates R n) =>
      aeval v g)
    funext l
    simp only [u, IsScalarTower.coe_toAlgHom']
    simp only [← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq, hscale, mul_comm]

theorem sliceToChart_dehomChart (i : Fin (n + 1)) (z : ChartRing R n i) :
    sliceToChart R n i (dehomChart R n i z) = z := by
  obtain ⟨k, g, hg, rfl⟩ := Away.mk_surjective _ (isHomogeneous_X R i) z
  have hg' : g.IsHomogeneous k := by simpa using hg
  apply HomogeneousLocalization.val_injective
  rw [dehomChart_mk R n i k g hg', val_sliceToChart_dehomogenize R n i g hg']
  rfl

theorem dehomChart_sliceToChart (i : Fin (n + 1)) (y : SliceRing R n i) :
    dehomChart R n i (sliceToChart R n i y) = y := by
  suffices h : (dehomChart R n i).comp (sliceToChart R n i) = RingHom.id _ from congr($h y)
  apply MvPolynomial.ringHom_ext
  · intro r
    have : fromZeroRingHom (grading R n) _ (constants R n r) =
        Away.mk _ (isHomogeneous_X R i) 0 (C r) (by simpa using isHomogeneous_C _ r) := by
      apply HomogeneousLocalization.val_injective
      rfl
    simp only [RingHom.comp_apply, sliceToChart, coe_eval₂Hom, eval₂_C, RingHom.id_apply, this]
    rw [dehomChart_mk R n i 0 (C r) (isHomogeneous_C _ r)]
    simp [dehomogenize]
  · intro l
    simp only [RingHom.comp_apply, sliceToChart, coe_eval₂Hom, eval₂_X, RingHom.id_apply,
      chartCoordinate]
    rw [dehomChart_mk R n i 1 (X l.1) (isHomogeneous_X R l.1), dehomogenize_other]

/-- The standard chart ring is the polynomial ring on the slice x_i = 1. -/
def chartEquivSlice (i : Fin (n + 1)) : ChartRing R n i ≃+* SliceRing R n i :=
  RingEquiv.ofRingHom (dehomChart R n i) (sliceToChart R n i)
    (RingHom.ext (dehomChart_sliceToChart R n i))
    (RingHom.ext (sliceToChart_dehomChart R n i))

/-- The divisor chart ring is the slice ring modulo the dehomogenized equation. -/
def divisorChartEquivSlice {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : DivisorChartRing R n f hf i ≃+* SliceDivisorRing R n f i :=
  Ideal.quotientEquiv _ _ (chartEquivSlice R n i) (by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {dehomChart R n i _}
    rw [dehomChart_equation])


/-- The coefficient algebra on the degree-zero chart localization. -/
instance chartAlgebra (i : Fin (n + 1)) : Algebra R (ChartRing R n i) :=
  ((fromZeroRingHom (grading R n) _).comp (constants R n)).toAlgebra

@[simp]
theorem dehomChart_algebraMap (i : Fin (n + 1)) (r : R) :
    dehomChart R n i (algebraMap R (ChartRing R n i) r) = C r := by
  change dehomChart R n i (((fromZeroRingHom (grading R n) _).comp (constants R n)) r) = C r
  simpa only [sliceToChart, coe_eval₂Hom, eval₂_C] using
    dehomChart_sliceToChart R n i (C r)

/-- Dehomogenization respects the specified coefficient algebra. -/
def chartAlgEquivSlice (i : Fin (n + 1)) : ChartRing R n i ≃ₐ[R] SliceRing R n i :=
  { chartEquivSlice R n i with
    commutes' := dehomChart_algebraMap R n i }

/-- The quotient chart identification as an equivalence of coefficient algebras. -/
def divisorChartAlgEquivSlice {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) : DivisorChartRing R n f hf i ≃ₐ[R] SliceDivisorRing R n f i :=
  Ideal.quotientEquivAlg _ _ (chartAlgEquivSlice R n i) (by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {dehomChart R n i _}
    rw [dehomChart_equation])

/-- Formal smoothness transfers to the dehomogenized polynomial presentation. -/
theorem sliceDivisor_formallySmooth {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1))
    [Algebra.FormallySmooth R (DivisorChartRing R n f hf i)] :
    Algebra.FormallySmooth R (SliceDivisorRing R n f i) :=
  Algebra.FormallySmooth.of_equiv (divisorChartAlgEquivSlice R n f hf i)

end Projective.Hypersurface
