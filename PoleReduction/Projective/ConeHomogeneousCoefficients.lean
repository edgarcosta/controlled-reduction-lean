import PoleReduction.Projective.ComplementConeForms
import PoleReduction.DifferentialForms.LocalizedDifferentialBasis

/-! # Homogeneous coefficients in the actual cone localization

The integer-weight pieces are unions of the actual homogeneous numerator
images. Raising the denominator proves that every element has one numerator,
including negative weights. No spectral or cohomology comparison is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial KaehlerDifferential

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance 2000] Submodule.module
attribute [local instance] MvPolynomial.gradedAlgebra

variable (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- A single homogeneous numerator presentation at integer weight `q`. -/
def coneCoefficientMap (q : ℤ) (m : ℕ) :
    Koszul.coefficientSpace R (Fin (n + 1)) ((m : ℤ) * (d : ℤ) + q) →ₗ[R]
      Localization.Away f where
  toFun b := algebraMap (Coordinates R n) (Localization.Away f) b.val *
    IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m
  map_add' b c := by simp only [Submodule.coe_add, map_add, add_mul]
  map_smul' c b := by
    simp only [Submodule.coe_smul, Algebra.smul_def, map_mul,
      RingHom.id_apply, mul_assoc]
    rw [← IsScalarTower.algebraMap_apply R (Coordinates R n) (Localization.Away f)]

include hf in
/-- Raising the pole denominator preserves the fraction and its integer weight. -/
theorem coneCoefficientMap_raise (q : ℤ) (m : ℕ)
    (b : Koszul.coefficientSpace R (Fin (n + 1)) ((m : ℤ) * (d : ℤ) + q)) :
    ∃ c : Koszul.coefficientSpace R (Fin (n + 1))
        (((m + 1 : ℕ) : ℤ) * (d : ℤ) + q),
      coneCoefficientMap R (d := d) f q (m + 1) c = coneCoefficientMap R (d := d) f q m b := by
  refine ⟨⟨f * b.val, ?_⟩, ?_⟩
  · change (f * b.val).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) _
    convert (Koszul.homogeneous_int_of_nat hf).mul b.property using 1
    push_cast
    ring
  · change algebraMap (Coordinates R n) (Localization.Away f) (f * b.val) *
        IsLocalization.Away.invSelf (S := Localization.Away f) f ^ (m + 1) = _
    rw [map_mul, pow_succ]
    have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away f) f
    calc
      _ = (algebraMap (Coordinates R n) (Localization.Away f) f *
          IsLocalization.Away.invSelf (S := Localization.Away f) f) *
          (algebraMap (Coordinates R n) (Localization.Away f) b.val *
            IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m) := by ring
      _ = _ := by rw [hu, one_mul]; rfl

include hf in
/-- The homogeneous numerator images are nested at a fixed weight. -/
theorem coneCoefficientMap_range_mono (q : ℤ) :
    Monotone (fun m => LinearMap.range (coneCoefficientMap R (d := d) f q m)) := by
  apply monotone_nat_of_le_succ
  rintro m x ⟨b, rfl⟩
  exact coneCoefficientMap_raise R f hf q m b

/-- The actual weight-`q` piece in the localization of the homogeneous cone. -/
def coneHomogeneousPiece (q : ℤ) : Submodule R (Localization.Away f) :=
  ⨆ m : ℕ, LinearMap.range (coneCoefficientMap R (d := d) f q m)

include hf in
/-- Membership has an actual homogeneous polynomial numerator at one pole order. -/
theorem mem_coneHomogeneousPiece_iff (q : ℤ) (a : Localization.Away f) :
    a ∈ coneHomogeneousPiece R (d := d) f q ↔
      ∃ m : ℕ, ∃ b : Coordinates R n,
        b.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) ((m : ℤ) * (d : ℤ) + q) ∧
        algebraMap (Coordinates R n) (Localization.Away f) b *
          IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m = a := by
  rw [coneHomogeneousPiece,
    Submodule.mem_iSup_of_directed _ (coneCoefficientMap_range_mono R f hf q).directed_le]
  constructor
  · rintro ⟨m, b, hb⟩
    exact ⟨m, b.val, b.property, hb⟩
  · rintro ⟨m, b, hb, he⟩
    exact ⟨m, ⟨b, hb⟩, he⟩

include hf in
/-- The product of actual fractions adds their homogeneous weights. -/
theorem coneHomogeneousPiece_mul {q s : ℤ} {a b : Localization.Away f}
    (ha : a ∈ coneHomogeneousPiece R (d := d) f q) (hb : b ∈ coneHomogeneousPiece R (d := d) f s) :
    a * b ∈ coneHomogeneousPiece R (d := d) f (q + s) := by
  obtain ⟨m, A, hA, rfl⟩ := (mem_coneHomogeneousPiece_iff R f hf q a).mp ha
  obtain ⟨k, B, hB, rfl⟩ := (mem_coneHomogeneousPiece_iff R f hf s b).mp hb
  apply (mem_coneHomogeneousPiece_iff R f hf (q + s) _).mpr
  refine ⟨m + k, A * B, ?_, ?_⟩
  · convert hA.mul hB using 1
    push_cast
    ring
  · rw [map_mul, pow_add]
    ring

include hf in
/-- Every actual projective function has weight zero on the cone. -/
theorem complementConeInclusion_mem (a : ComplementRing R n f) :
    complementConeInclusion R f a ∈ coneHomogeneousPiece R (d := d) f 0 := by
  obtain ⟨m, b, hb, he⟩ := exists_complementConeInclusion_fraction R f hf a
  apply (mem_coneHomogeneousPiece_iff R f hf 0 _).mpr
  refine ⟨m, b, ?_, he.symm⟩
  simpa only [Nat.cast_mul, add_zero] using Koszul.homogeneous_int_of_nat hb

/-- The dual coordinate derivation extends the literal polynomial partial derivative. -/
theorem localizedPartial_polynomial (i : Fin (n + 1)) (b : Coordinates R n) :
    localizedPartial R (Localization.Away f) f i
        (algebraMap (Coordinates R n) (Localization.Away f) b) =
      algebraMap (Coordinates R n) (Localization.Away f) (pderiv i b) := by
  change (localizedCoordinateBasis R (Localization.Away f) f).coord i
    (D R (Localization.Away f) (algebraMap (Coordinates R n) (Localization.Away f) b)) = _
  rw [D_polynomial]
  simp only [map_sum, map_smul, polynomialCoordinates,
    ← localizedCoordinateBasis_apply R (Localization.Away f) f]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

/-- The quotient rule retains a literal polynomial numerator and one additional pole. -/
theorem localizedPartial_fraction (i : Fin (n + 1)) (b : Coordinates R n) (m : ℕ) :
    localizedPartial R (Localization.Away f) f i
        (algebraMap (Coordinates R n) (Localization.Away f) b *
          IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m) =
      algebraMap (Coordinates R n) (Localization.Away f)
        (f * pderiv i b - (m : R) • (b * pderiv i f)) *
          IsLocalization.Away.invSelf (S := Localization.Away f) f ^ (m + 1) := by
  let A := Localization.Away f
  let φ := algebraMap (Coordinates R n) A
  let u := IsLocalization.Away.invSelf (S := A) f
  have hu : u * φ f = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf f
  have h := congrArg ((localizedCoordinateBasis R A f).coord i)
    (D_pole R A (φ f) u (φ b) hu m)
  have h' : localizedPartial R A f i (φ b * u ^ m) =
      u ^ m * φ (pderiv i b) -
        ((m : A) * (φ b * u ^ (m + 1))) * φ (pderiv i f) := by
    simp only [map_sub, map_smul] at h
    change localizedPartial R A f i (φ b * u ^ m) =
      u ^ m • localizedPartial R A f i (φ b) -
        ((m : A) * φ b * u ^ (m + 1)) • localizedPartial R A f i (φ f) at h
    rw [localizedPartial_polynomial, localizedPartial_polynomial] at h
    simpa only [smul_eq_mul, mul_assoc] using h
  change localizedPartial R A f i (φ b * u ^ m) = _
  rw [h']
  change _ = φ (f * pderiv i b - (m : R) • (b * pderiv i f)) * u ^ (m + 1)
  simp only [map_sub, map_mul, Algebra.smul_def, map_natCast,
    pow_succ]
  calc
    _ = (u * φ f) * (u ^ m * φ (pderiv i b)) -
        ((m : A) * (φ b * (u ^ m * u))) * φ (pderiv i f) := by rw [hu, one_mul]
    _ = _ := by ring

include hf in
/-- Coordinate differentiation lowers the homogeneous weight by one. -/
theorem coneHomogeneousPiece_partial {q : ℤ} {a : Localization.Away f}
    (ha : a ∈ coneHomogeneousPiece R (d := d) f q) (i : Fin (n + 1)) :
    localizedPartial R (Localization.Away f) f i a ∈
      coneHomogeneousPiece R (d := d) f (q - 1) := by
  obtain ⟨m, b, hb, rfl⟩ := (mem_coneHomogeneousPiece_iff R f hf q a).mp ha
  apply (mem_coneHomogeneousPiece_iff R f hf (q - 1) _).mpr
  refine ⟨m + 1, f * pderiv i b - (m : R) • (b * pderiv i f), ?_, ?_⟩
  · have h1 := (Koszul.homogeneous_int_of_nat hf).mul
      (pderiv_weighted_homogeneous R hb i)
    have h2 := hb.mul (pderiv_weighted_homogeneous R (Koszul.homogeneous_int_of_nat hf) i)
    have h1' : (f * pderiv i b).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ)
        (((m + 1 : ℕ) : ℤ) * (d : ℤ) + (q - 1)) := by
      convert h1 using 1
      push_cast
      ring
    have h2' : (b * pderiv i f).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ)
        (((m + 1 : ℕ) : ℤ) * (d : ℤ) + (q - 1)) := by
      convert h2 using 1
      push_cast
      ring
    have h2s : (m : R) • (b * pderiv i f) ∈
        Koszul.coefficientSpace R (Fin (n + 1))
          (((m + 1 : ℕ) : ℤ) * (d : ℤ) + (q - 1)) :=
      (Koszul.coefficientSpace R (Fin (n + 1)) _).smul_mem (m : R) h2'
    exact h1'.sub h2s
  · exact (localizedPartial_fraction R f i b m).symm

include hf in
/-- A homogeneous polynomial is a homogeneous cone coefficient with pole zero. -/
theorem coneHomogeneousPiece_polynomial (q : ℤ) (b : Coordinates R n)
    (hb : b.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) q) :
    algebraMap (Coordinates R n) (Localization.Away f) b ∈
      coneHomogeneousPiece R (d := d) f q := by
  apply (mem_coneHomogeneousPiece_iff R f hf q _).mpr
  exact ⟨0, b, by simpa only [Nat.cast_zero, zero_mul, zero_add] using hb,
    by rw [pow_zero, mul_one]⟩

include hf in
/-- The inverse equation has homogeneous weight minus its degree. -/
theorem coneHomogeneousPiece_invSelf :
    IsLocalization.Away.invSelf (S := Localization.Away f) f ∈
      coneHomogeneousPiece R (d := d) f (-(d : ℤ)) := by
  apply (mem_coneHomogeneousPiece_iff R f hf (-(d : ℤ)) _).mpr
  refine ⟨1, 1, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul, add_neg_cancel] using
      (MvPolynomial.isWeightedHomogeneous_one R (1 : Fin (n + 1) → ℤ))
  · rw [map_one, pow_one, one_mul]

include hf in
/-- Base scalars have homogeneous weight zero in the cone. -/
theorem coneHomogeneousPiece_algebraMap (a : R) :
    algebraMap R (Localization.Away f) a ∈ coneHomogeneousPiece R (d := d) f 0 := by
  simpa only [AlgHom.commutes] using
    complementConeInclusion_mem R f hf (algebraMap R (ComplementRing R n f) a)

include hf in
/-- Finitely many coefficients of one weight admit a common homogeneous denominator. -/
theorem coneHomogeneousPiece_common_fraction {ι : Type*} [Finite ι]
    (q : ℤ) (a : ι → Localization.Away f)
    (ha : ∀ i, a i ∈ coneHomogeneousPiece R (d := d) f q) :
    ∃ m : ℕ, ∃ b : ι → Coordinates R n,
      (∀ i, (b i).IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ)
        ((m : ℤ) * (d : ℤ) + q)) ∧
      ∀ i, algebraMap (Coordinates R n) (Localization.Away f) (b i) *
        IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m = a i := by
  classical
  let := Fintype.ofFinite ι
  have hmem (i : ι) : ∃ m : ℕ, a i ∈ LinearMap.range
      (coneCoefficientMap R (d := d) f q m) :=
    (Submodule.mem_iSup_of_directed _ (coneCoefficientMap_range_mono R f hf q).directed_le).mp
      (ha i)
  choose m hm using hmem
  let M := Finset.univ.sup m
  have hM (i : ι) : a i ∈ LinearMap.range (coneCoefficientMap R (d := d) f q M) :=
    coneCoefficientMap_range_mono R f hf q (Finset.le_sup (Finset.mem_univ i)) (hm i)
  choose b hb using hM
  exact ⟨M, fun i => (b i).val, fun i => (b i).property, hb⟩

end Projective.DifferentialForms
