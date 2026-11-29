import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.PadicValNat
import PoleReduction.Toric.StoredPrecision

/-! The actual unramified coefficient ring for the CHK row precision theorem. -/

noncomputable section

namespace CHKWitt

variable (p a : ℕ) [Fact p.Prime]

abbrev R := WittVector p (GaloisField p a)
abbrev K := FractionRing (R p a)

example : PerfectRing (GaloisField p a) p := inferInstance
example : IsDiscreteValuationRing (R p a) := inferInstance
example : IsFractionRing (R p a) (K p a) := inferInstance

/-- The natural prime, rather than an unspecified associated element, is a uniformizer. -/
theorem prime_irreducible : Irreducible (p : R p a) := WittVector.irreducible p

theorem maximalIdeal_eq_prime :
    IsLocalRing.maximalIdeal (R p a) = Ideal.span {(p : R p a)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (prime_irreducible p a)

/-- Every nonzero coefficient has a power of the natural prime times a unit. -/
theorem exists_prime_pow_mul_unit (x : R p a) (hx : x ≠ 0) :
    ∃ (b : ℕ) (u : (R p a)ˣ), x = (p : R p a) ^ b * u :=
  WittVector.exists_eq_pow_p_mul' x hx

/-- The discrete valuation is normalized by assigning value one to the natural prime. -/
theorem prime_addVal : IsDiscreteValuationRing.addVal (R p a) (p : R p a) = 1 :=
  IsDiscreteValuationRing.addVal_uniformizer (prime_irreducible p a)

theorem prime_ne_zero : (p : R p a) ≠ 0 := (prime_irreducible p a).ne_zero

theorem fraction_prime_ne_zero : (p : K p a) ≠ 0 := by
  simpa using IsFractionRing.injective (R p a) (K p a) |>.ne (prime_ne_zero p a)

/-- A natural integer prime to `p` is a unit of the Witt coefficient ring. -/
theorem natCast_isUnit (k : ℕ) (hk : ¬p ∣ k) : IsUnit (k : R p a) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hcoeff : (k : R p a).coeff 0 = (k : GaloisField p a) := by
    change WittVector.constantCoeff (k : R p a) = _
    exact map_natCast _ k
  rw [hcoeff]
  exact (CharP.cast_eq_zero_iff (GaloisField p a) p k).not.mpr hk

/-- The natural denominator factors with exactly its usual `p`-adic exponent. -/
theorem natCast_factorization (k : ℕ) (hk : k ≠ 0) :
    ∃ u : (R p a)ˣ, (k : R p a) = (p : R p a) ^ padicValNat p k * u := by
  have hu := natCast_isUnit p a (k.divMaxPow p)
    (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hk)
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, ?_⟩
  rw [hu]
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun n : ℕ ↦ (n : R p a)) (Nat.pow_padicValNat_mul_divMaxPow p k).symm

theorem natCast_addVal (k : ℕ) (hk : k ≠ 0) :
    IsDiscreteValuationRing.addVal (R p a) (k : R p a) = padicValNat p k := by
  obtain ⟨u, hu⟩ := natCast_factorization p a k hk
  exact IsDiscreteValuationRing.addVal_def _ u (prime_irreducible p a) _
    (hu.trans (mul_comm _ _))

theorem natCast_ne_zero (k : ℕ) (hk : k ≠ 0) : (k : R p a) ≠ 0 := by
  obtain ⟨u, hu⟩ := natCast_factorization p a k hk
  rw [hu]
  exact mul_ne_zero (pow_ne_zero _ (prime_ne_zero p a)) u.ne_zero

/-- Signed exponent valuations use the absolute value of the integer exponent. -/
theorem intCast_addVal (z : ℤ) (hz : z ≠ 0) :
    IsDiscreteValuationRing.addVal (R p a) (z : R p a) = padicValNat p z.natAbs := by
  cases z with
  | ofNat n => exact natCast_addVal p a n (by simpa using hz)
  | negSucc n =>
    simpa only [Int.cast_negSucc, AddValuation.map_neg, Int.natAbs_negSucc,
      Nat.cast_add, Nat.cast_one] using natCast_addVal p a (n + 1) (Nat.succ_ne_zero n)

/-- The usual integer valuation, with the value at zero kept infinite. -/
def integerValuation (z : ℤ) : ℕ∞ :=
  if z = 0 then ⊤ else (padicValNat p z.natAbs : ℕ∞)

theorem intCast_addVal_eq_integerValuation (z : ℤ) :
    IsDiscreteValuationRing.addVal (R p a) (z : R p a) = integerValuation p z := by
  by_cases hz : z = 0
  · simp [integerValuation, hz]
  · simpa [integerValuation, hz] using intCast_addVal p a z hz

/-- The paper's explicit minimum agrees with the abstract multiplier minimum. -/
theorem explicit_min_eq_multMin {ι : Type*} [Fintype ι] (k : ℕ) (hk : k ≠ 0)
    (u w : ι → ℤ) :
    ((padicValNat p k : ℕ∞) ⊓
      Finset.univ.inf (fun i ↦ integerValuation p (u i + w i))).toNat =
      CHK.multMin (k : R p a) (fun i ↦ ((u i + w i : ℤ) : R p a)) := by
  simp only [CHK.multMin, CHK.multMinE, natCast_addVal p a k hk,
    intCast_addVal_eq_integerValuation]

/-- Positive extension degree gives the intended finite residue field. -/
theorem residue_card (ha : 0 < a) : Nat.card (GaloisField p a) = p ^ a :=
  GaloisField.card p a (Nat.ne_of_gt ha)

/-- A negative power is genuinely fractional: the inverse prime is not integral. -/
theorem inverse_prime_not_integral :
    (p : K p a)⁻¹ ∉ Set.range (algebraMap (R p a) (K p a)) := by
  rintro ⟨r, hr⟩
  apply (prime_irreducible p a).not_isUnit
  apply isUnit_iff_exists_inv.mpr
  refine ⟨r, ?_⟩
  apply IsFractionRing.injective (R p a) (K p a)
  simpa only [map_mul, map_one, map_natCast, hr] using
    mul_inv_cancel₀ (fraction_prime_ne_zero p a)

/-- The singleton exponent support used for the zero and fractional regression examples. -/
def singletonSupport : Finset (Fin 1 → ℤ) := {0}

/-- A genuine stored numerator row with constant multiplier one. -/
def unitStoredRow : (singletonSupport → R p a) →ₗ[R p a] R p a :=
  CHK.storedRow (p : R p a) (1 : Fin 1 → ℤ) 0
    (s := singletonSupport) (t := singletonSupport) (by intro v hv; simpa using hv)
    0 (fun _ ↦ LinearMap.id) ⟨0, by simp [singletonSupport]⟩

theorem unitStoredRow_apply (g : singletonSupport → R p a) :
    unitStoredRow p a g = g ⟨0, by simp [singletonSupport]⟩ := by
  change CHK.numerator _ _ _ _ _ _ g _ = _
  rw [CHK.numerator_coeff]
  simp only [CHK.component, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearMap.id_apply]
  simp [CHK.shiftInto, singletonSupport]
  rfl

theorem unitStoredRow_entry (z : singletonSupport) :
    CHK.entry (unitStoredRow p a) z = 1 := by
  have hz : z = ⟨0, by simp [singletonSupport]⟩ :=
    Subtype.ext (Finset.mem_singleton.mp z.property)
  subst z
  simp [CHK.entry, unitStoredRow_apply]

/-- A stored linear row realizes negative output precision on the actual fraction field. -/
theorem storedRow_negative_test :
    CHK.storedErrors (K := K p a) (p : R p a) (unitStoredRow p a) (p : R p a) 0 =
      CHK.fractionalPower (p : R p a) (-1) := by
  rw [CHK.storedErrors_eq_rowError]
  have hmin : ∀ z : singletonSupport, (0 : ℕ∞) ≤
      IsDiscreteValuationRing.addVal (R p a) (CHK.entry (unitStoredRow p a) z) :=
    fun _ ↦ bot_le
  have hatt : ∃ z : singletonSupport,
      IsDiscreteValuationRing.addVal (R p a) (CHK.entry (unitStoredRow p a) z) = 0 := by
    exact ⟨⟨0, by simp [singletonSupport]⟩, by simp [unitStoredRow_entry]⟩
  simpa using CHK.rowError_eq_fractionalPower (K := K p a) (p : R p a)
    (prime_irreducible p a) (CHK.entry (unitStoredRow p a)) (p : R p a) 0 0 1
    hmin hatt (prime_addVal p a)

/-- The negative example contains the inverse prime, which is genuinely nonintegral. -/
theorem inverse_prime_mem_negative_test :
    (p : K p a)⁻¹ ∈
      CHK.storedErrors (K := K p a) (p : R p a) (unitStoredRow p a) (p : R p a) 0 := by
  rw [storedRow_negative_test]
  refine ⟨1, ?_⟩
  simp

/-- Setting every splitting component to zero yields an actual zero stored row. -/
def zeroStoredRow : (singletonSupport → R p a) →ₗ[R p a] R p a :=
  CHK.storedRow (p : R p a) (1 : Fin 1 → ℤ) 0
    (s := singletonSupport) (t := singletonSupport) (by intro v hv; simpa using hv)
    0 (fun _ ↦ 0) ⟨0, by simp [singletonSupport]⟩

theorem zeroStoredRow_apply (g : singletonSupport → R p a) :
    zeroStoredRow p a g = 0 := by
  change CHK.numerator _ _ _ _ _ _ g _ = _
  rw [CHK.numerator_coeff]
  simp only [CHK.component, LinearMap.comp_apply, LinearMap.zero_apply]
  simp

theorem storedRow_zero_test (N : ℕ) :
    CHK.storedErrors (K := K p a) (p : R p a) (zeroStoredRow p a) (p : R p a) N = {0} := by
  apply CHK.storedErrors_zero
  intro z
  exact zeroStoredRow_apply p a _

section StoredRow

variable {ι : Type*} [Fintype ι] {s t : Finset (ι → ℤ)}
  (k : ℕ) (w ν : ι → ℤ) (fits : ∀ v ∈ s, v + ν ∈ t)
  (A₀ : (t → R p a) →ₗ[R p a] (s → R p a))
  (A : ι → (t → R p a) →ₗ[R p a] (s → R p a)) (v : s)

/-- Proposition 6.2 on the actual Witt coefficient ring and the actual stored row. -/
theorem storedRow_exact (hk : k ≠ 0) (N : ℕ)
    (hm : ∃ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z ≠ 0) :
    ∃ b : ℕ,
      (∀ z, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z)) ∧
      (∃ z, IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z) = b) ∧
      CHK.storedErrors (K := K p a) (p : R p a)
        (CHK.storedRow (k : R p a) w ν fits A₀ A v) (k : R p a) N =
        CHK.fractionalPower (p : R p a) ((N : ℤ) + b - padicValNat p k) := by
  classical
  exact CHK.storedErrors_exact (p : R p a) (prime_irreducible p a) _ _ N _
    (natCast_addVal p a k hk) hm

/-- The zero-row clause of Proposition 6.2 on the actual Witt coefficient ring. -/
theorem storedRow_zero (N : ℕ)
    (hz : ∀ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z = 0) :
    CHK.storedErrors (K := K p a) (p : R p a)
      (CHK.storedRow (k : R p a) w ν fits A₀ A v) (k : R p a) N = {0} := by
  classical
  exact CHK.storedErrors_zero _ _ _ _ hz

/-- The attained exact order for all precisions dominates the CHK multiplier bound. -/
theorem storedRow_exact_all (hk : k ≠ 0)
    (hm : ∃ z, CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z ≠ 0) :
    ∃ b : ℕ, CHK.multMin (k : R p a) (CHK.shifts w v) ≤ b ∧
      (∀ z, (b : ℕ∞) ≤ IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z)) ∧
      (∃ z, IsDiscreteValuationRing.addVal (R p a)
        (CHK.entry (CHK.storedRow (k : R p a) w ν fits A₀ A v) z) = b) ∧
      ∀ N : ℕ, CHK.storedErrors (K := K p a) (p : R p a)
        (CHK.storedRow (k : R p a) w ν fits A₀ A v) (k : R p a) N =
        CHK.fractionalPower (p : R p a) ((N : ℤ) + b - padicValNat p k) := by
  classical
  exact CHK.controlled_exact (p : R p a) (prime_irreducible p a) (k : R p a)
    w ν fits A₀ A v (padicValNat p k) (natCast_ne_zero p a k hk)
    (natCast_addVal p a k hk) hm

/-- The guaranteed precision with the explicit integer minimum from Theorem 6.1. -/
theorem storedRow_precision_explicit (hk : k ≠ 0) (N : ℕ) :
    CHK.storedErrors (K := K p a) (p : R p a)
      (CHK.storedRow (k : R p a) w ν fits A₀ A v) (k : R p a) N ⊆
      CHK.fractionalPower (p : R p a)
        ((N : ℤ) + (((padicValNat p k : ℕ∞) ⊓
          Finset.univ.inf (fun i ↦ integerValuation p (v.val i + w i))).toNat : ℤ) -
          padicValNat p k) := by
  rw [explicit_min_eq_multMin p a k hk v.val w]
  exact CHK.controlled_precision (p : R p a) (prime_irreducible p a) (k : R p a)
    w ν fits A₀ A v (padicValNat p k) (natCast_ne_zero p a k hk)
    (natCast_addVal p a k hk) N

end StoredRow

end CHKWitt

#print axioms CHKWitt.prime_irreducible
#print axioms CHKWitt.natCast_factorization
#print axioms CHKWitt.natCast_addVal
#print axioms CHKWitt.intCast_addVal
#print axioms CHKWitt.storedRow_exact
#print axioms CHKWitt.storedRow_exact_all
#print axioms CHKWitt.storedRow_zero
#print axioms CHKWitt.storedRow_negative_test
#print axioms CHKWitt.storedRow_zero_test
#print axioms CHKWitt.inverse_prime_not_integral

#print axioms CHKWitt.explicit_min_eq_multMin
#print axioms CHKWitt.storedRow_precision_explicit
