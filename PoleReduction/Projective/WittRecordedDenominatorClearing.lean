import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import PoleReduction.Projective.WittCharacteristicZero
import PoleReduction.DifferentialForms.DenominatorRecordValuation

/-!
# Integral clearing of retained strict denominator histories

For a Witt fraction field, the valuation bound on a natural denominator
produces an actual integral scalar whose image is `p^e` divided by that
denominator. Finite sums preserve these integral witnesses. The path-length
premise must be supplied by the geometric descent construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

open scoped BigOperators

namespace Projective

open DecreasingDenominatorRecords

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F]

local notation "W" => WittVector p k

/-- The valuation inequality gives an integral scalar, with its literal image in `F`. -/
theorem witt_scaled_inverse_natCast_integral (r e : Nat) (hr : r ≠ 0)
    (he : padicValNat p r ≤ e) :
    ∃ a : W, algebraMap W F a = (p : F) ^ e * (r : F)⁻¹ := by
  let : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  obtain ⟨u, hu⟩ := DifferentialForms.witt_natCast_factorization
    (K := k) (p := p) r hr
  let a : W := (p : W) ^ (e - padicValNat p r) * (↑(u⁻¹) : W)
  have ha : a * (r : W) = (p : W) ^ e := by
    rw [hu]
    calc
      _ = ((p : W) ^ (e - padicValNat p r) * (p : W) ^ padicValNat p r) *
          ((↑(u⁻¹) : W) * (u : W)) := by dsimp [a]; ring
      _ = (p : W) ^ e := by rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel he]
  refine ⟨a, ?_⟩
  have haF := congrArg (algebraMap W F) ha
  simp only [map_mul, map_natCast, map_pow] at haF
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  apply mul_right_cancel₀ hrF
  rw [mul_assoc, inv_mul_cancel₀ hrF, mul_one]
  exact haF

/-- A path of residue-bearing length supplies an actual integral clearing scalar. -/
theorem witt_scaled_inverse_path_integral {m current : Nat}
    (r : DecreasingDenominatorRecords.Path m current) (N : Nat)
    (hlen : r.weights.length ≤ N - 1) :
    ∃ a : W, algebraMap W F a =
      (p : F) ^ poleExponent p N m * (r.weights.prod : F)⁻¹ :=
  witt_scaled_inverse_natCast_integral F r.weights.prod (poleExponent p N m)
    (Nat.ne_of_gt r.product_pos)
    (r.padicValNat_product_le_poleExponent p N Fact.out hlen)

/-- Starting with scalar one, the stored denominator has the same integral clearing witness. -/
theorem witt_scaled_inverse_record_integral {m current : Nat}
    (r : Record W m current) (hc : r.originalScalar = 1) (N : Nat)
    (hlen : r.path.weights.length ≤ N - 1) :
    ∃ a : W, algebraMap W F a =
      (p : F) ^ poleExponent p N m * (algebraMap W F r.denominator)⁻¹ := by
  rw [Record.map_denominator, hc, map_one, one_mul]
  exact witt_scaled_inverse_path_integral F r.path N hlen

variable {M MF : Type*} [AddCommGroup M] [Module (WittVector p k) M]
  [AddCommGroup MF] [Module F MF] [Module (WittVector p k) MF]
  [IsScalarTower (WittVector p k) F MF]

/-- Integral numerators and scalar clearing witnesses remain integral after finite addition. -/
theorem witt_recorded_sum_integral {J : Type*} [Fintype J] (g : M →ₗ[W] MF)
    (N m : Nat) (current : J → Nat) (records : ∀ j, Record W m (current j))
    (hc : ∀ j, (records j).originalScalar = 1)
    (hlen : ∀ j, (records j).path.weights.length ≤ N - 1) (eta : J → M) :
    ∃ z : M, g z = (p : F) ^ poleExponent p N m •
      ∑ j, (algebraMap W F (records j).denominator)⁻¹ • g (eta j) := by
  choose a ha using fun j => witt_scaled_inverse_record_integral F (records j) (hc j) N (hlen j)
  refine ⟨∑ j, a j • eta j, ?_⟩
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← IsScalarTower.algebraMap_smul F (a j) (g (eta j)), ha j, mul_smul]

end Projective
