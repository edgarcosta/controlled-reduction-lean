import PoleReduction.Toric.ToricChartGluing
import PoleReduction.Toric.ToricWeightPolytope
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Laurent descriptions of sections on smooth toric charts

Dual lattice bases embed chart rings and their intersections in Laurent polynomials.
Character twists describe numerator sections and their restrictions. Completeness
of the fan gives Cech exactness and identifies global sections by Newton support.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial


namespace Projective.ToricChart.SmoothFan.LocalAlgebraHelpers
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

def dualBasis (b : Module.Basis σ ℤ (σ → ℤ)) : Module.Basis σ ℤ (σ → ℤ) :=
  b.dualBasis.map (dotProductEquiv ℤ σ).symm

@[simp] theorem dualBasis_apply (b : Module.Basis σ ℤ (σ → ℤ)) (i j : σ) :
    dualBasis b i j = b.repr (Pi.single j 1) i := by
  simp [dualBasis, dotProductEquiv, LinearMap.single_apply]

@[simp] theorem dotProduct_dualBasis (b : Module.Basis σ ℤ (σ → ℤ)) (i j : σ) :
    dotProduct (dualBasis b i) (b j) = if i = j then 1 else 0 := by
  have h := congrArg (fun l : Module.Dual ℤ (σ → ℤ) => l (b j))
    ((dotProductEquiv ℤ σ).apply_symm_apply (b.dualBasis i))
  change dotProduct ((dotProductEquiv ℤ σ).symm (b.dualBasis i)) (b j) = _ at h
  simpa only [Module.Basis.dualBasis_apply_self, dualBasis,
    Module.Basis.map_apply, eq_comm] using h

@[simp] theorem dualBasis_repr (b : Module.Basis σ ℤ (σ → ℤ)) (w : σ → ℤ) (i : σ) :
    (dualBasis b).repr w i = dotProduct w (b i) := by
  conv_rhs => rw [← (dualBasis b).sum_repr w]
  simp only [sum_dotProduct, smul_dotProduct, dotProduct_dualBasis]
  simp

def weight (b : Module.Basis σ ℤ (σ → ℤ)) : (σ →₀ ℕ) →+ (σ → ℤ) :=
  (dualBasis b).repr.symm.toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (Int.ofNatHom))

theorem weight_apply (b : Module.Basis σ ℤ (σ → ℤ)) (d : σ →₀ ℕ) :
    weight b d = ∑ i, (d i : ℤ) • dualBasis b i := by
  simpa [weight] using ((dualBasis b).sum_repr (weight b d)).symm

@[simp] theorem dotProduct_weight (b : Module.Basis σ ℤ (σ → ℤ))
    (d : σ →₀ ℕ) (i : σ) : dotProduct (weight b d) (b i) = (d i : ℤ) := by
  rw [← dualBasis_repr]
  simp [weight]

theorem weight_injective (b : Module.Basis σ ℤ (σ → ℤ)) :
    Function.Injective (weight b) := by
  intro d e h
  ext i
  have h' := congrArg (fun w => dotProduct w (b i)) h
  simpa using h'

@[simp] theorem weight_single (b : Module.Basis σ ℤ (σ → ℤ)) (i : σ) :
    weight b (Finsupp.single i 1) = dualBasis b i := by
  simp [weight, Finsupp.mapRange_single]

@[simp] theorem weight_eq (b : Module.Basis σ ℤ (σ → ℤ)) (w : σ → ℤ)
    (h : ∀ i, 0 ≤ dotProduct w (b i)) :
    weight b (Finsupp.equivFunOnFinite.symm (fun i => (dotProduct w (b i)).toNat)) = w := by
  apply (dualBasis b).repr.injective
  ext i
  simp [weight, dualBasis_repr, Int.toNat_of_nonneg (h i)]

def embedding (b : Module.Basis σ ℤ (σ → ℤ)) :
    MvPolynomial σ R →ₐ[R] AddMonoidAlgebra R (σ → ℤ) :=
  aeval (fun i => AddMonoidAlgebra.single (dualBasis b i) 1)

theorem embedding_eq (b : Module.Basis σ ℤ (σ → ℤ)) :
    embedding (R := R) b = AddMonoidAlgebra.mapDomainAlgHom R R (weight b) := by
  apply MvPolynomial.algHom_ext
  intro i
  change aeval _ (X i) = AddMonoidAlgebra.mapDomain (weight b) (AddMonoidAlgebra.single
    (Finsupp.single i 1) 1)
  simp [weight_single]

theorem embedding_injective (b : Module.Basis σ ℤ (σ → ℤ)) :
    Function.Injective (embedding (R := R) b) := by
  rw [embedding_eq]
  exact AddMonoidAlgebra.mapDomain_injective (weight_injective b)

@[simp] theorem embedding_monomial (b : Module.Basis σ ℤ (σ → ℤ))
    (d : σ →₀ ℕ) (r : R) :
    embedding b (monomial d r) = AddMonoidAlgebra.single (weight b d) r := by
  rw [embedding_eq]
  change AddMonoidAlgebra.mapDomain (weight b) (AddMonoidAlgebra.single d r) = _
  simp

@[simp] theorem character_inverse (w : σ → ℤ) :
    Ring.inverse (AddMonoidAlgebra.single w (1 : R)) =
      AddMonoidAlgebra.single (-w) 1 := Ring.inverse_unit (CHK.latticeUnit R w)

lemma laurentMonomial_single (d : σ → σ → ℤ) (e : σ → ℤ) :
    Projective.ToricChart.laurentMonomial
      (fun i => AddMonoidAlgebra.single (d i) (1 : R)) e =
      AddMonoidAlgebra.single (∑ i, e i • d i) 1 := by
  unfold Projective.ToricChart.laurentMonomial
  have he (i : σ) :
      (if 0 ≤ e i then AddMonoidAlgebra.single (d i) (1 : R) ^ (e i).toNat
        else Ring.inverse (AddMonoidAlgebra.single (d i) (1 : R)) ^ (e i).natAbs) =
      AddMonoidAlgebra.single (e i • d i) 1 := by
    split_ifs with h
    · simp only [AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      ext j
      simp [Pi.smul_apply, Int.toNat_of_nonneg h]
    · simp only [character_inverse, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      ext j
      have hi : ((e i).natAbs : ℤ) = -e i := by
        rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_ge h)]
      simp [Pi.smul_apply, hi]
  simp_rw [he]
  rw [AddMonoidAlgebra.prod_single]
  simp

lemma character_pow (w : σ → ℤ) (m : ℕ) :
    AddMonoidAlgebra.single w (1 : R) ^ m =
      AddMonoidAlgebra.single (fun i => (m : ℤ) * w i) 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1

lemma inverse_map_character {A : Type*} [CommRing A]
    (j : AddMonoidAlgebra R (σ → ℤ) →+* A) (w : σ → ℤ) :
    Ring.inverse (j (AddMonoidAlgebra.single w 1)) = j (AddMonoidAlgebra.single (-w) 1) := by
  simpa [CHK.latticeUnit] using Ring.inverse_unit ((CHK.latticeUnit R w).map j.toMonoidHom)

lemma character_pole_identity {A : Type*} [CommRing A]
    (j : AddMonoidAlgebra R (σ → ℤ) →+* A) (w : σ → ℤ)
    (f b : AddMonoidAlgebra R (σ → ℤ)) (m : ℕ) :
    j (AddMonoidAlgebra.single (fun i => (m : ℤ) * w i) 1 * b) *
      Ring.inverse (j f) ^ m =
    j b * Ring.inverse (j (AddMonoidAlgebra.single (-w) 1 * f)) ^ m := by
  have hw : IsUnit (AddMonoidAlgebra.single (-w) (1 : R)) :=
    (CHK.latticeUnit R (-w)).isUnit
  rw [map_mul, map_mul,
    Ring.inverse_mul (Or.inl (hw.map j)),
    inverse_map_character]
  simp only [neg_neg, mul_pow, ← map_pow, character_pow]
  ring

end Projective.ToricChart.SmoothFan.LocalAlgebraHelpers

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech ToricVanishing
universe u
variable {R : Type u} [CommRing R]
  {σ : Type u} [Fintype σ] [DecidableEq σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

/-- The character dual to a primitive ray of a cone. -/
def dualCharacter (c : F.Cone) (i : σ) : σ → ℤ :=
  fun j => (F.basis c).repr (Pi.single j 1) i

lemma dualCharacter_eq_dualBasis (c : F.Cone) (i : σ) :
    F.dualCharacter c i = LocalAlgebraHelpers.dualBasis (F.basis c) i := by
  ext j
  simp [dualCharacter]

@[simp] lemma dotProduct_dualCharacter (c : F.Cone) (i j : σ) :
    dotProduct (F.dualCharacter c i) (F.basis c j) = if i = j then 1 else 0 := by
  rw [F.dualCharacter_eq_dualBasis]
  exact LocalAlgebraHelpers.dotProduct_dualBasis _ _ _

lemma dotProduct_dualCharacter_apply (c : F.Cone) (i : σ) (w : σ → ℤ) :
    dotProduct (F.dualCharacter c i) w = (F.basis c).repr w i := by
  rw [F.dualCharacter_eq_dualBasis]
  have h := congrArg (fun l : Module.Dual ℤ (σ → ℤ) => l w)
    ((dotProductEquiv ℤ σ).apply_symm_apply ((F.basis c).dualBasis i))
  change dotProduct ((dotProductEquiv ℤ σ).symm ((F.basis c).dualBasis i)) w = _ at h
  simpa only [Module.Basis.dualBasis_apply, LocalAlgebraHelpers.dualBasis,
    Module.Basis.map_apply] using h

lemma sum_dotProduct_dualCharacter (c : F.Cone) (w : σ → ℤ) :
    (∑ i, dotProduct w (F.basis c i) • F.dualCharacter c i) = w := by
  simpa only [F.dualCharacter_eq_dualBasis, LocalAlgebraHelpers.dualBasis_repr] using
    (LocalAlgebraHelpers.dualBasis (F.basis c)).sum_repr w

def chartWeight (c : F.Cone) : (σ →₀ ℕ) →+ (σ → ℤ) :=
  LocalAlgebraHelpers.weight (F.basis c)

@[simp] lemma chartWeight_apply (c : F.Cone) (d : σ →₀ ℕ) :
    F.chartWeight c d = ∑ i, (d i : ℤ) • F.dualCharacter c i := by
  simpa only [chartWeight, dualCharacter_eq_dualBasis] using
    LocalAlgebraHelpers.weight_apply (F.basis c) d

@[simp] lemma dotProduct_chartWeight (c : F.Cone) (d : σ →₀ ℕ) (i : σ) :
    dotProduct (F.chartWeight c d) (F.basis c i) = (d i : ℤ) :=
  LocalAlgebraHelpers.dotProduct_weight _ _ _

lemma chartWeight_injective (c : F.Cone) : Function.Injective (F.chartWeight c) :=
  LocalAlgebraHelpers.weight_injective _

lemma chartWeight_eq (c : F.Cone) (w : σ → ℤ) (h : ∀ i, 0 ≤ dotProduct w (F.basis c i)) :
    F.chartWeight c (Finsupp.equivFunOnFinite.symm (fun i => (dotProduct w
      (F.basis c i)).toNat)) = w :=
  LocalAlgebraHelpers.weight_eq _ _ h

def chartToLaurent (c : F.Cone) : MvPolynomial σ R →ₐ[R] AddMonoidAlgebra R (σ → ℤ) :=
  aeval (fun i => AddMonoidAlgebra.single (F.dualCharacter c i) 1)

lemma chartToLaurent_eq_embedding (c : F.Cone) :
    F.chartToLaurent c = LocalAlgebraHelpers.embedding (F.basis c) := by
  simp only [chartToLaurent, LocalAlgebraHelpers.embedding, F.dualCharacter_eq_dualBasis]

@[simp] lemma chartToLaurent_X (c : F.Cone) (i : σ) :
    F.chartToLaurent c (X i) = AddMonoidAlgebra.single (F.dualCharacter c i) 1 := by
  simp [chartToLaurent]

theorem chartToLaurent_injective (c : F.Cone) :
    Function.Injective (F.chartToLaurent c) := by
  rw [F.chartToLaurent_eq_embedding]
  exact LocalAlgebraHelpers.embedding_injective _

@[simp] lemma chartToLaurent_monomial (c : F.Cone) (d : σ →₀ ℕ) (r : R) :
    F.chartToLaurent c (monomial d r) = AddMonoidAlgebra.single (F.chartWeight c d) r := by
  rw [F.chartToLaurent_eq_embedding]
  exact LocalAlgebraHelpers.embedding_monomial _ _ _

theorem chartToLaurent_equation (c : F.Cone) :
    F.chartToLaurent c (F.equation c) = AddMonoidAlgebra.single (-F.vertex c) 1 * f := by
  classical
  rw [equation, chartPolynomial, map_sum]
  calc
    _ = ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single (u - F.vertex c) (f.coeff u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [F.chartToLaurent_monomial]
      congr 1
      exact F.chartWeight_eq c (u - F.vertex c) (F.vertex_le c u hu)
    _ = AddMonoidAlgebra.single (-F.vertex c) 1 * f := by
      have hf := congrArg (fun g : AddMonoidAlgebra R (σ → ℤ) =>
        AddMonoidAlgebra.single (-F.vertex c) 1 * g) (AddMonoidAlgebra.sum_coeff_single f)
      simpa [Finsupp.sum, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
        sub_eq_add_neg, add_comm] using hf

def maximalInterElement (V : NonemptySet F.Cone) (c : F.Cone) : MvPolynomial σ R :=
  ∏ a ∈ V.val, F.overlapElement c a

theorem isUnit_chartToLaurent_inter (V : NonemptySet F.Cone) (c : F.Cone) :
    IsUnit (F.chartToLaurent c (F.maximalInterElement V c)) := by
  classical
  simp only [maximalInterElement, overlapElement, map_prod]
  apply IsUnit.prod_iff.mpr
  intro a ha
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [F.chartToLaurent_X]
  exact (CHK.latticeUnit R _).isUnit

def maximalInterToLaurent (V : NonemptySet F.Cone) (c : F.Cone) :
    Localization.Away (F.maximalInterElement V c) →ₐ[R] AddMonoidAlgebra R (σ → ℤ) :=
  IsLocalization.Away.liftAlgHom _ (F.isUnit_chartToLaurent_inter V c)

@[simp] lemma maximalInterToLaurent_algebraMap (V : NonemptySet F.Cone) (c : F.Cone)
    (p : MvPolynomial σ R) :
    F.maximalInterToLaurent V c (algebraMap (MvPolynomial σ R) _ p) = F.chartToLaurent c p := by
  exact IsLocalization.Away.lift_eq (F.maximalInterElement V c)
    (F.isUnit_chartToLaurent_inter V c) p

theorem maximalInterToLaurent_injective (V : NonemptySet F.Cone) (c : F.Cone) :
    Function.Injective (F.maximalInterToLaurent V c) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (F.maximalInterElement V c)) (F.maximalInterToLaurent V c).toRingHom).2
  intro p q
  constructor
  · intro h
    exact congrArg (F.maximalInterToLaurent V c) h
  · intro h
    apply congrArg (algebraMap (MvPolynomial σ R) _)
    apply F.chartToLaurent_injective c
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      F.maximalInterToLaurent_algebraMap] using h

def twistedInterMap (m : ℕ) (V : NonemptySet F.Cone) (c : F.Cone) :
    Localization.Away (F.maximalInterElement V c) →ₗ[R] AddMonoidAlgebra R (σ → ℤ) :=
  (LinearMap.mulLeft R (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1)).comp
    (F.maximalInterToLaurent V c).toLinearMap

private theorem clear_rational_coordinates (w : σ → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : σ → ℤ, (fun k => (z k : ℚ)) = (n : ℚ) • w := by
  classical
  let n : ℕ := ∏ k, (w k).den
  have hn : 0 < n := Finset.prod_pos fun k _ => (w k).pos
  have hd : ∀ k, (w k).den ∣ n := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  choose q hq using hd
  refine ⟨n, hn, fun k => (q k : ℤ) * (w k).num, ?_⟩
  funext k
  change (((q k : ℤ) * (w k).num : ℤ) : ℚ) = (n : ℚ) * w k
  have hrat : ((w k).num : ℚ) = w k * ((w k).den : ℚ) :=
    (div_eq_iff (by exact_mod_cast (w k).den_ne_zero)).mp (Rat.num_div_den (w k))
  rw [Int.cast_mul, Int.cast_natCast, hrat, hq k, Nat.cast_mul]
  ring

theorem dualFunctional_intCast (c : F.Cone) (w : σ → ℤ) (i : σ) :
    dualFunctional F.basis c i (fun k => (w k : ℚ)) =
      ((F.basis c).repr w i : ℚ) := by
  have hw : ∑ k, w k • Pi.single k (1 : ℤ) = w := by
    ext k
    simp only [zsmul_eq_mul, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Int.cast_eq,
      Pi.single_apply, mul_ite, mul_one, mul_zero, eq_comm]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hr : (F.basis c).repr w i =
      ∑ k, w k * (F.basis c).repr (Pi.single k 1) i := by
    conv_lhs => rw [← hw]
    rw [map_sum]
    simp only [Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul]
    rfl
  change (∑ k, ((F.basis c).repr (Pi.single k 1) i : ℚ) * (w k : ℚ)) = _
  rw [hr]
  simp only [Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem dualFunctional_sum_repr (c : F.Cone) (w : σ → ℚ) :
    ∑ i, dualFunctional F.basis c i w •
      (fun k => (F.basis c i k : ℚ)) = w := by
  obtain ⟨n, hn, z, hz⟩ := clear_rational_coordinates w
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr (i : σ) : ((F.basis c).repr z i : ℚ) =
      (n : ℚ) * dualFunctional F.basis c i w := by
    rw [← F.dualFunctional_intCast, hz, map_smul]
    rfl
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hnq
  calc
    (n : ℚ) * ∑ i, dualFunctional F.basis c i w * (F.basis c i k : ℚ) =
        ∑ i, ((F.basis c).repr z i : ℚ) * (F.basis c i k : ℚ) := by
      simp_rw [Finset.mul_sum, hr, mul_assoc]
    _ = (z k : ℚ) := by
      have hz' := congrFun ((F.basis c).sum_repr z) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz'
      exact_mod_cast hz'
    _ = (n : ℚ) * w k := congrFun hz k

theorem inter_rational (c d : F.Cone) (w : σ → ℚ)
    (hc : w ∈ ConvexNerve.polyhedralCone (dualFunctional F.basis) c)
    (hd : w ∈ ConvexNerve.polyhedralCone (dualFunctional F.basis) d)
    (i : σ) (hi : F.basis c i ∉ Set.range (F.basis d)) :
    dualFunctional F.basis c i w = 0 := by
  obtain ⟨n, hn, z, hz⟩ := clear_rational_coordinates w
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hr (a : F.Cone) (j : σ) : ((F.basis a).repr z j : ℚ) =
      (n : ℚ) * dualFunctional F.basis a j w := by
    rw [← F.dualFunctional_intCast, hz, map_smul]
    rfl
  have hzc (j : σ) : 0 ≤ (F.basis c).repr z j := by
    have h := mul_nonneg hnq.le (hc j)
    rw [← hr] at h
    exact_mod_cast h
  have hzd (j : σ) : 0 ≤ (F.basis d).repr z j := by
    have h := mul_nonneg hnq.le (hd j)
    rw [← hr] at h
    exact_mod_cast h
  have hi' := F.inter c d z hzc hzd i hi
  have hzero : (n : ℚ) * dualFunctional F.basis c i w = 0 := by
    rw [← hr, hi', Int.cast_zero]
  exact (mul_eq_zero.mp hzero).resolve_left hnq.ne'

theorem pairing_basis_expansion (c : F.Cone) (u : σ → ℤ) (w : σ → ℚ) :
    pairing u w = ∑ i, dualFunctional F.basis c i w *
      ((dotProduct u (F.basis c i) : ℤ) : ℚ) := by
  conv_lhs => rw [← F.dualFunctional_sum_repr c w]
  simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Int.cast_sum, Int.cast_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem pairing_sub_int (u v : σ → ℤ) (w : σ → ℚ) :
    pairing (u - v) w = pairing u w - pairing v w := by
  simp [pairing, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem pairing_intCast (u v : σ → ℤ) :
    pairing u (fun k => (v k : ℚ)) = ((dotProduct u v : ℤ) : ℚ) := by
  simp [pairing, dotProduct, Int.cast_sum, Int.cast_mul]

theorem pairing_nonneg_of_coordinates (c : F.Cone) (u : σ → ℤ) (w : σ → ℚ)
    (hw : w ∈ ConvexNerve.polyhedralCone (dualFunctional F.basis) c)
    (hu : ∀ i, 0 ≤ dotProduct u (F.basis c i)) :
    0 ≤ pairing u w := by
  rw [F.pairing_basis_expansion]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by exact_mod_cast hu i)

theorem mem_allowed_inter_iff (m : ℕ) (V : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ V.val) (u : σ → ℤ) :
    u ∈ allowed (ConvexNerve.polyhedralCone (dualFunctional F.basis))
        (dilateWeights m f.coeff.support) V.val ↔
      ∀ i, (∀ a ∈ V.val, i ∈ F.commonRays c a) →
        0 ≤ dotProduct (u - (fun j => (m : ℤ) * F.vertex c j)) (F.basis c i) := by
  let vc : σ → ℤ := fun j => (m : ℤ) * F.vertex c j
  have hv : vc ∈ dilateWeights m f.coeff.support :=
    Finset.mem_image.mpr ⟨F.vertex c, F.vertex_mem c, rfl⟩
  have hmin : ∀ w ∈ ConvexNerve.polyhedralCone (dualFunctional F.basis) c,
      ∀ v ∈ dilateWeights m f.coeff.support, pairing vc w ≤ pairing v w := by
    intro w hw v hv
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hv
    apply sub_nonneg.mp
    rw [← pairing_sub_int]
    apply F.pairing_nonneg_of_coordinates c _ w hw
    intro i
    have he : (fun j => (m : ℤ) * v j) - vc = (m : ℤ) • (v - F.vertex c) := by
      ext j
      simp [vc, mul_sub]
    rw [he, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (F.vertex_le c v hv' i)
  rw [mem_allowed_iff_of_minimizer _ _ hc hv hmin]
  constructor
  · intro hu i hi
    have hw : (fun k => (F.basis c i k : ℚ)) ∈
        ⋂ a ∈ V.val, ConvexNerve.polyhedralCone (dualFunctional F.basis) a := by
      simp only [Set.mem_iInter]
      intro a ha j
      obtain ⟨l, hl⟩ := F.mem_commonRays.mp (hi a ha)
      rw [← hl, F.dualFunctional_intCast]
      simp only [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    have h := sub_nonneg.mpr (hu _ hw)
    rw [← pairing_sub_int, pairing_intCast] at h
    exact_mod_cast h
  · intro hu w hw
    have hw' : ∀ a ∈ V.val,
        w ∈ ConvexNerve.polyhedralCone (dualFunctional F.basis) a := by
      simpa only [Set.mem_iInter] using hw
    apply sub_nonneg.mp
    rw [← pairing_sub_int, F.pairing_basis_expansion c]
    apply Finset.sum_nonneg
    intro i hi
    by_cases hcommon : ∀ a ∈ V.val, i ∈ F.commonRays c a
    · exact mul_nonneg (hw' c hc i) (by exact_mod_cast hu i hcommon)
    · push Not at hcommon
      obtain ⟨a, ha, hia⟩ := hcommon
      have hnot : F.basis c i ∉ Set.range (F.basis a) := by
        rintro ⟨j, hj⟩
        exact hia (F.mem_commonRays.mpr ⟨j, hj⟩)
      rw [F.inter_rational c a w (hw' c hc) (hw' a ha) i hnot, zero_mul]

lemma maximalInter_unit_coordinate (V : NonemptySet F.Cone) (c : F.Cone) (i : σ)
    (h : ∃ a ∈ V.val, i ∉ F.commonRays c a) :
    IsUnit (algebraMap (MvPolynomial σ R)
      (Localization.Away (F.maximalInterElement V c)) (X i)) := by
  obtain ⟨a, ha, hi⟩ := h
  apply IsLocalization.Away.isUnit_of_dvd (F.maximalInterElement V c)
  exact (Finset.dvd_prod_of_mem (fun j => (X j : MvPolynomial σ R))
    (Finset.mem_compl.mpr hi)).trans
      (Finset.dvd_prod_of_mem (F.overlapElement c) ha)

def interWeight (V : NonemptySet F.Cone) (c : F.Cone) : σ → ℤ :=
  ∑ a ∈ V.val, ∑ i ∈ (F.commonRays c a)ᶜ, F.dualCharacter c i

lemma chartToLaurent_interElement (V : NonemptySet F.Cone) (c : F.Cone) :
    F.chartToLaurent c (F.maximalInterElement V c) =
      AddMonoidAlgebra.single (F.interWeight V c) 1 := by
  simp [maximalInterElement, overlapElement, map_prod, AddMonoidAlgebra.prod_single, interWeight]

lemma dotProduct_interWeight (V : NonemptySet F.Cone) (c : F.Cone) (i : σ)
    (hi : ∀ a ∈ V.val, i ∈ F.commonRays c a) :
    dotProduct (F.interWeight V c) (F.basis c i) = 0 := by
  simp only [interWeight, sum_dotProduct]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro j hj
  rw [F.dotProduct_dualCharacter]
  have hji : j ≠ i := by
    intro h
    subst j
    exact (Finset.mem_compl.mp hj) (hi a ha)
  simp [hji]

lemma chartToLaurent_supported (c : F.Cone) (p : MvPolynomial σ R) :
    (F.chartToLaurent c p).coeff ∈ Finsupp.supported R R
      {w | ∀ i, 0 ≤ dotProduct w (F.basis c i)} := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
      rw [F.chartToLaurent_monomial]
      exact Finsupp.single_mem_supported R r (fun i => by
        rw [F.dotProduct_chartWeight]
        exact Int.natCast_nonneg _)
  | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add]
      exact Submodule.add_mem _ hp hq

lemma maximalInterToLaurent_support (V : NonemptySet F.Cone) (c : F.Cone)
    (b : Localization.Away (F.maximalInterElement V c))
    (u : σ → ℤ) (hu : u ∈ (F.maximalInterToLaurent V c b).coeff.support)
    (i : σ) (hi : ∀ a ∈ V.val, i ∈ F.commonRays c a) :
    0 ≤ dotProduct u (F.basis c i) := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (F.maximalInterElement V c) b
  have he := congrArg (F.maximalInterToLaurent V c) hp
  simp only [map_mul, map_pow, F.maximalInterToLaurent_algebraMap,
    F.chartToLaurent_interElement, AddMonoidAlgebra.single_pow, one_pow] at he
  have hc := congrArg (fun z : AddMonoidAlgebra R (σ → ℤ) =>
    z.coeff (u + n • F.interWeight V c)) he
  simp only [AddMonoidAlgebra.coeff_mul_single_add, mul_one] at hc
  have hs : u + n • F.interWeight V c ∈ (F.chartToLaurent c p).coeff.support := by
    rw [Finsupp.mem_support_iff, ← hc]
    exact Finsupp.mem_support_iff.mp hu
  have hh := (Finsupp.mem_supported R _).mp (F.chartToLaurent_supported c p) hs i
  simpa only [add_dotProduct, smul_dotProduct, F.dotProduct_interWeight V c i hi,
    smul_zero, add_zero] using hh

lemma maximalInterToLaurent_laurentMonomial (V : NonemptySet F.Cone) (c : F.Cone)
    (w : σ → ℤ)
    (hw : ∀ i, (∀ a ∈ V.val, i ∈ F.commonRays c a) →
      0 ≤ dotProduct w (F.basis c i)) :
    F.maximalInterToLaurent V c
      (laurentMonomial
        (fun i => algebraMap (MvPolynomial σ R)
          (Localization.Away (F.maximalInterElement V c)) (X i))
        (fun i => dotProduct w (F.basis c i))) = AddMonoidAlgebra.single w 1 := by
  change (F.maximalInterToLaurent V c).toRingHom _ = _
  rw [map_laurentMonomial]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      F.maximalInterToLaurent_algebraMap, F.chartToLaurent_X]
    rw [LocalAlgebraHelpers.laurentMonomial_single, F.sum_dotProduct_dualCharacter]
  · intro i hi
    apply F.maximalInter_unit_coordinate
    by_contra! h
    exact (not_le_of_gt hi) (hw i h)

lemma mem_twistedInter_range_coordinates (m : ℕ) (V : NonemptySet F.Cone)
    (c : F.Cone) (g : AddMonoidAlgebra R (σ → ℤ)) :
    g ∈ LinearMap.range (F.twistedInterMap m V c) ↔
      ∀ u ∈ g.coeff.support, ∀ i,
        (∀ a ∈ V.val, i ∈ F.commonRays c a) →
          0 ≤ dotProduct (u - (fun j => (m : ℤ) * F.vertex c j)) (F.basis c i) := by
  constructor
  · rintro ⟨b, rfl⟩ u hu i hi
    have hu' : - (fun j => (m : ℤ) * F.vertex c j) + u ∈
        (F.maximalInterToLaurent V c b).coeff.support := by
      simpa [twistedInterMap, Finsupp.mem_support_iff,
        AddMonoidAlgebra.coeff_single_mul_apply] using hu
    simpa [sub_eq_add_neg, add_comm] using
      F.maximalInterToLaurent_support V c b _ hu' i hi
  · intro hg
    let S : Set (σ → ℤ) := {u | ∀ i,
      (∀ a ∈ V.val, i ∈ F.commonRays c a) →
        0 ≤ dotProduct (u - (fun j => (m : ℤ) * F.vertex c j)) (F.basis c i)}
    have hmem : g ∈ AddMonoidAlgebra.supported R R S := hg
    have hle : AddMonoidAlgebra.supported R R S ≤ LinearMap.range (F.twistedInterMap m V c) := by
      rw [AddMonoidAlgebra.supported_eq_span_single]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨laurentMonomial
        (fun i => algebraMap (MvPolynomial σ R)
          (Localization.Away (F.maximalInterElement V c)) (X i))
        (fun i => dotProduct (u - (fun j => (m : ℤ) * F.vertex c j))
          (F.basis c i)), ?_⟩
      change AddMonoidAlgebra.single _ 1 * F.maximalInterToLaurent V c _ = _
      rw [F.maximalInterToLaurent_laurentMonomial V c _ hu,
        AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      abel
    exact hle hmem

theorem mem_twistedInter_range_iff (m : ℕ) (V : NonemptySet F.Cone)
    (c : F.Cone) (hc : c ∈ V.val) (g : AddMonoidAlgebra R (σ → ℤ)) :
    g ∈ LinearMap.range (F.twistedInterMap m V c) ↔
      g.coeff ∈ Finsupp.supported R R
        (allowed (ConvexNerve.polyhedralCone (dualFunctional F.basis))
          (dilateWeights m f.coeff.support) V.val) := by
  rw [F.mem_twistedInter_range_coordinates, Finsupp.mem_supported]
  constructor
  · intro hg u hu
    exact (F.mem_allowed_inter_iff m V c hc u).2 (hg u hu)
  · intro hg u hu
    exact (F.mem_allowed_inter_iff m V c hc u).1 (hg hu)


lemma transitionExponent_dualCharacter_sum (c d : F.Cone) (j : σ) :
    (∑ i, F.transitionExponent d c i j • F.dualCharacter d i) = F.dualCharacter c j := by
  simpa only [transitionExponent, F.dotProduct_dualCharacter_apply] using
    F.sum_dotProduct_dualCharacter d (F.dualCharacter c j)

lemma transitionPoint_chartToLaurent (c d : F.Cone) (j : σ) :
    F.transitionPoint d c
      (fun i => AddMonoidAlgebra.single (F.dualCharacter d i) (1 : R)) j =
      AddMonoidAlgebra.single (F.dualCharacter c j) 1 := by
  simp only [transitionPoint, LocalAlgebraHelpers.laurentMonomial_single,
    F.transitionExponent_dualCharacter_sum]

/-- Restriction is the actual monomial coordinate change between localizations. -/
theorem exists_maximalRestriction {V W : NonemptySet F.Cone} (h : V.val ⊆ W.val)
    (c d : F.Cone) (hc : c ∈ V.val) (hd : d ∈ W.val) :
    ∃ φ : Localization.Away (F.maximalInterElement V c) →ₐ[R]
        Localization.Away (F.maximalInterElement W d),
      (F.maximalInterToLaurent W d).comp φ = F.maximalInterToLaurent V c ∧
      ∀ i, φ (algebraMap (MvPolynomial σ R) _ (X i)) =
        F.transitionPoint d c
          (fun j => algebraMap (MvPolynomial σ R)
            (Localization.Away (F.maximalInterElement W d)) (X j)) i := by
  let A := Localization.Away (F.maximalInterElement W d)
  let x : σ → A := fun j => algebraMap (MvPolynomial σ R) A (X j)
  have hx : ∀ j ∉ F.commonRays d c, IsUnit (x j) := by
    intro j hj
    exact F.maximalInter_unit_coordinate W d j ⟨c, h hc, hj⟩
  have hy : ∀ a ∈ V.val, ∀ i ∉ F.commonRays c a,
      IsUnit (F.transitionPoint d c x i) := by
    intro a ha i hi
    by_cases hicd : i ∈ F.commonRays c d
    · obtain ⟨j, hji⟩ := F.mem_commonRays.mp hicd
      have hja : j ∉ F.commonRays d a := by
        intro hja
        obtain ⟨l, hl⟩ := F.mem_commonRays.mp hja
        exact hi (F.mem_commonRays.mpr ⟨l, hl.trans hji⟩)
      obtain ⟨v, hv⟩ := F.transitionPoint_common d c x hx j i hji.symm
      rw [hv]
      exact v.isUnit.mul (F.maximalInter_unit_coordinate W d j ⟨a, h ha, hja⟩)
    · exact F.isUnit_transitionPoint d c x hx i hicd
  let ψ : MvPolynomial σ R →ₐ[R] A := aeval (F.transitionPoint d c x)
  have hψ : IsUnit (ψ (F.maximalInterElement V c)) := by
    simp only [maximalInterElement, overlapElement, map_prod]
    apply IsUnit.prod_iff.mpr
    intro a ha
    apply IsUnit.prod_iff.mpr
    intro i hi
    simpa only [ψ, aeval_X] using hy a ha i (Finset.mem_compl.mp hi)
  let φ : Localization.Away (F.maximalInterElement V c) →ₐ[R] A :=
    IsLocalization.Away.liftAlgHom _ (f := ψ) hψ
  have hφ (p : MvPolynomial σ R) :
      φ (algebraMap (MvPolynomial σ R) _ p) = ψ p :=
    IsLocalization.Away.lift_eq (F.maximalInterElement V c) hψ p
  refine ⟨φ, ?_, ?_⟩
  · apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement V c))
    apply MvPolynomial.algHom_ext
    intro i
    change F.maximalInterToLaurent W d
        (φ (algebraMap (MvPolynomial σ R) _ (X i))) =
      F.maximalInterToLaurent V c (algebraMap (MvPolynomial σ R) _ (X i))
    rw [hφ, F.maximalInterToLaurent_algebraMap, F.chartToLaurent_X]
    simp only [ψ, aeval_X]
    calc
      F.maximalInterToLaurent W d (F.transitionPoint d c x i) =
          F.transitionPoint d c (fun j => F.maximalInterToLaurent W d (x j)) i := by
        simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
          F.map_transitionPoint (F.maximalInterToLaurent W d).toRingHom d c x hx i
      _ = AddMonoidAlgebra.single (F.dualCharacter c i) 1 := by
        simp only [x, A, F.maximalInterToLaurent_algebraMap, F.chartToLaurent_X]
        exact F.transitionPoint_chartToLaurent c d i
  · intro i
    rw [hφ]
    exact aeval_X _ _

/-- Multiplication by f^m identifies the local pole generator with its character twist. -/
theorem local_pole_generator (m : ℕ) (V : NonemptySet F.Cone) (c : F.Cone)
    (b : Localization.Away (F.maximalInterElement V c)) :
    let L := AddMonoidAlgebra R (σ → ℤ)
    let j := algebraMap L (Localization.Away f)
    j (F.twistedInterMap m V c b) * (Ring.inverse (j f)) ^ m =
      j (F.maximalInterToLaurent V c b) *
        (Ring.inverse (j (F.chartToLaurent c (F.equation c)))) ^ m := by
  dsimp only
  simp only [twistedInterMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, F.chartToLaurent_equation]
  exact LocalAlgebraHelpers.character_pole_identity _ (F.vertex c) f
    (F.maximalInterToLaurent V c b) m

private theorem allowed_mono_intersection {ι : Type*}
    (C : ι → Set (σ → ℚ)) (Q : Finset (σ → ℤ)) {s t : Finset ι}
    (hst : s ⊆ t) : allowed C Q s ⊆ allowed C Q t := by
  intro u hu w hw
  apply hu w
  simp only [Set.mem_iInter] at hw ⊢
  exact fun i hi => hw i (hst hi)

private theorem commonDelta_linearMap {ι : Type*} [LinearOrder ι]
    {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A →ₗ[R] B) (a : ℕ) (x : CommonCochains (ι := ι) A a) :
    commonDelta R B a (fun I => e (x I)) =
      fun I => e (commonDelta R A a x I) := by
  funext I
  simp only [commonDelta, delta_apply, LinearMap.id_apply, map_sum, map_smul]

variable [LinearOrder F.Cone]

def maximalNumeratorSections (m : ℕ) (V : NonemptySet F.Cone) :
    Submodule R (AddMonoidAlgebra R (σ → ℤ)) :=
  LinearMap.range (F.twistedInterMap m V (V.val.min' V.property))

theorem maximalNumeratorSections_restricts (m : ℕ) {V W : NonemptySet F.Cone}
    (h : V.val ⊆ W.val) :
    F.maximalNumeratorSections m V ≤ F.maximalNumeratorSections m W := by
  intro g hg
  apply (F.mem_twistedInter_range_iff m W _ (Finset.min'_mem _ _) g).2
  have hg' := (F.mem_twistedInter_range_iff m V _ (Finset.min'_mem _ _) g).1 hg
  exact Finsupp.supported_mono (allowed_mono_intersection _ _ h) hg'

theorem maximalNumeratorSections_exact (m a : ℕ)
    (x : CommonCochains (ι := F.Cone) (AddMonoidAlgebra R (σ → ℤ)) (a + 1))
    (hx : commonDelta R (AddMonoidAlgebra R (σ → ℤ)) (a + 1) x = 0)
    (hb : ∀ I, x I ∈ F.maximalNumeratorSections m I.val) :
    ∃ y : CommonCochains (ι := F.Cone) (AddMonoidAlgebra R (σ → ℤ)) a,
      commonDelta R (AddMonoidAlgebra R (σ → ℤ)) a y = x ∧ ∀ I,
        y I ∈ F.maximalNumeratorSections m I.val := by
  let E : AddMonoidAlgebra R (σ → ℤ) ≃ₗ[R] ((σ → ℤ) →₀ R) :=
    AddMonoidAlgebra.coeffLinearEquiv R
  have hx' : commonDelta R ((σ → ℤ) →₀ R) (a + 1) (fun I => (x I).coeff) = 0 := by
    calc
      commonDelta R ((σ → ℤ) →₀ R) (a + 1) (fun I => (x I).coeff) =
          fun I => (commonDelta R (AddMonoidAlgebra R (σ → ℤ)) (a + 1) x I).coeff :=
        commonDelta_linearMap E.toLinearMap (a + 1) x
      _ = 0 := by rw [hx]; rfl
  obtain ⟨y, hy, hyb⟩ := exists_primitive R R (dualFunctional F.basis)
    (complete_of_lattice F.basis F.complete) (dilateWeights m f.coeff.support) a
    (fun I => (x I).coeff) hx'
    (fun I => (F.mem_twistedInter_range_iff m I.val _ (Finset.min'_mem _ _) (x I)).1 (hb I))
  refine ⟨fun I => AddMonoidAlgebra.ofCoeff (y I), ?_, ?_⟩
  · calc
      commonDelta R (AddMonoidAlgebra R (σ → ℤ)) a
          (fun I => AddMonoidAlgebra.ofCoeff (y I)) =
          fun I => AddMonoidAlgebra.ofCoeff (commonDelta R ((σ → ℤ) →₀ R) a y I) :=
        commonDelta_linearMap E.symm.toLinearMap a y
      _ = x := by rw [hy]
  · intro I
    exact (F.mem_twistedInter_range_iff m I.val _ (Finset.min'_mem _ _) _).2 (hyb I)

theorem global_numerator_sections_iff (m : ℕ) (g : AddMonoidAlgebra R (σ → ℤ)) :
    (∀ c, g ∈ F.maximalNumeratorSections m (Index.singleton c).val) ↔
      Toric.SupportedIn (Toric.newtonPolytope f) m g := by
  constructor
  · intro hg
    have hg0 : g.coeff ∈ Finsupp.supported R R
        {u | ∀ w : σ → ℚ, ∃ v ∈ g.coeff.support, pairing v w ≤ pairing u w} := by
      rw [Finsupp.mem_supported]
      intro u hu w
      exact ⟨u, hu, le_rfl⟩
    have hcoc := (constant_cocycle R R
      (ConvexNerve.polyhedralCone (dualFunctional F.basis)) g.coeff.support g.coeff hg0).1
    have hb : ∀ I : Index F.Cone 0, g.coeff ∈ Finsupp.supported R R
        (allowed (ConvexNerve.polyhedralCone (dualFunctional F.basis))
          (dilateWeights m f.coeff.support) I.val.val) := by
      intro I
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp I.property
      have hI : I = Index.singleton c := by
        apply Subtype.ext
        apply Subtype.ext
        exact hc
      subst I
      exact (F.mem_twistedInter_range_iff m (Index.singleton c).val _
        (Finset.min'_mem _ _) g).1 (hg c)
    obtain ⟨g', hg', hgg'⟩ := zero_cocycle_newton_support R F.basis F.complete f m
      (fun _ => g.coeff) hcoc hb
    obtain ⟨c, _⟩ := F.complete 0
    have hgg : g = g' := AddMonoidAlgebra.coeff_injective (hgg' (Index.singleton c))
    simpa only [hgg] using hg'
  · intro hg c
    exact (F.mem_twistedInter_range_iff m (Index.singleton c).val _
      (Finset.min'_mem _ _) g).2
      ((newton_support_constant_cocycle R F.basis f g m hg).2 (Index.singleton c))

end Projective.ToricChart.SmoothFan
