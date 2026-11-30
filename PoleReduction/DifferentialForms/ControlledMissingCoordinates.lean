import PoleReduction.DifferentialForms.ControlledPolynomialDomain

/-! # Affine controlled reduction with missing coordinates

The coefficient at every missing coordinate vanishes. Each derivative term
then supplies the coordinate factor needed to preserve the polynomial domain.
-/

set_option autoImplicit false
noncomputable section
universe u
open MvPolynomial
open scoped BigOperators
namespace Projective.DifferentialForms.Remark116
attribute [local instance 2000] Submodule.module

def rawMatrix {R : Type u} [CommRing R] {n d D : Nat}
    {f : Polynomial R n} {T : Finset (Vars n)} {v : Exponent n}
    (s : ControlledSplitting f d T D) (q : SeedMap R n d D T v)
    (c : Vars n -> R) (g : Numerators R n d T v) : Polynomial R n :=
  Finset.univ.sum (fun i =>
    (C (if Membership.mem T i then c i else c i + 1) * s.coeff i (q g) +
      X i * pderiv i (s.coeff i (q g))) *
      monomial (controlledShift (if Membership.mem T i then T.erase i else T)) 1)


variable {R : Type u} [CommRing R] {n d D : Nat}
    {f : Polynomial R n} {T : Finset (Vars n)} {v : Exponent n}

private def rawLinear (s : ControlledSplitting f d T D) (q : SeedMap R n d D T v)
    (c : Vars n → R) : Numerators R n d T v →ₗ[R] Polynomial R n :=
  ∑ i, (LinearMap.mulRight R
      (monomial (controlledShift (if i ∈ T then T.erase i else T)) 1) ∘ₗ
    ((if i ∈ T then c i else c i + 1) • LinearMap.id +
      LinearMap.mulLeft R (X i) ∘ₗ (pderiv i).toLinearMap)) ∘ₗ s.coeff i ∘ₗ q

private theorem rawLinear_apply (s : ControlledSplitting f d T D)
    (q : SeedMap R n d D T v) (c : Vars n → R) (g : Numerators R n d T v) :
    rawLinear s q c g = rawMatrix s q c g := by
  simp only [rawLinear, rawMatrix, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, smul_eq_C_mul]

theorem monomial_controlledShift (U : Finset (Vars n)) :
    monomial (controlledShift U) (1 : R) = ∏ i ∈ U, X i := by
  simp only [controlledShift, monomial_sum_one, X]

private theorem shift_dvd {U V : Finset (Vars n)} (hUV : U ⊆ V) :
    monomial (controlledShift U) (1 : R) ∣ monomial (controlledShift V) 1 := by
  classical
  apply MvPolynomial.monomial_dvd_monomial.mpr
  refine ⟨Or.inr ?_, dvd_rfl⟩
  intro i
  by_cases hi : i ∈ U
  · simp [controlledShift_apply, hi, hUV hi]
  · simp [controlledShift_apply, hi]

theorem rawMatrix_homogeneous (s : ControlledSplitting f d T D)
    (q : SeedMap R n d D T v) (hD : D + T.card = baseDegree n d + d)
    (c : Vars n → R) (g : Numerators R n d T v) :
    (rawMatrix s q c g).IsWeightedHomogeneous (1 : Vars n → Int) (baseDegree n d : Int) := by
  classical
  have hprod (U : Finset (Vars n)) :
      (monomial (controlledShift U) (1 : R)).IsWeightedHomogeneous
        (1 : Vars n → Int) (U.card : Int) := by
    rw [← controlledShift_degree U, ← Koszul.weight_one_int]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  apply Submodule.sum_mem (weightedHomogeneousSubmodule R (1 : Vars n → Int) _)
  intro i _
  have hc := s.coeff_homogeneous i (q g)
  have hx := (isWeightedHomogeneous_X R (1 : Vars n → Int) i).mul
    (pderiv_weighted_homogeneous R hc i)
  have hx' : (X i * pderiv i (s.coeff i (q g))).IsWeightedHomogeneous
      (1 : Vars n → Int) ((D : Int) - d + if i ∈ T then 1 else 0) := by
    convert hx using 1
    simp only [Pi.one_apply]
    ring
  have hadd := (hc.C_mul (if i ∈ T then c i else c i + 1)).add hx'
  have hDz : (D : Int) + T.card = (baseDegree n d : Int) + d := by exact_mod_cast hD
  by_cases hi : i ∈ T
  · have h := hadd.mul (hprod (T.erase i))
    have hcz : ((T.erase i).card : Int) + 1 = (T.card : Int) := by
      exact_mod_cast Finset.card_erase_add_one hi
    have hdeg : (D : Int) - d + 1 + ((T.erase i).card : Int) = baseDegree n d := by omega
    simpa only [mem_weightedHomogeneousSubmodule, hi, ite_true, hdeg] using h
  · have h := hadd.mul (hprod T)
    have hdeg : (D : Int) - d + 0 + (T.card : Int) = baseDegree n d := by omega
    simpa only [mem_weightedHomogeneousSubmodule, hi, ite_false, hdeg] using h

theorem rawMatrix_mem (s : ControlledSplitting f d T D) (q : SeedMap R n d D T v)
    (hD : D + T.card = baseDegree n d + d) (c : Vars n → R)
    (hc : ∀ i, i ∈ missing T v → c i = 0) (g : Numerators R n d T v) :
    rawMatrix s q c g ∈ domain R n d T v := by
  classical
  refine ⟨rawMatrix_homogeneous s q hD c g, ?_⟩
  suffices hdiv : monomial (controlledShift (missing T v)) (1 : R) ∣ rawMatrix s q c g by
    obtain ⟨w, hw⟩ := hdiv
    exact ⟨w, hw.symm⟩
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i ∈ missing T v
  · have hiT := (Finset.mem_filter.mp hi).1
    simp only [hiT, ite_true, hc i hi, map_zero, zero_mul, zero_add]
    have hprod : X i * monomial (controlledShift (T.erase i)) (1 : R) =
        monomial (controlledShift T) 1 := by
      simp only [monomial_controlledShift]
      exact Finset.mul_prod_erase T _ hiT
    have he : (X i * pderiv i (s.coeff i (q g))) *
        monomial (controlledShift (T.erase i)) 1 =
        pderiv i (s.coeff i (q g)) * monomial (controlledShift T) 1 := by
      rw [← hprod]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right (shift_dvd (Finset.filter_subset _ _)) _
  · apply dvd_mul_of_dvd_right
    apply shift_dvd
    intro j hj
    by_cases hiT : i ∈ T
    · simp only [hiT, ite_true, Finset.mem_erase]
      exact ⟨fun h => hi (h ▸ hj), (Finset.mem_filter.mp hj).1⟩
    · simpa only [hiT, ite_false] using (Finset.mem_filter.mp hj).1

private theorem rawLinear_affine (s : ControlledSplitting f d T D)
    (q : SeedMap R n d D T v) (c : Vars n → R) :
    rawLinear s q c = rawLinear s q 0 +
      ∑ i, c i • (rawLinear s q (Pi.single i 1) - rawLinear s q 0) := by
  classical
  let Q (i : Vars n) :=
    LinearMap.mulRight R (monomial (controlledShift (if i ∈ T then T.erase i else T)) 1) ∘ₗ
      s.coeff i ∘ₗ q
  have hdiff (c : Vars n → R) :
      rawLinear s q c - rawLinear s q 0 = ∑ i, c i • Q i := by
    apply LinearMap.ext
    intro g
    simp only [rawLinear, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Pi.zero_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Q]
    split_ifs <;> simp [add_smul, add_mul]
  have hsingle (i : Vars n) :
      rawLinear s q (Pi.single i 1) - rawLinear s q 0 = Q i := by
    rw [hdiff]
    simp [Pi.single_apply]
  simp_rw [hsingle]
  exact sub_eq_iff_eq_add'.mp (hdiff c)

theorem affine_domain_maps (R : Type u) [CommRing R] (n d D : Nat) :
  forall (f : Polynomial R n) (T : Finset (Vars n)) (v : Exponent n),
    v.degree = d → D + T.card = baseDegree n d + d →
    forall (s : ControlledSplitting f d T D) (q : SeedMap R n d D T v),
    exists (A : Module.End R (Numerators R n d T v))
      (B : Vars n → Module.End R (Numerators R n d T v)),
      (forall i, Membership.mem (missing T v) i → B i = 0) ∧
      forall (c : Vars n → R),
        (forall i, Membership.mem (missing T v) i → c i = 0) →
        forall g, (A g + Finset.univ.sum (fun i => HSMul.hSMul (c i) (B i g))).val =
          rawMatrix s q c g := by
  classical
  intro f T v _hv hD s q
  let M (c : Vars n → R) (hc : ∀ i, i ∈ missing T v → c i = 0) :=
    (rawLinear s q c).codRestrict (domain R n d T v)
      (fun g => by rw [rawLinear_apply]; exact rawMatrix_mem s q hD c hc g)
  have hM (c : Vars n → R) (hc) (g) : (M c hc g).val = rawMatrix s q c g :=
    rawLinear_apply s q c g
  let A := M 0 (by simp)
  let B (i : Vars n) := if hi : i ∈ missing T v then 0 else
    M (Pi.single i 1) (by
      intro j hj
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [hij]) - A
  refine ⟨A, B, ?_, ?_⟩
  · intro i hi
    simp [B, hi]
  · intro c hc g
    have h := LinearMap.congr_fun (rawLinear_affine s q c) g
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, rawLinear_apply] at h
    rw [h]
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
    rw [show (A g).val = rawMatrix s q 0 g from hM 0 (by simp) g]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ missing T v
    · simp [B, hi, hc i hi]
    · simp [B, hi, A, hM]

end Projective.DifferentialForms.Remark116
