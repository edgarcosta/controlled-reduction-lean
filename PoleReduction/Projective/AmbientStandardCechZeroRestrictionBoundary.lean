import PoleReduction.Projective.StandardComplementZeroWeightAgreement
import PoleReduction.Projective.AmbientStandardCechZeroWeightTotal
import PoleReduction.Projective.TensorAmbientStandardCechInclusion

/-!
# Zero-weight ambient cocycles restrict to actual complement boundaries

The supported constant exterior rows are acyclic in positive Cech degree.
Their normalized equation images are closed and restriction-compatible.
On the Euler kernel these images are the actual generic ambient inclusion.
The resulting primitives are assembled with the original total signs.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization
attribute [local instance 2500] standardCechIntersectionFormsModule
attribute [local instance 2600] standardComplementConstantFormModule
attribute [local instance 2700] standardComplementConstantFormCoefficientTower

variable {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
local notation "L" => CHK.LaurentRing (ι := Fin (n + 2)) R

local instance (priority := 3000) zeroRestrictionComplementCoefficientModule
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) :
    Module K (Forms K (TensorStandardComplementIntersectionRing R K (n + 1) f hf I) q) :=
  coefficientModule K (TensorStandardComplementIntersectionRing R K (n + 1) f hf I) q

/-- Realize the literal Laurent values on each original complement intersection. -/
def standardLaurentCommonCechToComplement (a q : Nat)
    (x : StandardLaurentCommonCechForms R (n + 1) a q) :
    StandardCechForms R K (n + 1) f hf a q :=
  fun I => standardLaurentConstantToComplement R K (n + 1) f hf I.val q (x I)

/-- Every component of the supported realization is closed over the coefficient field. -/
theorem standardLaurentCommonCechToComplement_closed (a q : Nat)
    (x : StandardLaurentCommonCechForms R (n + 1) a q) :
    standardCechExteriorDerivative R K (n + 1) f hf a q
      (standardLaurentCommonCechToComplement R K n f hf a q x) = 0 := by
  funext I
  exact standardLaurentConstantToComplement_closed R K (n + 1) f hf I.val q (x I)

private theorem additiveMap_neg_one_pow
    {S T M P : Type*} [Ring S] [Ring T] [AddCommGroup M] [AddCommGroup P]
    [Module S M] [Module T P] (G : M →+ P) (r : Nat) (w : M) :
    (-1 : T) ^ r • G w = G ((-1 : S) ^ r • w) := by
  induction r with
  | zero => simp only [pow_zero, one_smul]
  | succ r ih =>
      rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_smul, neg_smul, map_neg, ih]

/-- The coefficient-field signs are the original integral signs after realization. -/
theorem standardLaurentConstantToComplement_sign
    (I : StandardIntersectionIndex (n + 1)) (q r : Nat) (w : Forms R L q) :
    (-1 : K) ^ r • standardLaurentConstantToComplement R K (n + 1) f hf I q w =
      standardLaurentConstantToComplement R K (n + 1) f hf I q ((-1 : R) ^ r • w) := by
  exact additiveMap_neg_one_pow
    (standardLaurentConstantToComplement R K (n + 1) f hf I q).toAddMonoidHom r w

private theorem commonDelta_additiveRealization
    {S T ι M : Type*} [CommRing S] [CommRing T] [LinearOrder ι]
    [AddCommGroup M] [Module S M]
    (P : FiniteOrderedCech.NonemptySet ι → Type*)
    [∀ I, AddCommGroup (P I)] [∀ I, Module T (P I)]
    (res : ∀ {I J : FiniteOrderedCech.NonemptySet ι}, I.val ⊆ J.val → P I →ₗ[T] P J)
    (G : ∀ I, M →+ P I) (a : Nat)
    (x : FiniteOrderedCech.CommonCochains (ι := ι) M a)
    (hres : ∀ (I : FiniteOrderedCech.Index ι (a + 1)) (i : I.val.val),
      res (I.face_subset i) (G (I.face i).val (x (I.face i))) = G I.val (x (I.face i))) :
    FiniteOrderedCech.delta T P res a (fun I => G I.val (x I)) =
      fun I => G I.val (FiniteOrderedCech.commonDelta S M a x I) := by
  classical
  funext I
  simp only [FiniteOrderedCech.delta_apply, FiniteOrderedCech.commonDelta,
    LinearMap.id_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hres I i]
  exact additiveMap_neg_one_pow (G I.val) _ _

/-- Supported realization commutes with the literal alternating restriction and its face signs. -/
theorem standardLaurentCommonCechToComplement_delta (a q : Nat)
    (x : StandardLaurentCommonCechForms R (n + 1) a q)
    (hx : ∀ I, x I ∈ standardLaurentZeroSupportedForms R (n + 1) I.val.val q) :
    standardCechDelta R K (n + 1) f hf a q
        (standardLaurentCommonCechToComplement R K n f hf a q x) =
      standardLaurentCommonCechToComplement R K n f hf (a + 1) q
        (FiniteOrderedCech.commonDelta R (Forms R L q) a x) := by
  exact commonDelta_additiveRealization
    (S := R) (T := K)
    (fun I : StandardIntersectionIndex (n + 1) =>
      Forms K (TensorStandardComplementIntersectionRing R K (n + 1) f hf I) q)
    (fun hIJ => standardCechRestriction R K (n + 1) f hf q hIJ)
    (fun I => (standardLaurentConstantToComplement R K (n + 1) f hf I q).toAddMonoidHom)
    a x (fun I i => standardLaurentConstantToComplement_restriction
      R K (n + 1) f hf (I.face_subset i) q _ (hx (I.face i)))

variable [CharZero K]

/-- An actual positive-degree zero-weight row becomes the boundary of closed complement forms. -/
theorem ambientStandardCechZeroWeight_restriction_rowBoundary (hd : 0 < d)
    (a q : Nat) (x : AmbientStandardCechForms R (n + 1) (a + 1) q)
    (hm : ∀ I, x I ∈ standardIntersectionFormWeight R (n + 1) I.val q 0)
    (hx : ambientStandardCechDelta R (n + 1) (a + 1) q x = 0) :
    ∃ y : StandardCechForms R K (n + 1) f hf a q,
      standardCechExteriorDerivative R K (n + 1) f hf a q y = 0 ∧
      standardCechDelta R K (n + 1) f hf a q y =
        tensorAmbientStandardCechToComplement R K (n + 1) f hf (a + 1) q
          (ambientStandardCechToGeneric R K (n + 1) (a + 1) q x) := by
  classical
  by_cases hq : q ≤ n + 1
  · have hxL : FiniteOrderedCech.commonDelta R (Forms R L q) (a + 1)
        (ambientStandardCechToLaurent R n (a + 1) q x) = 0 := by
      rw [ambientStandardCechToLaurent_delta, hx, map_zero]
    obtain ⟨v, hv, hvx⟩ := standardLaurentSupportedCommon_exact R (n + 1) q hq a
      (ambientStandardCechToLaurent R n (a + 1) q x)
      (fun I => ⟨hm I, standardIntersectionFormWeight_zero_supported R (n + 1) I.val q (hm I)⟩)
      hxL
    refine ⟨standardLaurentCommonCechToComplement R K n f hf a q v,
      standardLaurentCommonCechToComplement_closed R K n f hf a q v, ?_⟩
    rw [standardLaurentCommonCechToComplement_delta R K n f hf a q v hv, hvx]
    funext I
    exact standardIntersectionZeroWeightToComplement_agrees R K n f hf hd I.val q (x I) (hm I)
  · refine ⟨0, map_zero _, ?_⟩
    rw [ambientStandardCechForms_eq_zero_of_formDegree_lt R n (a + 1) q (by omega) x,
      map_zero, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the closed row primitives with the unchanged total differential convention. -/
theorem ambientStandardCechZeroWeight_tail_restrictionBoundary (hd : 0 < d)
    (a q : Nat) (z : AmbientStandardCechTotalForms R (n + 1) (a + 1) q)
    (hm : AmbientStandardCechTotalWeightZero R n (a + 1) q z)
    (hz : ambientStandardCechTotalHorizontalDelta R n (a + 1) q z = 0) :
    ∃ y : StandardCechTotalForms R K (n + 1) f hf a q,
      standardCechTotalDifferential R K (n + 1) f hf a q y =
        (0, tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf (a + 1) q
          (ambientStandardCechTotalToGeneric R K (n + 1) (a + 1) q z)) := by
  induction q generalizing a with
  | zero =>
      obtain ⟨y, hyd, hy⟩ := ambientStandardCechZeroWeight_restriction_rowBoundary
        R K n f hf hd a 0 z hm hz
      refine ⟨y, ?_⟩
      rw [standardCechTotalDifferential_zero, hyd, smul_zero, hy]
      rfl
  | succ q ih =>
      obtain ⟨u, hud, hu⟩ := ambientStandardCechZeroWeight_restriction_rowBoundary
        R K n f hf hd a (q + 1) z.1 hm.1 (congrArg Prod.fst hz)
      obtain ⟨v, hv⟩ := ih (a + 1) z.2 hm.2 (congrArg Prod.snd hz)
      refine ⟨(u, v), ?_⟩
      rw [standardCechTotalDifferential_succ, hud, smul_zero, hu, hv,
        standardCechTotalHead_succ]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact add_zero _
        · exact zero_add _

/-- Every positive-degree actual ambient zero-weight cocycle dies on the generic complement. -/
theorem ambientStandardCechZeroWeight_restriction_boundary (hd : 0 < d)
    (q : Nat) (z : AmbientStandardCechTotalForms R (n + 1) 0 (q + 1))
    (hm : AmbientStandardCechTotalWeightZero R n 0 (q + 1) z)
    (hz : ambientStandardCechTotalDifferential R (n + 1) 0 (q + 1) z = 0) :
    ∃ y : StandardCechTotalForms R K (n + 1) f hf 0 q,
      standardCechTotalDifferential R K (n + 1) f hf 0 q y =
        tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf 0 (q + 1)
          (ambientStandardCechTotalToGeneric R K (n + 1) 0 (q + 1) z) := by
  have hzH := ambientStandardCechTotalHorizontalDelta_eq_zero_of_closed R n 0 (q + 1) z hm hz
  have hzhead : z.1 = 0 := ambientStandardCechZeroWeight_zero_closed_eq_zero R n (q + 1)
    (by omega) z.1 hm.1 (congrArg Prod.fst hzH)
  obtain ⟨y, hy⟩ := ambientStandardCechZeroWeight_tail_restrictionBoundary R K n f hf hd
    0 q z.2 hm.2 (congrArg Prod.snd hzH)
  refine ⟨y, hy.trans ?_⟩
  apply Prod.ext
  · change 0 = tensorAmbientStandardCechToComplement R K (n + 1) f hf 0 (q + 1)
      (ambientStandardCechToGeneric R K (n + 1) 0 (q + 1) z.1)
    rw [hzhead, map_zero, map_zero]
  · rfl

end Projective.Hypersurface
