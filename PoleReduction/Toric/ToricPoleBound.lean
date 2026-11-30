import PoleReduction.Toric.ToricLogRepresentative
import PoleReduction.Toric.ToricSmallPole
import PoleReduction.Toric.TorusControlledReduction

/-!
# Toric pole bounds and integral coordinates

The restriction maps below evaluate logarithmic chart forms on the Laurent
complement presentation. A fixed equation-open chart receives the whole
torus complement, so evaluating the degree-zero Cech component of a total
boundary produces one primitive on that presentation.

The bounded representative comes from the supplied integral logarithmic
representative and bounded row elimination. The coordinate proof uses the
splittings in `IntegralToricBasis`. Its divisions by k - 1 are integral
under the stated unit hypothesis and n + 1 <= p.
-/



noncomputable section
open scoped BigOperators TensorProduct
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 400000

section
variable (R S A U : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing U]
  [Algebra R S] [Algebra R A] [Algebra R U] [Algebra S U] [Algebra A U]
  [IsScalarTower R S U] [IsScalarTower R A U]
  {I : Type*} (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))

attribute [local instance 2000] Projective.DifferentialForms.formsScalarModule
  Projective.DifferentialForms.formsScalarTower Projective.DifferentialForms.formsTower

def unitLogMap : LogCotangent R A y →ₗ[A] Ω[U⁄S] :=
  LogCotangent.liftLinear (KaehlerDifferential.map R S A U)
    (fun i => (↑((z i)⁻¹) : U) • D S U (z i : U)) (by
      intro i
      rw [KaehlerDifferential.map_D, hz i, ← algebraMap_smul U, hz i, smul_smul,
        Units.mul_inv, one_smul])

def unitLogFormsMap (q : ℕ) : LogForms R A y q →ₗ[R] Forms S U q := by
  let W : Ω[U⁄S] [⋀^Fin q]→ₗ[A] Forms S U q :=
    { toMultilinearMap := (exteriorPower.ιMulti U q).toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := (exteriorPower.ιMulti U q).map_eq_zero_of_eq }
  exact (exteriorPower.alternatingMapLinearEquiv
    (W.compLinearMap (unitLogMap R S A U y z hz))).restrictScalars R

@[simp] theorem unitLogMap_d (a : A) :
    unitLogMap R S A U y z hz (LogCotangent.d R A y a) =
      D S U (algebraMap A U a) := by
  simp [unitLogMap]

@[simp] theorem unitLogMap_dlog (i : I) :
    unitLogMap R S A U y z hz (LogCotangent.dlog R A y i) =
      (↑((z i)⁻¹) : U) • D S U (z i : U) := by
  simp [unitLogMap]

@[simp] theorem unitLogFormsMap_iota (q : ℕ) (v : Fin q → LogCotangent R A y) :
    unitLogFormsMap R S A U y z hz q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti U q (fun i => unitLogMap R S A U y z hz (v i)) := by
  simp only [unitLogFormsMap, LinearMap.restrictScalars_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem unitLogFormsMap_smul (q : ℕ) (a : A) (w : LogForms R A y q) :
    unitLogFormsMap R S A U y z hz q (a • w) =
      algebraMap A U a • unitLogFormsMap R S A U y z hz q w := by
  change exteriorPower.alternatingMapLinearEquiv _ (a • w) = _
  rw [map_smul]
  rfl
end

section Closed
variable (S U : Type*) [CommRing S] [CommRing U] [Algebra S U]
  {τ : Type*} [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial τ S) U] [IsScalarTower S (MvPolynomial τ S) U]
  (f : MvPolynomial τ S) [IsLocalization.Away f U]

 def ClosedOneForm (v : Ω[U⁄S]) : Prop :=
  ∀ q (w : Forms S U q),
    exteriorDerivative S U f (q + 1) (wedgeLeft S U q v w) =
      -(wedgeLeft S U (q + 1) v (exteriorDerivative S U f q w))

 theorem D_unit_inv (v : Uˣ) :
    D S U (↑v⁻¹ : U) = -(((↑v⁻¹ : U) * (↑v⁻¹ : U)) • D S U (v : U)) := by
  have hp : (v : U) • D S U (↑v⁻¹ : U) +
      (↑v⁻¹ : U) • D S U (v : U) = 0 := by
    rw [← Derivation.leibniz, Units.mul_inv, Derivation.map_one_eq_zero]
  have hd := eq_neg_of_add_eq_zero_left hp
  have hi := congrArg (fun x : Ω[U⁄S] => (↑v⁻¹ : U) • x) hd
  simpa only [smul_neg, smul_smul, Units.inv_mul, one_smul] using hi

 theorem closedOneForm_D (a : U) : ClosedOneForm S U f (D S U a) :=
  fun q w => exteriorDerivative_wedge_D S U f q a w

 theorem closedOneForm_unit (v : Uˣ) :
    ClosedOneForm S U f ((↑v⁻¹ : U) • D S U (v : U)) := by
  intro q w
  have hd := exteriorDerivative_wedge_D S U f q (v : U) w
  have hw (r : ℕ) (a : U) (v : Ω[U⁄S]) (w : Forms S U r) :
      wedgeLeft S U r (a • v) w = a • wedgeLeft S U r v w := by
    exact congrArg (fun T => T w) ((wedgeLeft S U r).map_smul a v)
  rw [hw, hw, exteriorDerivative_smul, D_unit_inv, hd]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    wedgeLeft_self, smul_zero, neg_zero, zero_add, smul_neg]

 theorem exteriorDerivative_iotaMulti_closed (q : ℕ) (v : Fin q → Ω[U⁄S])
    (hv : ∀ i, ClosedOneForm S U f (v i)) :
    exteriorDerivative S U f q (exteriorPower.ιMulti U q v) = 0 := by
  induction q with
  | zero =>
      rw [show v = (fun i : Fin 0 => D S U (Fin.elim0 i)) from Subsingleton.elim _ _]
      exact exteriorDerivative_exact_wedge S U f 0 Fin.elim0
  | succ q ih =>
      rw [← Fin.cons_self_tail v, ← wedgeLeft_ιMulti, hv 0,
        ih (Fin.tail v) (fun i => hv i.succ), map_zero, neg_zero]

 theorem exteriorDerivative_smul_iotaMulti_closed (q : ℕ) (a : U)
    (v : Fin q → Ω[U⁄S]) (hv : ∀ i, ClosedOneForm S U f (v i)) :
    exteriorDerivative S U f q (a • exteriorPower.ιMulti U q v) =
      exteriorPower.ιMulti U (q + 1) (Fin.cons (D S U a) v) := by
  rw [exteriorDerivative_smul, exteriorDerivative_iotaMulti_closed S U f q v hv,
    smul_zero, add_zero, wedgeLeft_ιMulti]
end Closed

section Differential
variable (R S A U : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing U]
  [Algebra R S] [Algebra R A] [Algebra R U] [Algebra S U] [Algebra A U]
  [IsScalarTower R S U] [IsScalarTower R A U]
  {I : Type*} [Finite I] (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ S) U] [IsScalarTower S (MvPolynomial τ S) U]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ S) [IsLocalization.Away g U]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

attribute [local instance 2000] Projective.DifferentialForms.formsScalarModule
  Projective.DifferentialForms.formsScalarTower Projective.DifferentialForms.formsTower

 theorem unitLogFormsMap_weighted (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    unitLogFormsMap R S A U y z hz q (weightedLogWedge R A y q a v) =
      algebraMap A U a • exteriorPower.ιMulti U q
        (fun i => unitLogMap R S A U y z hz (logDifferentialGenerator R A y (v i))) := by
  rw [weightedLogWedge, unitLogFormsMap_smul, unitLogFormsMap_iota]
  rfl

 theorem unitLogFormsMap_differential (q : ℕ) (w : LogForms R A y q) :
    unitLogFormsMap R S A U y z hz (q + 1) (logExteriorDerivative R A y f e hy q w) =
      exteriorDerivative S U g q (unitLogFormsMap R S A U y z hz q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w v hw hv => simp only [map_add, hw, hv]
  | hv a v =>
      let t : Fin q → Ω[U⁄S] := fun j =>
        unitLogMap R S A U y z hz (logDifferentialGenerator R A y (v j))
      have ht : ∀ j, ClosedOneForm S U g (t j) := by
        intro j
        dsimp only [t]
        cases hv : v j with
        | inl b =>
            simp only [logDifferentialGenerator, unitLogMap_d]
            exact closedOneForm_D S U g (algebraMap A U b)
        | inr i =>
            simp only [logDifferentialGenerator, unitLogMap_dlog]
            exact closedOneForm_unit S U g (z i)
      rw [logExteriorDerivative_generator, unitLogFormsMap_weighted,
        unitLogFormsMap_weighted, map_one, one_smul]
      rw [exteriorDerivative_smul_iotaMulti_closed S U g q (algebraMap A U a) t ht]
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, logDifferentialGenerator, unitLogMap_d]
      · rfl
local instance unitFormsTower (q : ℕ) : IsScalarTower R S (Forms S U q) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap S U (algebraMap R S r)) • w = (algebraMap R U r) • w
  rw [← IsScalarTower.algebraMap_apply R S U]

def unitLogGenericMap (q : ℕ) : S ⊗[R] LogForms R A y q →ₗ[S] Forms S U q :=
  by
    letI : IsScalarTower R S (Forms S U q) := unitFormsTower R S U q
    let l : LogForms R A y q →ₗ[R] Forms S U q := unitLogFormsMap R S A U y z hz q
    exact LinearMap.liftBaseChange (R := R) (N := Forms S U q) S l

 theorem unitLogGenericMap_differential (q : ℕ) (w : S ⊗[R] LogForms R A y q) :
    unitLogGenericMap R S A U y z hz (q + 1)
      ((logExteriorDerivative R A y f e hy q).baseChange S w) =
      exteriorDerivative S U g q (unitLogGenericMap R S A U y z hz q w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w v hw hv => simp only [map_add, hw, hv]
  | tmul a w =>
      simp only [unitLogGenericMap, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
        unitLogFormsMap_differential R S A U y z hz f g e hy]
      exact ((exteriorDerivative S U g q).map_smul a _).symm
end Differential
end



noncomputable section
set_option maxHeartbeats 400000

 theorem localization_relation_transfer
    {C L H U : Type*} [CommRing C] [CommRing L] [CommRing H] [CommRing U]
    (g : C) (e : C →+* L) (j : L →+* H) (hj : Function.Injective j)
    (v : L →+* U)
    (ψ : Localization.Away g →+* H) (φ : Localization.Away g →+* U)
    (hψ : ∀ x, ψ (algebraMap C (Localization.Away g) x) = j (e x))
    (hφ : ∀ x, φ (algebraMap C (Localization.Away g) x) = v (e x))
    (hg : IsUnit (v (e g)))
    (w : Localization.Away g) (l r : L) (h : j l * ψ w = j r) :
    v l * φ w = v r := by
  let a := (IsLocalization.Away.sec g w).1
  let k := (IsLocalization.Away.sec g w).2
  have hs := IsLocalization.Away.sec_spec g w
  have hsψ := congrArg ψ hs
  have hsφ := congrArg φ hs
  simp only [map_mul, hψ, map_pow] at hsψ
  simp only [map_mul, hφ, map_pow] at hsφ
  change ψ w * j (e g) ^ k = j (e a) at hsψ
  change φ w * v (e g) ^ k = v (e a) at hsφ
  have hbase : l * e a = r * e g ^ k := by
    apply hj
    simp only [map_mul, map_pow]
    rw [← hsψ, ← mul_assoc, h]
  apply (hg.pow k).mul_left_injective
  change (v l * φ w) * v (e g) ^ k = v r * v (e g) ^ k
  rw [mul_assoc, hsφ, ← map_mul, hbase, map_mul, map_pow]
end



noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open scoped BigOperators
open MvPolynomial
namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

def chartEvaluation (c : F.Cone) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] LaurentComplementPresentation R K f :=
  (integralLaurentEvaluation R K f).comp (F.chartToLaurent c)

 theorem chartEvaluation_X_isUnit (c : F.Cone) (i : Fin (n + 1)) :
    IsUnit (F.chartEvaluation (K := K) c (X i)) := by
  change IsUnit (integralLaurentEvaluation R K f (F.chartToLaurent c (X i)))
  rw [F.chartToLaurent_X]
  exact (CHK.latticeUnit R (F.dualCharacter c i)).isUnit.map
    (integralLaurentEvaluation R K f).toMonoidHom

 theorem chartEvaluation_equation_isUnit (c : F.Cone) :
    IsUnit (F.chartEvaluation (K := K) c (F.equation c)) := by
  change IsUnit (integralLaurentEvaluation R K f (F.chartToLaurent c (F.equation c)))
  rw [F.chartToLaurent_equation, map_mul]
  apply IsUnit.mul
  · exact (CHK.latticeUnit R (-F.vertex c)).isUnit.map
      (integralLaurentEvaluation R K f).toMonoidHom
  · exact IsUnit.of_mul_eq_one_right _ (laurentEquationInverse_spec R K f)

 theorem rep_effectiveFixedPiece (c : F.Cone) :
    F.rep (F.effectiveInter (Index.singleton (F.effectiveFixedPiece c)).val) =
      F.fixedPiece c := by
  simp [rep, effectiveInter, Index.singleton, effectiveFixedPiece]

 theorem chartEvaluation_fixedInter_isUnit (c : F.Cone) :
    IsUnit (F.chartEvaluation (K := K) c
      (F.interElement (F.effectiveInter (Index.singleton (F.effectiveFixedPiece c)).val))) := by
  let x : Fin (n + 1) → LaurentComplementPresentation R K f :=
    fun i => F.chartEvaluation (K := K) c (X i)
  have hx : ∀ i, IsUnit (x i) := F.chartEvaluation_X_isUnit c
  have heval : aeval x = F.chartEvaluation (K := K) c := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X x i
  have he : IsUnit (aeval x (F.equation c)) := by
    rw [heval]
    exact F.chartEvaluation_equation_isUnit c
  have hp : IsUnit (aeval x (F.pieceElement c (F.fixedPiece c))) := by
    apply (F.isUnit_aeval_pieceElement_iff c (F.fixedPiece c) x).mpr
    refine ⟨fun i _ => hx i, ?_⟩
    change IsUnit (aeval (F.transitionPoint c c x) (F.fixedPiece c).element)
    rw [F.transitionPoint_self, F.fixedPiece_element]
    exact he
  simpa [interElement, effectiveInter, Index.singleton, rep, effectiveFixedPiece, fixedPiece, heval] using hp

abbrev fixedInterPolynomial (c : F.Cone) :=
  F.interElement (F.effectiveInter (Index.singleton (F.effectiveFixedPiece c)).val)

def fixedRegularEvaluation (c : F.Cone) :
    Localization.Away (F.fixedInterPolynomial c) →ₐ[R] LaurentComplementPresentation R K f :=
  IsLocalization.Away.liftAlgHom (F.fixedInterPolynomial c)
    (F.chartEvaluation_fixedInter_isUnit (K := K) c)

 theorem fixedRegularEvaluation_algebraMap (c : F.Cone)
    (a : MvPolynomial (Fin (n + 1)) R) :
    F.fixedRegularEvaluation (K := K) c
      (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (F.fixedInterPolynomial c)) a) =
      F.chartEvaluation (K := K) c a := by
  exact IsLocalization.Away.lift_eq (F.fixedInterPolynomial c)
    (F.chartEvaluation_fixedInter_isUnit (K := K) c) a

 theorem fixedRegularEvaluation_t_isUnit (c : F.Cone) :
    IsUnit (F.fixedRegularEvaluation (K := K) c
      (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).t) := by
  change IsUnit (F.fixedRegularEvaluation (K := K) c
    (algebraMap (MvPolynomial (Fin (n + 1)) R) _
      (F.equation (F.rep (F.effectiveInter
        (Index.singleton (F.effectiveFixedPiece c)).val)).cone)))
  rw [F.fixedRegularEvaluation_algebraMap, F.rep_effectiveFixedPiece]
  exact F.chartEvaluation_equation_isUnit c

def fixedComplementEvaluation (c : F.Cone) :
    (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).A →ₐ[R]
      LaurentComplementPresentation R K f := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  letI : IsScalarTower R D.P D.A := D.towerPA
  let φ : D.P →ₐ[R] LaurentComplementPresentation R K f :=
    F.fixedRegularEvaluation (K := K) c
  exact IsLocalization.Away.liftAlgHom D.t (f := φ)
    (F.fixedRegularEvaluation_t_isUnit (K := K) c)

theorem fixedComplementEvaluation_algebraMap (c : F.Cone)
    (a : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P) :
    F.fixedComplementEvaluation (K := K) c
      (algebraMap (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).A a) =
      F.fixedRegularEvaluation (K := K) c a := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  letI : IsScalarTower R D.P D.A := D.towerPA
  let φ : D.P →ₐ[R] LaurentComplementPresentation R K f :=
    F.fixedRegularEvaluation (K := K) c
  exact IsLocalization.Away.lift_eq D.t
    (F.fixedRegularEvaluation_t_isUnit (K := K) c) a

theorem chartEvaluation_X (c : F.Cone) (i : Fin (n + 1)) :
    F.chartEvaluation (K := K) c (X i) =
      CHK.monomial (LaurentComplementPresentation R K f)
        (CHK.torusCoordinateUnit K (presentationEquation R K f)) (F.dualCharacter c i) := by
  simp [chartEvaluation, F.chartToLaurent_X, integralLaurentEvaluation,
    CHK.evalAlgHom, CHK.monomialHom]

def fixedCharacterUnit (c : F.Cone) (i : Fin (n + 1)) :
    (LaurentComplementPresentation R K f)ˣ :=
  CHK.monomialUnit (LaurentComplementPresentation R K f)
    (CHK.torusCoordinateUnit K (presentationEquation R K f)) (F.dualCharacter c i)

theorem fixedRegularEvaluation_y (c : F.Cone)
    (i : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).I) :
    F.fixedRegularEvaluation (K := K) c
      ((F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).y i) =
      (F.fixedCharacterUnit (K := K) c
        (show Fin (n + 1) from (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).e i) :
          LaurentComplementPresentation R K f) := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  change F.fixedRegularEvaluation (K := K) c (D.y i) = _
  rw [D.hy i]
  change F.fixedRegularEvaluation (K := K) c
    (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (F.fixedInterPolynomial c))
      (X (show Fin (n + 1) from D.e i))) = _
  rw [F.fixedRegularEvaluation_algebraMap, F.chartEvaluation_X]
  rfl

theorem fixedComplementEvaluation_y (c : F.Cone)
    (i : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).I) :
    F.fixedComplementEvaluation (K := K) c
      (algebraMap (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).A
          ((F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).y i)) =
      (F.fixedCharacterUnit (K := K) c
        (show Fin (n + 1) from (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).e i) :
          LaurentComplementPresentation R K f) := by
  rw [F.fixedComplementEvaluation_algebraMap, F.fixedRegularEvaluation_y]

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

 theorem effectiveLogarithmic_bounded (a q : ℕ) (x : F.EffectiveTotal a q)
    (hx : F.effectiveLogarithmic a q x) :
    F.effectiveBounded id a q x := by
  induction q generalizing a with
  | zero =>
      intro I
      exact F.effectiveLog_le_bounded 0 I.val (hx I)
  | succ q ih =>
      exact ⟨fun I => F.effectiveLog_le_bounded (q + 1) I.val (hx.1 I),
        ih (a + 1) x.2 hx.2⟩

variable [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

theorem effective_bounded_elimination (hf : FaceNondegenerate f)
    (a q : ℕ) (x : F.EffectiveTotal a q)
    (hx : F.effectiveBounded id a q x)
    (hclosed : F.effectiveDifferential a q x = 0) :
    ∃ eta : CechTotal.Cochain F.effectiveInt a q,
      ∃ nu : CechTotal.Primitive F.effectiveInt a q,
        (∀ I, eta I ∈ F.effectivePole q q I.val) ∧
        CechTotal.delta R F.effectiveInt F.effectiveRes a q eta = 0 ∧
        CechTotal.PrimitiveBounded R F.effectiveInt
          (fun q V => F.effectivePole q q V) a q nu ∧
        x = CechTotal.head R F.effectiveInt a q eta +
          CechTotal.primitiveDifferential R F.effectiveInt F.effectiveRes F.effectiveD a q nu := by
  exact CechTotal.bounded_elimination R F.effectiveInt
    (fun q V => F.effectivePole q q V) F.effectiveRes F.effectiveD
    (fun h h' q => F.effectiveRes_comp h h' q)
    (fun h q x => F.effectiveD_res h q x)
    (fun V q x => F.effectiveD_sq V q x)
    (fun V q x hx => F.effectiveD_pole q q V x hx)
    (fun a q x hx hclosed => F.effective_form_rows_exact hf q a q x hx hclosed)
    a q x hx (by rw [hclosed]; rfl)


end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
universe u
variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

abbrev LaurentTopCohomology :=
  (localizedDeRhamComplex K (LaurentComplementPresentation R K f)
    (CHK.torusDenominator K (presentationEquation R K f))).homology (n + 1)

def laurentPoleClass (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    LaurentTopCohomology K f :=
  topDeRhamClass K (LaurentComplementPresentation R K f)
    (CHK.torusDenominator K (presentationEquation R K f)) n (by simp)
    (laurentPoleForm R K f g m)

def logarithmicDerivative (i : Fin (n + 1))
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) :
    AddMonoidAlgebra R (Fin (n + 1) → ℤ) :=
  AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 g.coeff)

structure IntegralToricBasis (β : Type) [Fintype β] where
  pole : β → ℕ
  numerator : β → AddMonoidAlgebra R (Fin (n + 1) → ℤ)
  supported : ∀ i, SupportedIn (newtonPolytope f) (pole i) (numerator i)
  pole_le : ∀ i, pole i ≤ n + 1
  basis : Module.Basis β K (LaurentTopCohomology K f)
  represents : ∀ i, basis i = laurentPoleClass K f (numerator i) (pole i)
  constant : ∃ a : β →₀ R,
    (∀ i ∈ a.support, pole i = 0) ∧ a.sum (fun i c => c • numerator i) = 1
  split : ∀ (k : ℕ), 1 ≤ k → k ≤ n + 1 →
    ∀ h : AddMonoidAlgebra R (Fin (n + 1) → ℤ), SupportedIn (newtonPolytope f) k h →
      ∃ a : β →₀ R, ∃ g₀ : AddMonoidAlgebra R (Fin (n + 1) → ℤ),
      ∃ gi : Fin (n + 1) → AddMonoidAlgebra R (Fin (n + 1) → ℤ),
        (∀ i ∈ a.support, pole i = k) ∧
        SupportedIn (newtonPolytope f) (k - 1) g₀ ∧
        (∀ i, SupportedIn (newtonPolytope f) (k - 1) (gi i)) ∧
        h = a.sum (fun i c => c • numerator i) + f * g₀ +
          if k = 1 then 0 else ∑ i, gi i * logarithmicDerivative i f

theorem laurentPoleForm_add
    (g h : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    laurentPoleForm R K f (g + h) m =
      laurentPoleForm R K f g m + laurentPoleForm R K f h m := by
  unfold laurentPoleForm logarithmicPoleForm
  rw [map_add, add_mul]
  exact add_smul _ _ _

theorem laurentPoleForm_smul
    (r : R) (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    laurentPoleForm R K f (r • g) m =
      algebraMap R K r • laurentPoleForm R K f g m := by
  simp only [laurentPoleForm, map_smul, logarithmicPoleForm, Algebra.smul_mul_assoc,
    smul_assoc, ← IsScalarTower.algebraMap_smul K r]

theorem laurentPoleClass_add
    (g h : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    laurentPoleClass K f (g + h) m =
      laurentPoleClass K f g m + laurentPoleClass K f h m := by
  simp only [laurentPoleClass, laurentPoleForm_add, map_add]

theorem laurentPoleClass_smul
    (r : R) (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    laurentPoleClass K f (r • g) m =
      algebraMap R K r • laurentPoleClass K f g m := by
  unfold laurentPoleClass
  rw [laurentPoleForm_smul]
  exact (topDeRhamClass K (LaurentComplementPresentation R K f)
    (CHK.torusDenominator K (presentationEquation R K f)) n (by simp)).map_smul _ _

theorem supportedIn_logarithmicDerivative
    {Delta : Set (Fin (n + 1) → ℝ)} {m : ℕ}
    {g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)}
    (hg : SupportedIn Delta m g) (i : Fin (n + 1)) :
    SupportedIn Delta m (logarithmicDerivative i g) := by
  intro u hu
  apply hg u
  by_contra h
  have hz : g.coeff u = 0 := Finsupp.notMem_support_iff.mp h
  have he : (logarithmicDerivative i g).coeff u = 0 := by
    simp [logarithmicDerivative, CHKToricRow.weighted, hz]
  exact (Finsupp.mem_support_iff.mp hu) he

theorem supportedIn_zero_is_constant
    {Delta : Set (Fin (n + 1) → ℝ)}
    {g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)}
    (hg : SupportedIn Delta 0 g) :
    g = AddMonoidAlgebra.single 0 (g.coeff 0) := by
  apply AddMonoidAlgebra.coeff_injective
  ext u
  by_cases hu : u = 0
  · subst u
    simp
  · have hn : u ∉ g.coeff.support := by
      intro hm
      obtain ⟨x, _, hxu⟩ := hg u hm
      have hzero : exponentPoint u = 0 := by
        simpa only [Nat.cast_zero, zero_smul] using hxu.symm
      apply hu
      ext i
      have hi := congrFun hzero i
      change (u i : ℝ) = 0 at hi
      change u i = 0
      exact_mod_cast hi
    simp [Finsupp.notMem_support_iff.mp hn, hu]

theorem integralLaurentEvaluation_logarithmicDerivative
    (i : Fin (n + 1)) (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) :
    integralLaurentEvaluation R K f (logarithmicDerivative i g) =
      logarithmicPartial K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f)) i
          (integralLaurentEvaluation R K f g) := by
  simpa only [integralLaurentEvaluation, logarithmicDerivative, CHK.eval_eq_evalAlgHom, AddMonoidAlgebra.ofCoeff_coeff,
    Derivation.restrictScalars_apply, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero] using
    CHK.eval_weighted
      ((logarithmicPartial K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f)) i).restrictScalars R)
      (CHK.torusCoordinateUnit K (presentationEquation R K f)) i
      (logarithmicPartial_restrict_coordinate R K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f))
        (CHK.torusCoordinateUnit K (presentationEquation R K f))
        (fun j => CHK.torusCoordinateUnit_val K (presentationEquation R K f) j) i)
      0 g.coeff

theorem laurentPoleForm_logarithmicReduction
    (gi : Fin (n + 1) → AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (k : ℕ) :
    ∃ xi : Forms K (LaurentComplementPresentation R K f) n,
      k • laurentPoleForm R K f (∑ i, gi i * logarithmicDerivative i f) (k + 1) =
        laurentPoleForm R K f (∑ i, logarithmicDerivative i (gi i)) k +
          exteriorDerivative K (LaurentComplementPresentation R K f)
            (CHK.torusDenominator K (presentationEquation R K f)) n xi := by
  let U := LaurentComplementPresentation R K f
  let D := CHK.torusDenominator K (presentationEquation R K f)
  let x := CHK.torusCoordinateUnit K (presentationEquation R K f)
  let e := integralLaurentEvaluation R K f
  let b := ∑ i, gi i * logarithmicDerivative i f
  let h := ∑ i, logarithmicDerivative i (gi i)
  have hs : (0 : U) * e f + ∑ i, e (gi i) * logarithmicPartial K U D i (e f) = e b := by
    simp only [b, map_sum, map_mul, integralLaurentEvaluation_logarithmicDerivative,
      zero_mul, zero_add, e]
    rfl
  have hn : logarithmicControlledNumerator K U D k (fun _ => 0) 0 (fun i => e (gi i)) = e h := by
    simp only [logarithmicControlledNumerator, h, map_sum, e,
      integralLaurentEvaluation_logarithmicDerivative, mul_zero, zero_mul, add_zero, zero_add]
    rfl
  let xi := logarithmicReductionPrimitive K U x (laurentEquationInverse R K f) 1
    (fun i => e (gi i)) k
  have hp := logarithmicReductionPrimitive_derivative K U D x
    (fun i => CHK.torusCoordinateUnit_val K (presentationEquation R K f) i)
    (e f) (laurentEquationInverse R K f) (e b) 0 1
    (fun i => e (gi i)) (fun _ => 0)
    (laurentEquationInverse_spec R K f) hs (fun _ => by simp) k
  rw [hn] at hp
  simp only [one_mul] at hp
  refine ⟨xi, ?_⟩
  change k • logarithmicPoleForm K U x (laurentEquationInverse R K f) (e b) (k + 1) =
    logarithmicPoleForm K U x (laurentEquationInverse R K f) (e h) k +
      exteriorDerivative K U D n xi
  exact (sub_eq_iff_eq_add').mp hp.symm

theorem laurentPoleClass_eq_of_primitive
    (a : K) (g h : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m k : ℕ)
    (xi : Forms K (LaurentComplementPresentation R K f) n)
    (hxi : a • laurentPoleForm R K f g m = laurentPoleForm R K f h k +
      exteriorDerivative K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f)) n xi) :
    a • laurentPoleClass K f g m = laurentPoleClass K f h k := by
  unfold laurentPoleClass
  rw [← map_smul]
  apply (topDeRhamClass_eq_iff K (LaurentComplementPresentation R K f)
    (CHK.torusDenominator K (presentationEquation R K f)) n (by simp) _ _).mpr
  rw [hxi, add_sub_cancel_left]
  exact exteriorDerivative_mem_exactDifferentialSpan K (LaurentComplementPresentation R K f)
    (CHK.torusDenominator K (presentationEquation R K f)) n xi

theorem laurentPoleClass_logarithmicReduction
    (gi : Fin (n + 1) → AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (k : ℕ) :
    (k : K) • laurentPoleClass K f (∑ i, gi i * logarithmicDerivative i f) (k + 1) =
      laurentPoleClass K f (∑ i, logarithmicDerivative i (gi i)) k := by
  obtain ⟨xi, hxi⟩ := laurentPoleForm_logarithmicReduction K f gi k
  apply laurentPoleClass_eq_of_primitive K f (k : K) _ _ (k + 1) k xi
  convert hxi using 1
  exact Nat.cast_smul_eq_nsmul K k _

theorem toric_reduction_index_isUnit
    (p : ℕ) (hunit : ∀ k : ℕ, ¬p ∣ k → IsUnit (k : R))
    (hnp : n + 1 ≤ p) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    IsUnit ((k - 1 : ℕ) : R) := by
  apply hunit
  intro hdiv
  have hp_le := Nat.le_of_dvd (by omega : 0 < k - 1) hdiv
  omega

theorem laurentPoleClass_zero (m : ℕ) :
    laurentPoleClass K f 0 m = 0 := by
  simp only [laurentPoleClass, laurentPoleForm, map_zero, logarithmicPoleForm, zero_mul,
    zero_smul]

theorem laurentPoleClass_sum {ι : Type*} (s : Finset ι)
    (g : ι → AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ) :
    laurentPoleClass K f (∑ i ∈ s, g i) m = ∑ i ∈ s, laurentPoleClass K f (g i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, laurentPoleClass_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, laurentPoleClass_add, ih, Finset.sum_insert hi]

theorem laurentPoleClass_mul_equation
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (k : ℕ) :
    laurentPoleClass K f (f * g) (k + 1) = laurentPoleClass K f g k := by
  unfold laurentPoleClass
  congr 1
  have hp := laurentPoleForm_raisePole R K f g (m := k) (N := k + 1) (by omega)
  simpa only [show k + 1 - k = 1 by omega, pow_one] using hp.symm

theorem supportedIn_sum {ι : Type*} {Delta : Set (Fin (n + 1) → ℝ)} {m : ℕ}
    (s : Finset ι) (g : ι → AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hg : ∀ i ∈ s, SupportedIn Delta m (g i)) :
    SupportedIn Delta m (∑ i ∈ s, g i) := by
  intro u hu
  by_contra h
  have hz : ∀ i ∈ s, (g i).coeff u = 0 := by
    intro i hi
    by_contra hc
    exact h (hg i hi u (Finsupp.mem_support_iff.mpr hc))
  have hs : (∑ i ∈ s, g i).coeff u = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero hz
  exact (Finsupp.mem_support_iff.mp hu) hs

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [Module.Flat R K] [CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable {β : Type} [Fintype β] (B : IntegralToricBasis K f β)

def integralCoordinates (v : LaurentTopCohomology K f) : Prop :=
  ∀ i, B.basis.repr v i ∈ (algebraMap R K).range

theorem integralCoordinates_add {v w : LaurentTopCohomology K f}
    (hv : integralCoordinates K f B v) (hw : integralCoordinates K f B w) :
    integralCoordinates K f B (v + w) := by
  intro i
  change B.basis.repr (v + w) i ∈ (algebraMap R K).range
  rw [map_add, Finsupp.add_apply]
  exact (algebraMap R K).range.add_mem (hv i) (hw i)

theorem integralCoordinates_smul (r : R) {v : LaurentTopCohomology K f}
    (hv : integralCoordinates K f B v) :
    integralCoordinates K f B (algebraMap R K r • v) := by
  intro i
  change B.basis.repr (algebraMap R K r • v) i ∈ (algebraMap R K).range
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact (algebraMap R K).range.mul_mem ⟨r, rfl⟩ (hv i)

theorem integralCoordinates_sum {ι : Type*} (s : Finset ι)
    (v : ι → LaurentTopCohomology K f)
    (hv : ∀ j ∈ s, integralCoordinates K f B (v j)) :
    integralCoordinates K f B (∑ j ∈ s, v j) := by
  intro i
  change B.basis.repr (∑ j ∈ s, v j) i ∈ (algebraMap R K).range
  rw [map_sum, Finsupp.finsetSum_apply]
  exact (algebraMap R K).range.sum_mem (fun j hj => hv j hj i)

theorem integralCoordinates_basis (j : β) : integralCoordinates K f B (B.basis j) := by
  classical
  intro i
  change B.basis.repr (B.basis j) i ∈ (algebraMap R K).range
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact (algebraMap R K).range.one_mem
  · exact (algebraMap R K).range.zero_mem

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [Module.Flat R K] [CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
variable {β : Type} [Fintype β] (B : IntegralToricBasis K f β)

theorem integralCoordinates_zero : integralCoordinates K f B 0 := by
  intro i
  change B.basis.repr 0 i ∈ (algebraMap R K).range
  rw [map_zero, Finsupp.zero_apply]
  exact (algebraMap R K).range.zero_mem

theorem integralCoordinates_complement (a : β →₀ R) (k : ℕ)
    (ha : ∀ i ∈ a.support, B.pole i = k) :
    integralCoordinates K f B
      (laurentPoleClass K f (a.sum (fun i c => c • B.numerator i)) k) := by
  classical
  rw [Finsupp.sum, laurentPoleClass_sum]
  apply integralCoordinates_sum K f B
  intro i hi
  rw [laurentPoleClass_smul, ← ha i hi, ← B.represents i]
  exact integralCoordinates_smul K f B (a i) (integralCoordinates_basis K f B i)

theorem integralCoordinates_supported_zero
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hg : SupportedIn (newtonPolytope f) 0 g) :
    integralCoordinates K f B (laurentPoleClass K f g 0) := by
  obtain ⟨a, ha, hsum⟩ := B.constant
  have hb := integralCoordinates_complement K f B a 0 ha
  rw [hsum] at hb
  have hconst : g = g.coeff 0 • (1 : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) := by
    rw [supportedIn_zero_is_constant hg]
    simp [AddMonoidAlgebra.one_def]
  rw [hconst, laurentPoleClass_smul]
  exact integralCoordinates_smul K f B (g.coeff 0) hb

theorem integralCoordinates_supported
    (p : ℕ) (hunit : ∀ k : ℕ, ¬p ∣ k → IsUnit (k : R)) (hnp : n + 1 ≤ p)
    (k : ℕ) : k ≤ n + 1 →
      ∀ g : AddMonoidAlgebra R (Fin (n + 1) → ℤ),
        SupportedIn (newtonPolytope f) k g →
          integralCoordinates K f B (laurentPoleClass K f g k) := by
  classical
  induction k with
  | zero =>
      intro _ g hg
      exact integralCoordinates_supported_zero K f B g hg
  | succ k ih =>
      intro hk g hg
      obtain ⟨a, g₀, gi, ha, hg₀, hgi, hsplit⟩ := B.split (k + 1) (by omega) hk g hg
      have hlow : k ≤ n + 1 := by omega
      have hzero := ih hlow g₀ (by simpa using hg₀)
      have hsum := integralCoordinates_complement K f B a (k + 1) ha
      have hproduct : integralCoordinates K f B (laurentPoleClass K f (f * g₀) (k + 1)) := by
        rw [laurentPoleClass_mul_equation]
        exact hzero
      rw [hsplit, laurentPoleClass_add, laurentPoleClass_add]
      apply integralCoordinates_add K f B (integralCoordinates_add K f B hsum hproduct)
      by_cases hkzero : k = 0
      · subst k
        simp only [zero_add, ite_true, laurentPoleClass_zero]
        exact integralCoordinates_zero K f B
      · rw [if_neg (by omega)]
        have hderiv : SupportedIn (newtonPolytope f) k
            (∑ i, logarithmicDerivative i (gi i)) := by
          apply supportedIn_sum Finset.univ
          intro i _
          exact supportedIn_logarithmicDerivative (by simpa using hgi i) i
        have hint := ih hlow (∑ i, logarithmicDerivative i (gi i)) hderiv
        have hdenom : IsUnit (k : R) := by
          simpa using toric_reduction_index_isUnit (R := R) p hunit hnp (k := k + 1) (by omega) hk
        obtain ⟨r, hr⟩ := hdenom.exists_left_inv
        have hrK : algebraMap R K r * (k : K) = 1 := by
          simpa using congrArg (algebraMap R K) hr
        have hrel := laurentPoleClass_logarithmicReduction K f gi k
        have hclass : laurentPoleClass K f (∑ i, gi i * logarithmicDerivative i f) (k + 1) =
            algebraMap R K r • laurentPoleClass K f (∑ i, logarithmicDerivative i (gi i)) k := by
          calc
            _ = (algebraMap R K r * (k : K)) •
                laurentPoleClass K f (∑ i, gi i * logarithmicDerivative i f) (k + 1) := by
              rw [hrK, one_smul]
            _ = algebraMap R K r • ((k : K) •
                laurentPoleClass K f (∑ i, gi i * logarithmicDerivative i f) (k + 1)) :=
              mul_smul _ _ _
            _ = _ := congrArg (fun v => algebraMap R K r • v) hrel
        rw [hclass]
        exact integralCoordinates_smul K f B r hint

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators TensorProduct
open KaehlerDifferential

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def fixedGenericRestriction (c : F.Cone) (q : ℕ) :
    (F.effectiveCover K).Gen (Index.singleton (F.effectiveFixedPiece c)).val q →ₗ[K]
      Forms K (LaurentComplementPresentation R K f) q := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let φ : D.A →ₐ[R] LaurentComplementPresentation R K f :=
    F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A (LaurentComplementPresentation R K f) := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A (LaurentComplementPresentation R K f) :=
    IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → (LaurentComplementPresentation R K f)ˣ := fun i =>
    F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.A (LaurentComplementPresentation R K f)
      (algebraMap D.P D.A (D.y i)) = (z i : LaurentComplementPresentation R K f) := by
    intro i
    exact F.fixedComplementEvaluation_y (K := K) c i
  exact unitLogGenericMap R K D.A (LaurentComplementPresentation R K f)
    (fun i => algebraMap D.P D.A (D.y i)) z hz q

theorem fixedGenericRestriction_differential (c : F.Cone) (q : ℕ)
    (w : (F.effectiveCover K).Gen (Index.singleton (F.effectiveFixedPiece c)).val q) :
    F.fixedGenericRestriction (K := K) c (q + 1)
        ((F.effectiveCover K).d (Index.singleton (F.effectiveFixedPiece c)).val q w) =
      exteriorDerivative K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f)) q
          (F.fixedGenericRestriction (K := K) c q w) := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let φ : D.A →ₐ[R] LaurentComplementPresentation R K f :=
    F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A (LaurentComplementPresentation R K f) := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A (LaurentComplementPresentation R K f) :=
    IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → (LaurentComplementPresentation R K f)ˣ := fun i =>
    F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.A (LaurentComplementPresentation R K f)
      (algebraMap D.P D.A (D.y i)) = (z i : LaurentComplementPresentation R K f) := by
    intro i
    exact F.fixedComplementEvaluation_y (K := K) c i
  change unitLogGenericMap R K D.A (LaurentComplementPresentation R K f)
    (fun i => algebraMap D.P D.A (D.y i)) z hz (q + 1) ((D.dK K q) w) = _
  exact unitLogGenericMap_differential R K D.A (LaurentComplementPresentation R K f)
    (fun i => algebraMap D.P D.A (D.y i)) z hz D.g
    (CHK.torusDenominator K (presentationEquation R K f)) D.eA D.hyA q w

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped BigOperators
open KaehlerDifferential MvPolynomial
open Projective Projective.CommonResidue Projective.DifferentialForms Projective.ToricChart

 theorem laurentMonomial_units
    {σ U : Type*} [Fintype σ] [CommRing U] (x : σ → Uˣ) (u : σ → ℤ) :
    laurentMonomial (fun i => (x i : U)) u = CHK.monomial U x u := by
  rw [laurentMonomial, CHK.monomial_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hu : u i with
  | ofNat k => simp
  | negSucc k =>
      rw [if_neg (by omega), Ring.inverse_unit]
      change (↑(x i)⁻¹ : U) ^ (k + 1) = ↑(x i ^ (-((k + 1 : ℕ) : ℤ)))
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

 theorem D_monomial
    {σ K U : Type*} [Fintype σ] [CommRing K] [CommRing U] [Algebra K U]
    (x : σ → Uˣ) (u : σ → ℤ) :
    D K U (CHK.monomial U x u) =
      CHK.monomial U x u • ∑ i, (u i : U) • ((↑(x i)⁻¹ : U) • D K U (x i : U)) := by
  rw [← laurentMonomial_units]
  exact derivation_laurent_product (D K U) (fun i => (x i : U))
    (fun i => (↑(x i)⁻¹ : U) • D K U (x i : U)) u
    (fun i => by rw [smul_smul, Units.mul_inv, one_smul])
    (fun i _ => (x i).isUnit)

section Relation
variable {R K P U I : Type*} [CommRing R] [CommRing K] [CommRing P] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R U] [Algebra K U] [IsScalarTower R K U]
  [Algebra P U] [IsScalarTower R P U]
  (y : I → P)

 theorem map_log_relation
    (L : LogCotangent R P y →ₛₗ[algebraMap P U] Ω[U⁄K])
    (hL : ∀ a, L (LogCotangent.d R P y a) = D K U (algebraMap P U a))
    (a : P) (w : LogCotangent R P y) (hw : a • w = LogCotangent.d R P y a)
    (t : Uˣ) (ht : algebraMap P U a = (t : U)) :
    L w = (↑t⁻¹ : U) • D K U (t : U) := by
  have h := congrArg L hw
  rw [LinearMap.map_smulₛₗ, hL, ht] at h
  apply t.isUnit.isSMulRegular Ω[U⁄K]
  change (t : U) • L w = (t : U) • ((↑t⁻¹ : U) • D K U (t : U))
  rw [smul_smul, Units.mul_inv, one_smul]
  exact h
end Relation

section Combination
variable {σ P U M N : Type*} [Fintype σ] [DecidableEq σ]
  [CommRing P] [CommRing U] [AddCommGroup M] [AddCommGroup N]
  [Module P M] [Module U N]

theorem character_linear_combination
    (b d : σ → σ → ℤ)
    (hbd : ∀ k j, ∑ i, b i k * d i j = if j = k then 1 else 0)
    (φ : P →+* U) (L : M →ₛₗ[φ] N) (w : σ → M) (v : σ → N)
    (hw : ∀ i, L (w i) = ∑ j, (d i j : U) • v j) (k : σ) :
    L (∑ i, (b i k : P) • w i) = v k := by
  have hc (j : σ) : ∑ i, (b i k : U) * (d i j : U) = if j = k then 1 else 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite, Int.cast_one, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : U)) (hbd k j)
  simp only [map_sum, LinearMap.map_smulₛₗ, map_intCast, hw, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hc]
  simp
end Combination
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped TensorProduct
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K P A U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra R U] [Algebra K U]
  [Algebra P A] [Algebra P U] [Algebra A U]
  [IsScalarTower R P A] [IsScalarTower R P U] [IsScalarTower R A U]
  [IsScalarTower P A U] [IsScalarTower R K U]
  {I : Type*} [Finite I] (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))
attribute [local instance 2000] formsScalarModule formsScalarTower formsTower

theorem unitLogFormsMap_logFormMap (q : ℕ) (w : LogForms R P y q) :
    unitLogFormsMap R K A U (fun i => algebraMap P A (y i)) z
        (fun i => (IsScalarTower.algebraMap_apply P A U (y i)).symm.trans (hz i)) q
        (logFormMap R P y A q w) = unitLogFormsMap R K P U y z hz q w := by
  induction w using logForms_induction R P y q with
  | hz => simp only [map_zero]
  | ha w v hw hv => simp only [map_add, hw, hv]
  | hv a v =>
      rw [logFormMap_weightedLogWedge, unitLogFormsMap_weighted, unitLogFormsMap_weighted,
        ← IsScalarTower.algebraMap_apply P A U]
      congr 1
      congr 1
      funext j
      cases hv : v j with
      | inl b =>
          simp only [Sum.map_inl, logDifferentialGenerator, unitLogMap_d,
            ← IsScalarTower.algebraMap_apply P A U]
      | inr i =>
          simp only [Sum.map_inr, logDifferentialGenerator, unitLogMap_dlog, id_eq]
end
end



noncomputable section
set_option maxHeartbeats 400000
open scoped BigOperators
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms Projective.ToricChart

def topExteriorIndex (N : ℕ) : Set.powersetCard (Fin N) N :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin N)).toOrderEmbedding)

theorem topExteriorIndex_eq (N : ℕ) (s : Set.powersetCard (Fin N) N) :
    s = topExteriorIndex N := by
  apply Subtype.ext
  have hs : s.val = Finset.univ := s.val.eq_univ_of_card (by simpa using s.property)
  have ht : (topExteriorIndex N).val = Finset.univ :=
    (topExteriorIndex N).val.eq_univ_of_card (by simpa using (topExteriorIndex N).property)
  exact hs.trans ht.symm

theorem topExterior_basis {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {N : ℕ} (b : Module.Basis (Fin N) A M) :
    b.exteriorPower N (topExteriorIndex N) = exteriorPower.ιMulti A N b := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  simp only [topExteriorIndex, Equiv.symm_apply_apply]
  rfl

theorem topExterior_sum_repr {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {N : ℕ} (b : Module.Basis (Set.powersetCard (Fin N) N) A M) (w : M) :
    w = b.repr w (topExteriorIndex N) • b (topExteriorIndex N) := by
  classical
  conv_lhs => rw [← b.sum_repr w]
  apply Finset.sum_eq_single (topExteriorIndex N)
  · intro s _ hs
    exact False.elim (hs (topExteriorIndex_eq N s))
  · simp
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K P U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R U] [Algebra K U] [Algebra P U]
  [IsScalarTower R K U] [IsScalarTower R P U]
  {I : Type*} (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))

def unitLogSemilinear : LogCotangent R P y →ₛₗ[algebraMap P U] Ω[U⁄K] where
  toFun := unitLogMap R K P U y z hz
  map_add' := (unitLogMap R K P U y z hz).map_add
  map_smul' a w := by
    simpa only [algebraMap_smul] using (unitLogMap R K P U y z hz).map_smul a w

@[simp] theorem unitLogSemilinear_d (a : P) :
    unitLogSemilinear R K P U y z hz (LogCotangent.d R P y a) =
      D K U (algebraMap P U a) := by
  exact unitLogMap_d R K P U y z hz a
end
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

abbrev effectiveCharacterBasis (V : NonemptySet F.EffectivePiece) :=
  characterBasis (F.rep (F.effectiveInter V)).J
    (F.interElement (F.effectiveInter V)) (F.isUnit_inter_nonboundary (F.effectiveInter V))
    (F.basis (F.rep (F.effectiveInter V)).cone)

theorem fixed_characterBasis_map (c : F.Cone)
    (L : LogCotangent R (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P
      (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).y
      →ₛₗ[(show (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P →+*
        LaurentComplementPresentation R K f from (F.fixedRegularEvaluation (K := K) c).toRingHom)]
        Ω[LaurentComplementPresentation R K f⁄K])
    (hL : ∀ a, L (LogCotangent.d R _
      (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).y a) =
        D K (LaurentComplementPresentation R K f) (F.fixedRegularEvaluation (K := K) c a))
    (i : Fin (n + 1)) :
    L (F.effectiveCharacterBasis (Index.singleton (F.effectiveFixedPiece c)).val i) =
      (↑(CHK.torusCoordinateUnit K (presentationEquation R K f) i)⁻¹ :
        LaurentComplementPresentation R K f) •
          D K (LaurentComplementPresentation R K f)
            (CHK.torusCoordinateUnit K (presentationEquation R K f) i :
              LaurentComplementPresentation R K f) := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let D := F.effectiveData V
  let U := LaurentComplementPresentation R K f
  let G := F.fixedInterPolynomial c
  let J := (F.rep (F.effectiveInter V)).J
  let x := CHK.torusCoordinateUnit K (presentationEquation R K f)
  let v : Fin (n + 1) → Ω[U⁄K] := fun j => (↑(x j)⁻¹ : U) • KaehlerDifferential.D K U (x j : U)
  let t := F.fixedCharacterUnit (K := K) c
  let φ : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  letI : Algebra D.P U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.P U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  have hcone : (F.rep (F.effectiveInter V)).cone = c :=
    congrArg Piece.cone (F.rep_effectiveFixedPiece c)
  have ht (j : Fin (n + 1)) :
      φ (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away G) (X j)) = (t j : U) := by
    change F.fixedRegularEvaluation (K := K) c
      (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (F.fixedInterPolynomial c)) (X j)) = _
    rw [F.fixedRegularEvaluation_algebraMap, F.chartEvaluation_X]
    rfl
  have hc (j : Fin (n + 1)) : L (coordinateLog J G j) = ∑ l, (F.dualCharacter c j l : U) • v l := by
    have hrel := map_log_relation D.y L hL
      (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away G) (X j))
      (coordinateLog J G j) (coordinateLog_relation J G (F.isUnit_inter_nonboundary _) j)
      (t j) (ht j)
    have hd : KaehlerDifferential.D K U (t j : U) =
        (t j : U) • ∑ l, (F.dualCharacter c j l : U) • v l := D_monomial x (F.dualCharacter c j)
    rw [hrel, hd, smul_smul, Units.inv_mul, one_smul]
  have hbd (k j : Fin (n + 1)) : ∑ l, F.basis c l k * F.dualCharacter c l j =
      if j = k then 1 else 0 := by
    have h := congrFun (F.sum_dotProduct_dualCharacter c (Pi.single k 1)) j
    simpa [dotProduct, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using h
  change L (characterBasis J G (F.isUnit_inter_nonboundary _) (F.basis _) i) = v i
  rw [hcone, characterBasis_eq_sum]
  simp only [coordinateLogBasis_apply]
  exact character_linear_combination (fun j k => F.basis c j k) (F.dualCharacter c) hbd
    φ.toRingHom L (coordinateLog J G) v hc i

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped BigOperators
open KaehlerDifferential
open Projective Projective.CommonResidue Projective.DifferentialForms

theorem logarithmicVolumeForm_eq_iota
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ}
    [Algebra (MvPolynomial (Fin (n + 1)) K) A]
    (x : Fin (n + 1) → Aˣ) (hx : ∀ i, (x i : A) = polynomialCoordinates K A i) :
    logarithmicVolumeForm K A x =
      exteriorPower.ιMulti A (n + 1) (fun i => (↑(x i)⁻¹ : A) • D K A (x i : A)) := by
  rw [AlternatingMap.map_smul_univ]
  unfold logarithmicVolumeForm logarithmicVolumeCoefficient volumeForm
  congr 1
  congr 1
  funext i
  rw [hx]

section
variable (R K P U : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing U]
  [Algebra R K] [Algebra R P] [Algebra R U] [Algebra K U] [Algebra P U]
  [IsScalarTower R K U] [IsScalarTower R P U]
  {I : Type*} (y : I → P) (z : I → Uˣ)
  (hz : ∀ i, algebraMap P U (y i) = (z i : U))
attribute [local instance 2000] formsScalarModule formsScalarTower formsTower

theorem unitLogFormsMap_top_basis {N : ℕ}
    (b : Module.Basis (Fin N) P (LogCotangent R P y)) (v : Fin N → Ω[U⁄K])
    (hb : ∀ i, unitLogMap R K P U y z hz (b i) = v i) :
    unitLogFormsMap R K P U y z hz N (b.exteriorPower N (topExteriorIndex N)) =
      exteriorPower.ιMulti U N v := by
  rw [topExterior_basis, unitLogFormsMap_iota]
  congr 1
  funext i
  exact hb i
end
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped BigOperators

namespace Projective.CommonResidue.AdaptedCover
open FiniteOrderedCech
variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrder ι]
  (C : AdaptedCover R K ι)

theorem genFirst_differential_apply (a q : ℕ) (x : C.GenTotal a q) (I : Index ι a) :
    (C.genDifferential a q x).1 I = (-1 : K) ^ a • C.d I.val q (C.genFirst a q x I) := by
  cases q <;> rfl
end Projective.CommonResidue.AdaptedCover

namespace Projective.Toric
open DifferentialForms ToricChart CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [Module.Flat R K] [CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem effective_global_primitive_of_restriction
    (F : SmoothFan f) [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
    (I : Index F.EffectivePiece 0)
    (g h : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m k : ℕ) (a : K)
    (omega eta : CechTotal.Cochain F.effectiveInt 0 (n + 1))
    (restrict : ∀ q, (F.effectiveCover K).Gen I.val q →ₗ[K]
      Forms K (LaurentComplementPresentation R K f) q)
    (hd : ∀ q z, restrict (q + 1) ((F.effectiveCover K).d I.val q z) =
      exteriorDerivative K (LaurentComplementPresentation R K f)
        (CHK.torusDenominator K (presentationEquation R K f)) q (restrict q z))
    (homega : restrict (n + 1) ((F.effectiveCover K).toGen I.val (n + 1) (omega I)) =
      laurentPoleForm R K f g m)
    (heta : restrict (n + 1) ((F.effectiveCover K).toGen I.val (n + 1) (eta I)) =
      laurentPoleForm R K f h k)
    (tau : (F.effectiveCover K).GenTotal 0 n)
    (htau : a • (F.effectiveCover K).genHead 0 (n + 1)
        (fun J => (F.effectiveCover K).toGen J.val (n + 1) (omega J)) -
      (F.effectiveCover K).genHead 0 (n + 1)
        (fun J => (F.effectiveCover K).toGen J.val (n + 1) (eta J)) =
      (F.effectiveCover K).genDifferential 0 n tau) :
    ∃ xi : Forms K (LaurentComplementPresentation R K f) n,
      a • laurentPoleForm R K f g m = laurentPoleForm R K f h k +
        exteriorDerivative K (LaurentComplementPresentation R K f)
          (CHK.torusDenominator K (presentationEquation R K f)) n xi := by
  have hfirst := congrArg (fun z => z.1 I) htau
  rw [(F.effectiveCover K).genFirst_differential_apply] at hfirst
  simp only [pow_zero, one_smul] at hfirst
  have hr := congrArg (restrict (n + 1)) hfirst
  change restrict (n + 1)
      (a • (F.effectiveCover K).toGen I.val (n + 1) (omega I) -
        (F.effectiveCover K).toGen I.val (n + 1) (eta I)) = _ at hr
  rw [map_sub, (restrict (n + 1)).map_smul, homega, heta, hd] at hr
  exact ⟨restrict n ((F.effectiveCover K).genFirst 0 n tau I),
    (sub_eq_iff_eq_add').mp hr⟩

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators
open KaehlerDifferential

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def fixedRegularRestriction (c : F.Cone) (q : ℕ) :
    (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms q →ₗ[R]
      Forms K (LaurentComplementPresentation R K f) q := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  letI : Algebra D.P U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.P U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.P U (D.y i) = (z i : U) :=
    fun i => F.fixedRegularEvaluation_y (K := K) c i
  exact unitLogFormsMap R K D.P U D.y z hz q

theorem fixedRegularRestriction_top_frame (c : F.Cone) :
    F.fixedRegularRestriction (K := K) c (n + 1)
      (F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
        (topExteriorIndex (n + 1))) =
      logarithmicVolumeForm K (LaurentComplementPresentation R K f)
        (CHK.torusCoordinateUnit K (presentationEquation R K f)) := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let D := F.effectiveData V
  let U := LaurentComplementPresentation R K f
  let φ : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  letI : Algebra D.P U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.P U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.P U (D.y i) = (z i : U) :=
    fun i => F.fixedRegularEvaluation_y (K := K) c i
  let L : LogCotangent R D.P D.y →ₛₗ[φ.toRingHom] Ω[U⁄K] :=
    unitLogSemilinear R K D.P U D.y z hz
  have hL : ∀ a, L (LogCotangent.d R D.P D.y a) = KaehlerDifferential.D K U (φ a) :=
    fun a => unitLogSemilinear_d R K D.P U D.y z hz a
  let b : Module.Basis (Fin (n + 1)) D.P (LogCotangent R D.P D.y) :=
    F.effectiveCharacterBasis V
  let x := CHK.torusCoordinateUnit K (presentationEquation R K f)
  let v : Fin (n + 1) → Ω[U⁄K] := fun i => (↑(x i)⁻¹ : U) • KaehlerDifferential.D K U (x i : U)
  have hb : ∀ i, unitLogMap R K D.P U D.y z hz (b i) = v i :=
    fun i => F.fixed_characterBasis_map c L hL i
  have ht := unitLogFormsMap_top_basis R K D.P U D.y z hz b v hb
  change F.fixedRegularRestriction (K := K) c (n + 1)
    (F.effectiveFrame V (n + 1) (topExteriorIndex (n + 1))) = exteriorPower.ιMulti U (n + 1) v at ht
  exact ht.trans (logarithmicVolumeForm_eq_iota x
    (fun i => CHK.torusCoordinateUnit_val K (presentationEquation R K f) i)).symm

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

theorem fixed_pole_coefficient_transfer (c : F.Cone) (m : ℕ)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms (n + 1))
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hcoeff :
      ((F.effectivePoleEquiv m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val
        (F.effectiveDivide m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val w))
          (topExteriorIndex (n + 1))).val =
        algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
          (RationalFunctions (R := R) (σ := Fin (n + 1))) g) :
    integralLaurentEvaluation R K f (AddMonoidAlgebra.single
        (fun i => (m : ℤ) * F.vertex c i) 1) *
      F.fixedRegularEvaluation (K := K) c
        ((F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)).repr w
          (topExteriorIndex (n + 1))) = integralLaurentEvaluation R K f g := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let G := F.fixedInterPolynomial c
  let L := AddMonoidAlgebra R (Fin (n + 1) → ℤ)
  let H := RationalFunctions (R := R) (σ := Fin (n + 1))
  let U := LaurentComplementPresentation R K f
  let e : MvPolynomial (Fin (n + 1)) R →+* L := (F.chartToLaurent c).toRingHom
  let j : L →+* H := algebraMap L H
  let v : L →+* U := (integralLaurentEvaluation R K f).toRingHom
  let ψ := (F.chartToFraction c G (F.effectiveInterElement_ne_zero V)).toRingHom
  let φ := (F.fixedRegularEvaluation (K := K) c).toRingHom
  have hψ (a : MvPolynomial (Fin (n + 1)) R) :
      ψ (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away G) a) = j (e a) := by
    exact IsLocalization.Away.lift_eq G (F.isUnit_chartToFraction c G (F.effectiveInterElement_ne_zero V)) a
  have hφ (a : MvPolynomial (Fin (n + 1)) R) :
      φ (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away G) a) = v (e a) :=
    F.fixedRegularEvaluation_algebraMap c a
  have hG : IsUnit (v (e G)) := F.chartEvaluation_fixedInter_isUnit (K := K) c
  rw [F.effectivePoleEquiv_divide] at hcoeff
  simp only [F.rep_effectiveFixedPiece] at hcoeff
  exact localization_relation_transfer G e j (IsFractionRing.injective L H) v ψ φ hψ hφ hG
    ((F.effectiveFrame V (n + 1)).repr w (topExteriorIndex (n + 1)))
    (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1) g hcoeff

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
open scoped TensorProduct
open Projective Projective.CommonResidue Projective.DifferentialForms

section
variable (R K A U : Type*) [CommRing R] [CommRing K] [CommRing A] [CommRing U]
  [Algebra R K] [Algebra R A] [Algebra R U] [Algebra K U] [Algebra A U]
  [IsScalarTower R K U] [IsScalarTower R A U]
  {I : Type*} (y : I → A) (z : I → Uˣ)
  (hz : ∀ i, algebraMap A U (y i) = (z i : U))
attribute [local instance 2000] formsScalarModule formsScalarTower formsTower

theorem unitLogGenericMap_one (q : ℕ) (w : LogForms R A y q) :
    unitLogGenericMap R K A U y z hz q (1 ⊗ₜ[R] w) = unitLogFormsMap R K A U y z hz q w := by
  simp only [unitLogGenericMap, LinearMap.liftBaseChange_one_tmul]
end
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators TensorProduct
open KaehlerDifferential

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

def fixedIntegralRestriction (c : F.Cone) (q : ℕ) :
    F.effectiveInt q (Index.singleton (F.effectiveFixedPiece c)).val →ₗ[R]
      Forms K (LaurentComplementPresentation R K f) q := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.A →ₐ[R] U := F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.A U (algebraMap D.P D.A (D.y i)) = (z i : U) :=
    fun i => F.fixedComplementEvaluation_y (K := K) c i
  exact unitLogFormsMap R K D.A U (fun i => algebraMap D.P D.A (D.y i)) z hz q

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Projective Projective.CommonResidue Projective.DifferentialForms

namespace Projective.CommonResidue
variable {R K U : Type} [CommRing R] [CommRing K] [CommRing U]
  [Algebra R K] [Algebra K U] [Algebra R U] [IsScalarTower R K U]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem map_divide_denominator (D : LogChartData R)
    (φP : D.P →ₐ[R] U) (φA : D.A →ₐ[R] U)
    (hφ : ∀ a, φA (algebraMap D.P D.A a) = φP a)
    (E : ∀ q, D.IntForms q →ₗ[R] Forms K U q)
    (Pmap : ∀ q, D.RegForms q →ₗ[R] Forms K U q)
    (hE : ∀ q a w, E q (a • w) = φA a • E q w)
    (hreg : ∀ q w, E q (reg R D.P D.A D.y q w) = Pmap q w)
    (q m : ℕ) (w : D.RegForms q) :
    φP D.t ^ m • E q (divide R D.P D.A D.y D.t q m w) = Pmap q w := by
  let a := IsLocalization.Away.invSelf (S := D.A) D.t
  have hu : φP D.t * φA a = 1 := by
    have h := congrArg φA (IsLocalization.Away.mul_invSelf (S := D.A) D.t)
    rw [map_mul, map_one, hφ] at h
    exact h
  change φP D.t ^ m • E q (a ^ m • reg R D.P D.A D.y q w) = _
  rw [hE, hreg, map_pow, smul_smul, ← mul_pow, hu, one_pow, one_smul]
end Projective.CommonResidue
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators TensorProduct
open KaehlerDifferential

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem fixedGenericRestriction_toGen (c : F.Cone) (q : ℕ)
    (w : F.effectiveInt q (Index.singleton (F.effectiveFixedPiece c)).val) :
    F.fixedGenericRestriction (K := K) c q
      ((F.effectiveCover K).toGen (Index.singleton (F.effectiveFixedPiece c)).val q w) =
      F.fixedIntegralRestriction (K := K) c q w := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.A →ₐ[R] U := F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.A U (algebraMap D.P D.A (D.y i)) = (z i : U) :=
    fun i => F.fixedComplementEvaluation_y (K := K) c i
  change unitLogGenericMap R K D.A U (fun i => algebraMap D.P D.A (D.y i)) z hz q
    (1 ⊗ₜ[R] w) = unitLogFormsMap R K D.A U (fun i => algebraMap D.P D.A (D.y i)) z hz q w
  exact unitLogGenericMap_one R K D.A U _ z hz q w

theorem fixedIntegralRestriction_smul (c : F.Cone) (q : ℕ)
    (a : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).A)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).IntForms q) :
    F.fixedIntegralRestriction (K := K) c q (a • w) =
      F.fixedComplementEvaluation (K := K) c a • F.fixedIntegralRestriction (K := K) c q w := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.A →ₐ[R] U := F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.A U (algebraMap D.P D.A (D.y i)) = (z i : U) :=
    fun i => F.fixedComplementEvaluation_y (K := K) c i
  change unitLogFormsMap R K D.A U _ z hz q (a • w) =
    φ a • unitLogFormsMap R K D.A U _ z hz q w
  exact unitLogFormsMap_smul R K D.A U _ z hz q a w

theorem fixedRegularRestriction_smul (c : F.Cone) (q : ℕ)
    (a : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms q) :
    F.fixedRegularRestriction (K := K) c q (a • w) =
      F.fixedRegularEvaluation (K := K) c a • F.fixedRegularRestriction (K := K) c q w := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  letI : Algebra D.P U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.P U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.P U (D.y i) = (z i : U) :=
    fun i => F.fixedRegularEvaluation_y (K := K) c i
  change unitLogFormsMap R K D.P U D.y z hz q (a • w) =
    φ a • unitLogFormsMap R K D.P U D.y z hz q w
  exact unitLogFormsMap_smul R K D.P U D.y z hz q a w

theorem fixedIntegralRestriction_reg (c : F.Cone) (q : ℕ)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms q) :
    F.fixedIntegralRestriction (K := K) c q
      (reg R (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).P
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).A
          (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).y q w) =
      F.fixedRegularRestriction (K := K) c q w := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φ : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  letI : Algebra D.P U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.P U := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let z : D.I → Uˣ := fun i => F.fixedCharacterUnit (K := K) c (show Fin (n + 1) from D.e i)
  have hz : ∀ i, algebraMap D.P U (D.y i) = (z i : U) :=
    fun i => F.fixedRegularEvaluation_y (K := K) c i
  let ψ : D.A →ₐ[R] U := F.fixedComplementEvaluation (K := K) c
  letI : Algebra D.A U := ψ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U := IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  letI : IsScalarTower D.P D.A U := IsScalarTower.of_algebraMap_eq
    (fun a => (F.fixedComplementEvaluation_algebraMap (K := K) c a).symm)
  have hzA : ∀ i, algebraMap D.A U (algebraMap D.P D.A (D.y i)) = (z i : U) :=
    fun i => F.fixedComplementEvaluation_y (K := K) c i
  change unitLogFormsMap R K D.A U _ z hzA q (logFormMap R D.P D.y D.A q w) =
    unitLogFormsMap R K D.P U D.y z hz q w
  exact unitLogFormsMap_logFormMap R K D.P D.A U D.y z hz q w

theorem fixedIntegralRestriction_divide_denom (c : F.Cone) (q m : ℕ)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms q) :
    F.fixedRegularEvaluation (K := K) c
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).t ^ m •
      F.fixedIntegralRestriction (K := K) c q
        (F.effectiveDivide m q (Index.singleton (F.effectiveFixedPiece c)).val w).val =
      F.fixedRegularRestriction (K := K) c q w := by
  let D := F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val
  let U := LaurentComplementPresentation R K f
  let φP : D.P →ₐ[R] U := F.fixedRegularEvaluation (K := K) c
  let φA : D.A →ₐ[R] U := F.fixedComplementEvaluation (K := K) c
  exact map_divide_denominator D φP φA
    (fun a => F.fixedComplementEvaluation_algebraMap (K := K) c a)
    (fun q => F.fixedIntegralRestriction (K := K) c q)
    (fun q => F.fixedRegularRestriction (K := K) c q)
    (fun q a w => F.fixedIntegralRestriction_smul (K := K) c q a w)
    (fun q w => F.fixedIntegralRestriction_reg (K := K) c q w) q m w

theorem fixedGenericRestriction_divide_denom (c : F.Cone) (q m : ℕ)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms q) :
    F.fixedRegularEvaluation (K := K) c
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).t ^ m •
      F.fixedGenericRestriction (K := K) c q
        ((F.effectiveCover K).toGen (Index.singleton (F.effectiveFixedPiece c)).val q
          (F.effectiveDivide m q (Index.singleton (F.effectiveFixedPiece c)).val w).val) =
      F.fixedRegularRestriction (K := K) c q w := by
  rw [F.fixedGenericRestriction_toGen]
  exact F.fixedIntegralRestriction_divide_denom c q m w

theorem fixedRegularRestriction_top_coeff (c : F.Cone)
    (w : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms (n + 1)) :
    F.fixedRegularRestriction (K := K) c (n + 1) w =
      F.fixedRegularEvaluation (K := K) c
          ((F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)).repr w
            (topExteriorIndex (n + 1))) •
        logarithmicVolumeForm K (LaurentComplementPresentation R K f)
          (CHK.torusCoordinateUnit K (presentationEquation R K f)) := by
  let b := F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
  have hw := topExterior_sum_repr b w
  calc
    _ = F.fixedRegularRestriction (K := K) c (n + 1)
        (b.repr w (topExteriorIndex (n + 1)) • b (topExteriorIndex (n + 1))) :=
      congrArg (F.fixedRegularRestriction (K := K) c (n + 1)) hw
    _ = F.fixedRegularEvaluation (K := K) c (b.repr w (topExteriorIndex (n + 1))) •
        F.fixedRegularRestriction (K := K) c (n + 1) (b (topExteriorIndex (n + 1))) :=
      F.fixedRegularRestriction_smul c (n + 1) _ _
    _ = _ := congrArg (fun v => F.fixedRegularEvaluation (K := K) c
      (b.repr w (topExteriorIndex (n + 1))) • v) (F.fixedRegularRestriction_top_frame c)

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
open scoped BigOperators
open Projective Projective.Toric

theorem poleCharacter_cancel {R σ : Type*} [CommRing R]
    (v : σ → ℤ) (m : ℕ) :
    (AddMonoidAlgebra.single (-v) (1 : R)) ^ m *
      AddMonoidAlgebra.single (fun i => (m : ℤ) * v i) 1 = 1 := by
  have he : m • (-v) + (fun i => (m : ℤ) * v i) = 0 := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul]
  calc
    _ = AddMonoidAlgebra.single (m • (-v) + (fun i => (m : ℤ) * v i)) (1 : R) := by
      simp only [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
    _ = 1 := by rw [he]; rfl

theorem pole_twist_cancel {U : Type*} [CommRing U]
    (a b u g : U) (hu : u * b = 1) (m : ℕ) :
    (a * b) ^ m * (g * u ^ m) = a ^ m * g := by
  have h : b ^ m * u ^ m = 1 := by
    rw [← mul_pow, mul_comm b u, hu, one_pow]
  calc
    _ = a ^ m * g * (b ^ m * u ^ m) := by rw [mul_pow]; ring
    _ = _ := by rw [h, mul_one]
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

private def formRowsNumeratorMap (m : ℕ)
    (V : NonemptySet F.EffectivePiece) :
    (F.effectiveData V).P →ₗ[R] RationalFunctions (R := R) (σ := σ) :=
  (LinearMap.mulLeft R
    (algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single
        (fun i => (m : ℤ) * F.vertex (F.rep (F.effectiveInter V)).cone i) 1))).comp
    (F.chartToFraction (F.rep (F.effectiveInter V)).cone
      (F.interElement (F.effectiveInter V))
      (F.effectiveInterElement_ne_zero V)).toLinearMap

private theorem effectiveFrame_regMap {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (q : ℕ) (w : (F.effectiveData V).RegForms q) :
    (F.effectiveFrame W q).repr
      ((F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
        (Finset.image_subset_image h)).regMap q w) =
      Finsupp.mapRange (F.restrictionAlgHom (Finset.image_subset_image h))
        (map_zero _) ((F.effectiveFrame V q).repr w) := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  apply characterFormsEquiv_pullback
    (F.rep U).J (F.rep T).J (F.interElement U) (F.interElement T)
    (F.isUnit_inter_nonboundary U) (F.isUnit_inter_nonboundary T)
    (F.basis (F.rep U).cone) (F.basis (F.rep T).cone)
    (F.restrictionAlgHom hUT) (F.restriction_map_y hUT)
  · exact F.restrictionAlgHom_interPoint hUT
  · intro i j hneg
    apply hx j
    intro hj
    obtain ⟨k, hk⟩ := F.mem_commonRays.mp hj
    have he := F.transitionExponent_common (F.rep T).cone (F.rep U).cone j k hk i
    change F.transitionExponent (F.rep T).cone (F.rep U).cone j i < 0 at hneg
    rw [he] at hneg
    split_ifs at hneg <;> omega

private theorem effectiveFraction_restriction {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) :
    (F.chartToFraction (F.rep (F.effectiveInter W)).cone
      (F.interElement (F.effectiveInter W)) (F.effectiveInterElement_ne_zero W)).comp
      (F.restrictionAlgHom (Finset.image_subset_image h)) =
    F.chartToFraction (F.rep (F.effectiveInter V)).cone
      (F.interElement (F.effectiveInter V)) (F.effectiveInterElement_ne_zero V) := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  apply IsLocalization.algHom_ext (Submonoid.powers (F.interElement U))
  apply AlgHom.ext
  intro p
  change F.chartToFraction (F.rep T).cone (F.interElement T)
    (F.effectiveInterElement_ne_zero W)
    (F.restrictionAlgHom hUT (algebraMap _ _ p)) =
      F.chartToFraction (F.rep U).cone (F.interElement U)
        (F.effectiveInterElement_ne_zero V) (algebraMap _ _ p)
  rw [F.restrictionAlgHom_map hUT, F.comparison_chartToFraction_algebraMap]
  exact F.comparison_chartToFraction_transition (F.rep U).cone (F.rep T).cone
    (F.interElement T) (F.effectiveInterElement_ne_zero W) hx p

set_option maxHeartbeats 400000 in
omit [IsDomain R] in
private theorem logDivide_pullback (D D' : LogChartData R) (φ : LogChartHom D D')
    (c : D'.P) (hc : IsUnit c) (ht : φ.toAlgHom D.t = c * D'.t)
    (m q : ℕ) (w : D.RegForms q) :
    φ.intMap q (divide R D.P D.A D.y D.t q m w) =
      divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w) := by
  have hci : c ^ m * (Ring.inverse c) ^ m = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ hc, one_pow]
  have hu : IsUnit (algebraMap D'.P D'.A ((φ.toAlgHom D.t) ^ m)) := by
    rw [map_pow]
    exact φ.isUnit_map_t.pow m
  have hcancel : Function.Injective
      (fun z : D'.IntForms q => (φ.toAlgHom D.t) ^ m • z) := by
    intro z z' he
    apply hu.isSMulRegular (D'.IntForms q)
    simpa only [IsScalarTower.algebraMap_smul] using he
  apply hcancel
  change (φ.toAlgHom D.t) ^ m • φ.intMap q (divide R D.P D.A D.y D.t q m w) =
    (φ.toAlgHom D.t) ^ m •
      divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w)
  calc
    (φ.toAlgHom D.t) ^ m • φ.intMap q (divide R D.P D.A D.y D.t q m w) =
        φ.intMap q (D.t ^ m • divide R D.P D.A D.y D.t q m w) := by
      rw [φ.intMap_smul, map_pow]
    _ = reg R D'.P D'.A D'.y q (φ.regMap q w) := by
      rw [divide_denom, φ.intMap_reg]
    _ = (φ.toAlgHom D.t) ^ m •
        divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w) := by
      rw [ht, mul_pow, mul_smul, divide_denom, map_smul, smul_smul,
        hci]
      exact (one_smul D'.P (reg R D'.P D'.A D'.y q (φ.regMap q w))).symm

private theorem effectiveDivide_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ)
    (w : (F.effectiveData V).RegForms q) :
    let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)
    let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
      (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
    F.effectiveRes h q (F.effectiveDivide m q V w) =
      F.effectiveDivide m q W ((Ring.inverse c) ^ m • φ.regMap q w) := by
  let D := F.effectiveData V
  let D' := F.effectiveData W
  let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
    (Finset.image_subset_image h)
  let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
    (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
  have hx := (F.inter_piece_data (F.effectiveInter W) (F.rep (F.effectiveInter V))
    (Finset.image_subset_image h (F.rep_mem (F.effectiveInter V)))).1
  have hc : IsUnit c := F.isUnit_equationCharacter _ _ _ hx
  have ht : φ.toAlgHom D.t = c * D'.t := by
    change F.restrictionAlgHom (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h) (algebraMap _ _ (F.equation _)) = _
    erw [F.restrictionAlgHom_map,
      F.aeval_transitionPoint_equation _ _ _ hx, F.aeval_interPoint]
    rfl
  change φ.intMap q (divide R D.P D.A D.y D.t q m w) =
    divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w)
  exact logDivide_pullback D D' φ c hc ht m q w

-- Cache the induced structures to keep dependent cochain synthesis within the heartbeat budget.
local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectivePole m q V) := inferInstance

local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectivePole m q V) := inferInstance

private def effectivePoleRes {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) :
    F.effectivePole m q V →ₗ[R] F.effectivePole m q W :=
  ((F.effectiveRes h q).comp (F.effectivePole m q V).subtype).codRestrict (F.effectivePole m q W)
    (fun x => (F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)).intMap_mem_pole q m x x.property)

set_option backward.isDefEq.respectTransparency false in
private theorem effectiveNumeratorMap_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m : ℕ) (a : (F.effectiveData V).P) :
    let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)
    let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
      (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
    F.formRowsNumeratorMap m W ((Ring.inverse c) ^ m * φ.toAlgHom a) =
      F.formRowsNumeratorMap m V a := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  exact F.comparison_fraction_numerator m (F.rep U).cone (F.rep T).cone
    (F.interElement U) (F.interElement T)
    (F.effectiveInterElement_ne_zero V) (F.effectiveInterElement_ne_zero W)
    hx (F.restrictionAlgHom hUT) (F.effectiveFraction_restriction h) a

private theorem effectivePoleEquiv_res_divide {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) (w : (F.effectiveData V).RegForms q)
    (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv m q W
      (F.effectivePoleRes h m q (F.effectiveDivide m q V w))) s).val =
      ((F.effectivePoleEquiv m q V (F.effectiveDivide m q V w)) s).val := by
  let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
    (Finset.image_subset_image h)
  let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
    (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
  let w' := (Ring.inverse c) ^ m • φ.regMap q w
  have hd : F.effectivePoleRes h m q (F.effectiveDivide m q V w) =
      F.effectiveDivide m q W w' := Subtype.ext (F.effectiveDivide_res h m q w)
  have hc : (F.effectiveFrame W q).repr w' s =
      (Ring.inverse c) ^ m * φ.toAlgHom ((F.effectiveFrame V q).repr w s) := by
    dsimp only [w']
    rw [map_smul, Finsupp.smul_apply, F.effectiveFrame_regMap h q w]
    rfl
  calc
    _ = ((F.effectivePoleEquiv m q W (F.effectiveDivide m q W w')) s).val :=
      congrArg (fun z : F.effectivePole m q W => ((F.effectivePoleEquiv m q W z) s).val) hd
    _ = F.formRowsNumeratorMap m W ((F.effectiveFrame W q).repr w' s) :=
      F.effectivePoleEquiv_divide m q W w' s
    _ = F.formRowsNumeratorMap m W
        ((Ring.inverse c) ^ m * φ.toAlgHom ((F.effectiveFrame V q).repr w s)) :=
      congrArg (F.formRowsNumeratorMap m W) hc
    _ = F.formRowsNumeratorMap m V ((F.effectiveFrame V q).repr w s) :=
      F.effectiveNumeratorMap_res h m _
    _ = _ := (F.effectivePoleEquiv_divide m q V w s).symm

private theorem effectivePoleEquiv_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) (x : F.effectivePole m q V)
    (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv m q W (F.effectivePoleRes h m q x)) s).val =
      ((F.effectivePoleEquiv m q V x) s).val := by
  obtain ⟨w, hw⟩ := x.property
  have hx : x = F.effectiveDivide m q V w := Subtype.ext hw.symm
  rw [hx]
  exact F.effectivePoleEquiv_res_divide h m q w s

theorem effectivePole_restrictions_eq {V V' W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (h' : V'.val ⊆ W.val) (m q : ℕ)
    (x : F.effectivePole m q V) (y : F.effectivePole m q V')
    (hc : ∀ s : Set.powersetCard σ q,
      ((F.effectivePoleEquiv m q V x) s).val = ((F.effectivePoleEquiv m q V' y) s).val) :
    F.effectiveRes h q x.val = F.effectiveRes h' q y.val := by
  have he : F.effectivePoleRes h m q x = F.effectivePoleRes h' m q y := by
    apply (F.effectivePoleEquiv m q W).injective
    apply Finsupp.ext
    intro s
    apply Subtype.ext
    exact (F.effectivePoleEquiv_res h m q x s).trans
      ((hc s).trans (F.effectivePoleEquiv_res h' m q y s).symm)
  exact congrArg Subtype.val he

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R K σ : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [Module.Flat R K] [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

theorem effectiveToGeneric_zero (a q : ℕ) :
    F.effectiveToGeneric K a q 0 = 0 := by
  induction q generalizing a with
  | zero =>
      funext I
      exact map_zero ((F.effectiveCover K).toGen I.val 0)
  | succ q ih =>
      apply Prod.ext
      · funext I
        exact map_zero ((F.effectiveCover K).toGen I.val (q + 1))
      · exact ih (a + 1)

theorem effectiveToGeneric_add (a q : ℕ) (x y : F.EffectiveTotal a q) :
    F.effectiveToGeneric K a q (x + y) =
      F.effectiveToGeneric K a q x + F.effectiveToGeneric K a q y := by
  induction q generalizing a with
  | zero =>
      funext I
      exact map_add ((F.effectiveCover K).toGen I.val 0) (x I) (y I)
  | succ q ih =>
      apply Prod.ext
      · funext I
        exact map_add ((F.effectiveCover K).toGen I.val (q + 1)) (x.1 I) (y.1 I)
      · exact ih (a + 1) x.2 y.2

theorem effectiveToGeneric_head (a q : ℕ) (x : CechTotal.Cochain F.effectiveInt a q) :
    F.effectiveToGeneric K a q (CechTotal.head R F.effectiveInt a q x) =
      (F.effectiveCover K).genHead a q (fun I => (F.effectiveCover K).toGen I.val q (x I)) := by
  cases q with
  | zero => rfl
  | succ q =>
      apply Prod.ext
      · rfl
      · exact F.effectiveToGeneric_zero (a + 1) q

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

theorem effectivePole_eq_divide (m q : ℕ) (V : NonemptySet F.EffectivePiece)
    (x : F.effectivePole m q V) :
    ∃ w : (F.effectiveData V).RegForms q, x = F.effectiveDivide m q V w := by
  obtain ⟨w, hw⟩ := x.property
  exact ⟨w, Subtype.ext hw.symm⟩

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.FiniteOrderedCech.Index
variable {ι : Type*} [LinearOrder ι]
theorem exists_pair (I : Index ι 1) : ∃ i j, ∃ hij : i < j, I = pair i j hij := by
  obtain ⟨i, j, hij, hI⟩ := Finset.card_eq_two.mp I.property
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, j, hlt, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI
  · refine ⟨j, i, hgt, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa only [pair, Finset.pair_comm] using hI
end Projective.FiniteOrderedCech.Index

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
  {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectivePole m q V) := inferInstance
local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectivePole m q V) := inferInstance

theorem supportedNumerator_mem (hf : FaceNondegenerate f) (m : ℕ)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (hg : SupportedIn (newtonPolytope f) m g)
    (I : Index F.EffectivePiece 0) :
    algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
      (RationalFunctions (R := R) (σ := Fin (n + 1))) g ∈ F.effectiveNumeratorSections m I.val := by
  obtain ⟨i, hi⟩ := I.val.property
  have hI := Index.eq_singleton_of_mem I i hi
  subst I
  exact ((F.effective_global_sections hf m _).mpr ⟨g, hg, rfl⟩) i

def effectiveSupportedPoleSection (hf : FaceNondegenerate f) (m : ℕ)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (hg : SupportedIn (newtonPolytope f) m g)
    (I : Index F.EffectivePiece 0) : F.effectivePole m (n + 1) I.val :=
  (F.effectivePoleEquiv m (n + 1) I.val).symm
    (Finsupp.equivFunOnFinite.symm (fun _ =>
      ⟨algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
        (RationalFunctions (R := R) (σ := Fin (n + 1))) g,
          F.supportedNumerator_mem hf m g hg I⟩))

theorem effectiveSupportedPoleSection_coeff (hf : FaceNondegenerate f) (m : ℕ)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (hg : SupportedIn (newtonPolytope f) m g)
    (I : Index F.EffectivePiece 0) (s : Set.powersetCard (Fin (n + 1)) (n + 1)) :
    ((F.effectivePoleEquiv m (n + 1) I.val (F.effectiveSupportedPoleSection hf m g hg I)) s).val =
      algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
        (RationalFunctions (R := R) (σ := Fin (n + 1))) g := by
  unfold effectiveSupportedPoleSection
  rw [LinearEquiv.apply_symm_apply]
  rfl

attribute [local irreducible] effectiveSupportedPoleSection effectivePoleEquiv

theorem effectiveSupportedPoleSection_restrictions_eq (hf : FaceNondegenerate f) (m : ℕ)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (hg : SupportedIn (newtonPolytope f) m g)
    (I J : Index F.EffectivePiece 0) (W : NonemptySet F.EffectivePiece)
    (hI : I.val.val ⊆ W.val) (hJ : J.val.val ⊆ W.val) :
    F.effectiveRes hI (n + 1) (F.effectiveSupportedPoleSection hf m g hg I).val =
      F.effectiveRes hJ (n + 1) (F.effectiveSupportedPoleSection hf m g hg J).val := by
  exact F.effectivePole_restrictions_eq hI hJ m (n + 1)
    (F.effectiveSupportedPoleSection hf m g hg I) (F.effectiveSupportedPoleSection hf m g hg J)
    (fun s => (F.effectiveSupportedPoleSection_coeff hf m g hg I s).trans
      (F.effectiveSupportedPoleSection_coeff hf m g hg J s).symm)

theorem effectiveSupportedPoleSection_delta (hf : FaceNondegenerate f) (m : ℕ)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (hg : SupportedIn (newtonPolytope f) m g) :
    CechTotal.delta R F.effectiveInt F.effectiveRes 0 (n + 1)
      (fun I => (F.effectiveSupportedPoleSection hf m g hg I).val) = 0 := by
  funext I
  obtain ⟨i, j, hij, rfl⟩ := Index.exists_pair I
  change FiniteOrderedCech.delta R (F.effectiveInt (n + 1))
    (fun h => F.effectiveRes h (n + 1)) 0
      (fun I => (F.effectiveSupportedPoleSection hf m g hg I).val) (Index.pair i j hij) = 0
  rw [delta_zero_pair]
  exact sub_eq_zero.mpr (F.effectiveSupportedPoleSection_restrictions_eq hf m g hg
    (Index.singleton j) (Index.singleton i) (Index.pair i j hij).val
    (Index.singleton_subset_pair_right i j hij) (Index.singleton_subset_pair_left i j hij))

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech Toric DifferentialForms
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

theorem fixedRegularEvaluation_equation (c : F.Cone) :
    F.fixedRegularEvaluation (K := K) c
        (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).t =
      integralLaurentEvaluation R K f (AddMonoidAlgebra.single (-F.vertex c) 1) *
        integralLaurentEvaluation R K f f := by
  change F.fixedRegularEvaluation (K := K) c
    (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (F.fixedInterPolynomial c))
      (F.equation (F.rep (F.effectiveInter (Index.singleton (F.effectiveFixedPiece c)).val)).cone)) = _
  rw [F.fixedRegularEvaluation_algebraMap, F.rep_effectiveFixedPiece]
  change integralLaurentEvaluation R K f (F.chartToLaurent c (F.equation c)) = _
  rw [F.chartToLaurent_equation, map_mul]

theorem fixedRegularNumerator_coefficient (c : F.Cone) (m : ℕ)
    (z : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms (n + 1))
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hcoeff :
      ((F.effectivePoleEquiv m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val
        (F.effectiveDivide m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val z))
          (topExteriorIndex (n + 1))).val =
        algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
          (RationalFunctions (R := R) (σ := Fin (n + 1))) g) :
    F.fixedRegularEvaluation (K := K) c
      ((F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)).repr z
        (topExteriorIndex (n + 1))) =
      integralLaurentEvaluation R K f (AddMonoidAlgebra.single (-F.vertex c) 1) ^ m *
        integralLaurentEvaluation R K f g := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let e := integralLaurentEvaluation R K f
  have hc := F.fixed_pole_coefficient_transfer (K := K) c m z g hcoeff
  have hchar : e (AddMonoidAlgebra.single (-F.vertex c) 1) ^ m *
      e (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1) = 1 := by
    simpa only [map_mul, map_pow, map_one] using
      congrArg e (poleCharacter_cancel (R := R) (F.vertex c) m)
  have hnum : F.fixedRegularEvaluation (K := K) c
      ((F.effectiveFrame V (n + 1)).repr z (topExteriorIndex (n + 1))) =
        e (AddMonoidAlgebra.single (-F.vertex c) 1) ^ m * e g := by
    calc
      _ = (e (AddMonoidAlgebra.single (-F.vertex c) 1) ^ m *
          e (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1)) *
            F.fixedRegularEvaluation (K := K) c
              ((F.effectiveFrame V (n + 1)).repr z (topExteriorIndex (n + 1))) := by
        rw [hchar, one_mul]
      _ = _ := by rw [mul_assoc, hc]
  exact hnum

theorem fixedGenericRestriction_divide_poleForm (c : F.Cone) (m : ℕ)
    (z : (F.effectiveData (Index.singleton (F.effectiveFixedPiece c)).val).RegForms (n + 1))
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hnum : F.fixedRegularEvaluation (K := K) c
      ((F.effectiveFrame (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)).repr z
        (topExteriorIndex (n + 1))) =
      integralLaurentEvaluation R K f (AddMonoidAlgebra.single (-F.vertex c) 1) ^ m *
        integralLaurentEvaluation R K f g) :
    F.fixedGenericRestriction (K := K) c (n + 1)
      ((F.effectiveCover K).toGen (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
        (F.effectiveDivide m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val z).val) =
      laurentPoleForm R K f g m := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let D := F.effectiveData V
  let U := LaurentComplementPresentation R K f
  let e := integralLaurentEvaluation R K f
  apply ((F.fixedRegularEvaluation_t_isUnit (K := K) c).pow m).isSMulRegular
    (Forms K U (n + 1))
  change F.fixedRegularEvaluation (K := K) c D.t ^ m •
      F.fixedGenericRestriction (K := K) c (n + 1)
        ((F.effectiveCover K).toGen V (n + 1) (F.effectiveDivide m (n + 1) V z).val) =
    F.fixedRegularEvaluation (K := K) c D.t ^ m • laurentPoleForm R K f g m
  rw [F.fixedGenericRestriction_divide_denom, F.fixedRegularRestriction_top_coeff, hnum]
  unfold laurentPoleForm logarithmicPoleForm
  rw [smul_smul, F.fixedRegularEvaluation_equation]
  congr 1
  exact (pole_twist_cancel
    (e (AddMonoidAlgebra.single (-F.vertex c) 1)) (e f) (laurentEquationInverse R K f) (e g)
    (laurentEquationInverse_spec R K f) m).symm


theorem fixedGenericRestriction_poleForm (c : F.Cone) (m : ℕ)
    (w : F.effectiveInt (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val)
    (hw : w ∈ F.effectivePole m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ))
    (hcoeff : ∀ s : Set.powersetCard (Fin (n + 1)) (n + 1),
      ((F.effectivePoleEquiv m (n + 1) (Index.singleton (F.effectiveFixedPiece c)).val
        ⟨w, hw⟩) s).val =
        algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
          (RationalFunctions (R := R) (σ := Fin (n + 1))) g) :
    F.fixedGenericRestriction (K := K) c (n + 1)
      ((F.effectiveCover K).toGen (Index.singleton (F.effectiveFixedPiece c)).val (n + 1) w) =
      laurentPoleForm R K f g m := by
  let V := (Index.singleton (F.effectiveFixedPiece c)).val
  let x : F.effectivePole m (n + 1) V := ⟨w, hw⟩
  obtain ⟨z, hz⟩ := F.effectivePole_eq_divide m (n + 1) V x
  have hcz := (congrArg (fun x : F.effectivePole m (n + 1) V =>
    ((F.effectivePoleEquiv m (n + 1) V x) (topExteriorIndex (n + 1))).val) hz).symm.trans
      (hcoeff (topExteriorIndex (n + 1)))
  have hnum := F.fixedRegularNumerator_coefficient (K := K) c m z g hcz
  have hwz : w = (F.effectiveDivide m (n + 1) V z).val := congrArg Subtype.val hz
  exact (congrArg (fun y => F.fixedGenericRestriction (K := K) c (n + 1)
    ((F.effectiveCover K).toGen V (n + 1) y)) hwz).trans
      (F.fixedGenericRestriction_divide_poleForm c m z g hnum)

end Projective.ToricChart.SmoothFan
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
universe u
variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

include hR hFrac hFlat hCharZero in
theorem effective_global_primitive
    (F : SmoothFan f) [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]
    (hf : FaceNondegenerate f)
    (g h : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m k : ℕ) (a : K)
    (omega eta : CommonResidue.CechTotal.Cochain F.effectiveInt 0 (n + 1))
    (homega : ∀ I, omega I ∈ F.effectivePole m (n + 1) I.val)
    (heta : ∀ I, eta I ∈ F.effectivePole k (n + 1) I.val)
    (homegaCoeff : ∀ (I : FiniteOrderedCech.Index F.EffectivePiece 0)
      (s : Set.powersetCard (Fin (n + 1)) (n + 1)),
      ((F.effectivePoleEquiv m (n + 1) I.val ⟨omega I, homega I⟩) s).val =
        algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
          (SmoothFan.RationalFunctions (R := R) (σ := Fin (n + 1))) g)
    (hetaCoeff : ∀ (I : FiniteOrderedCech.Index F.EffectivePiece 0)
      (s : Set.powersetCard (Fin (n + 1)) (n + 1)),
      ((F.effectivePoleEquiv k (n + 1) I.val ⟨eta I, heta I⟩) s).val =
        algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
          (SmoothFan.RationalFunctions (R := R) (σ := Fin (n + 1))) h)
    (tau : (F.effectiveCover K).GenTotal 0 n)
    (htau : a • (F.effectiveCover K).genHead 0 (n + 1)
        (fun I => (F.effectiveCover K).toGen I.val (n + 1) (omega I)) -
      (F.effectiveCover K).genHead 0 (n + 1)
        (fun I => (F.effectiveCover K).toGen I.val (n + 1) (eta I)) =
      (F.effectiveCover K).genDifferential 0 n tau) :
    ∃ xi : Forms K (LaurentComplementPresentation R K f) n,
      a • laurentPoleForm R K f g m = laurentPoleForm R K f h k +
        exteriorDerivative K (LaurentComplementPresentation R K f)
          (CHK.torusDenominator K (presentationEquation R K f)) n xi := by
  classical
  let c : F.Cone := Classical.choice inferInstance
  let I := FiniteOrderedCech.Index.singleton (F.effectiveFixedPiece c)
  apply effective_global_primitive_of_restriction K f F I g h m k a omega eta
    (fun q => F.fixedGenericRestriction (K := K) c q)
    (fun q z => F.fixedGenericRestriction_differential c q z) ?_ ?_ tau htau
  · exact F.fixedGenericRestriction_poleForm c m (omega I) (homega I) g
      (fun s => homegaCoeff I s)
  · exact F.fixedGenericRestriction_poleForm c k (eta I) (heta I) h
      (fun s => hetaCoeff I s)

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
universe u
variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

include hR hFrac hFlat hCharZero in
theorem toric_boundedRepresentative_of_smoothFan
    (F : SmoothFan f) (hf : FaceNondegenerate f)
    (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬p ∣ k → IsUnit (k : R))
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ)
    (hg : SupportedIn (newtonPolytope f) m g) :
    ∃ h : AddMonoidAlgebra R (Fin (n + 1) → ℤ),
      SupportedIn (newtonPolytope f) (n + 1) h ∧
      ∃ xi : Forms K (LaurentComplementPresentation R K f) n,
        (p : K) ^ poleExponent p (n + 1) m • laurentPoleForm R K f g m =
          laurentPoleForm R K f h (n + 1) +
            exteriorDerivative K (LaurentComplementPresentation R K f)
              (CHK.torusDenominator K (presentationEquation R K f)) n xi := by
  classical
  by_cases hm : m ≤ n + 1
  · exact smallPole_poleExponent_boundedRepresentative R K f g hm hg p
  let : Nonempty F.Cone := ⟨(F.complete 0).choose⟩
  let : LinearOrder F.Cone :=
    LinearOrder.lift' (Fintype.equivFin F.Cone) (Fintype.equivFin F.Cone).injective
  let : Nonempty F.EffectivePiece := F.effectivePiece_nonempty
  let omega : CommonResidue.CechTotal.Cochain F.effectiveInt 0 (n + 1) :=
    fun I => (F.effectiveSupportedPoleSection hf m g hg I).val
  have homega : ∀ I, omega I ∈ F.effectivePole m (n + 1) I.val :=
    fun I => (F.effectiveSupportedPoleSection hf m g hg I).property
  have hdelta : CommonResidue.CechTotal.delta R F.effectiveInt F.effectiveRes 0 (n + 1) omega = 0 :=
    F.effectiveSupportedPoleSection_delta hf m g hg
  obtain ⟨lambda, tau, hlog, hclosed, hrep⟩ :=
    F.effective_integral_log_representative K hf c hc p hunit m (by omega) omega homega hdelta
  have hbounded : F.effectiveBounded id 0 (n + 1) lambda :=
    F.effectiveLogarithmic_bounded 0 (n + 1) lambda hlog
  obtain ⟨eta, nu, heta, hdeltaEta, _, heq⟩ :=
    F.effective_bounded_elimination hf 0 (n + 1) lambda hbounded hclosed
  obtain ⟨z, ⟨hz, hcoeff⟩, _⟩ :=
    F.effective_form_global_sections hf (n + 1) (n + 1) eta heta hdeltaEta
  let h := z (topExteriorIndex (n + 1))
  have hh : SupportedIn (newtonPolytope f) (n + 1) h := hz (topExteriorIndex (n + 1))
  change lambda = CommonResidue.CechTotal.head R F.effectiveInt 0 (n + 1) eta +
    F.effectiveDifferential 0 n nu at heq
  let C := F.effectiveCover K
  have heqK : F.effectiveToGeneric K 0 (n + 1) lambda =
      C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (eta I)) +
        C.genDifferential 0 n (F.effectiveToGeneric K 0 n nu) :=
    (congrArg (F.effectiveToGeneric K 0 (n + 1)) heq).trans
      ((F.effectiveToGeneric_add (K := K) 0 (n + 1) _ _).trans
        (congrArg₂ (fun x y : C.GenTotal 0 (n + 1) => x + y)
          (F.effectiveToGeneric_head (K := K) 0 (n + 1) eta)
          (F.effectiveToGeneric_differential K 0 n nu)))
  let tau' := F.effectiveToGeneric K 0 n nu + tau
  have htau : (p : K) ^ poleExponent p (n + 1) m • C.genHead 0 (n + 1)
        (fun I => C.toGen I.val (n + 1) (omega I)) -
      C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (eta I)) =
      C.genDifferential 0 n tau' := by
    calc
      _ = (F.effectiveToGeneric K 0 (n + 1) lambda + C.genDifferential 0 n tau) -
          C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (eta I)) :=
        congrArg (fun x => x - C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (eta I))) hrep
      _ = C.genDifferential 0 n (F.effectiveToGeneric K 0 n nu) + C.genDifferential 0 n tau := by
        rw [heqK]
        abel
      _ = _ := ((C.genDifferential 0 n).map_add _ _).symm
  refine ⟨h, hh, ?_⟩
  apply effective_global_primitive K f F hf g h m (n + 1)
    ((p : K) ^ poleExponent p (n + 1) m) omega eta homega heta ?_ ?_ tau' htau
  · intro I s
    exact F.effectiveSupportedPoleSection_coeff hf m g hg I s
  · intro I s
    exact (hcoeff I s).trans (congrArg
      (fun t => algebraMap (AddMonoidAlgebra R (Fin (n + 1) → ℤ))
        (SmoothFan.RationalFunctions (R := R) (σ := Fin (n + 1))) (z t))
      (topExteriorIndex_eq (n + 1) s))

end Projective.Toric
end



noncomputable section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators

namespace Projective.Toric
open DifferentialForms ToricChart
universe u
variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : ℕ}
  (f : AddMonoidAlgebra R (Fin (n + 1) → ℤ))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

include hR hFrac hFlat hCharZero in
theorem toric_coordinates_of_smoothFan
    (F : SmoothFan f) (hf : FaceNondegenerate f)
    (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬p ∣ k → IsUnit (k : R))
    (hnp : n + 1 ≤ p) {β : Type} [Fintype β]
    (B : IntegralToricBasis K f β)
    (g : AddMonoidAlgebra R (Fin (n + 1) → ℤ)) (m : ℕ)
    (hg : SupportedIn (newtonPolytope f) m g) (i : β) :
    ∃ a : R, algebraMap R K a = B.basis.repr
      ((p : K) ^ poleExponent p (n + 1) m • laurentPoleClass K f g m) i := by
  obtain ⟨h, hh, xi, hxi⟩ :=
    toric_boundedRepresentative_of_smoothFan K f F hf c hc p hunit g m hg
  have hclass := laurentPoleClass_eq_of_primitive K f
    ((p : K) ^ poleExponent p (n + 1) m) g h m (n + 1) xi hxi
  have hcoords := integralCoordinates_supported K f B p hunit hnp (n + 1) (by omega) h hh
  rw [hclass]
  exact hcoords i

end Projective.Toric
end
