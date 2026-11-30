import PoleReduction.Toric.ToricAmbientLift
import PoleReduction.Toric.ToricAmbientCoefficient

/-!
# Integral logarithmic representatives on the effective toric cover

Evaluation of character coefficients at a fixed section kills logarithmic boundaries.
This detects the integral ambient correction in a lift of the scaled residue cocycle.
-/

noncomputable section
open scoped BigOperators TensorProduct
open Projective.CommonResidue
open MvPolynomial KaehlerDifferential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

section Eval
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I σ : Type*} [Fintype σ] [LinearOrder σ]
  (y : I → A)
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (g : MvPolynomial σ R) [IsLocalization.Away g A]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (X (e i)))
  (he : Function.Surjective e)
  (ε : A →ₐ[R] R) (hε : ∀ i, ε (y i) = 0)

include g hy he hε in
private theorem eval_log_d (L : LogCotangent R A y →ₗ[A] A) (a : A) :
    ε (L (LogCotangent.d R A y a)) = 0 := by
  classical
  have hX (i : σ) : ε (L (LogCotangent.d R A y (algebraMap (MvPolynomial σ R) A (X i)))) = 0 := by
    obtain ⟨j, rfl⟩ := he i
    rw [← hy j, ← LogCotangent.relation, map_smul, smul_eq_mul, map_mul, hε, zero_mul]
  rw [LogCotangent.d_apply, ← (Projective.DifferentialForms.localizedCoordinateBasis R A g).sum_repr (D R A a)]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul, Projective.DifferentialForms.localizedCoordinateBasis_apply]
  change ε _ * ε (L (LogCotangent.d R A y _)) = 0
  rw [hX, mul_zero]

include g hy he hε in
private theorem eval_log_derivative (q : ℕ) (L : LogForms R A y (q + 1) →ₗ[A] A)
    (w : LogForms R A y q) :
    ε (L (dE R A y g e hy q w)) = 0 := by
  classical
  simp only [dE, logExteriorDerivative, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.flip_apply, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  exact eval_log_d R A y g e hy he ε hε
    (L.comp ((logWedgeLeft R A y q).flip _)) _

end Eval

section Transport
variable (R : Type*) [CommRing R] {I σ : Type*} [Fintype σ] [LinearOrder σ]
variable (P B : Type*) [CommRing P] [CommRing B] [Algebra R P] [Algebra R B]
  [Algebra P B] [IsScalarTower R P B]
  (z : I → P)
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial σ R) B] [IsScalarTower R (MvPolynomial σ R) B]
  (f : MvPolynomial σ R) (g : MvPolynomial σ R)
  [IsLocalization.Away f P] [IsLocalization.Away g B]
  (e : I ↪ σ)
  (hz : ∀ i, z i = algebraMap (MvPolynomial σ R) P (X (e i)))
  (hzB : ∀ i, algebraMap P B (z i) = algebraMap (MvPolynomial σ R) B (X (e i)))
  (he : Function.Surjective e)

include he in
private theorem coord_basis_restrict (i : σ) :
    LogCotangent.restrictionLinear R P z B (logCoordinateBasis R P z f e hz i) =
      logCoordinateBasis R B (fun i => algebraMap P B (z i)) g e hzB i := by
  obtain ⟨j, rfl⟩ := he i
  rw [logCoordinateBasis_boundary, LogCotangent.restrictionLinear_dlog,
    logCoordinateBasis_boundary]

include he in
private theorem char_basis_restrict (b : Module.Basis σ ℤ (σ → ℤ)) (i : σ) :
    LogCotangent.restrictionLinear R P z B
      (Projective.ToricChart.characterChange (logCoordinateBasis R P z f e hz) b i) =
    Projective.ToricChart.characterChange
      (logCoordinateBasis R B (fun i => algebraMap P B (z i)) g e hzB) b i := by
  simp only [Projective.ToricChart.characterChange_apply, Int.cast_smul_eq_zsmul, map_sum, map_zsmul,
    coord_basis_restrict R P B z f g e hz hzB he]

include he in
private theorem char_exterior_restrict (b : Module.Basis σ ℤ (σ → ℤ)) (q : ℕ)
    (s : Set.powersetCard σ q) :
    logFormMap R P z B q
      ((Projective.ToricChart.characterChange (logCoordinateBasis R P z f e hz) b).exteriorPower q s) =
      (Projective.ToricChart.characterChange
        (logCoordinateBasis R B (fun i => algebraMap P B (z i)) g e hzB) b).exteriorPower q s := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, logFormMap_ιMulti]
  congr 1
  funext j
  exact char_basis_restrict R P B z f g e hz hzB he b _
end Transport

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

def effectiveFixedPiece (c : F.Cone) : F.EffectivePiece :=
  ⟨F.fixedPiece c, by rw [F.fixedPiece_element]; exact F.equation_ne_zero c⟩

private abbrev fixedIndex (c : F.Cone) := Index.singleton (F.effectiveFixedPiece c)

@[simp] private theorem fixed_rep (c : F.Cone) :
    F.rep (F.effectiveInter (F.fixedIndex c).val) = F.fixedPiece c := by
  simp [rep, effectiveInter, fixedIndex, Index.singleton, effectiveFixedPiece]

private theorem fixed_interElement (c : F.Cone) :
    F.interElement (F.effectiveInter (F.fixedIndex c).val) = F.equation c := by
  unfold interElement
  rw [fixed_rep]
  change (∏ a ∈ ({F.fixedPiece c} : Finset F.Piece), F.pieceElement c a) = _
  rw [Finset.prod_singleton, pieceElement]
  have hov : F.overlapElement c c = 1 := by
    have hr : F.commonRays c c = Finset.univ := by
      ext i
      simp [mem_commonRays]
    simp [overlapElement, hr]
  have ht : F.transition c c (F.fixedPiece c).element =
      algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (F.overlapElement c c)) (F.equation c) := by
    simp only [transition, transitionPoint_self, fixedPiece_element]
    have hh : aeval (F.overlapPoint c c) =
        Algebra.algHom R (MvPolynomial (Fin (n + 1)) R)
          (Localization.Away (F.overlapElement c c)) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact aeval_X _ i
    exact AlgHom.congr_fun hh _
  have hsec := IsLocalization.Away.sec_spec (F.overlapElement c c)
    (F.transition c c (F.fixedPiece c).element)
  rw [ht] at hsec
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) R)
      (Localization.Away (F.overlapElement c c))) := by
    apply IsLocalization.injective (M := Submonoid.powers (F.overlapElement c c))
      (Localization.Away (F.overlapElement c c))
    exact powers_le_nonZeroDivisors_of_noZeroDivisors (by rw [hov]; exact one_ne_zero)
  have hh : F.equation c =
      (IsLocalization.Away.sec (F.overlapElement c c)
        (F.transition c c (F.fixedPiece c).element)).1 := by
    apply hinj
    simpa only [ht, hov, map_one, one_pow, mul_one] using hsec
  change F.overlapElement c c * _ = _
  rw [hov, one_mul]
  exact hh.symm

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

private theorem fixed_e_surjective (c : F.Cone) :
    Function.Surjective (F.effectiveData (F.fixedIndex c).val).e := by
  intro i
  refine ⟨⟨i, ?_⟩, rfl⟩
  change i ∈ (F.rep (F.effectiveInter (F.fixedIndex c).val)).J
  rw [fixed_rep]
  exact Finset.mem_univ _

private theorem fixed_eA_surjective (c : F.Cone) :
    Function.Surjective (F.effectiveData (F.fixedIndex c).val).eA :=
  F.fixed_e_surjective c

private def fixedOriginP (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c))) :
    (F.effectiveData (F.fixedIndex c).val).P →ₐ[R] R :=
  { ToricFixedPoint.atOrigin (F.interElement (F.effectiveInter (F.fixedIndex c).val))
      (by rw [fixed_interElement, equation, constantCoeff_chartPolynomial f _ _ (F.vertex_le c)]; exact hc)
    with commutes' := fun r => ToricFixedPoint.atOrigin_algebraMap R _ _ r }

private theorem fixedOriginP_t (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c))) :
    F.fixedOriginP c hc (F.effectiveData (F.fixedIndex c).val).t = f.coeff (F.vertex c) := by
  unfold fixedOriginP
  change ToricFixedPoint.atOrigin _ (by rw [fixed_interElement, equation, constantCoeff_chartPolynomial f _ _ (F.vertex_le c)]; exact hc)
    (algebraMap _ _ (F.equation (F.rep (F.effectiveInter (F.fixedIndex c).val)).cone)) = _
  rw [fixed_rep]
  change ToricFixedPoint.atOrigin _ (by rw [fixed_interElement, equation, constantCoeff_chartPolynomial f _ _ (F.vertex_le c)]; exact hc) (algebraMap _ _ (F.equation c)) = _
  rw [ToricFixedPoint.atOrigin, IsLocalization.Away.lift_eq]
  exact constantCoeff_chartPolynomial f _ _ (F.vertex_le c)

private def fixedOrigin (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c))) :
    (F.effectiveData (F.fixedIndex c).val).A →ₐ[R] R :=
  IsLocalization.Away.liftAlgHom (F.effectiveData (F.fixedIndex c).val).t
    (f := F.fixedOriginP c hc) (by rw [fixedOriginP_t]; exact hc)

private theorem fixedOrigin_y (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (i : (F.effectiveData (F.fixedIndex c).val).I) :
    F.fixedOrigin c hc
      (algebraMap _ _ ((F.effectiveData (F.fixedIndex c).val).y i)) = 0 := by
  rw [fixedOrigin, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  dsimp only [fixedOriginP, effectiveData, chartData, boundaryChartData]
  simp [ToricFixedPoint.atOrigin, IsLocalization.Away.lift_eq]

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

private def fixedAmbientFrame (c : F.Cone) (q : ℕ) :
    Module.Basis (Set.powersetCard (Fin (n + 1)) q)
      (F.effectiveData (F.fixedIndex c).val).A (F.effectiveInt q (F.fixedIndex c).val) :=
  (characterChange
    (logCoordinateBasis R (F.effectiveData (F.fixedIndex c).val).A
      (fun i => algebraMap _ _ ((F.effectiveData (F.fixedIndex c).val).y i))
      (F.effectiveData (F.fixedIndex c).val).g
      (F.effectiveData (F.fixedIndex c).val).eA
      (F.effectiveData (F.fixedIndex c).val).hyA) (F.basis c)).exteriorPower q

private theorem fixedFrame_eq (c : F.Cone) (q : ℕ) :
    F.effectiveFrame (F.fixedIndex c).val q =
      (characterChange (logCoordinateBasis R (F.effectiveData (F.fixedIndex c).val).P
        (F.effectiveData (F.fixedIndex c).val).y (F.effectiveData (F.fixedIndex c).val).f
        (F.effectiveData (F.fixedIndex c).val).e (F.effectiveData (F.fixedIndex c).val).hy)
        (F.basis c)).exteriorPower q := by
  unfold effectiveFrame characterBasis
  congr 2
  ext i
  rw [coordinateLogBasis_eq_smul]
  have hi : i ∈ (F.rep (F.effectiveInter (F.fixedIndex c).val)).J := by
    rw [fixed_rep]
    exact Finset.mem_univ _
  simp only [hi, ite_true, one_smul]
  rfl

private theorem fixedFrame_restrict (c : F.Cone) (q : ℕ)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (F.effectiveDivide 0 q (F.fixedIndex c).val
      (F.effectiveFrame (F.fixedIndex c).val q s)).val = F.fixedAmbientFrame c q s := by
  have hz (w : (F.effectiveData (F.fixedIndex c).val).RegForms q) :
      (F.effectiveDivide 0 q (F.fixedIndex c).val w).val =
        logFormMap R (F.effectiveData (F.fixedIndex c).val).P
          (F.effectiveData (F.fixedIndex c).val).y
          (F.effectiveData (F.fixedIndex c).val).A q w := by
    change (1 : (F.effectiveData (F.fixedIndex c).val).A) •
      logFormMap R (F.effectiveData (F.fixedIndex c).val).P
        (F.effectiveData (F.fixedIndex c).val).y (F.effectiveData (F.fixedIndex c).val).A q w = _
    exact one_smul _ _
  rw [hz]
  apply Eq.trans (congrArg
    (logFormMap R (F.effectiveData (F.fixedIndex c).val).P
      (F.effectiveData (F.fixedIndex c).val).y (F.effectiveData (F.fixedIndex c).val).A q)
    (congrArg (fun b => b s) (F.fixedFrame_eq c q)))
  let : Algebra (MvPolynomial (F.effectiveData (F.fixedIndex c).val).σ R)
      (F.effectiveData (F.fixedIndex c).val).A := (F.effectiveData (F.fixedIndex c).val).polyA
  let : IsScalarTower R (MvPolynomial (F.effectiveData (F.fixedIndex c).val).σ R)
      (F.effectiveData (F.fixedIndex c).val).A := (F.effectiveData (F.fixedIndex c).val).towerPolyA
  let : IsLocalization.Away (F.effectiveData (F.fixedIndex c).val).g
      (F.effectiveData (F.fixedIndex c).val).A := (F.effectiveData (F.fixedIndex c).val).locA
  exact char_exterior_restrict R (F.effectiveData (F.fixedIndex c).val).P
    (F.effectiveData (F.fixedIndex c).val).A (F.effectiveData (F.fixedIndex c).val).y
    (F.effectiveData (F.fixedIndex c).val).f (F.effectiveData (F.fixedIndex c).val).g
    (F.effectiveData (F.fixedIndex c).val).e (F.effectiveData (F.fixedIndex c).val).hy
    (F.effectiveData (F.fixedIndex c).val).hyA (F.fixed_e_surjective c) (F.basis c) q s

private def fixedEval (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) q) :
    F.effectiveInt q (F.fixedIndex c).val →ₗ[R] R :=
  (F.fixedOrigin c hc).toLinearMap.comp
    (((F.fixedAmbientFrame c q).coord s).restrictScalars R)

private theorem fixedEval_frame (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s t : Set.powersetCard (Fin (n + 1)) q) :
    F.fixedEval c hc q s
      (F.effectiveDivide 0 q (F.fixedIndex c).val
        (F.effectiveFrame (F.fixedIndex c).val q t)).val = if s = t then 1 else 0 := by
  classical
  simp [fixedEval, fixedFrame_restrict, Module.Basis.coord_apply, Finsupp.single_apply,
    eq_comm]

private theorem fixedEval_d (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) (q + 1))
    (w : F.effectiveInt q (F.fixedIndex c).val) :
    F.fixedEval c hc (q + 1) s (F.effectiveD (F.fixedIndex c).val q w) = 0 := by
  exact eval_log_derivative R _ _ _ _ _ (F.fixed_eA_surjective c)
    (F.fixedOrigin c hc) (F.fixedOrigin_y c hc) q
    ((F.fixedAmbientFrame c (q + 1)).coord s) w

variable (K : Type) [Field K] [Algebra R K] [Module.Flat R K]

private def fixedEvalK (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) q) :
    (F.effectiveCover K).Gen (F.fixedIndex c).val q →ₗ[K] K :=
  LinearMap.liftBaseChange K ((Algebra.linearMap R K).comp (F.fixedEval c hc q s))

@[simp] private theorem fixedEvalK_toGen (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) q)
    (w : F.effectiveInt q (F.fixedIndex c).val) :
    F.fixedEvalK K c hc q s ((F.effectiveCover K).toGen (F.fixedIndex c).val q w) =
      algebraMap R K (F.fixedEval c hc q s w) := by
  change LinearMap.liftBaseChange K _ (1 ⊗ₜ[R] w) = _
  simp [LinearMap.liftBaseChange_tmul]

private theorem fixedEvalK_d (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) (q + 1))
    (w : (F.effectiveCover K).Gen (F.fixedIndex c).val q) :
    F.fixedEvalK K c hc (q + 1) s ((F.effectiveCover K).d (F.fixedIndex c).val q w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a w =>
    change LinearMap.liftBaseChange K _ (a ⊗ₜ[R] F.effectiveD (F.fixedIndex c).val q w) = 0
    simp [LinearMap.liftBaseChange_tmul, fixedEval_d]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

private theorem fixedEvalK_invariant (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (q : ℕ) (s : Set.powersetCard (Fin (n + 1)) q)
    (v : Set.powersetCard (Fin (n + 1)) q →₀ K) :
    F.fixedEvalK K c hc q s (F.effectiveGenericInvariant K q v (F.fixedIndex c)) = v s := by
  classical
  simp [effectiveGenericInvariant, Finsupp.sum, map_sum, map_smul,
    fixedEvalK_toGen, fixedEval_frame, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  exact fun h => h.symm

end Projective.ToricChart.SmoothFan

section FinsuppHelpers
variable {R P K M N ι : Type*} [CommRing R] [CommRing P] [CommRing K]
  [Algebra R P] [Algebra R K] [AddCommGroup M] [Module P M] [Module R M]
  [IsScalarTower R P M] [AddCommGroup N] [Module K N]

private theorem basis_integral_sum (b : Module.Basis ι P M) (r : ι →₀ R) :
    b.repr.symm (Finsupp.mapRange (algebraMap R P) (map_zero _) r) =
      ∑ i ∈ r.support, r i • b i := by
  classical
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_mapRange_index]
  · simp only [algebraMap_smul, Finsupp.sum]
  · intro i; exact zero_smul P (b i)

private theorem invariant_baseChange (b : Module.Basis ι P M)
    (L : M →ₛₗ[algebraMap R K] N) (r : ι →₀ R) :
    L (b.repr.symm (Finsupp.mapRange (algebraMap R P) (map_zero _) r)) =
      (Finsupp.mapRange (algebraMap R K) (map_zero _) r).sum (fun i a => a • L (b i)) := by
  classical
  rw [basis_integral_sum]
  rw [Finsupp.sum_mapRange_index]
  · simp only [map_sum, map_smulₛₗ, Finsupp.sum]
  · intro i; exact zero_smul K (L (b i))


private theorem divide_zero_mem_L (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]
    (q : ℕ) (w : Projective.CommonResidue.LogForms R P y q) :
    Projective.CommonResidue.divide R P A y t q 0 w ∈
      Projective.CommonResidue.L R P A y t q := by
  have hz : Projective.CommonResidue.divide R P A y t q 0 w =
      Projective.CommonResidue.reg R P A y q w := by
    simp only [Projective.CommonResidue.divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]
  rw [hz]
  cases q with
  | zero => exact ⟨w, hz⟩
  | succ q => exact Submodule.mem_sup_left ⟨w, rfl⟩

end FinsuppHelpers

namespace Projective.CommonResidue.AdaptedCover
open FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι) (hC : C.IsAdapted)

include hC in
private theorem toGen_delta (a q : ℕ)
    (w : CechTotal.Cochain (fun q V => C.Int V q) a q) :
    C.genDelta a q (fun I => C.toGen I.val q (w I)) =
      fun I => C.toGen I.val q (CechTotal.delta R (fun q V => C.Int V q) C.restrictInt a q w I) := by
  funext I
  simp only [genDelta, CechTotal.delta, FiniteOrderedCech.delta_apply, map_sum,
    map_smulₛₗ, sign, map_pow, map_neg, map_one, hC.toGen_restrict]

end Projective.CommonResidue.AdaptedCover


namespace Projective.CommonResidue.CechTotal
open FiniteOrderedCech
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
  (E : ℕ → NonemptySet ι → Type*) [∀ q V, AddCommGroup (E q V)]
  [∀ q V, Module R (E q V)] (B : ∀ q V, Submodule R (E q V))

private theorem bounded_zero (a q : ℕ) : Bounded R E B a q 0 := by
  induction q generalizing a with
  | zero => exact fun I => (B 0 I.val).zero_mem
  | succ q ih => exact ⟨fun I => (B (q + 1) I.val).zero_mem, ih (a + 1)⟩

private theorem bounded_sub (a q : ℕ) (x y : Total E a q)
    (hx : Bounded R E B a q x) (hy : Bounded R E B a q y) :
    Bounded R E B a q (x - y) := by
  induction q generalizing a with
  | zero => exact fun I => (B 0 I.val).sub_mem (hx I) (hy I)
  | succ q ih =>
    exact ⟨fun I => (B (q + 1) I.val).sub_mem (hx.1 I) (hy.1 I), ih _ _ _ hx.2 hy.2⟩


private theorem bounded_head (a q : ℕ) (x : Cochain E a q)
    (hx : ∀ I, x I ∈ B q I.val) :
    Bounded R E B a q (head R E a q x) := by
  cases q with
  | zero => exact hx
  | succ q => exact ⟨hx, bounded_zero E B (a + 1) q⟩

end Projective.CommonResidue.CechTotal

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

@[simp] private theorem effectiveToGeneric_zero (a q : ℕ) :
    F.effectiveToGeneric K a q 0 = 0 := by
  induction q generalizing a with
  | zero => funext I; exact map_zero _
  | succ q ih => exact Prod.ext (by funext I; exact map_zero _) (ih _)

private theorem effectiveToGeneric_sub (a q : ℕ) (x y : F.EffectiveTotal a q) :
    F.effectiveToGeneric K a q (x - y) =
      F.effectiveToGeneric K a q x - F.effectiveToGeneric K a q y := by
  induction q generalizing a with
  | zero => funext I; exact map_sub _ _ _
  | succ q ih => exact Prod.ext (by funext I; exact map_sub _ _ _) (ih _ _ _)

private theorem effectiveToGeneric_head (a q : ℕ) (x : CechTotal.Cochain F.effectiveInt a q) :
    F.effectiveToGeneric K a q (CechTotal.head R F.effectiveInt a q x) =
      (F.effectiveCover K).genHead a q (fun I => (F.effectiveCover K).toGen I.val q (x I)) := by
  cases q with
  | zero => rfl
  | succ q => exact Prod.ext rfl (F.effectiveToGeneric_zero K _ _)

private theorem effectiveToGen_injective (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    Function.Injective ((F.effectiveCover K).toGen V q) := by
  let D := F.effectiveData V
  let : Module.Free D.A (D.IntForms q) := Module.Free.of_basis
    ((logCoordinateBasis R D.A (fun i => algebraMap D.P D.A (D.y i))
      D.g D.eA D.hyA).exteriorPower q)
  let : Module.Flat D.A (D.IntForms q) := Module.Flat.of_free
  let : Module.Flat (MvPolynomial D.τ R) D.A := IsLocalization.flat D.A (Submonoid.powers D.g)
  let : Module.Flat R D.A := Module.Flat.trans R (MvPolynomial D.τ R) D.A
  let : Module.Flat R (D.IntForms q) := Module.Flat.trans R D.A (D.IntForms q)
  have h := Module.Flat.rTensor_preserves_injective_linearMap
    (M := D.IntForms q) (Algebra.linearMap R K) (IsFractionRing.injective R K)
  have h' := h.comp (TensorProduct.lid R (D.IntForms q)).symm.injective
  change Function.Injective (fun w : D.IntForms q => (1 : K) ⊗ₜ[R] w)
  convert h' using 1
  funext w
  simp only [Function.comp_apply, TensorProduct.lid_symm_apply,
    LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

private theorem effectiveToGeneric_injective (a q : ℕ) :
    Function.Injective (F.effectiveToGeneric K a q) := by
  induction q generalizing a with
  | zero =>
    intro x y h
    funext I
    exact F.effectiveToGen_injective K I.val 0 (congrFun h I)
  | succ q ih =>
    intro x y h
    apply Prod.ext
    · funext I
      exact F.effectiveToGen_injective K I.val (q + 1) (congrFun (congrArg Prod.fst h) I)
    · exact ih _ (congrArg Prod.snd h)

private theorem effective_top_d_zero (V : NonemptySet F.EffectivePiece)
    (w : (F.effectiveCover K).Gen V (n + 1)) :
    (F.effectiveCover K).d V (n + 1) w = 0 := by
  let D := F.effectiveData V
  let b := logCoordinateBasis R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA
  let : Subsingleton (D.IntForms (n + 1 + 1)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq (n + 1 + 1)
      (by change Nat.card (Fin (n + 1)) < n + 1 + 1; simp)
  change (F.effectiveData V).dK K (n + 1) w = 0
  change ((dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA (n + 1)).baseChange K) w = 0
  exact Subsingleton.elim _ _

end Projective.ToricChart.SmoothFan


namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

private theorem effectiveInvariant_toGen (q : ℕ) (r : Set.powersetCard (Fin (n + 1)) q →₀ R)
    (I : Index F.EffectivePiece 0) :
    (F.effectiveCover K).toGen I.val q (F.effectiveInvariant q r I) =
      F.effectiveGenericInvariant K q (Finsupp.mapRange (algebraMap R K) (map_zero _) r) I := by
  let u := (F.effectivePole 0 q I.val).subtype.comp (F.effectiveDivide 0 q I.val)
  exact invariant_baseChange (F.effectiveFrame I.val q)
    (((F.effectiveCover K).toGen I.val q).comp u) r

private theorem effectiveInvariant_log (q : ℕ) (r : Set.powersetCard (Fin (n + 1)) q →₀ R)
    (I : Index F.EffectivePiece 0) :
    F.effectiveInvariant q r I ∈ F.effectiveLog q I.val := by
  exact divide_zero_mem_L R (F.effectiveData I.val).P (F.effectiveData I.val).A
    (F.effectiveData I.val).y (F.effectiveData I.val).t q
    ((F.effectiveFrame I.val q).repr.symm
      (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) r))

private theorem effectiveInvariant_head_log (q : ℕ) (r : Set.powersetCard (Fin (n + 1)) q →₀ R) :
    F.effectiveLogarithmic 0 q (CechTotal.head R F.effectiveInt 0 q (F.effectiveInvariant q r)) := by
  apply CechTotal.bounded_head F.effectiveInt F.effectiveLog
  intro I
  exact F.effectiveInvariant_log (q := q) (r := r) I

private theorem effective_generic_delta_zero
    (omega : CechTotal.Cochain F.effectiveInt 0 (n + 1))
    (hdelta : CechTotal.delta R F.effectiveInt F.effectiveRes 0 (n + 1) omega = 0) :
    (F.effectiveCover K).genDelta 0 (n + 1)
      (fun I => (F.effectiveCover K).toGen I.val (n + 1) (omega I)) = 0 := by
  have hh := (F.effectiveCover K).toGen_delta
    (F.effectiveCover_isAdapted K (IsFractionRing.injective R K)) 0 (n + 1) omega
  have hd : CechTotal.delta R (fun q V => (F.effectiveCover K).Int V q)
      (F.effectiveCover K).restrictInt 0 (n + 1) omega = 0 := hdelta
  rw [hd] at hh
  exact hh.trans (by funext I; exact map_zero _)

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K] [Module.Flat R K]
  {n : ℕ} {f : AddMonoidAlgebra R (Fin (n + 1) → ℤ)} (F : SmoothFan f)
  [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]


theorem effective_ambient_coefficient_integral
    (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (lambda : F.EffectiveTotal 0 (n + 1))
    (omega : CechTotal.Cochain F.effectiveInt 0 (n + 1))
    (rho : (F.effectiveCover K).GenTotal 0 (n + 1))
    (hfixed : rho.1 (Index.singleton (F.effectiveFixedPiece c)) =
      (F.effectiveCover K).toGen (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
        (omega (Index.singleton (F.effectiveFixedPiece c))))
    (v : Set.powersetCard (Fin (n + 1)) (n + 1) →₀ K)
    (beta : (F.effectiveCover K).GenTotal 0 n)
    (hbeta : F.effectiveGenericBounded K (fun _ => 0) 0 n beta)
    (heq : F.effectiveToGeneric K 0 (n + 1) lambda -
      rho -
      (F.effectiveCover K).genHead 0 (n + 1) (F.effectiveGenericInvariant K (n + 1) v) =
        (F.effectiveCover K).genDifferential 0 n beta) :
    ∃ r : Set.powersetCard (Fin (n + 1)) (n + 1) →₀ R,
      Finsupp.mapRange (algebraMap R K) (map_zero _) r = v := by
  classical
  let I := F.fixedIndex c
  let r : Set.powersetCard (Fin (n + 1)) (n + 1) →₀ R :=
    Finsupp.equivFunOnFinite.symm (fun s => F.fixedEval c hc (n + 1) s (lambda.1 I - omega I))
  refine ⟨r, ?_⟩
  ext s
  have hd : F.fixedEvalK K c hc (n + 1) s
      (((F.effectiveCover K).genDifferential 0 n beta).1 I) = 0 := by
    cases n with
    | zero =>
      simp only [AdaptedCover.genDifferential, CechTotal.differential_zero, pow_zero, one_smul]
      change F.fixedEvalK K c hc 1 s ((F.effectiveCover K).d I.val 0 (beta I)) = 0
      exact F.fixedEvalK_d K c hc 0 s _
    | succ n =>
      simp only [AdaptedCover.genDifferential, CechTotal.differential_succ, pow_zero, one_smul]
      change F.fixedEvalK K c hc (n + 1 + 1) s
        ((F.effectiveCover K).d I.val (n + 1) (beta.1 I)) = 0
      exact F.fixedEvalK_d K c hc (n + 1) s _
  have hh := congrArg (fun z : (F.effectiveCover K).GenTotal 0 (n + 1) =>
    F.fixedEvalK K c hc (n + 1) s (z.1 I)) heq
  change F.fixedEvalK K c hc (n + 1) s
      ((F.effectiveCover K).toGen I.val (n + 1) (lambda.1 I) -
        rho.1 I - F.effectiveGenericInvariant K (n + 1) v I) = _ at hh
  rw [hfixed, map_sub, map_sub, fixedEvalK_toGen, fixedEvalK_toGen,
    fixedEvalK_invariant, hd] at hh
  change algebraMap R K (F.fixedEval c hc (n + 1) s (lambda.1 I - omega I)) = v s
  rw [map_sub, map_sub]
  exact sub_eq_zero.mp hh

variable [hCharZero : CharZero K]

include hFrac hCharZero in
theorem effective_integral_log_representative
    (hf : FaceNondegenerate f) (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬p ∣ k → IsUnit (k : R))
    (m : ℕ) (hm : 1 ≤ m)
    (omega : CechTotal.Cochain F.effectiveInt 0 (n + 1))
    (homega : ∀ I, omega I ∈ F.effectivePole m (n + 1) I.val)
    (hdelta : CechTotal.delta R F.effectiveInt F.effectiveRes 0 (n + 1) omega = 0) :
    ∃ lambda : F.EffectiveTotal 0 (n + 1), ∃ tau : (F.effectiveCover K).GenTotal 0 n,
      F.effectiveLogarithmic 0 (n + 1) lambda ∧
      F.effectiveDifferential 0 (n + 1) lambda = 0 ∧
      (p : K) ^ poleExponent p (n + 1) m •
        (F.effectiveCover K).genHead 0 (n + 1) (fun I => (F.effectiveCover K).toGen I.val (n + 1) (omega I)) =
        F.effectiveToGeneric K 0 (n + 1) lambda + (F.effectiveCover K).genDifferential 0 n tau := by
  classical
  let C := F.effectiveCover K
  have hC := F.effectiveCover_isAdapted K (IsFractionRing.injective R K)
  obtain ⟨rho, tau, hrlog, hrclosed, hreq, ⟨z, hz, _hzclosed⟩, hfixed⟩ :=
    C.commonResidue_of_logChartModels hC (fun V _ => ⟨F.effectiveLogChartModel K V⟩)
      p hunit n m hm omega homega (F.effective_generic_delta_zero K omega hdelta)
      (fun I => F.effective_top_d_zero K I.val _)
  let a : R := (p : R) ^ poleExponent p (n + 1) m
  let k : K := (p : K) ^ poleExponent p (n + 1) m
  have hak : algebraMap R K a = k := by simp [a, k]
  have hscaledlog : C.TotalLogarithmic 0 (n + 1) (k • rho) := by
    have hs (q a : ℕ) (x : C.GenTotal a q) (hx : C.TotalLogarithmic a q x) :
        C.TotalLogarithmic a q (k • x) := by
      induction q generalizing a with
      | zero => exact fun I => (C.log I.val 0).smul_mem k (hx I)
      | succ q ih => exact ⟨fun I => (C.log I.val (q + 1)).smul_mem k (hx.1 I),
          ih _ _ hx.2⟩
    exact hs _ _ rho hrlog
  have hscaledclosed : C.genDifferential 0 (n + 1) (k • rho) = 0 := by
    rw [map_smul, hrclosed, smul_zero]
  obtain ⟨lambda, hllog, hlclosed, hlbounded⟩ := F.effective_closed_integral_lift K hf n
    (by simp) (k • rho) hscaledlog hscaledclosed z (by rwa [map_smul])
  have hxclosed : C.genDifferential 0 (n + 1)
      (F.effectiveToGeneric K 0 (n + 1) lambda - k • rho) = 0 := by
    rw [map_sub, ← F.effectiveToGeneric_differential K 0 (n + 1) lambda, hlclosed,
      F.effectiveToGeneric_zero K 0 (n + 1 + 1), hscaledclosed, sub_self]
  have hamb := F.effective_generic_ambient_cohomology K hf (n + 1)
    (F.effectiveToGeneric K 0 (n + 1) lambda - k • rho) hlbounded hxclosed
  change ∃! v : Set.powersetCard (Fin (n + 1)) (n + 1) →₀ K,
    ∃ beta : C.GenTotal 0 n, F.effectiveGenericBounded K (fun _ => 0) 0 n beta ∧
      F.effectiveToGeneric K 0 (n + 1) lambda - k • rho =
        C.genHead 0 (n + 1) (F.effectiveGenericInvariant K (n + 1) v) +
          C.genDifferential 0 n beta at hamb
  obtain ⟨v, ⟨beta, hbeta, heq⟩, _⟩ := hamb
  have hmiss : C.missesDivisor (Index.singleton (F.effectiveFixedPiece c)).val := by
    change ∃ b ∈ (F.effectiveInter (Index.singleton (F.effectiveFixedPiece c)).val).val,
      b.dir = none
    exact ⟨F.fixedPiece c, by simp [effectiveInter, Index.singleton, effectiveFixedPiece], rfl⟩
  have hfs : (k • rho).1 (Index.singleton (F.effectiveFixedPiece c)) =
      C.toGen (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
        ((a • omega) (Index.singleton (F.effectiveFixedPiece c))) := by
    change k • rho.1 (Index.singleton (F.effectiveFixedPiece c)) =
      C.toGen (Index.singleton (F.effectiveFixedPiece c)).val (n + 1)
        (a • omega (Index.singleton (F.effectiveFixedPiece c)))
    rw [map_smulₛₗ, hak, (hfixed (F.effectiveFixedPiece c) hmiss).2]
  obtain ⟨r, hr⟩ := F.effective_ambient_coefficient_integral K c hc lambda (fun I => a • omega I)
    (k • rho) hfs v beta hbeta (by rw [heq]; abel)
  let H := CechTotal.head R F.effectiveInt 0 (n + 1) (F.effectiveInvariant (n + 1) r)
  let lambda' := lambda - H
  have hH : F.effectiveToGeneric K 0 (n + 1) H =
      C.genHead 0 (n + 1) (F.effectiveGenericInvariant K (n + 1) v) := by
    rw [effectiveToGeneric_head]
    congr 1
    funext I
    rw [F.effectiveInvariant_toGen K, hr]
  have hlambda' : F.effectiveToGeneric K 0 (n + 1) lambda' =
      k • rho + C.genDifferential 0 n beta := by
    rw [effectiveToGeneric_sub, hH]
    change F.effectiveToGeneric K 0 (n + 1) lambda -
      C.genHead 0 (n + 1) (F.effectiveGenericInvariant K (n + 1) v) = _
    calc
      _ = (F.effectiveToGeneric K 0 (n + 1) lambda - k • rho) + k • rho -
          C.genHead 0 (n + 1) (F.effectiveGenericInvariant K (n + 1) v) := by abel
      _ = _ := by rw [heq]; abel
  have hsq : C.genDifferential 0 (n + 1) (C.genDifferential 0 n beta) = 0 :=
    CechTotal.differential_sq_apply K (fun q V => C.Gen V q) C.restrictGen C.d
      hC.restrictGen_comp hC.d_restrict hC.d_d 0 n beta
  refine ⟨lambda', k • tau - beta, ?_, ?_, ?_⟩
  · exact CechTotal.bounded_sub F.effectiveInt F.effectiveLog 0 (n + 1) lambda H hllog
      (F.effectiveInvariant_head_log (n + 1) r)
  · apply F.effectiveToGeneric_injective K 0 (n + 1 + 1)
    rw [F.effectiveToGeneric_zero K 0 (n + 1 + 1),
      F.effectiveToGeneric_differential K 0 (n + 1), hlambda', map_add,
      hscaledclosed, hsq, add_zero]
  · change k • C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (omega I)) = _
    rw [hlambda', map_sub, map_smul, hreq, smul_sub]
    abel

end Projective.ToricChart.SmoothFan
