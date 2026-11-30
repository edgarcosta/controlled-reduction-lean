import PoleReduction.Toric.ToricChartGluing
import PoleReduction.DifferentialForms.CommonResidue.LogChartHom
import PoleReduction.DifferentialForms.CommonResidue.LogExteriorDerivative
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.Module

/-! # Character frames on localized toric charts

Rescaling the omitted coordinates by units gives a logarithmic coordinate basis.
A unimodular lattice change gives the character frame. Its exterior products
are closed, and their coefficient vectors commute with monomial logarithmic pullback.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart

section Frames

section Matrix

universe v
variable {σ : Type v} [Fintype σ] [DecidableEq σ]

def characterMatrix (A : Type*) [CommRing A]
    (b : Module.Basis σ ℤ (σ → ℤ)) : Matrix σ σ A :=
  fun i j => (b i j : A)

theorem characterMatrix_det_isUnit (A : Type*) [CommRing A]
    (b : Module.Basis σ ℤ (σ → ℤ)) :
    IsUnit (characterMatrix A b).det := by
  let P := (Pi.basisFun ℤ σ).toMatrix b
  let : Invertible P := (Pi.basisFun ℤ σ).invertibleToMatrix b
  have hP : IsUnit P.det := Matrix.isUnit_det_of_invertible P
  have h : characterMatrix A b = (Int.castRingHom A).mapMatrix P.transpose := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det, Matrix.det_transpose]
  exact hP.map (Int.castRingHom A)

def characterChange {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (c : Module.Basis σ A M) (b : Module.Basis σ ℤ (σ → ℤ)) : Module.Basis σ A M :=
  c.map ((characterMatrix A b).toLinearEquiv c (characterMatrix_det_isUnit A b))

theorem characterChange_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (c : Module.Basis σ A M) (b : Module.Basis σ ℤ (σ → ℤ)) (i : σ) :
    characterChange c b i = ∑ j, (b j i : A) • c j := by
  simp [characterChange, Matrix.toLinearEquiv_apply, characterMatrix]

theorem characterChange_repr {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (c : Module.Basis σ A M) (b : Module.Basis σ ℤ (σ → ℤ)) (i j : σ) :
    c.repr (characterChange c b i) j = (b j i : A) := by
  simp [characterChange_apply, Finsupp.single_apply]

omit [DecidableEq σ] in
theorem character_basis_change_sum
    (b b' : Module.Basis σ ℤ (σ → ℤ)) (j k : σ) :
    ∑ i, b i k * b.repr (b' j) i = b' j k := by
  have h := congrFun (b.sum_repr (b' j)) k
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h

end Matrix

open CommonResidue
universe u
variable {R : Type u} [CommRing R] {σ : Type u} [Fintype σ] [LinearOrder σ]

abbrev chartBoundary (J : Finset σ) (g : MvPolynomial σ R) : J → Localization.Away g :=
  fun i => algebraMap (MvPolynomial σ R) _ (X i.val)

def coordinateLog (J : Finset σ) (g : MvPolynomial σ R) (i : σ) :
    LogCotangent R (Localization.Away g) (chartBoundary J g) :=
  if h : i ∈ J then LogCotangent.dlog R _ (chartBoundary J g) ⟨i, h⟩
  else Ring.inverse (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) •
    LogCotangent.d R _ (chartBoundary J g)
      (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))

def characterLog (J : Finset σ) (g : MvPolynomial σ R)
    (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) :
    LogCotangent R (Localization.Away g) (chartBoundary J g) :=
  ∑ i, ((dotProduct u (b i) : ℤ) : Localization.Away g) • coordinateLog J g i

def coordinateLogUnits (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) :
    σ → (Localization.Away g)ˣ :=
  fun i => if h : i ∈ J then 1 else (hunit i h).unit⁻¹

omit [Fintype σ] in
theorem coordinateLogUnits_coe (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (i : σ) :
    (coordinateLogUnits J g hunit i : Localization.Away g) =
      if i ∈ J then 1 else Ring.inverse
        (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) := by
  by_cases hi : i ∈ J
  · simp [coordinateLogUnits, hi]
  · simp [coordinateLogUnits, hi, Ring.inverse_of_isUnit (hunit i hi)]

def coordinateLogBasis (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) :
    Module.Basis σ (Localization.Away g)
      (LogCotangent R (Localization.Away g) (chartBoundary J g)) :=
  (logCoordinateBasis R (Localization.Away g) (chartBoundary J g) g
    (Function.Embedding.subtype _) (fun _ => rfl)).unitsSMul (coordinateLogUnits J g hunit)

omit [Fintype σ] [LinearOrder σ] in
theorem logCoordinateBasis_complement (J : Finset σ) (g : MvPolynomial σ R)
    (i : σ) (hi : i ∉ J) :
    logCoordinateBasis R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl) i =
    LogCotangent.d R _ (chartBoundary J g)
      (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) := by
  have he : i ∉ Set.range (Function.Embedding.subtype (fun i => i ∈ J)) := by
    simpa using hi
  calc
    _ = LogCotangent.ofKaehler R (Localization.Away g) (chartBoundary J g)
        (DifferentialForms.localizedCoordinateBasis R (Localization.Away g) g i) :=
      logBasis_complement (chartBoundary J g)
        (DifferentialForms.localizedCoordinateBasis R (Localization.Away g) g)
        (Function.Embedding.subtype _) _
        (DifferentialForms.localizedCoordinateBasis_apply R (Localization.Away g) g)
        (fun _ => rfl) i he
    _ = _ := by rw [DifferentialForms.localizedCoordinateBasis_apply]; rfl

omit [Fintype σ] in
theorem coordinateLogBasis_eq_smul (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (i : σ) :
    coordinateLogBasis J g hunit i =
      (if i ∈ J then 1 else Ring.inverse
        (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) •
      logCoordinateBasis R (Localization.Away g) (chartBoundary J g) g
        (Function.Embedding.subtype _) (fun _ => rfl) i := by
  rw [coordinateLogBasis, Module.Basis.unitsSMul_apply, Units.smul_def, coordinateLogUnits_coe]

omit [Fintype σ] in
theorem coordinateLogBasis_apply (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (i : σ) : coordinateLogBasis J g hunit i = coordinateLog J g i := by
  rw [coordinateLogBasis_eq_smul]
  by_cases hi : i ∈ J
  · simp only [hi, ite_eq_left, one_smul, coordinateLog, dite_eq_left]
    exact logCoordinateBasis_boundary R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl) ⟨i, hi⟩
  · rw [ite_eq_right hi, coordinateLog, dite_eq_right hi, logCoordinateBasis_complement J g i hi]

/-- All omitted boundary coordinates are units on a toric chart refinement. -/
def characterBasis (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) :
    Module.Basis σ (Localization.Away g)
      (LogCotangent R (Localization.Away g) (chartBoundary J g)) := by
  exact characterChange (coordinateLogBasis J g hunit) b

theorem characterBasis_apply (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (i : σ) :
    characterBasis J g hunit b i = characterLog J g b (Pi.single i 1) := by
  simp only [characterBasis, characterChange_apply, coordinateLogBasis_apply, characterLog,
    single_dotProduct, one_mul]

theorem characterBasis_eq_sum (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (i : σ) :
    characterBasis J g hunit b i = ∑ j, (b j i : Localization.Away g) •
      coordinateLogBasis J g hunit j :=
  characterChange_apply _ _ _

theorem characterBasis_repr (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (i j : σ) :
    (coordinateLogBasis J g hunit).repr (characterBasis J g hunit b i) j =
      (b j i : Localization.Away g) :=
  characterChange_repr _ _ _ _

def characterFormsEquiv (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : ℕ) :
    LogForms R (Localization.Away g) (chartBoundary J g) q ≃ₗ[Localization.Away g]
      (Set.powersetCard σ q →₀ Localization.Away g) :=
  (characterBasis J g hunit b).exteriorPower q |>.repr

end Frames

section Closedness

private theorem linearMap_derivation_prod_zero
    {R A M N ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M]
    [AddCommGroup N] [Module A N]
    (δ : Derivation R A M) (L : M →ₗ[A] N) (s : Finset ι) (a : ι → A)
    (ha : ∀ i ∈ s, L (δ (a i)) = 0) : L (δ (∏ i ∈ s, a i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, δ.leibniz, map_add, map_smul, map_smul,
        ha i (Finset.mem_insert_self _ _), ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))]
      simp

private theorem linearMap_zero_of_integer_coordinates
    {R A M N ι : Type*} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module A M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι]
    (b : Module.Basis ι A M) (L : M →ₗ[R] N)
    (hb : ∀ i, L (b i) = 0) (w : M)
    (hw : ∀ i, ∃ n : ℤ, b.repr w i = (n : A)) : L w = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [← b.sum_repr w, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨n, hn⟩ := hw i
  rw [hn, Int.cast_smul_eq_zsmul, map_zsmul, hb, zsmul_zero]

private theorem exterior_integer_coordinates
    {A M ι κ : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [LinearOrder ι] [LinearOrder κ]
    (b : Module.Basis ι A M) (c : Module.Basis κ A M)
    (a : κ → ι → ℤ) (ha : ∀ i j, b.repr (c i) j = (a i j : A))
    (q : ℕ) (s : Set.powersetCard κ q) (t : Set.powersetCard ι q) :
    ∃ n : ℤ, (b.exteriorPower q).repr (c.exteriorPower q s) t = (n : A) := by
  classical
  let vs := Set.powersetCard.ofFinEmbEquiv.symm s
  let vt := Set.powersetCard.ofFinEmbEquiv.symm t
  refine ⟨(Matrix.of (fun i j : Fin q => a (vs i) (vt j))).det, ?_⟩
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Function.comp_apply, Module.Basis.coord_apply, ha]
  exact ((Int.castRingHom A).map_det (Matrix.of (fun i j : Fin q => a (vs i) (vt j)))).symm

private theorem rescaled_exterior_closed
    {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [LinearOrder ι]
    (b c : Module.Basis ι A M) (r : ι → A)
    (hc : ∀ i, c i = r i • b i)
    (δ : Derivation R A M) (hr : ∀ i, ∃ a : A, δ (r i) = a • b i)
    (q : ℕ)
    (D : (⋀[A]^q M) →ₗ[R] (⋀[A]^(q + 1) M))
    (W : M →ₗ[A] (⋀[A]^q M) →ₗ[A] (⋀[A]^(q + 1) M))
    (hD : ∀ a s, D (a • b.exteriorPower q s) = W (δ a) (b.exteriorPower q s))
    (hW : ∀ v w, W v (exteriorPower.ιMulti A q w) =
      exteriorPower.ιMulti A (q + 1) (Fin.cons v w))
    (s : Set.powersetCard ι q) : D (c.exteriorPower q s) = 0 := by
  classical
  let v := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs : c.exteriorPower q s =
      (∏ j : Fin q, r (v j)) • b.exteriorPower q s := by
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
    change exteriorPower.ιMulti A q (fun j => c (v j)) =
      (∏ j : Fin q, r (v j)) • exteriorPower.ιMulti A q (fun j => b (v j))
    simp_rw [hc]
    exact (exteriorPower.ιMulti A q).map_smul_univ _ _
  rw [hs, hD]
  apply linearMap_derivation_prod_zero δ (W.flip (b.exteriorPower q s))
  intro j hj
  obtain ⟨a, ha⟩ := hr (v j)
  rw [ha, map_smul]
  have hz : W (b (v j)) (b.exteriorPower q s) = 0 := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hW]
    apply (exteriorPower.ιMulti A (q + 1)).map_eq_zero_of_eq
      (i := 0) (j := j.succ)
    · simp [v]
    · exact (Fin.succ_ne_zero j).symm
  change a • W (b (v j)) (b.exteriorPower q s) = 0
  rw [hz, smul_zero]

open CommonResidue
open MvPolynomial
universe u
variable {R : Type u} [CommRing R] {σ : Type u} [Fintype σ] [LinearOrder σ]

theorem coordinateLogBasis_exterior_closed (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (q : ℕ) (s : Set.powersetCard σ q) :
    logExteriorDerivative R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl) q
        ((coordinateLogBasis J g hunit).exteriorPower q s) = 0 := by
  apply rescaled_exterior_closed
    (logCoordinateBasis R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl))
    (coordinateLogBasis J g hunit)
    (fun i => if i ∈ J then 1 else Ring.inverse
      (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (coordinateLogBasis_eq_smul J g hunit)
    (LogCotangent.d R (Localization.Away g) (chartBoundary J g))
    ?_ q _ (logWedgeLeft R (Localization.Away g) (chartBoundary J g) q)
    (logExteriorDerivative_smul_basis R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl) q)
    (logWedgeLeft_ιMulti R (Localization.Away g) (chartBoundary J g) q) s
  intro i
  by_cases hi : i ∈ J
  · refine ⟨0, ?_⟩
    simp [hi]
  · refine ⟨-(Ring.inverse
      (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) ^ 2, ?_⟩
    rw [ite_eq_right hi, logCoordinateBasis_complement J g i hi]
    exact (LogCotangent.d R (Localization.Away g) (chartBoundary J g)).leibniz_of_mul_eq_one
      (Ring.inverse_mul_cancel _ (hunit i hi))

theorem character_exterior_closed (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (b : Module.Basis σ ℤ (σ → ℤ)) (q : ℕ) (s : Set.powersetCard σ q) :
    logExteriorDerivative R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl) q
        ((characterBasis J g hunit b).exteriorPower q s) = 0 := by
  apply linearMap_zero_of_integer_coordinates
    ((coordinateLogBasis J g hunit).exteriorPower q) _
    (coordinateLogBasis_exterior_closed J g hunit q)
  exact exterior_integer_coordinates (coordinateLogBasis J g hunit)
    (characterBasis J g hunit b) (fun i j => b j i)
    (characterBasis_repr J g hunit b) q s

end Closedness

section Naturality

section DerivationHelpers
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

omit [IsScalarTower R A M] in
theorem derivation_pow_of_log (D : Derivation R A M) (a : A) (v : M)
    (h : D a = a • v) (n : ℕ) :
    D (a ^ n) = a ^ n • ((n : A) • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih, h]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, smul_add, smul_smul]
    module

omit [IsScalarTower R A M] in
theorem derivation_inverse_of_log (D : Derivation R A M) (a : A) (v : M)
    (h : D a = a • v) (ha : IsUnit a) :
    D (Ring.inverse a) = Ring.inverse a • (-v) := by
  calc
    D (Ring.inverse a) = -(Ring.inverse a ^ 2 • (a • v)) := by
      rw [D.leibniz_of_mul_eq_one (Ring.inverse_mul_cancel a ha), h, neg_smul]
    _ = -(Ring.inverse a • v) := by
      rw [smul_smul, pow_two, mul_assoc, Ring.inverse_mul_cancel a ha, mul_one]
    _ = Ring.inverse a • (-v) := (smul_neg _ _).symm

omit [IsScalarTower R A M] in
theorem derivation_intPower_of_log (D : Derivation R A M) (a : A) (v : M)
    (h : D a = a • v) (n : ℤ) (ha : n < 0 → IsUnit a) :
    D (if 0 ≤ n then a ^ n.toNat else Ring.inverse a ^ n.natAbs) =
      (if 0 ≤ n then a ^ n.toNat else Ring.inverse a ^ n.natAbs) • ((n : A) • v) := by
  split_ifs with hn
  · rw [derivation_pow_of_log D a v h]
    have hc : (n.toNat : A) = (n : A) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : A))
        (Int.toNat_of_nonneg hn)
    rw [hc]
  · rw [derivation_pow_of_log D (Ring.inverse a) (-v)
      (derivation_inverse_of_log D a v h (ha (lt_of_not_ge hn)))]
    have hc : -(n.natAbs : A) = (n : A) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : A))
          (Int.eq_neg_natAbs_of_nonpos (le_of_lt (lt_of_not_ge hn))).symm
    rw [smul_neg, ← neg_smul, hc]

omit [IsScalarTower R A M] in
theorem derivation_prod_of_log {ι : Type*} (D : Derivation R A M)
    (s : Finset ι) (a : ι → A) (v : ι → M) (h : ∀ i, D (a i) = a i • v i) :
    D (∏ i ∈ s, a i) = (∏ i ∈ s, a i) • ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, h i, ih]
    simp only [smul_add, smul_smul]
    rw [mul_comm (∏ j ∈ s, a j) (a i), add_comm]

omit [IsScalarTower R A M] in
theorem derivation_laurent_product {ι : Type*} [Fintype ι]
    (D : Derivation R A M) (x : ι → A) (v : ι → M) (e : ι → ℤ)
    (h : ∀ i, D (x i) = x i • v i) (hu : ∀ i, e i < 0 → IsUnit (x i)) :
    D (∏ i, if 0 ≤ e i then x i ^ (e i).toNat else
      Ring.inverse (x i) ^ (e i).natAbs) =
      (∏ i, if 0 ≤ e i then x i ^ (e i).toNat else
        Ring.inverse (x i) ^ (e i).natAbs) • ∑ i, (e i : A) • v i := by
  exact derivation_prod_of_log D Finset.univ _ _
    (fun i => derivation_intPower_of_log D (x i) (v i) (h i) (e i) (hu i))

end DerivationHelpers

section RegularityHelpers
variable {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem basis_isSMulRegular (b : Module.Basis ι A M) {a : A}
    (ha : IsRegular a) : IsSMulRegular M a := by
  intro x y h
  apply b.repr.injective
  ext i
  apply ha.1
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using
    congrArg (fun m => b.repr m i) h

end RegularityHelpers

theorem localized_X_isRegular {R σ : Type*} [CommRing R]
    (g : MvPolynomial σ R) (i : σ) :
    IsRegular (algebraMap (MvPolynomial σ R) (Localization.Away g) (MvPolynomial.X i)) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g)
    (Localization.Away g)
    (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors

open CommonResidue
open MvPolynomial

universe u
variable {R : Type u} [CommRing R] {σ : Type u} [Fintype σ] [LinearOrder σ]

omit [Fintype σ] in
theorem coordinateLog_relation (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (i : σ) :
    algebraMap (MvPolynomial σ R) (Localization.Away g) (X i) • coordinateLog J g i =
      LogCotangent.d R _ (chartBoundary J g)
        (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) := by
  unfold coordinateLog
  split_ifs with hi
  · exact LogCotangent.relation R _ (chartBoundary J g) ⟨i, hi⟩
  · rw [smul_smul, Ring.mul_inverse_cancel _ (hunit i hi), one_smul]

omit [Fintype σ] [LinearOrder σ] in
theorem chartBoundary_isSMulRegular (J : Finset σ) (g : MvPolynomial σ R) (i : J) :
    IsSMulRegular (LogCotangent R (Localization.Away g) (chartBoundary J g))
      (chartBoundary J g i) :=
  basis_isSMulRegular
    (logCoordinateBasis R (Localization.Away g) (chartBoundary J g) g
      (Function.Embedding.subtype _) (fun _ => rfl)) (localized_X_isRegular g i.val)

omit [Fintype σ] [LinearOrder σ] in
theorem boundaryMultiple_isSMulRegular (J : Finset σ) (g : MvPolynomial σ R)
    (z : Localization.Away g) (hz : IsBoundaryMultiple (chartBoundary J g) z) :
    IsSMulRegular (LogCotangent R (Localization.Away g) (chartBoundary J g)) z := by
  rcases hz with hz | ⟨i, v, rfl⟩
  · exact hz.isSMulRegular _
  · exact (v.isSMulRegular _).mul (chartBoundary_isSMulRegular J g i)

theorem d_laurentMonomial (J : Finset σ) (g : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (e : σ → ℤ)
    (hneg : ∀ i, e i < 0 → IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) :
    LogCotangent.d R _ (chartBoundary J g)
      (laurentMonomial (fun i => algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) e) =
    laurentMonomial (fun i => algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) e •
      ∑ i, (e i : Localization.Away g) • coordinateLog J g i := by
  exact derivation_laurent_product (LogCotangent.d R _ (chartBoundary J g)) _ _ e
    (fun i => (coordinateLog_relation J g hunit i).symm) hneg

theorem coordinateLog_naturality (J J' : Finset σ) (g g' : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (hunit' : ∀ i ∉ J', IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X i)))
    (b b' : Module.Basis σ ℤ (σ → ℤ))
    (φ : Localization.Away g →ₐ[R] Localization.Away g')
    (hboundary : ∀ i : J, IsBoundaryMultiple (chartBoundary J' g') (φ (chartBoundary J g i)))
    (hcoord : ∀ i, φ (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) =
      laurentMonomial (fun j => algebraMap (MvPolynomial σ R) (Localization.Away g') (X j))
        (fun j => b.repr (b' j) i))
    (hneg : ∀ i j, b.repr (b' j) i < 0 →
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X j)))
    (L : LogCotangent R (Localization.Away g) (chartBoundary J g) →ₛₗ[φ.toRingHom]
      LogCotangent R (Localization.Away g') (chartBoundary J' g'))
    (hd : ∀ a, L (LogCotangent.d R _ (chartBoundary J g) a) =
      LogCotangent.d R _ (chartBoundary J' g') (φ a)) (i : σ) :
    L (coordinateLog J g i) =
      ∑ j, (b.repr (b' j) i : Localization.Away g') • coordinateLog J' g' j := by
  have hreg : IsSMulRegular
      (LogCotangent R (Localization.Away g') (chartBoundary J' g'))
      (φ (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i))) := by
    by_cases hi : i ∈ J
    · exact boundaryMultiple_isSMulRegular J' g' _ (hboundary ⟨i, hi⟩)
    · exact ((hunit i hi).map φ.toRingHom).isSMulRegular _
  apply hreg
  dsimp only
  rw [← show L (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i) •
      coordinateLog J g i) =
      φ (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) •
        L (coordinateLog J g i) from L.map_smulₛₗ _ _,
    coordinateLog_relation J g hunit i, hd, hcoord]
  exact d_laurentMonomial J' g' hunit' _ (hneg i)

theorem characterBasis_naturality (J J' : Finset σ) (g g' : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (hunit' : ∀ i ∉ J', IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X i)))
    (b b' : Module.Basis σ ℤ (σ → ℤ))
    (φ : Localization.Away g →ₐ[R] Localization.Away g')
    (hboundary : ∀ i : J, IsBoundaryMultiple (chartBoundary J' g') (φ (chartBoundary J g i)))
    (hcoord : ∀ i, φ (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) =
      laurentMonomial (fun j => algebraMap (MvPolynomial σ R) (Localization.Away g') (X j))
        (fun j => b.repr (b' j) i))
    (hneg : ∀ i j, b.repr (b' j) i < 0 →
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X j)))
    (L : LogCotangent R (Localization.Away g) (chartBoundary J g) →ₛₗ[φ.toRingHom]
      LogCotangent R (Localization.Away g') (chartBoundary J' g'))
    (hd : ∀ a, L (LogCotangent.d R _ (chartBoundary J g) a) =
      LogCotangent.d R _ (chartBoundary J' g') (φ a)) (i : σ) :
    L (characterBasis J g hunit b i) = characterBasis J' g' hunit' b' i := by
  simp only [characterBasis_eq_sum, coordinateLogBasis_apply, map_sum, L.map_smulₛₗ,
    map_intCast, coordinateLog_naturality J J' g g' hunit hunit' b b' φ
      hboundary hcoord hneg L hd, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  ext j
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg (fun z : ℤ => (z : Localization.Away g'))
    (character_basis_change_sum b b' j i)
  simpa only [Int.cast_sum, Int.cast_mul] using h

end Naturality

section Coefficients

theorem basis_repr_transport {ι A B M N : Type*}
    [Finite ι] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (φ : A →+* B) (c : Module.Basis ι A M) (c' : Module.Basis ι B N)
    (P : M →+ N)
    (hsmul : ∀ (a : A) (w : M), P (a • w) = φ a • P w)
    (hbasis : ∀ i, P (c i) = c' i) (w : M) :
    c'.repr (P w) = Finsupp.mapRange φ (map_zero φ) (c.repr w) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hw : P w = ∑ i, φ (c.repr w i) • c' i := by
    calc
      P w = P (∑ i, c.repr w i • c i) := congrArg P (c.sum_repr w).symm
      _ = _ := by simp only [map_sum, hsmul, hbasis]
  rw [hw]
  ext i
  simp [Finsupp.single_apply]

end Coefficients

section Restriction

open CommonResidue
universe u
variable {R : Type u} [CommRing R] {σ : Type u} [Fintype σ] [LinearOrder σ]

/-- Character exterior coordinates commute with the actual logarithmic pullback. -/
theorem characterFormsEquiv_pullback (J J' : Finset σ) (g g' : MvPolynomial σ R)
    (hunit : ∀ i ∉ J, IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)))
    (hunit' : ∀ i ∉ J', IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X i)))
    (b b' : Module.Basis σ ℤ (σ → ℤ))
    (φ : Localization.Away g →ₐ[R] Localization.Away g')
    (hboundary : ∀ i : J, IsBoundaryMultiple (chartBoundary J' g') (φ (chartBoundary J g i)))
    (hcoord : ∀ i, φ (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) =
      laurentMonomial (fun j => algebraMap (MvPolynomial σ R) (Localization.Away g') (X j))
        (fun j => b.repr (b' j) i))
    (hneg : ∀ i j, b.repr (b' j) i < 0 →
      IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g') (X j)))
    (q : ℕ) (w : LogForms R (Localization.Away g) (chartBoundary J g) q) :
    characterFormsEquiv J' g' hunit' b' q
      (logPullback (chartBoundary J g) (chartBoundary J' g') φ hboundary q w) =
    Finsupp.mapRange φ (map_zero φ) (characterFormsEquiv J g hunit b q w) := by
  let L : LogCotangent R (Localization.Away g) (chartBoundary J g) →ₛₗ[φ.toRingHom]
      LogCotangent R (Localization.Away g') (chartBoundary J' g') :=
    { toFun := logCotangentPullback (chartBoundary J g) (chartBoundary J' g') φ hboundary
      map_add' := (logCotangentPullback (chartBoundary J g)
        (chartBoundary J' g') φ hboundary).map_add
      map_smul' := logCotangentPullback_smul (chartBoundary J g)
        (chartBoundary J' g') φ hboundary }
  apply basis_repr_transport φ.toRingHom
    ((characterBasis J g hunit b).exteriorPower q)
    ((characterBasis J' g' hunit' b').exteriorPower q)
    (logPullback (chartBoundary J g) (chartBoundary J' g') φ hboundary q).toAddMonoidHom
  · exact logPullback_smul (chartBoundary J g) (chartBoundary J' g') φ hboundary q
  · intro s
    simp only [LinearMap.toAddMonoidHom_coe, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family]
    rw [logPullback_ιMulti]
    congr 1
    funext k
    exact characterBasis_naturality J J' g g' hunit hunit' b b' φ hboundary hcoord hneg
      L (logCotangentPullback_d (chartBoundary J g) (chartBoundary J' g') φ hboundary) _

end Restriction

end Projective.ToricChart
