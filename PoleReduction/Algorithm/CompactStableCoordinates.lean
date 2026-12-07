import PoleReduction.Algorithm.CompactLatticeExtraction
import PoleReduction.Arithmetic.FrobeniusProductPrecision

/-!
# Source coordinates and Frobenius on the saturated compact lattice

The selected interior columns give source representatives through the adjugate
of their minor. Its valuation bounds their common denominator. The pole-N
Laurent estimate proves stability of L, hence of S = L intersect V.
The matrix on S uses weight zero, with no scaling or extraction loss.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

namespace Projective.VerifiedAlgorithm

open Matrix Projective.Toric Projective.ToricChart Projective.FrobeniusColumn
open Projective.FrobeniusPrecision
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I
local notation "V" => compactInteriorSpace I
local notation "d" => compactRank I

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _
local instance : Module W H := Module.compHom _ (algebraMap W K)
local instance : IsScalarTower W K H :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def compactCoefficientFrobenius : K →+* K :=
  IsFractionRing.map (WittVector.frobenius_bijective C.p C.k).injective

theorem compactCoefficientFrobenius_map (z : W) :
    compactCoefficientFrobenius (algebraMap W K z) =
      algebraMap W K (WittVector.frobenius z) := by
  unfold compactCoefficientFrobenius IsFractionRing.map
  exact IsLocalization.map_eq _ _

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)
  (hint : CompactInteriorComparison I)

def compactCoordinates : V →ₗ[K] (Fin d -> K) :=
  (LinearMap.pi fun j => LinearMap.proj ((compactMinorIndices I hcheck hcomp hint).1 j)).comp
    ((computedToricCohomologyBasis I hcheck hcomp).equivFun.toLinearMap.comp
      (compactInteriorSpace I).subtype)

theorem compactCoordinates_synthesis (x : Fin d -> K) :
    compactCoordinates I hcheck hcomp hint (compactSynthesis I hcheck hcomp hint x) = x := by
  have hc : (computedToricCohomologyBasis I hcheck hcomp).equivFun
      (toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec x)) =
      (compactExtractionMatrix I hcheck hcomp hint).mulVec x := by
    ext i
    exact DFunLike.congr_fun (toricCoordinateClass_coordinates I hcheck hcomp _) i
  change ((computedToricCohomologyBasis I hcheck hcomp).equivFun
    (toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec x))) ∘
      (compactMinorIndices I hcheck hcomp hint).1 = x
  rw [hc]
  change ((compactExtractionMatrix I hcheck hcomp hint).submatrix
    (compactMinorIndices I hcheck hcomp hint).1 id).mulVec x = x
  rw [compactExtractionMatrix_rows, Matrix.one_mulVec]

theorem compactSynthesis_coordinates (x : V) :
    compactSynthesis I hcheck hcomp hint (compactCoordinates I hcheck hcomp hint x) = x :=
  compactExtraction_identity I hcheck hcomp hint x

def compactCoordinateEquiv : (Fin d -> K) ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (compactSynthesis I hcheck hcomp hint)
    (compactCoordinates I hcheck hcomp hint)
    (LinearMap.ext (compactSynthesis_coordinates I hcheck hcomp hint))
    (LinearMap.ext (compactCoordinates_synthesis I hcheck hcomp hint))

/-- The ordered basis consists of the columns of the saturation matrix. -/
def compactCohomologyBasis : Module.Basis (Fin d) K V :=
  (Pi.basisFun K (Fin d)).map (compactCoordinateEquiv I hcheck hcomp hint)

theorem compactCohomologyBasis_apply (j : Fin d) :
    compactCohomologyBasis I hcheck hcomp hint j =
      compactSynthesis I hcheck hcomp hint (Pi.single j 1) := by
  simp [compactCohomologyBasis, compactCoordinateEquiv, Pi.basisFun_apply]

theorem compactCoordinates_basis (i j : Fin d) :
    compactCoordinates I hcheck hcomp hint (compactCohomologyBasis I hcheck hcomp hint j) i =
      (Pi.single j (1 : K) : Fin d -> K) i := by
  rw [compactCohomologyBasis_apply, compactCoordinates_synthesis]

theorem compactSynthesis_sum (x : Fin d -> K) :
    compactSynthesis I hcheck hcomp hint x =
      ∑ j, x j • compactCohomologyBasis I hcheck hcomp hint j := by
  apply (compactCoordinateEquiv I hcheck hcomp hint).symm.injective
  change compactCoordinates I hcheck hcomp hint _ = compactCoordinates I hcheck hcomp hint _
  rw [compactCoordinates_synthesis, map_sum]
  ext i
  simp [map_smul, compactCoordinates_basis, Pi.single_apply]

/-- Source coefficients multiply the explicitly selected interior pole numerators. -/
def compactSourceCoordinates : Matrix (Fin d) (Fin d) K :=
  let D := ((compactInteriorColumns I).map (algebraMap W K)).submatrix
    (compactMinorIndices I hcheck hcomp hint).1 (compactMinorIndices I hcheck hcomp hint).2
  D.det⁻¹ • D.adjugate

def compactSourceExponent : Nat := compactMinorExponent I hcheck hcomp hint

def compactSourcePole (j : Fin d) : Nat :=
  ((compactMinorIndices I hcheck hcomp hint).2 j).1.val + 1

def compactSourceNumerator (j : Fin d) :
    supportedNumeratorSpace I W (compactSourcePole I hcheck hcomp hint j) :=
  compactInteriorNumerator I (compactSourcePole I hcheck hcomp hint j)
    ((compactMinorIndices I hcheck hcomp hint).2 j).2

theorem compactSourcePole_bound (j : Fin d) :
    1 <= compactSourcePole I hcheck hcomp hint j ∧
      compactSourcePole I hcheck hcomp hint j <= I.N := by
  have h := ((compactMinorIndices I hcheck hcomp hint).2 j).1.isLt
  dsimp [compactSourcePole]
  omega

theorem compactSourceCoordinates_spec (j : Fin d) :
    (compactCohomologyBasis I hcheck hcomp hint j).val =
      ∑ k, compactSourceCoordinates I hcheck hcomp hint k j •
        toricNumeratorClass I (compactSourcePole I hcheck hcomp hint k)
          (compactSourceNumerator I hcheck hcomp hint k).val := by
  classical
  rw [compactCohomologyBasis_apply]
  change toricCoordinateClass I
    ((compactExtractionMatrix I hcheck hcomp hint).mulVec (Pi.single j 1)) = _
  have hmul : compactExtractionMatrix I hcheck hcomp hint =
      (((compactInteriorColumns I).map (algebraMap W K)).submatrix id
        (compactMinorIndices I hcheck hcomp hint).2) *
          compactSourceCoordinates I hcheck hcomp hint := rfl
  rw [hmul, Matrix.mulVec_single_one]
  change toricCoordinateClass I
    (fun i => ∑ k, algebraMap W K
      (compactInteriorColumns I i ((compactMinorIndices I hcheck hcomp hint).2 k)) *
        compactSourceCoordinates I hcheck hcomp hint k j) = _
  have he : (fun i => ∑ k, algebraMap W K
      (compactInteriorColumns I i ((compactMinorIndices I hcheck hcomp hint).2 k)) *
        compactSourceCoordinates I hcheck hcomp hint k j) =
      ∑ k, compactSourceCoordinates I hcheck hcomp hint k j •
        (fun i => algebraMap W K
          (compactInteriorColumns I i ((compactMinorIndices I hcheck hcomp hint).2 k))) := by
    ext i
    simp [mul_comm]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  congr 1
  exact toricIntegralTerminalCoordinates_spec I _
    (compactSourcePole_bound I hcheck hcomp hint k).2 _

private theorem compactSourceDet_nonzero :
    ((compactInteriorColumns I).submatrix (compactMinorIndices I hcheck hcomp hint).1
      (compactMinorIndices I hcheck hcomp hint).2).det ≠ 0 := by
  intro hz
  exact (compactMinor_certificate I hcheck hcomp hint).1 (by rw [hz, map_zero])

private theorem compactSourceDet_clears :
    ∃ u : W, algebraMap W K u = (C.p : K) ^ compactSourceExponent I hcheck hcomp hint /
      algebraMap W K ((compactInteriorColumns I).submatrix
        (compactMinorIndices I hcheck hcomp hint).1
        (compactMinorIndices I hcheck hcomp hint).2).det := by
  let D := ((compactInteriorColumns I).submatrix
    (compactMinorIndices I hcheck hcomp hint).1 (compactMinorIndices I hcheck hcomp hint).2).det
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' D
    (compactSourceDet_nonzero I hcheck hcomp hint)
  have hm : m <= compactSourceExponent I hcheck hcomp hint := by
    by_contra h
    have hd : (C.p : W) ^ (compactMinorExponent I hcheck hcomp hint + 1) ∣ D := by
      rw [hu]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by
        change ¬m <= compactMinorExponent I hcheck hcomp hint at h
        omega)) _
    exact (compactMinor_certificate I hcheck hcomp hint).1
      (by simpa only [map_zero] using
        (truncate_eq_iff_dvd C _ D 0).mpr (by simpa using hd))
  refine ⟨(C.p : W) ^ (compactSourceExponent I hcheck hcomp hint - m) * (↑u⁻¹ : W), ?_⟩
  have hp : (C.p : K) ≠ 0 := Nat.cast_ne_zero.mpr C.prime.out.ne_zero
  change _ = (C.p : K) ^ compactSourceExponent I hcheck hcomp hint / algebraMap W K D
  rw [hu, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, map_units_inv]
  conv_rhs => rw [show compactSourceExponent I hcheck hcomp hint =
    (compactSourceExponent I hcheck hcomp hint - m) + m from (Nat.sub_add_cancel hm).symm,
    pow_add]
  field_simp

/-- The source denominator is bounded before applying the extraction map. -/
theorem compactSourceCoordinates_bound (i j : Fin d) :
    ∃ z : W, algebraMap W K z = (C.p : K) ^ compactSourceExponent I hcheck hcomp hint *
      compactSourceCoordinates I hcheck hcomp hint i j := by
  obtain ⟨u, hu⟩ := compactSourceDet_clears I hcheck hcomp hint
  let D := (compactInteriorColumns I).submatrix (compactMinorIndices I hcheck hcomp hint).1
    (compactMinorIndices I hcheck hcomp hint).2
  refine ⟨u * D.adjugate i j, ?_⟩
  rw [map_mul, hu]
  have hd := (algebraMap W K).map_det D
  have ha := congrArg (fun M : Matrix (Fin d) (Fin d) K => M i j)
    (RingHom.map_adjugate (algebraMap W K) D)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hd ha
  change _ = (C.p : K) ^ compactSourceExponent I hcheck hcomp hint *
    ((D.map (algebraMap W K)).det⁻¹ * (D.map (algebraMap W K)).adjugate i j)
  rw [← hd, ← ha, div_eq_mul_inv, mul_assoc]

theorem compactSourceCoordinates_frobenius_bound (i j : Fin d) :
    ∃ z : W, algebraMap W K z = (C.p : K) ^ compactSourceExponent I hcheck hcomp hint *
      compactCoefficientFrobenius (compactSourceCoordinates I hcheck hcomp hint i j) := by
  obtain ⟨z, hz⟩ := compactSourceCoordinates_bound I hcheck hcomp hint i j
  refine ⟨WittVector.frobenius z, ?_⟩
  rw [← compactCoefficientFrobenius_map, hz, map_mul, map_pow, map_natCast]

theorem compactCoordinates_integral_iff (x : V) :
    x ∈ compactLattice I hcheck hcomp hint ↔
      ∃ y : Fin d -> W, compactCoordinates I hcheck hcomp hint x =
        fun j => algebraMap W K (y j) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, compactCoordinates_synthesis I hcheck hcomp hint _⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change compactSynthesis I hcheck hcomp hint (fun j => algebraMap W K (y j)) = x
    rw [← hy, compactSynthesis_coordinates]

theorem compactCohomologyBasis_mem (j : Fin d) :
    compactCohomologyBasis I hcheck hcomp hint j ∈ compactLattice I hcheck hcomp hint := by
  rw [compactCoordinates_integral_iff I hcheck hcomp hint,
    compactCohomologyBasis_apply I hcheck hcomp hint j, compactCoordinates_synthesis]
  refine ⟨Pi.single j 1, ?_⟩
  ext i
  by_cases h : i = j <;> simp [h]

variable (L : LaurentInteriorFrobeniusComparison I)

include hcheck hcomp in
/-- The pole-N estimate proves stability of the entire computed open lattice. -/
theorem interiorOpenLattice_stable (x : H) (hx : x ∈ toricOpenLattice I) :
    (C.p : K)⁻¹ • L.openFrobenius x ∈ toricOpenLattice I := by
  rw [← toricSourceLattice_top I hcheck hcomp] at hx
  obtain ⟨g, rfl⟩ := hx
  have h := toricFrobenius_divisible I hcheck hcomp L.openFrobenius L.dwork
    I.dimension_pos le_rfl g
  simpa only [Nat.sub_self, powerLattice_zero, LinearMap.comp_apply,
    Submodule.subtype_apply] using h

theorem interiorLattice_stable (x : V) (hx : x ∈ compactLattice I hcheck hcomp hint) :
    interiorNormalizedPFrobenius I L x ∈ compactLattice I hcheck hcomp hint := by
  rw [compactLattice_eq_intersection] at hx ⊢
  exact interiorOpenLattice_stable I hcheck hcomp L x.val hx

theorem interiorNormalizedPFrobenius_semilinear (c : K) (x : V) :
    interiorNormalizedPFrobenius I L (c • x) =
      compactCoefficientFrobenius c • interiorNormalizedPFrobenius I L x := by
  have hw (b : W) (y : V) :
      interiorNormalizedPFrobenius I L (algebraMap W K b • y) =
        compactCoefficientFrobenius (algebraMap W K b) • interiorNormalizedPFrobenius I L y := by
    apply Subtype.ext
    change (C.p : K)⁻¹ • L.openFrobenius (b • y.val) = _
    rw [L.open_semilinear, compactCoefficientFrobenius_map]
    change (C.p : K)⁻¹ • (WittVector.frobenius b • L.openFrobenius y.val) =
      algebraMap W K (WittVector.frobenius b) • ((C.p : K)⁻¹ • L.openFrobenius y.val)
    rw [← algebraMap_smul K (WittVector.frobenius b), smul_comm]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective W c
  have hb0 : algebraMap W K b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective W K).ne (nonZeroDivisors.ne_zero hb)
  have hσb : compactCoefficientFrobenius (algebraMap W K b) ≠ 0 := by
    simpa only [map_zero] using (compactCoefficientFrobenius (C := C)).injective.ne hb0
  apply smul_right_injective _ hσb
  dsimp only
  rw [← hw, smul_smul, mul_div_cancel₀ _ hb0, hw, smul_smul, ← map_mul,
    mul_div_cancel₀ _ hb0]

/-- The normalized interior p-action in the constructed saturated basis. -/
def interiorNormalizedMatrix : Matrix (Fin d) (Fin d) K :=
  fun i j => compactCoordinates I hcheck hcomp hint
    (interiorNormalizedPFrobenius I L (compactCohomologyBasis I hcheck hcomp hint j)) i


theorem interiorNormalizedMatrix_action (x : Fin d -> K) :
    interiorNormalizedPFrobenius I L (compactSynthesis I hcheck hcomp hint x) =
      compactSynthesis I hcheck hcomp hint
        ((interiorNormalizedMatrix I hcheck hcomp hint L).mulVec
          (fun j => compactCoefficientFrobenius (x j))) := by
  apply (compactCoordinateEquiv I hcheck hcomp hint).symm.injective
  change compactCoordinates I hcheck hcomp hint _ = compactCoordinates I hcheck hcomp hint _
  rw [compactCoordinates_synthesis, compactSynthesis_sum]
  simp only [map_sum, interiorNormalizedPFrobenius_semilinear, map_smul]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    interiorNormalizedMatrix]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def compactColumnWeight (_ : Fin d) : Nat := 0

theorem interiorNormalizedMatrix_integral :
    ∃ M : Matrix (Fin d) (Fin d) W,
      M.map (algebraMap W K) = interiorNormalizedMatrix I hcheck hcomp hint L ∧
        ColumnDivisible (C.p : W) (compactColumnWeight I) M := by
  classical
  have h (j : Fin d) := (compactCoordinates_integral_iff I hcheck hcomp hint _).mp
    (interiorLattice_stable I hcheck hcomp hint L _
      (compactCohomologyBasis_mem I hcheck hcomp hint j))
  choose y hy using h
  refine ⟨fun i j => y j i, ?_, ?_⟩
  · ext i j
    exact (congrFun (hy j) i).symm
  · intro i j
    simp [compactColumnWeight]

def compactScalingExponent : Nat := 0

private theorem scaledFrobeniusProduct {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    (M : Matrix ι ι R) (p c a : Nat) :
    frobeniusProduct σ ((p : R) ^ c • M) a =
      (p : R) ^ (a * c) • frobeniusProduct σ M a := by
  induction a with
  | zero => simp [frobeniusProduct]
  | succ a ih =>
    rw [frobeniusProduct, ih]
    have hm : σ.mapMatrix ((p : R) ^ (a * c) • frobeniusProduct σ M a) =
        (p : R) ^ (a * c) • σ.mapMatrix (frobeniusProduct σ M a) := by
      ext i j
      simp [map_mul, map_pow, map_natCast]
    rw [hm, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← pow_add,
      show c + a * c = (a + 1) * c by ring]
    rfl

private theorem scaledCharpolyRev {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (r : R) (i : Nat) :
    (r • M).charpolyRev.coeff i = r ^ i * M.charpolyRev.coeff i := by
  have he : (r • M).charpolyRev = M.charpolyRev.comp (Polynomial.C r * Polynomial.X) := by
    rw [Matrix.charpolyRev, Matrix.charpolyRev, Polynomial.comp]
    change _ = (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C r * Polynomial.X)) _
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro j k
    by_cases h : j = k <;>
      simp [Matrix.map_apply, Polynomial.coe_eval₂RingHom, h,
        Polynomial.eval₂_sub, Polynomial.eval₂_mul] <;> ring
  rw [he, Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- Scaling p-Frobenius by p^c multiplies coefficient i by p^(a*c*i). -/
theorem interiorScaling_coeff (σ : K →+* K) (a c i : Nat) :
    (frobeniusProduct σ ((C.p : K) ^ c •
      interiorNormalizedMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i =
      (C.p : K) ^ (a * c * i) *
        (frobeniusProduct σ
          (interiorNormalizedMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i := by
  rw [scaledFrobeniusProduct, scaledCharpolyRev, ← pow_mul]

/-- Source denominators cost delta digits; extraction and the chosen scaling cost zero. -/
theorem interiorNormalization_loss (r : Nat) (j : Fin d) (errors : Fin d -> H)
    (herr : ∀ k, errors k ∈ powerLattice (toricOpenLattice I) C.p
      (r + compactSourceExponent I hcheck hcomp hint)) :
    compactExtraction I hcheck hcomp hint
        (∑ k, compactCoefficientFrobenius
          (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p r ∧
    compactExtractionExponent = 0 ∧ compactScalingExponent = 0 ∧
    ∀ a c i : Nat,
      (frobeniusProduct compactCoefficientFrobenius
        ((C.p : K) ^ c • interiorNormalizedMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i =
        (C.p : K) ^ (a * c * i) *
          (frobeniusProduct compactCoefficientFrobenius
            (interiorNormalizedMatrix I hcheck hcomp hint L) a).charpolyRev.coeff i := by
  classical
  have he : (∑ k, compactCoefficientFrobenius
      (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
      powerLattice (toricOpenLattice I) C.p r := by
    apply (powerLattice (toricOpenLattice I) C.p r).sum_mem
    intro k _
    obtain ⟨z, hz, he⟩ := herr k
    obtain ⟨b, hb⟩ := compactSourceCoordinates_frobenius_bound I hcheck hcomp hint k j
    refine ⟨b • z, (toricOpenLattice I).smul_mem b hz, ?_⟩
    rw [← he, ← algebraMap_smul K ((C.p : W) ^ r),
      ← algebraMap_smul K ((C.p : W) ^ (r + compactSourceExponent I hcheck hcomp hint)),
      ← algebraMap_smul K b]
    simp only [map_pow, map_natCast, smul_smul, hb, pow_add, map_mul]
    congr 1
    ring
  refine ⟨?_, rfl, rfl, interiorScaling_coeff I hcheck hcomp hint L compactCoefficientFrobenius⟩
  have h := compactExtraction_error I hcheck hcomp hint r
    (∑ k, compactCoefficientFrobenius
      (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) 0 (by simpa using he)
  simpa only [map_zero, sub_zero] using h

variable (T : ToricOutputContract I) (P : CompactPResidueComparison I T)

include hcheck hcomp in
theorem compactOpenLattice_stable (x : H) (hx : x ∈ toricOpenLattice I) :
    (C.p : K)⁻¹ • P.openFrobenius x ∈ toricOpenLattice I :=
  interiorOpenLattice_stable I hcheck hcomp (compactLaurentComparison I T P) x hx

theorem compactLattice_stable (x : V) (hx : x ∈ compactLattice I hcheck hcomp hint) :
    compactNormalizedPFrobenius I T P x ∈ compactLattice I hcheck hcomp hint :=
  interiorLattice_stable I hcheck hcomp hint (compactLaurentComparison I T P) x hx

theorem compactNormalizedPFrobenius_semilinear (c : K) (x : V) :
    compactNormalizedPFrobenius I T P (c • x) =
      compactCoefficientFrobenius c • compactNormalizedPFrobenius I T P x :=
  interiorNormalizedPFrobenius_semilinear I (compactLaurentComparison I T P) c x

def compactNormalizedMatrix : Matrix (Fin d) (Fin d) K :=
  interiorNormalizedMatrix I hcheck hcomp hint (compactLaurentComparison I T P)

theorem compactNormalizedMatrix_spec (j : Fin d) :
    compactResidueEquiv I T
      (compactSynthesis I hcheck hcomp hint
        (fun i => compactNormalizedMatrix I hcheck hcomp hint T P i j)) =
        P.primitiveFrobenius
          (compactResidueEquiv I T (compactCohomologyBasis I hcheck hcomp hint j)) := by
  change compactResidueEquiv I T
    (compactSynthesis I hcheck hcomp hint (compactCoordinates I hcheck hcomp hint _)) = _
  rw [compactSynthesis_coordinates]
  exact compactResidue_frobenius I T P _

theorem compactNormalizedMatrix_action (x : Fin d -> K) :
    compactNormalizedPFrobenius I T P (compactSynthesis I hcheck hcomp hint x) =
      compactSynthesis I hcheck hcomp hint
        ((compactNormalizedMatrix I hcheck hcomp hint T P).mulVec
          (fun j => compactCoefficientFrobenius (x j))) :=
  interiorNormalizedMatrix_action I hcheck hcomp hint (compactLaurentComparison I T P) x

theorem compactNormalizedMatrix_integral :
    ∃ M : Matrix (Fin d) (Fin d) W,
      M.map (algebraMap W K) = compactNormalizedMatrix I hcheck hcomp hint T P ∧
        ColumnDivisible (C.p : W) (compactColumnWeight I) M :=
  interiorNormalizedMatrix_integral I hcheck hcomp hint (compactLaurentComparison I T P)

theorem compactScaling_coeff (σ : K →+* K) (a c i : Nat) :
    (frobeniusProduct σ ((C.p : K) ^ c •
      compactNormalizedMatrix I hcheck hcomp hint T P) a).charpolyRev.coeff i =
      (C.p : K) ^ (a * c * i) *
        (frobeniusProduct σ
          (compactNormalizedMatrix I hcheck hcomp hint T P) a).charpolyRev.coeff i :=
  interiorScaling_coeff I hcheck hcomp hint (compactLaurentComparison I T P) σ a c i

theorem compactNormalization_loss (r : Nat) (j : Fin d) (errors : Fin d -> H)
    (herr : ∀ k, errors k ∈ powerLattice (toricOpenLattice I) C.p
      (r + compactSourceExponent I hcheck hcomp hint)) :
    compactExtraction I hcheck hcomp hint
        (∑ k, compactCoefficientFrobenius
          (compactSourceCoordinates I hcheck hcomp hint k j) • errors k) ∈
      powerLattice (compactLattice I hcheck hcomp hint) C.p r ∧
    compactExtractionExponent = 0 ∧ compactScalingExponent = 0 ∧
    ∀ a c i : Nat,
      (frobeniusProduct compactCoefficientFrobenius
        ((C.p : K) ^ c • compactNormalizedMatrix I hcheck hcomp hint T P) a).charpolyRev.coeff i =
        (C.p : K) ^ (a * c * i) *
          (frobeniusProduct compactCoefficientFrobenius
            (compactNormalizedMatrix I hcheck hcomp hint T P) a).charpolyRev.coeff i :=
  interiorNormalization_loss I hcheck hcomp hint (compactLaurentComparison I T P) r j errors herr

end Projective.VerifiedAlgorithm
