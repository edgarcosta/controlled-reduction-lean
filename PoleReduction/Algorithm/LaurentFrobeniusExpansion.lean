import PoleReduction.Algorithm.FiniteCoefficientOperations
import PoleReduction.Toric.ToricSupport
import PoleReduction.DifferentialForms.DworkFrobeniusLift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.CharP.Algebra

/-!
# Laurent Frobenius numerators

Coefficient Frobenius and multiplication of exponents by `p` define the Laurent
lift. Shifting Witt coordinates and applying the inverse field Frobenius divides
its difference from the `p`-th power by `p`. The binomial identity then regroups
the retained terms, with the factor `p^N` from the logarithmic volume form.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open Projective.Toric
open scoped BigOperators Pointwise

variable (C : CoefficientInput) {N : Nat}
local notation "W" => WittVector C.p C.k
local notation "L" => AddMonoidAlgebra W (Fin N -> Int)

/-- Apply Witt Frobenius to coefficients and multiply every Laurent exponent by `p`. -/
def laurentFrobeniusLift : L →+* L :=
  (AddMonoidAlgebra.mapDomainRingHom W (nsmulAddMonoidHom C.p)).comp
    (AddMonoidAlgebra.mapRingHom _ WittVector.frobenius)

@[simp] theorem laurentFrobeniusLift_single (v : Fin N -> Int) (c : W) :
    laurentFrobeniusLift C (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single (C.p • v) (WittVector.frobenius c) := by
  simp [laurentFrobeniusLift, AddMonoidAlgebra.mapDomainRingHom]

private theorem residue_laurentFrobeniusLift (f : L) :
    AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff (laurentFrobeniusLift C f) =
      (AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff f) ^ C.p := by
  let : CharP (AddMonoidAlgebra C.k (Fin N -> Int)) C.p :=
    charP_of_injective_algebraMap (algebraMap C.k _).injective C.p
  let rho := AddMonoidAlgebra.mapRingHom (Fin N -> Int)
    (WittVector.constantCoeff : W →+* C.k)
  have he : rho.comp (laurentFrobeniusLift C) =
      (frobenius (AddMonoidAlgebra C.k (Fin N -> Int)) C.p).comp rho := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp [rho, WittVector.constantCoeff_apply, WittVector.coeff_frobenius_charP,
        AddMonoidAlgebra.single_pow, frobenius_def]
    · intro v
      simp [rho, AddMonoidAlgebra.single_pow, frobenius_def]
  exact DFunLike.congr_fun he f

private def divideWittPrime (x : W) : W :=
  WittVector.mk C.p (fun i => x.coeff (i + 1) ^ (C.p ^ (C.a - 1)))

private theorem divideWittPrime_zero : divideWittPrime C 0 = 0 := by
  ext i
  simp [divideWittPrime, zero_pow (pow_ne_zero _ C.prime.out.ne_zero)]

private theorem multiply_divideWittPrime (x : W) (hx : x.coeff 0 = 0) :
    (C.p : W) * divideWittPrime C x = x := by
  have hcard : Fintype.card C.k = C.p ^ C.a := by
    rw [← Nat.card_eq_fintype_card, C.card]
  ext i
  cases i with
  | zero =>
      rw [mul_comm, WittVector.mul_charP_coeff_zero, hx]
  | succ i =>
      rw [mul_comm, WittVector.mul_charP_coeff_succ]
      change (x.coeff (i + 1) ^ (C.p ^ (C.a - 1))) ^ C.p = _
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel C.degree_pos,
        ← hcard, FiniteField.pow_card]

/-- Divide each Laurent coefficient by `p` using the explicit shifted Witt coordinates. -/
def laurentFrobeniusCorrection (f : L) : L :=
  AddMonoidAlgebra.ofCoeff ((laurentFrobeniusLift C f - f ^ C.p).coeff.mapRange
    (divideWittPrime C) (divideWittPrime_zero C))

theorem laurentFrobeniusCorrection_coeff (f : L) (v : Fin N -> Int) (i : Nat) :
    ((laurentFrobeniusCorrection C f).coeff v).coeff i =
      (((laurentFrobeniusLift C f - f ^ C.p).coeff v).coeff (i + 1)) ^
        (C.p ^ (C.a - 1)) := rfl

theorem laurentFrobeniusCorrection_mul (f : L) :
    (C.p : W) • laurentFrobeniusCorrection C f = laurentFrobeniusLift C f - f ^ C.p := by
  have hres : AddMonoidAlgebra.mapRingHom _ WittVector.constantCoeff
      (laurentFrobeniusLift C f - f ^ C.p) = 0 := by
    rw [map_sub, map_pow, residue_laurentFrobeniusLift, sub_self]
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro v
  change (C.p : W) * divideWittPrime C ((laurentFrobeniusLift C f - f ^ C.p).coeff v) = _
  apply multiply_divideWittPrime
  have h := congrArg (fun g => g.coeff v) hres
  simpa only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
    Finsupp.mapRange_apply, Finsupp.zero_apply, WittVector.constantCoeff_apply] using h

theorem laurentFrobeniusLift_supported {Delta : Set (Fin N -> Real)} {m : Nat}
    {g : L} (hg : SupportedIn Delta m g) :
    SupportedIn Delta (C.p * m) (laurentFrobeniusLift C g) := by
  classical
  intro v hv
  change Membership.mem (Finsupp.mapDomain (nsmulAddMonoidHom C.p)
    (AddMonoidAlgebra.mapRingHom _ WittVector.frobenius g).coeff).support v at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  have hu' : Membership.mem g.coeff.support u :=
    Finsupp.support_mapRange (hf := map_zero WittVector.frobenius) hu
  have he : exponentPoint (C.p • u) = (C.p : Real) • exponentPoint u := by
    ext i
    simp [exponentPoint]
  change Membership.mem (((C.p * m : Nat) : Real) • Delta) (exponentPoint (C.p • u))
  rw [he, Nat.cast_mul, mul_smul]
  exact Set.smul_mem_smul_set (hg u hu')

private theorem supportedIn_sub {Delta : Set (Fin N -> Real)} {m : Nat}
    {f g : L} (hf : SupportedIn Delta m f) (hg : SupportedIn Delta m g) :
    SupportedIn Delta m (f - g) := by
  classical
  intro v hv
  rcases Finset.mem_union.mp (Finsupp.support_sub (by
    simpa only [AddMonoidAlgebra.coeff_sub] using hv)) with h | h
  · exact hf v h
  · exact hg v h

/-- The correction is integral and has support in `p * Delta`. -/
theorem laurentFrobeniusCorrection_spec {Delta : Set (Fin N -> Real)}
    (hDelta : Convex Real Delta) (f : L) (hf : SupportedIn Delta 1 f) :
    (C.p : W) • laurentFrobeniusCorrection C f = laurentFrobeniusLift C f - f ^ C.p ∧
      SupportedIn Delta C.p (laurentFrobeniusCorrection C f) := by
  refine ⟨laurentFrobeniusCorrection_mul C f, ?_⟩
  have hpow : SupportedIn Delta C.p (f ^ C.p) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero C.prime.out.ne_zero
    simpa only [hr, pow_succ, Nat.succ_eq_add_one] using
      (supportedIn_pow_mul hDelta hf hf r)
  have hlift : SupportedIn Delta C.p (laurentFrobeniusLift C f) := by
    simpa only [Nat.mul_one] using laurentFrobeniusLift_supported C hf
  intro v hv
  exact supportedIn_sub C hlift hpow v
    (Finsupp.support_mapRange (hf := divideWittPrime_zero C) hv)

/-- The retained numerator, including `p^N` for the logarithmic volume. -/
def laurentFrobeniusTermNumerator (m : Nat) (f g : L) (i : Nat) : L :=
  ((C.p : W) ^ N * (DworkLift.negBinom m i : W)) •
    (laurentFrobeniusLift C g * (laurentFrobeniusLift C f - f ^ C.p) ^ i)

/-- The sparse numerator after regrouping the retained terms. -/
def laurentFrobeniusSparseNumerator (m cutoff : Nat) (f g : L) (j : Nat) : L :=
  ((C.p : W) ^ N * (DworkLift.lemma110Coeff m cutoff j : W)) •
    (laurentFrobeniusLift C g * laurentFrobeniusLift C f ^ j)

theorem lifted_product_supported {Delta : Set (Fin N -> Real)}
    (hDelta : Convex Real Delta) {m : Nat} {g h : L}
    (hg : SupportedIn Delta m g) (hh : SupportedIn Delta C.p h) (i : Nat) :
    SupportedIn Delta (C.p * (m + i)) (laurentFrobeniusLift C g * h ^ i) := by
  induction i with
  | zero => simpa using laurentFrobeniusLift_supported C hg
  | succ i ih =>
      have hs := supportedIn_mul hDelta ih hh
      simpa only [pow_succ, ← mul_assoc, Nat.mul_add, Nat.mul_succ, Nat.add_succ] using hs

theorem laurentFrobeniusTermNumerator_supported {Delta : Set (Fin N -> Real)}
    (hDelta : Convex Real Delta) {m : Nat} {f g : L}
    (hf : SupportedIn Delta 1 f) (hg : SupportedIn Delta m g) (i : Nat) :
    SupportedIn Delta (C.p * (m + i)) (laurentFrobeniusTermNumerator C m f g i) := by
  rw [laurentFrobeniusTermNumerator, ← laurentFrobeniusCorrection_mul C f]
  apply supportedIn_smul
  apply lifted_product_supported C hDelta hg
  exact supportedIn_smul (laurentFrobeniusCorrection_spec C hDelta f hf).2 _

theorem laurentFrobeniusSparseNumerator_supported {Delta : Set (Fin N -> Real)}
    (hDelta : Convex Real Delta) {m cutoff : Nat} {f g : L}
    (hf : SupportedIn Delta 1 f) (hg : SupportedIn Delta m g) (j : Nat) :
    SupportedIn Delta (C.p * (m + j)) (laurentFrobeniusSparseNumerator C m cutoff f g j) := by
  apply supportedIn_smul
  apply lifted_product_supported C hDelta hg
  simpa only [Nat.mul_one] using laurentFrobeniusLift_supported C hf

theorem laurentFrobeniusTermNumerator_divisible (m : Nat) (f g : L) (i : Nat) :
    laurentFrobeniusTermNumerator C m f g i = (C.p : W) ^ (N + i) •
      ((DworkLift.negBinom m i : W) •
        (laurentFrobeniusLift C g * laurentFrobeniusCorrection C f ^ i)) := by
  rw [laurentFrobeniusTermNumerator, ← laurentFrobeniusCorrection_mul C f,
    smul_pow, mul_smul_comm, smul_smul, smul_smul, pow_add]
  congr 1
  ring

/-- Regroup the retained Laurent terms after clearing `f^(p*(m+cutoff-1))`. -/
theorem laurentFrobenius_regroup (m cutoff : Nat) (f g : L) :
    (Finset.range cutoff).sum (fun i => laurentFrobeniusTermNumerator C m f g i *
      (f ^ C.p) ^ (cutoff - 1 - i)) =
    (Finset.range cutoff).sum (fun j => laurentFrobeniusSparseNumerator C m cutoff f g j *
      (f ^ C.p) ^ (cutoff - 1 - j)) := by
  have he := DworkLift.regroup (laurentFrobeniusLift C f) (f ^ C.p)
    (fun i => algebraMap W L (DworkLift.negBinom m i : W)) cutoff
  have hc (j : Nat) :
      (Finset.Ico j cutoff).sum (fun i => (-1 : L) ^ (i + j) *
        algebraMap W L (DworkLift.negBinom m i : W) * (i.choose j : L)) =
      algebraMap W L (DworkLift.lemma110Coeff m cutoff j : W) := by
    simp only [DworkLift.lemma110Coeff, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, map_sum, map_mul, map_pow,
      map_neg, map_one, map_natCast, map_intCast]
  simp_rw [hc] at he
  have he' := congrArg (fun q => algebraMap W L ((C.p : W) ^ N) *
    laurentFrobeniusLift C g * q) he
  simpa only [Finset.mul_sum, laurentFrobeniusTermNumerator,
    laurentFrobeniusSparseNumerator, Algebra.smul_def, map_mul, mul_assoc, mul_left_comm,
    mul_comm] using he'

end Projective.VerifiedAlgorithm
