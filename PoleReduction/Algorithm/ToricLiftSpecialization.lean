import PoleReduction.Algorithm.ToricInput
import PoleReduction.Projective.WittCharacteristicZero
import PoleReduction.Toric.WeightedSpecialization
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Nondegeneracy of the Laurent lift

A singular torus point lies in a finite extension of the Witt fraction field.
Rescaling its coordinates by a uniformizer gives a singular point of a
special-fiber face, contradicting the input's face nondegeneracy.
-/

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart

private theorem finite_weight_minimum {J : Type*} (s : Finset J) (w : J -> Int) :
    exists h : Int, (forall j, Membership.mem s j -> h <= w j) /\
      (forall j, Membership.mem s j ->
        (w j = h <-> forall k, Membership.mem s k -> w j <= w k)) := by
  classical
  by_cases hs : s.Nonempty
  next =>
    obtain hmin := Finset.exists_min_image s w hs
    let j := hmin.choose
    have hj := hmin.choose_spec.1
    have hleast := hmin.choose_spec.2
    refine Exists.intro (w j) (And.intro hleast ?_)
    intro k hk
    constructor
    next => intro heq l hl; rw [heq]; exact hleast l hl
    next => intro h; exact le_antisymm (h j hj) (hleast k hk)
  next =>
    have hempty : s = Finset.empty := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    refine Exists.intro 0 (And.intro ?_ ?_)
    all_goals intro j hj; exact False.elim (Finset.notMem_empty j hj)

private theorem toricLift_nondegenerate_finite {C : CoefficientInput} (I : ToricInput C)
    (L : Type) [Field L] [Algebra (WittVector C.p C.k) L]
    [Algebra (FractionRing (WittVector C.p C.k)) L]
    [IsScalarTower (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)) L]
    [FiniteDimensional (FractionRing (WittVector C.p C.k)) L] :
    FaceNondegenerateOver (toricLift I) L := by
  classical
  let R := WittVector C.p C.k
  let K := FractionRing R
  let : CharZero R := Projective.wittVector_charZero (p := C.p) (k := C.k)
  let B := integralClosure R L
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr fun x y h =>
    hRL (by simp only [IsScalarTower.algebraMap_apply R B L, h])
  obtain hqdata := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := B) (IsLocalRing.maximalIdeal R)
  let q := hqdata.choose
  let : q.IsMaximal := hqdata.choose_spec.1
  let : q.LiesOver (IsLocalRing.maximalIdeal R) := hqdata.choose_spec.2
  have hqne : Not (q = Bot.bot) := by
    intro hzero
    have hpR : Membership.mem (IsLocalRing.maximalIdeal R) (C.p : R) :=
      (WittVector.irreducible C.p (k := C.k)).not_isUnit
    have hpB := (q.mem_of_liesOver (IsLocalRing.maximalIdeal R) (C.p : R)).mp hpR
    rw [hzero, Ideal.mem_bot] at hpB
    have hpL : algebraMap R L (C.p : R) = 0 := by
      rw [IsScalarTower.algebraMap_apply R B L]
      simp only [hpB, map_zero]
    exact (WittVector.irreducible C.p (k := C.k)).ne_zero
      (hRL (hpL.trans (map_zero _).symm))
  let A := Localization.AtPrime q
  let : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hqne A
  have hunits : forall y : q.primeCompl, IsUnit (algebraMap B L y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro hy
    have hyzero : (y : B) = 0 := IsFractionRing.injective B L (hy.trans (map_zero _).symm)
    apply y.property
    rw [hyzero]
    exact q.zero_mem
  let j : RingHom A L := IsLocalization.lift hunits
  let : Algebra A L := j.toAlgebra
  let : IsScalarTower B A L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq hunits r).symm
  let : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R B A,
      <- IsScalarTower.algebraMap_apply B A L,
      <- IsScalarTower.algebraMap_apply R B L]
  let : IsFractionRing A L := IsFractionRing.isFractionRing_of_isLocalization
    q.primeCompl A L q.primeCompl_le_nonZeroDivisors
  have hker : RingHom.ker (WittVector.constantCoeff : RingHom R C.k) <=
      RingHom.ker (algebraMap R (IsLocalRing.ResidueField A)) := by
    intro r hr
    change algebraMap R (IsLocalRing.ResidueField A) r = 0
    rw [IsScalarTower.algebraMap_apply R A (IsLocalRing.ResidueField A)]
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [IsScalarTower.algebraMap_apply R B A]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr
    apply (q.mem_of_liesOver (IsLocalRing.maximalIdeal R) r).mp
    have hmax : RingHom.ker (WittVector.constantCoeff : RingHom R C.k) =
        IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective _ (WittVector.constantCoeff_surjective C.p))
    exact Eq.mp (congrArg (fun J => Membership.mem J r) hmax) hr
  let phi : RingHom C.k (IsLocalRing.ResidueField A) :=
    (WittVector.constantCoeff : RingHom R C.k).liftOfSurjective
      (WittVector.constantCoeff_surjective C.p)
      (Subtype.mk (algebraMap R (IsLocalRing.ResidueField A)) hker)
  have hphi (r : R) : algebraMap R (IsLocalRing.ResidueField A) r =
      phi (WittVector.constantCoeff r) :=
    ((WittVector.constantCoeff : RingHom R C.k).liftOfSurjective_comp_apply
      (WittVector.constantCoeff_surjective C.p)
      (Subtype.mk (algebraMap R (IsLocalRing.ResidueField A)) hker) r).symm
  let E := AlgebraicClosure (IsLocalRing.ResidueField A)
  let rho : RingHom A E := algebraMap A E
  let kmap : RingHom C.k E := (algebraMap (IsLocalRing.ResidueField A) E).comp phi
  let : Algebra C.k E := kmap.toAlgebra
  have hcoeff (m : Fin I.N -> Int) :
      rho (algebraMap R A ((toricLift I).coeff m)) =
        algebraMap C.k E (I.equation.coeff m) := by
    change algebraMap A E (algebraMap R A ((toricLift I).coeff m)) = _
    rw [IsScalarTower.algebraMap_apply A (IsLocalRing.ResidueField A) E,
      <- IsScalarTower.algebraMap_apply R A (IsLocalRing.ResidueField A), hphi]
    change kmap (WittVector.constantCoeff ((coefficientLift C I.equation.coeff) m)) =
      kmap (I.equation.coeff m)
    rw [(coefficientLift_residue C I.equation.coeff).1 m]
  obtain hpi := IsDiscreteValuationRing.exists_irreducible A
  let pi := hpi.choose
  have hpirr : Irreducible pi := hpi.choose_spec
  have hpiL : Not (algebraMap A L pi = 0) := by
    exact fun h => hpirr.ne_zero (IsFractionRing.injective A L (h.trans (map_zero _).symm))
  have hpired : rho pi = 0 := by
    change algebraMap A E pi = 0
    rw [IsScalarTower.algebraMap_apply A (IsLocalRing.ResidueField A) E]
    have hzero : algebraMap A (IsLocalRing.ResidueField A) pi = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hpirr.not_isUnit
    rw [hzero, map_zero]
  intro w z hz
  by_contra hbad
  push Not at hbad
  have hcoord := fun i =>
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hpirr (Units.ne_zero (z i))
  choose v u hu using hcoord
  have hscale (i : Fin I.N) : (z i : L) = algebraMap A L (u i) * (algebraMap A L pi) ^ (v i) := by
    simpa only [Units.smul_def, Algebra.smul_def] using hu i
  let zbar : Fin I.N -> Units E := fun i => Units.map rho.toMonoidHom (u i)
  let s := faceSupport (toricLift I) w
  obtain hmin := finite_weight_minimum s (fun m => dotProduct m v)
  let h := hmin.choose
  have hw := hmin.choose_spec.1
  have heq := hmin.choose_spec.2
  have hsupport : s = faceSupport I.equation w := by
    simp only [s, faceSupport, toricLift_support]
  obtain hrefine := exists_faceSupport_refinement I.equation w v
  let w' := hrefine.choose
  have hface : faceSupport I.equation w' = s.filter (fun m => dotProduct m v = h) := by
    rw [hrefine.choose_spec, <- hsupport]
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun hm => (heq m hm).symm
  have hreduce (b : (Fin I.N -> Int) -> R)
      (hzero : s.sum (fun m => algebraMap R L (b m) * CHK.monomial L z m) = 0) :
      (faceSupport I.equation w').sum (fun m =>
        rho (algebraMap R A (b m)) * CHK.monomial E zbar m) = 0 := by
    rw [hface]
    apply reduction_of_laurent_sum_eq_zero (algebraMap A L) (IsFractionRing.injective A L)
      rho pi hpiL hpired z u v hscale s (fun m => algebraMap R A (b m)) h hw
    simpa only [<- IsScalarTower.algebraMap_apply R A L] using hzero
  have hsing : CHK.evalAlgHom C.k E zbar (initialForm I.equation w') = 0 := by
    have hzero : s.sum (fun m => algebraMap R L ((toricLift I).coeff m) *
        CHK.monomial L z m) = 0 := by
      simpa [initialForm, CHK.evalAlgHom, CHK.monomialHom, Algebra.smul_def, s] using hz
    have hres := hreduce (fun m => (toricLift I).coeff m) hzero
    simpa [initialForm, CHK.evalAlgHom, CHK.monomialHom, Algebra.smul_def, hcoeff] using hres
  obtain hnondeg := I.special_nondegenerate w' E zbar hsing
  let i := hnondeg.choose
  apply hnondeg.choose_spec
  change CHK.evalAlgHom C.k E zbar (logDeriv i (initialForm I.equation w')) = 0
  have hzero : s.sum (fun m => algebraMap R L ((m i : R) * (toricLift I).coeff m) *
      CHK.monomial L z m) = 0 := by
    simpa [logDeriv_initialForm, CHK.evalAlgHom, CHK.monomialHom,
      Algebra.smul_def, s, R, map_intCast] using hbad i
  have hres := hreduce (fun m => (m i : R) * (toricLift I).coeff m) hzero
  simp only [map_mul, hcoeff] at hres
  have hcast (n : Int) : rho (algebraMap R A (n : R)) = (n : E) := by
    exact (map_intCast (rho.comp (algebraMap R A)) n)
  simp only [hcast] at hres
  simpa [logDeriv_initialForm, CHK.evalAlgHom, CHK.monomialHom, Algebra.smul_def] using hres

private theorem toricLift_genericFiber {C : CoefficientInput} (I : ToricInput C) :
    FaceNondegenerateOver (toricLift I)
      (AlgebraicClosure (FractionRing (WittVector C.p C.k))) := by
  classical
  let R := WittVector C.p C.k
  let K := FractionRing R
  let Omega := AlgebraicClosure K
  intro w z hz
  let T : IntermediateField K Omega :=
    IntermediateField.adjoin K (Set.range (fun i => (z i : Omega)))
  let : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : IsScalarTower R K T := inferInstance
  let : IsScalarTower R T Omega := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R K T,
      <- IsScalarTower.algebraMap_apply K T Omega,
      <- IsScalarTower.algebraMap_apply R K Omega]
  let zT : Fin I.N -> Units T := fun i => Units.mk0
    (Subtype.mk (z i : Omega) (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)))
    (fun h => Units.ne_zero (z i) (congrArg Subtype.val h))
  have hzT : (fun i => Units.map (algebraMap T Omega).toMonoidHom (zT i)) = z := by
    funext i
    apply Units.ext
    rfl
  have heval (g : AddMonoidAlgebra R (Fin I.N -> Int)) :
      algebraMap T Omega (CHK.evalAlgHom R T zT g) = CHK.evalAlgHom R Omega z g := by
    simp only [CHK.evalAlgHom, AddMonoidAlgebra.lift_apply', CHK.monomialHom,
      MonoidHom.coe_mk, OneHom.coe_mk, Finsupp.sum, map_sum, map_mul]
    simp only [CHK.map_monomial, hzT, <- IsScalarTower.algebraMap_apply R T Omega]
  have hzero : CHK.evalAlgHom R T zT (initialForm (toricLift I) w) = 0 := by
    apply (algebraMap T Omega).injective
    rw [map_zero, heval]
    exact hz
  obtain hnondeg := toricLift_nondegenerate_finite I T w zT hzero
  refine Exists.intro hnondeg.choose ?_
  intro h
  apply hnondeg.choose_spec
  apply (algebraMap T Omega).injective
  rw [map_zero, heval]
  exact h

/-- The specified Laurent lift is face nondegenerate over both geometric fibers. -/
theorem toricLift_faceNondegenerate {C : CoefficientInput} (I : ToricInput C) :
    FaceNondegenerate (toricLift I) :=
  toricLift_faceNondegenerate_of_genericFiber I (toricLift_genericFiber I)

end Projective.VerifiedAlgorithm
