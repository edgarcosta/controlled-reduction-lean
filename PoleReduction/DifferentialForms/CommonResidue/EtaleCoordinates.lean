import PoleReduction.Algebra.EtaleSourceDescent
import PoleReduction.DifferentialForms.CommonResidue.SmoothCoordinates
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Unit rescaling of etale coordinates preserves independence in the cotangent fiber
at a point on their coordinate hyperplanes. -/

noncomputable section
set_option autoImplicit false
open MvPolynomial TensorProduct
local notation:50 x " IN " s:50 => Membership.mem s x
local notation:50 x " NOTIN " s:50 => Not (Membership.mem s x)
local infixr:35 " AND " => And

namespace Projective.CommonResidue

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_unit_mul_of_span_eq
    {C : Type} [CommRing C] {a z : C}
    (hz : Function.Injective (fun c : C => z * c))
    (h : Ideal.span {a} = Ideal.span {z}) :
    exists u : Units C, a = z * (u : C) := by
  have hab : a IN Ideal.span {z} := by
    rw [<- h]
    exact Ideal.mem_span_singleton_self a
  have hza : z IN Ideal.span {a} := by
    rw [h]
    exact Ideal.mem_span_singleton_self z
  let b := (Ideal.mem_span_singleton.mp hab).choose
  have hb := (Ideal.mem_span_singleton.mp hab).choose_spec
  let c := (Ideal.mem_span_singleton.mp hza).choose
  have hc := (Ideal.mem_span_singleton.mp hza).choose_spec
  have hbc : b * c = 1 := by
    apply hz
    calc z * (b * c) = a * c := by rw [<- mul_assoc, hb]
         _ = z := hc.symm
         _ = z * 1 := (mul_one z).symm
  exact Exists.intro (Units.mkOfMulEqOne b c hbc) hb

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem linearIndependent_differentials_of_etale_coordinates
    {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    {n m : Nat} (z : Fin n -> C)
    (het : let : Algebra (MvPolynomial (Fin n) R) C :=
      (MvPolynomial.aeval z).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) R) C)
    (e : Function.Embedding (Fin m) (Fin n)) (a : Fin m -> C)
    (hideal : forall i, Ideal.span {a i} = Ideal.span {z (e i)})
    (p : Ideal C) [p.IsPrime] (hpoint : forall i, z (e i) IN p) :
    LinearIndependent p.ResidueField (fun i =>
      TensorProduct.tmul C (1 : p.ResidueField) (KaehlerDifferential.D R C (a i))) := by
  classical
  let A := MvPolynomial (Fin n) R
  let : Algebra A C := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : Algebra.Etale A C := het
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (MvPolynomial.aeval_C z r).symm)
  have hreg (j : Fin n) : Function.Injective (fun c : C => z j * c) := by
    have hx : IsSMulRegular A (MvPolynomial.X j : A) :=
      (MvPolynomial.isRegular_X (R := R) (n := j)).left.isSMulRegular
    have hh := IsSMulRegular.of_flat (S := C) hx
    change Function.Injective (fun c : C => (MvPolynomial.aeval z) (MvPolynomial.X j) * c) at hh
    simpa only [MvPolynomial.aeval_X] using hh
  choose u hu using fun i => exists_unit_mul_of_span_eq (hreg (e i)) (hideal i)
  let b := ((KaehlerDifferential.mvPolynomialBasis R (Fin n)).baseChange C).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C)
  have hb (j : Fin n) : b j = KaehlerDifferential.D R C (z j) := by
    have hz : algebraMap A C (MvPolynomial.X j) = z j := MvPolynomial.aeval_X z j
    calc
      b j = (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C)
          (TensorProduct.tmul A 1 (KaehlerDifferential.D R A (MvPolynomial.X j))) := by
        simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
          KaehlerDifferential.mvPolynomialBasis_apply]
        rfl
      _ = KaehlerDifferential.D R C (algebraMap A C (MvPolynomial.X j)) := by
        rw [<- KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
        exact LinearEquiv.apply_symm_apply _ _
      _ = KaehlerDifferential.D R C (z j) := congrArg (KaehlerDifferential.D R C) hz
  have hi := ((b.baseChange p.ResidueField).linearIndependent.comp e e.injective).units_smul
    (fun i => Units.map (algebraMap C p.ResidueField).toMonoidHom (u i))
  have hd (i) : TensorProduct.tmul C (1 : p.ResidueField)
      (KaehlerDifferential.D R C (a i)) =
      HSMul.hSMul (Units.map (algebraMap C p.ResidueField).toMonoidHom (u i)).val
        (TensorProduct.tmul C (1 : p.ResidueField)
          (KaehlerDifferential.D R C (z (e i)))) := by
    rw [hu i, Derivation.leibniz]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one, Ideal.algebraMap_residueField_eq_zero.mpr (hpoint i),
      TensorProduct.zero_tmul, zero_add, Units.coe_map, TensorProduct.smul_tmul',
      Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  convert hi using 1
  funext i
  change TensorProduct.tmul C (1 : p.ResidueField) (KaehlerDifferential.D R C (a i)) =
    HSMul.hSMul (Units.map (algebraMap C p.ResidueField).toMonoidHom (u i)).val
      ((b.baseChange p.ResidueField) (e i))
  rw [Module.Basis.baseChange_apply, hb]
  exact hd i

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_smooth_away_of_etale_coordinates
    {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    {n m : Nat} (z : Fin n -> C)
    (het : let : Algebra (MvPolynomial (Fin n) R) C :=
      (MvPolynomial.aeval z).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) R) C)
    (e : Function.Embedding (Fin m) (Fin n)) (a : Fin m -> C)
    (hideal : forall i, Ideal.span {a i} = Ideal.span {z (e i)})
    (p : Ideal C) [p.IsPrime] (hpoint : forall i, z (e i) IN p) :
    let : Algebra (MvPolynomial (Fin m) R) C :=
      (MvPolynomial.aeval a).toRingHom.toAlgebra
    exists f : C, Not (Membership.mem p f) AND
      Algebra.Smooth (MvPolynomial (Fin m) R) (Localization.Away f) := by
  have hind := linearIndependent_differentials_of_etale_coordinates z het e a hideal p hpoint
  let A := MvPolynomial (Fin n) R
  let : Algebra A C := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : Algebra.Etale A C := het
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (MvPolynomial.aeval_C z r).symm)
  have : Algebra.Smooth R C := Algebra.Smooth.comp R A C
  exact exists_smooth_away_of_linearIndependent p a hind

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_away_equiv_iterated
    {P : Type} [CommRing P]
    (f : P) (h : Localization.Away f)
    (p : PrimeSpectrum P) (q : PrimeSpectrum (Localization.Away f))
    (hf : f NOTIN p.asIdeal)
    (hq : PrimeSpectrum.comap (algebraMap P (Localization.Away f)) q = p)
    (hh : h NOTIN q.asIdeal) :
    exists a : P, f * a NOTIN p.asIdeal AND
      Nonempty (AlgEquiv P (Localization.Away h) (Localization.Away (f * a))) := by
  let a := (IsLocalization.Away.sec f h).1
  have ha : Associated (algebraMap P (Localization.Away f) a) h :=
    IsLocalization.Away.associated_sec_fst f h
  have hqa : algebraMap P (Localization.Away f) a NOTIN q.asIdeal := by
    rwa [Ideal.mem_iff_of_associated ha]
  have hpa : a NOTIN p.asIdeal := by
    rw [<- hq]
    exact hqa
  have : IsLocalization.Away (algebraMap P (Localization.Away f) a) (Localization.Away h) :=
    IsLocalization.Away.of_associated ha.symm
  have : IsLocalization.Away (f * a) (Localization.Away h) :=
    IsLocalization.Away.mul' (Localization.Away f) (Localization.Away h) f a
  exact Exists.intro a (And.intro (p.isPrime.mul_notMem hf hpa)
    (Nonempty.intro (IsLocalization.algEquiv (Submonoid.powers (f * a)) _ _)))

end Projective.CommonResidue
