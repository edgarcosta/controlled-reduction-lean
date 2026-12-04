import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Derivation.ToSquareZero
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! For a formally smooth algebra, a splitting of selected differentials gives formal smoothness
over the corresponding polynomial ring. For a smooth algebra, independence in a cotangent fiber
gives a principal neighborhood where that polynomial map is smooth. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial
local infixr:35 " AND " => And

namespace Projective.CommonResidue

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem formallySmooth_eval_of_split_differentials
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FormallySmooth R B] {m : Nat}
    (a : Fin m -> B)
    (pi : LinearMap (RingHom.id B) (KaehlerDifferential R B) (Fin m -> B))
    (hpi : forall i, pi (KaehlerDifferential.D R B (a i)) = Pi.single i 1) :
    let : Algebra (MvPolynomial (Fin m) R) B :=
      (MvPolynomial.aeval a).toRingHom.toAlgebra
    Algebra.FormallySmooth (MvPolynomial (Fin m) R) B := by
  classical
  let A := MvPolynomial (Fin m) R
  let : Algebra A B := (MvPolynomial.aeval a).toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (MvPolynomial.aeval_C a r).symm)
  apply Algebra.FormallySmooth.of_comp_surjective
  intro E _ _ I hI f
  let : Algebra R E := ((algebraMap A E).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  have hLift := Algebra.FormallySmooth.comp_surjective R B I hI (f.restrictScalars R)
  let g := hLift.choose
  have hg := hLift.choose_spec
  let : Algebra B E := g.toRingHom.toAlgebra
  have : IsScalarTower R B E := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let eps (i : Fin m) : I := Subtype.mk (algebraMap A E (X i) - g (a i)) (by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub]
    have hh := AlgHom.congr_fun hg (a i)
    change Ideal.Quotient.mk I (g (a i)) = f (a i) at hh
    rw [hh]
    have hf := f.commutes (X i)
    apply sub_eq_zero.mpr
    exact hf.symm.trans (congrArg f (MvPolynomial.aeval_X a i)))
  let L : LinearMap (RingHom.id B) (Fin m -> B) I := (Pi.basisFun B (Fin m)).constr B eps
  let d : Derivation R B I := (L.comp pi).compDer (KaehlerDifferential.D R B)
  have hd (i) : d (a i) = eps i := by
    change L (pi (KaehlerDifferential.D R B (a i))) = eps i
    rw [hpi]
    simpa only [Pi.basisFun_apply] using (Pi.basisFun B (Fin m)).constr_basis B eps i
  let g' : AlgHom R B E := liftOfDerivationToSquareZero I hI d
  have hga (i) : g' (a i) = algebraMap A E (X i) := by
    change (d (a i) : E) + g (a i) = _
    rw [hd]
    exact sub_add_cancel _ _
  have hcomp : g'.toRingHom.comp (algebraMap A B) = algebraMap A E := by
    apply MvPolynomial.ringHom_ext
    next =>
      intro r
      change g' ((MvPolynomial.aeval a) (C r)) = _
      rw [MvPolynomial.aeval_C, g'.commutes]
      rfl
    next =>
      intro i
      change g' ((MvPolynomial.aeval a) (X i)) = _
      rw [MvPolynomial.aeval_X]
      exact hga i
  let lift : AlgHom A B E := { g'.toRingHom with commutes' := RingHom.congr_fun hcomp }
  refine Exists.intro lift ?_
  ext b
  change Ideal.Quotient.mk I (g' b) = f b
  rw [liftOfDerivationToSquareZero_mk_apply]
  exact AlgHom.congr_fun hg b

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem formallySmooth_eval_of_independent_differentials
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]
    {m : Nat} (a : Fin m -> B)
    (hind : LinearIndependent (IsLocalRing.ResidueField B)
      (fun i => TensorProduct.tmul B (1 : IsLocalRing.ResidueField B)
        (KaehlerDifferential.D R B (a i)))) :
    let : Algebra (MvPolynomial (Fin m) R) B :=
      (MvPolynomial.aeval a).toRingHom.toAlgebra
    Algebra.FormallySmooth (MvPolynomial (Fin m) R) B := by
  classical
  let k := IsLocalRing.ResidueField B
  let l := (Pi.basisFun B (Fin m)).constr B (fun i => KaehlerDifferential.D R B (a i))
  have : Module.Free B (KaehlerDifferential R B) := Module.free_of_flat_of_isLocalRing
  have hinj : Function.Injective (l.lTensor k) := by
    have heq : (fun i => l.baseChange k ((Pi.basisFun B (Fin m)).baseChange k i)) =
        (fun i => TensorProduct.tmul B (1 : k) (KaehlerDifferential.D R B (a i))) := by
      funext i
      simp [l]
    have hl := hind
    rw [<- heq] at hl
    have hi : Function.Injective (l.baseChange k) :=
      LinearMap.injective_of_linearIndependent
        ((Pi.basisFun B (Fin m)).baseChange k).span_eq hl
    exact hi
  have hsplit := (IsLocalRing.split_injective_iff_lTensor_residueField_injective l).mpr hinj
  let pi := hsplit.choose
  have hpi := hsplit.choose_spec
  apply formallySmooth_eval_of_split_differentials a pi
  intro i
  have hh := LinearMap.congr_fun hpi ((Pi.basisFun B (Fin m)) i)
  simpa [l] using hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem isSmoothAt_eval_of_linearIndependent
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (p : Ideal B) [p.IsPrime]
    {m : Nat} (a : Fin m -> B)
    (hind : LinearIndependent p.ResidueField (fun i =>
      TensorProduct.tmul B (1 : p.ResidueField) (KaehlerDifferential.D R B (a i)))) :
    let : Algebra (MvPolynomial (Fin m) R) B :=
      (MvPolynomial.aeval a).toRingHom.toAlgebra
    Algebra.IsSmoothAt (MvPolynomial (Fin m) R) p := by
  let C := Localization.AtPrime p
  let k := p.ResidueField
  have : Algebra.FormallySmooth R C := Algebra.FormallySmooth.comp R B C
  have : Algebra.EssFiniteType B C := .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType R C := .comp R B C
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B C
  let E := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    B C k k (KaehlerDifferential R B)).symm.trans (LinearEquiv.baseChange C k _ _ e)
  have he (i) : E (TensorProduct.tmul B (1 : k) (KaehlerDifferential.D R B (a i))) =
      TensorProduct.tmul C (1 : k) (KaehlerDifferential.D R C (algebraMap B C (a i))) := by
    simp [E, e, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  have hi : LinearIndependent k (fun i => TensorProduct.tmul C (1 : k)
      (KaehlerDifferential.D R C (algebraMap B C (a i)))) := by
    have hi := hind.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
    change LinearIndependent k (fun i => E
      (TensorProduct.tmul B (1 : k) (KaehlerDifferential.D R B (a i)))) at hi
    simpa only [he] using hi
  have hs := formallySmooth_eval_of_independent_differentials
    (R := R) (B := C) (fun i => algebraMap B C (a i)) hi
  let A := MvPolynomial (Fin m) R
  let : Algebra A B := (MvPolynomial.aeval a).toRingHom.toAlgebra
  change Algebra.FormallySmooth A C
  have hmap : (MvPolynomial.aeval (fun i => algebraMap B C (a i))).toRingHom =
      algebraMap A C := by
    apply MvPolynomial.ringHom_ext
    next =>
      intro r
      change (MvPolynomial.aeval (fun i => algebraMap B C (a i))) (MvPolynomial.C r) = _
      rw [MvPolynomial.aeval_C]
      change algebraMap R C r = algebraMap B C ((MvPolynomial.aeval a) (MvPolynomial.C r))
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R B C]
    next =>
      intro i
      change (MvPolynomial.aeval (fun i => algebraMap B C (a i))) (MvPolynomial.X i) =
        algebraMap B C ((MvPolynomial.aeval a) (MvPolynomial.X i))
      simp only [MvPolynomial.aeval_X]
  have halg : (MvPolynomial.aeval (fun i => algebraMap B C (a i))).toRingHom.toAlgebra =
      (inferInstance : Algebra A C) := by
    apply Algebra.algebra_ext
    exact RingHom.congr_fun hmap
  rw [halg] at hs
  exact hs

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_smooth_away_of_linearIndependent
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (p : Ideal B) [p.IsPrime]
    {m : Nat} (a : Fin m -> B)
    (hind : LinearIndependent p.ResidueField (fun i =>
      TensorProduct.tmul B (1 : p.ResidueField) (KaehlerDifferential.D R B (a i)))) :
    let : Algebra (MvPolynomial (Fin m) R) B :=
      (MvPolynomial.aeval a).toRingHom.toAlgebra
    exists f : B, Not (Membership.mem p f) AND
      Algebra.Smooth (MvPolynomial (Fin m) R) (Localization.Away f) := by
  let A := MvPolynomial (Fin m) R
  let : Algebra A B := (MvPolynomial.aeval a).toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (MvPolynomial.aeval_C a r).symm)
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A B
  have : Algebra.IsSmoothAt A p := isSmoothAt_eval_of_linearIndependent p a hind
  exact Algebra.IsSmoothAt.exists_notMem_smooth A p

end Projective.CommonResidue
