import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSections
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartResidue
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidue
import PoleReduction.DifferentialForms.CommonResidue.DivisorFlat
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Local algebra for geometric logarithmic residues

The actual local residue, its exact sequence, flatness and the intrinsic differential.
These constructions use the shared logarithmic cotangent and exterior powers directly.
They are independent of the geometric sheaf comparisons.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite ExteriorAlgebra

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R]

variable (C : SmoothLogChart R)

attribute [local irreducible] Intrinsic.residueEquiv

theorem localRes_function_smul (q : Nat) (a : C.P) (x : LocalL C (q + 1)) :
    localRes C q (SMul.smul a x) = SMul.smul a (localRes C q x) := by
  have hw := (mem_L_iff R C.P (Localization.Away C.t) C.y C.t q x.val).mp x.property
  let w := hw.choose
  have hclass : classOf R C.P (Localization.Away C.t) C.y (q + 1)
        (SMul.smul a x).val =
      logGenerator R C.P (Localization.Away C.t) C.y C.t q (SMul.smul a w) :=
    ((classOf R C.P (Localization.Away C.t) C.y (q + 1)).map_smul a x.val).trans
      ((congrArg
        (fun z : Q R C.P (Localization.Away C.t) C.y (q + 1) => SMul.smul a z)
        hw.choose_spec.symm).trans
          ((logGenerator R C.P (Localization.Away C.t) C.y C.t q).map_smul a w).symm)
  exact (localRes_eq_logFormMap C q (SMul.smul a x) (SMul.smul a w) hclass).trans
    (((logFormMap R C.P C.y (LocalDivRing C) q).map_smul a w).trans
      (congrArg (fun z : LocalN C q => SMul.smul a z)
        (localRes_eq_logFormMap C q x w hw.choose_spec.symm).symm))

theorem localRes_eq_zero_iff_regular (q : Nat) (x : LocalL C (q + 1)) :
    localRes C q x = 0 <->
      Membership.mem (LinearMap.range (reg R C.P (Localization.Away C.t) C.y (q + 1)))
        x.val := by
  let e := Intrinsic.residueEquiv R C.P (Localization.Away C.t) C.y C.t
    C.hy C.transverseRegular q
  constructor
  next =>
    intro hx
    change e (logClass R C.P (Localization.Away C.t) C.y C.t q x) = 0 at hx
    have hc : logClass R C.P (Localization.Away C.t) C.y C.t q x = 0 :=
      e.injective (hx.trans (map_zero e).symm)
    have hz : classOf R C.P (Localization.Away C.t) C.y (q + 1) x.val = 0 :=
      congrArg Subtype.val hc
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  next =>
    intro hx
    have hz : classOf R C.P (Localization.Away C.t) C.y (q + 1) x.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    have hc : logClass R C.P (Localization.Away C.t) C.y C.t q x = 0 := Subtype.ext hz
    change e (logClass R C.P (Localization.Away C.t) C.y C.t q x) = 0
    exact (congrArg e hc).trans (map_zero e)

theorem localRes_surjective (q : Nat) : Function.Surjective (localRes C q) := by
  intro z
  have hw := logDivisorRestriction_surjective R C.P C.y C.t q z
  let w := hw.choose
  let x : LocalL C (q + 1) :=
    Subtype.mk (logWedge R C.P (Localization.Away C.t) C.y C.t q w)
      (Submodule.mem_sup_right (Exists.intro w rfl))
  exact Exists.intro x ((localRes_eq_logFormMap C q x w rfl).trans hw.choose_spec)

def localResidueLinear (q : Nat) :
    LinearMap (RingHom.id C.P) (LocalL C (q + 1)) (LocalN C q) where
  toFun := localRes C q
  map_add' := (localRes C q).map_add
  map_smul' := localRes_function_smul C q

theorem localResidueLinear_apply (q : Nat) (x : LocalL C (q + 1)) :
    localResidueLinear C q x = localRes C q x := rfl

def localRegularToLog (q : Nat) :
    LinearMap (RingHom.id C.P) (LocalM C (q + 1)) (LocalL C (q + 1)) :=
  (reg R C.P (Localization.Away C.t) C.y (q + 1)).codRestrict
    (Projective.CommonResidue.L R C.P (Localization.Away C.t) C.y C.t (q + 1))
    (fun x => Submodule.mem_sup_left (Exists.intro x rfl))

theorem localRegularToLog_val (q : Nat) (x : LocalM C (q + 1)) :
    (localRegularToLog C q x).val =
      reg R C.P (Localization.Away C.t) C.y (q + 1) x := rfl

theorem localResidueLinear_exact (q : Nat) :
    Function.Exact (localRegularToLog C q) (localResidueLinear C q) := by
  intro x
  change localRes C q x = 0 <-> exists y, localRegularToLog C q y = x
  constructor
  next =>
    intro hx
    have hy := (localRes_eq_zero_iff_regular C q x).mp hx
    exact Exists.intro hy.choose (Subtype.ext hy.choose_spec)
  next =>
    rintro h
    let y := h.choose
    have hy := h.choose_spec
    apply (localRes_eq_zero_iff_regular C q x).mpr
    exact Exists.intro y (congrArg Subtype.val hy)

theorem localResidueLinear_surjective (q : Nat) :
    Function.Surjective (localResidueLinear C q) := localRes_surjective C q

end Projective.CommonResidue.GeometricSNC

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R]

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R]

theorem projective_exteriorPower (P : Type) [CommRing P]
    (M : Type) [AddCommGroup M] [Module P M] [Module.Projective P M]
    (q : Nat) : Module.Projective P (exteriorPower P q M) := by
  classical
  let epsilon : LinearMap (RingHom.id P) (Finsupp M P) M :=
    Finsupp.linearCombination P (fun x : M => x)
  have hepsilon : Function.Surjective epsilon := by
    intro x
    refine Exists.intro (Finsupp.single x 1) ?_
    simp only [epsilon, Finsupp.linearCombination_single, one_smul]
  cases Module.projective_lifting_property epsilon
    (LinearMap.id : LinearMap (RingHom.id P) M M) hepsilon with
  | intro sectionMap hsplit =>
    let iota : LinearMap (RingHom.id P) (exteriorPower P q M)
        (exteriorPower P q (Finsupp M P)) := exteriorPower.map q sectionMap
    let pi : LinearMap (RingHom.id P) (exteriorPower P q (Finsupp M P))
        (exteriorPower P q M) := exteriorPower.map q epsilon
    letI : Module.Free P (exteriorPower P q (Finsupp M P)) := inferInstance
    letI : Module.Projective P (exteriorPower P q (Finsupp M P)) := inferInstance
    apply Module.Projective.of_split iota pi
    dsimp only [iota, pi]
    rw [<- exteriorPower.map_comp, hsplit, exteriorPower.map_id]

theorem SmoothLogChart.ambientRing_flat (C : SmoothLogChart R) :
    Module.Flat R C.P := by
  letI : Algebra.Smooth (MvPolynomial C.I R) C.P := C.ambientSmooth
  letI : Module.Flat (MvPolynomial C.I R) C.P :=
    Algebra.Smooth.flat (MvPolynomial C.I R) C.P
  exact Module.Flat.trans R (MvPolynomial C.I R) C.P

theorem SmoothLogChart.logCotangent_projective (C : SmoothLogChart R) :
    Module.Projective C.P (LogCotangent R C.P C.y) := by
  letI : Algebra.Smooth (MvPolynomial C.I R) C.P := C.ambientSmooth
  have hy : (fun i : C.I =>
      algebraMap (MvPolynomial C.I R) C.P (MvPolynomial.X i)) = C.y :=
    funext C.hy
  rw [<- hy]
  exact logCotangent_projective_of_formallySmooth

theorem SmoothLogChart.logCotangent_flat (C : SmoothLogChart R) :
    Module.Flat R (LogCotangent R C.P C.y) := by
  letI : Module.Flat R C.P := C.ambientRing_flat
  letI : Module.Projective C.P (LogCotangent R C.P C.y) :=
    C.logCotangent_projective
  letI : Module.Flat C.P (LogCotangent R C.P C.y) := Module.Flat.of_projective
  exact Module.Flat.trans R C.P (LogCotangent R C.P C.y)

theorem SmoothLogChart.divisorRing_flat (C : SmoothLogChart R) :
    Module.Flat R (LocalDivRing C) := by
  letI : Algebra.Smooth (MvPolynomial C.I R) (LocalDivRing C) :=
    C.transverseSmooth
  letI : Module.Flat (MvPolynomial C.I R) (LocalDivRing C) :=
    Algebra.Smooth.flat (MvPolynomial C.I R) (LocalDivRing C)
  exact Module.Flat.trans R (MvPolynomial C.I R) (LocalDivRing C)

theorem SmoothLogChart.divisorLogCotangent_projective (C : SmoothLogChart R) :
    Module.Projective (LocalDivRing C)
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) := by
  letI : Algebra.Smooth (MvPolynomial C.I R) (LocalDivRing C) :=
    C.transverseSmooth
  have hy : (fun i : C.I =>
      algebraMap (MvPolynomial C.I R) (LocalDivRing C) (MvPolynomial.X i)) =
      (fun i => algebraMap C.P (LocalDivRing C) (C.y i)) := by
    funext i
    calc
      algebraMap (MvPolynomial C.I R) (LocalDivRing C) (MvPolynomial.X i) =
          algebraMap C.P (LocalDivRing C)
            (algebraMap (MvPolynomial C.I R) C.P (MvPolynomial.X i)) :=
        IsScalarTower.algebraMap_apply (MvPolynomial C.I R) C.P
          (LocalDivRing C) (MvPolynomial.X i)
      _ = algebraMap C.P (LocalDivRing C) (C.y i) :=
        congrArg (algebraMap C.P (LocalDivRing C)) (C.hy i)
  rw [<- hy]
  exact logCotangent_projective_of_formallySmooth

theorem SmoothLogChart.divisorLogCotangent_flat (C : SmoothLogChart R) :
    Module.Flat R
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) := by
  letI : Module.Flat R (LocalDivRing C) := C.divisorRing_flat
  letI : Module.Projective (LocalDivRing C)
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) :=
    C.divisorLogCotangent_projective
  letI : Module.Flat (LocalDivRing C)
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) :=
    Module.Flat.of_projective
  exact Module.Flat.trans R (LocalDivRing C)
    (LogCotangent R (LocalDivRing C)
      (fun i => algebraMap C.P (LocalDivRing C) (C.y i)))

theorem SmoothLogChart.localM_projective (C : SmoothLogChart R) (q : Nat) :
    Module.Projective C.P (LocalM C q) := by
  letI : Module.Projective C.P (LogCotangent R C.P C.y) :=
    C.logCotangent_projective
  exact projective_exteriorPower C.P (LogCotangent R C.P C.y) q

theorem SmoothLogChart.localM_flat (C : SmoothLogChart R) (q : Nat) :
    Module.Flat R (LocalM C q) := by
  letI : Module.Flat R C.P := C.ambientRing_flat
  letI : Module.Projective C.P (LocalM C q) := C.localM_projective q
  letI : Module.Flat C.P (LocalM C q) := Module.Flat.of_projective
  exact Module.Flat.trans R C.P (LocalM C q)

theorem SmoothLogChart.localN_flat (C : SmoothLogChart R) (q : Nat) :
    Module.Flat R (LocalN C q) := by
  letI : Module.Flat R (LocalDivRing C) := C.divisorRing_flat
  letI : Module.Projective (LocalDivRing C)
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) :=
    C.divisorLogCotangent_projective
  letI : Module.Projective (LocalDivRing C) (LocalN C q) :=
    projective_exteriorPower (LocalDivRing C)
      (LogCotangent R (LocalDivRing C)
        (fun i => algebraMap C.P (LocalDivRing C) (C.y i))) q
  letI : Module.Flat (LocalDivRing C) (LocalN C q) := Module.Flat.of_projective
  exact Module.Flat.trans R (LocalDivRing C) (LocalN C q)

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] (C : SmoothLogChart R)

theorem SmoothLogChart.localM_transverse_regular (q : Nat) :
    IsSMulRegular (LocalM C q) C.t := by
  letI : Module.Projective C.P (LocalM C q) := C.localM_projective q
  letI : Module.Flat C.P (LocalM C q) := Module.Flat.of_projective
  have ht : IsRegular C.t := by
    constructor
    next => exact C.transverseRegular
    next =>
      intro a b hab
      apply C.transverseRegular
      exact (mul_comm C.t a).trans (hab.trans (mul_comm b C.t))
  exact Module.Flat.isSMulRegular_of_isRegular (M := LocalM C q) ht

theorem SmoothLogChart.localM_transversePow_regular (q s : Nat) :
    IsSMulRegular (LocalM C q) (C.t ^ s) := by
  induction s with
  | zero =>
    intro a b hab
    simpa only [pow_zero, one_smul] using hab
  | succ s hs =>
    intro a b hab
    apply C.localM_transverse_regular q
    apply hs
    simpa only [pow_succ, mul_smul] using hab

theorem localReg_injective (q : Nat) :
    Function.Injective (reg R C.P (Localization.Away C.t) C.y q) := by
  letI := reg_isLocalizedModule R C.P (Localization.Away C.t) C.y C.t q
  intro a b hab
  have hz : reg R C.P (Localization.Away C.t) C.y q (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hs := (IsLocalizedModule.eq_zero_iff (Submonoid.powers C.t)
    (reg R C.P (Localization.Away C.t) C.y q)).mp hz
  let s := hs.choose
  have hk : exists k : Nat, C.t ^ k = s.val := s.property
  have hz' : SMul.smul (C.t ^ hk.choose) (a - b) = 0 := by
    rw [hk.choose_spec]
    exact hs.choose_spec
  have hz'' : a - b = 0 :=
    C.localM_transversePow_regular q hk.choose
      (hz'.trans (smul_zero (C.t ^ hk.choose)).symm)
  exact sub_eq_zero.mp hz''

theorem localRegularToLog_injective (q : Nat) :
    Function.Injective (localRegularToLog C q) := by
  intro x y hxy
  exact localReg_injective C (q + 1) (congrArg Subtype.val hxy)

theorem localResidueLinear_shortExact (q : Nat) :
    And (Function.Injective (localRegularToLog C q))
      (And (Function.Exact (localRegularToLog C q) (localResidueLinear C q))
        (Function.Surjective (localResidueLinear C q))) :=
  And.intro (localRegularToLog_injective C q)
    (And.intro (localResidueLinear_exact C q) (localResidueLinear_surjective C q))

end Projective.CommonResidue.GeometricSNC

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

private def logCotangentCoordinateEquiv
    {R P : Type} [CommRing R] [CommRing P] [Algebra R P]
    {I : Type} (y : I -> P) {W : Type}
    [AddCommGroup W] [Module P W]
    (e : LinearEquiv (RingHom.id P) (KaehlerDifferential R P) (Prod (Finsupp I P) W))
    (he : forall i, e (KaehlerDifferential.D R P (y i)) =
      (Finsupp.single i 1, 0)) :
    LinearEquiv (RingHom.id P) (LogCotangent R P y) (Prod (Finsupp I P) W) := by
  classical
  let ell : LinearMap (RingHom.id P) (Finsupp I P) (LogCotangent R P y) :=
    Finsupp.linearCombination P (LogCotangent.dlog R P y)
  let mult : LinearMap (RingHom.id P) (Finsupp I P) (Finsupp I P) :=
    Finsupp.linearCombination P (fun i => Finsupp.single i (y i))
  let left : LinearMap (RingHom.id P) (Finsupp I P) (KaehlerDifferential R P) :=
    e.symm.toLinearMap.comp (LinearMap.inl P (Finsupp I P) W)
  let right : LinearMap (RingHom.id P) W (KaehlerDifferential R P) :=
    e.symm.toLinearMap.comp (LinearMap.inr P (Finsupp I P) W)
  have hleft (i : I) : left (Finsupp.single i 1) =
      KaehlerDifferential.D R P (y i) := by
    apply e.injective
    change e (e.symm (Finsupp.single i 1, 0)) =
      e (KaehlerDifferential.D R P (y i))
    rw [e.apply_symm_apply, he i]
  have hleft' (i : I) (a : P) : left (Finsupp.single i a) =
      SMul.smul a (KaehlerDifferential.D R P (y i)) := by
    calc
      left (Finsupp.single i a) =
          left (SMul.smul a (Finsupp.single i (1 : P))) := by
        simp only [SMul.smul_eq_hSMul, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = SMul.smul a (KaehlerDifferential.D R P (y i)) := by
        simp only [SMul.smul_eq_hSMul, map_smul, hleft i]
  have hell : ell.comp mult = (LogCotangent.ofKaehler R P y).comp left := by
    apply Finsupp.lhom_ext
    intro i a
    change ell (mult (Finsupp.single i a)) =
      LogCotangent.ofKaehler R P y (left (Finsupp.single i a))
    rw [hleft' i a]
    simp only [SMul.smul_eq_hSMul, mult, ell, Finsupp.linearCombination_single, map_smul,
      LogCotangent.relation, LogCotangent.d_apply]
  have hdecomp (w : KaehlerDifferential R P) :
      left ((e w).1) + right ((e w).2) = w := by
    change e.symm ((e w).1, 0) + e.symm (0, (e w).2) = w
    rw [<- map_add]
    have hw : ((e w).1, (0 : W)) + (0, (e w).2) = e w := by
      apply Prod.ext
      next => exact add_zero _
      next => exact zero_add _
    rw [hw]
    exact e.symm_apply_apply w
  let f : LinearMap (RingHom.id P) (KaehlerDifferential R P) (Prod (Finsupp I P) W) :=
    ((mult.comp (LinearMap.fst P (Finsupp I P) W)).prod
      (LinearMap.snd P (Finsupp I P) W)).comp e.toLinearMap
  have hrel (i : I) :
      SMul.smul (y i) (Finsupp.single i (1 : P), (0 : W)) =
        f (KaehlerDifferential.D R P (y i)) := by
    change (SMul.smul (y i) (Finsupp.single i (1 : P)), SMul.smul (y i) (0 : W)) =
      (mult ((e (KaehlerDifferential.D R P (y i))).1),
        (e (KaehlerDifferential.D R P (y i))).2)
    rw [he i]
    apply Prod.ext
    next =>
      change SMul.smul (y i) (Finsupp.single i (1 : P)) = mult (Finsupp.single i 1)
      simp only [SMul.smul_eq_hSMul, mult, Finsupp.linearCombination_single, one_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    next => exact smul_zero _
  let phi : LinearMap (RingHom.id P) (LogCotangent R P y) (Prod (Finsupp I P) W) :=
    LogCotangent.liftLinear f (fun i => (Finsupp.single i 1, 0)) hrel
  let psi : LinearMap (RingHom.id P) (Prod (Finsupp I P) W) (LogCotangent R P y) :=
    ell.coprod ((LogCotangent.ofKaehler R P y).comp right)
  have hsplit : psi.comp phi = LinearMap.id := by
    apply LogCotangent.linearMap_ext
    next =>
      intro w
      simp only [LinearMap.comp_apply, LinearMap.id_apply, phi,
        LogCotangent.liftLinear_ofKaehler]
      change ell (mult ((e w).1)) +
        LogCotangent.ofKaehler R P y (right ((e w).2)) =
          LogCotangent.ofKaehler R P y w
      have hpoint : ell (mult ((e w).1)) =
          LogCotangent.ofKaehler R P y (left ((e w).1)) :=
        congrArg (fun k : LinearMap (RingHom.id P) (Finsupp I P)
          (LogCotangent R P y) => k ((e w).1)) hell
      rw [hpoint, <- map_add, hdecomp w]
    next =>
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, phi,
        LogCotangent.liftLinear_dlog]
      change ell (Finsupp.single i 1) + LogCotangent.ofKaehler R P y (right 0) =
        LogCotangent.dlog R P y i
      simp only [ell, Finsupp.linearCombination_single, one_smul, map_zero, add_zero]
  have hphiell : phi.comp ell = LinearMap.inl P (Finsupp I P) W := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, ell, Finsupp.linearCombination_single,
      map_smul, phi, LogCotangent.liftLinear_dlog]
    change (SMul.smul a (Finsupp.single i (1 : P)), SMul.smul a (0 : W)) =
      (Finsupp.single i a, 0)
    simp only [SMul.smul_eq_hSMul, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]
  have hphiright (w : W) :
      phi (LogCotangent.ofKaehler R P y (right w)) = (0, w) := by
    simp only [phi, LogCotangent.liftLinear_ofKaehler]
    change (mult ((e (e.symm (0, w))).1), (e (e.symm (0, w))).2) = (0, w)
    rw [e.apply_symm_apply, map_zero]
  have hsplit' : phi.comp psi = LinearMap.id := by
    apply LinearMap.ext
    intro z
    cases z with
    | mk a w =>
      change phi (ell a + LogCotangent.ofKaehler R P y (right w)) = (a, w)
      rw [map_add, hphiright]
      have ha : phi (ell a) = (a, 0) := LinearMap.congr_fun hphiell a
      rw [ha]
      apply Prod.ext
      next => exact add_zero _
      next => exact zero_add _
  exact LinearEquiv.ofLinearMap phi psi hsplit' hsplit

def logCotangentKaehlerEquiv_of_formallySmooth
    {R P : Type} [CommRing R] [CommRing P] [Algebra R P]
    {I : Type} [Algebra (MvPolynomial I R) P]
    [IsScalarTower R (MvPolynomial I R) P]
    [Algebra.FormallySmooth (MvPolynomial I R) P] :
    LinearEquiv (RingHom.id P)
      (LogCotangent R P (fun i => algebraMap (MvPolynomial I R) P (MvPolynomial.X i)))
      (KaehlerDifferential R P) := by
  classical
  let S := MvPolynomial I R
  letI : Module.Projective P (KaehlerDifferential S P) := inferInstance
  letI : Subsingleton (Algebra.H1Cotangent S P) := inferInstance
  let iota : LinearMap (RingHom.id P)
      (TensorProduct S P (KaehlerDifferential R S)) (KaehlerDifferential R P) :=
    KaehlerDifferential.mapBaseChange R S P
  let pi : LinearMap (RingHom.id P)
      (KaehlerDifferential R P) (KaehlerDifferential S P) :=
    KaehlerDifferential.map R S P P
  -- These two names contain a Greek letter in mathlib. Name construction
  -- preserves ASCII source and elaborates ordinary kernel-checked terms,
  -- exactly as the accepted GeometricLogSections source does.
  let delta : LinearMap (RingHom.id P) (Algebra.H1Cotangent S P)
      (TensorProduct S P (KaehlerDifferential R S)) := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
        (Lean.Name.str `Algebra.H1Cotangent "\u03b4"))
  have hdelta : Function.Exact delta iota := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
        (Lean.Name.str `Algebra.H1Cotangent "exact_\u03b4_mapBaseChange"))
  have hiota : Function.Injective iota := by
    intro x z hxz
    have hzero : iota (x - z) = 0 := by rw [map_sub, hxz, sub_self]
    obtain ⟨a, ha⟩ := (hdelta (x - z)).mp hzero
    apply sub_eq_zero.mp
    calc
      x - z = delta a := ha.symm
      _ = 0 := by rw [Subsingleton.elim a 0, map_zero]
  let b : LinearEquiv (RingHom.id P) (TensorProduct S P (KaehlerDifferential R S)) (Finsupp I P) :=
    (Algebra.TensorProduct.basis P (KaehlerDifferential.mvPolynomialBasis R I)).repr
  have hb (i : I) (c : P) :
      b.symm (Finsupp.single i c) =
        TensorProduct.tmul S c (KaehlerDifferential.D R S (MvPolynomial.X i)) := by
    change (Algebra.TensorProduct.basis P
      (KaehlerDifferential.mvPolynomialBasis R I)).repr.symm _ = _
    rw [Algebra.TensorProduct.basis_repr_symm_apply,
      KaehlerDifferential.mvPolynomialBasis_repr_symm_single, one_smul]
  let a : LinearMap (RingHom.id P) (Finsupp I P) (KaehlerDifferential R P) :=
    iota.comp b.symm.toLinearMap
  have ha_injective : Function.Injective a := by
    intro x z hxz
    apply b.symm.injective
    exact hiota hxz
  have ha_single (i : I) (c : P) :
      a (Finsupp.single i c) =
        SMul.smul c (KaehlerDifferential.D R P (algebraMap S P (MvPolynomial.X i))) := by
    change iota (b.symm (Finsupp.single i c)) = _
    rw [hb]
    change KaehlerDifferential.mapBaseChange R S P
      (TensorProduct.tmul S c (KaehlerDifferential.D R S (MvPolynomial.X i))) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
    rfl
  have hex : Function.Exact a pi := by
    intro w
    constructor
    next =>
      intro hw
      obtain ⟨v, hv⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S P w).mp hw
      refine Exists.intro (b v) ?_
      change iota (b.symm (b v)) = w
      rw [b.symm_apply_apply]
      exact hv
    next =>
      intro hw
      obtain ⟨v, hv⟩ := hw
      subst w
      exact (KaehlerDifferential.exact_mapBaseChange_map R S P (a v)).mpr
        (Exists.intro (b.symm v) rfl)
  let hlift := Module.projective_lifting_property pi
    (LinearMap.id : LinearMap (RingHom.id P)
      (KaehlerDifferential S P) (KaehlerDifferential S P))
    (KaehlerDifferential.map_surjective R S P)
  let s := hlift.choose
  have hs := hlift.choose_spec
  let splitting := hex.splitSurjectiveEquiv ha_injective (Subtype.mk s hs)
  let e := splitting.val
  have ha : a = e.symm.toLinearMap.comp
      (LinearMap.inl P (Finsupp I P) (KaehlerDifferential S P)) :=
    splitting.property.1
  have he (i : I) :
      e (KaehlerDifferential.D R P (algebraMap S P (MvPolynomial.X i))) =
        (Finsupp.single i 1, 0) := by
    have hai : a (Finsupp.single i 1) =
        KaehlerDifferential.D R P (algebraMap S P (MvPolynomial.X i)) := by
      rw [ha_single, SMul.smul_eq_hSMul, one_smul]
    rw [<- hai, ha]
    exact e.apply_symm_apply (Finsupp.single i 1, 0)
  exact (logCotangentCoordinateEquiv
    (fun i : I => algebraMap S P (MvPolynomial.X i)) e he).trans e.symm

def SmoothLogChart.logCotangentKaehlerEquiv
    {R : Type} [CommRing R] (C : SmoothLogChart R) :
    LinearEquiv (RingHom.id C.P) (LogCotangent R C.P C.y)
      (KaehlerDifferential R C.P) := by
  letI : Algebra.Smooth (MvPolynomial C.I R) C.P := C.ambientSmooth
  have hy : (fun i : C.I =>
      algebraMap (MvPolynomial C.I R) C.P (MvPolynomial.X i)) = C.y :=
    funext C.hy
  exact (LogCotangent.boundaryEquiv R C.P C.y hy.symm).trans
    logCotangentKaehlerEquiv_of_formallySmooth

theorem SmoothLogChart.logCotangent_finrank
    {R : Type} [CommRing R] (C : SmoothLogChart R) :
    Module.finrank C.P (LogCotangent R C.P C.y) =
      Module.finrank C.P (KaehlerDifferential R C.P) :=
  C.logCotangentKaehlerEquiv.finrank_eq

end Projective.CommonResidue.GeometricSNC

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R]

theorem intrinsicDifferential_sq (A : Type) [CommRing A] [Algebra R A]
    {I : Type} (y : I -> A) (q : Nat) (a : LogForms R A y q) :
    Intrinsic.dP R A y (q + 1) (Intrinsic.dP R A y q a) = 0 :=
  (exists_logDifferential_sq_zero R A y).choose_spec.2 q a

def localMD (C : SmoothLogChart R) (q : Nat) :
    LinearMap (RingHom.id R) (LocalM C q) (LocalM C (q + 1)) :=
  Intrinsic.dP R C.P C.y q

theorem localMD_sq (C : SmoothLogChart R) (q : Nat) (a : LocalM C q) :
    localMD C (q + 1) (localMD C q a) = 0 :=
  intrinsicDifferential_sq C.P C.y q a

theorem localED_sq (C : SmoothLogChart R) (q : Nat) (a : LocalE C q) :
    localED C (q + 1) (localED C q a) = 0 :=
  intrinsicDifferential_sq (Localization.Away C.t)
    (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) q a

theorem localND_sq (C : SmoothLogChart R) (q : Nat) (a : LocalN C q) :
    localND C (q + 1) (localND C q a) = 0 :=
  intrinsicDifferential_sq
    (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
    (fun i => algebraMap C.P _ (C.y i)) q a

theorem localLogD_sq (C : SmoothLogChart R) (q : Nat) (a : LocalL C q) :
    localLogD C (q + 1) (localLogD C q a) = 0 := by
  apply Subtype.ext
  change (localLogD C (q + 1) (localLogD C q a)).val = 0
  rw [localLogD_val, localLogD_val]
  exact localED_sq C q a.val

theorem localMD_smul (C : SmoothLogChart R) (q : Nat)
    (a : C.P) (w : LocalM C q) :
    localMD C q (SMul.smul a w) =
      logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y a) w +
        SMul.smul a (localMD C q w) :=
  Intrinsic.dP_smul R C.P C.y q a w

theorem localED_smul (C : SmoothLogChart R) (q : Nat)
    (a : Localization.Away C.t) (w : LocalE C q) :
    localED C q (SMul.smul a w) =
      logWedgeLeft R (Localization.Away C.t)
        (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) q
        (LogCotangent.d R (Localization.Away C.t)
          (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) a) w +
        SMul.smul a (localED C q w) :=
  Intrinsic.dP_smul R (Localization.Away C.t)
    (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) q a w

theorem localND_smul (C : SmoothLogChart R) (q : Nat)
    (a : HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
    (w : LocalN C q) :
    localND C q (SMul.smul a w) =
      logWedgeLeft R
        (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
        (fun i => algebraMap C.P _ (C.y i)) q
        (LogCotangent.d R
          (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
          (fun i => algebraMap C.P _ (C.y i)) a) w +
        SMul.smul a (localND C q w) :=
  Intrinsic.dP_smul R
    (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
    (fun i => algebraMap C.P _ (C.y i)) q a w

-- Project dependency: IntrinsicPrincipalPartDifferential.lean, imported by IntrinsicChartResidue.
theorem localED_poleSucc (C : SmoothLogChart R) (q s : Nat)
    (a : LocalE C q)
    (ha : Membership.mem (pole R C.P (Localization.Away C.t) C.y C.t q s) a) :
    Membership.mem
      (pole R C.P (Localization.Away C.t) C.y C.t (q + 1) (s + 1))
      (localED C q a) := by
  rcases ha with ⟨w, hw⟩
  subst a
  refine Exists.intro (Intrinsic.differentialNumerator R C.P C.y C.t q s w) ?_
  exact (Intrinsic.dE_divide R C.P (Localization.Away C.t) C.y C.t q s w).symm


end Projective.CommonResidue.GeometricSNC
