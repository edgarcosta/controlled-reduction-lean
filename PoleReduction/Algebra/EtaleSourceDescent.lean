import PoleReduction.Algebra.SourceFinitePresentation
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.RingHom.Etale

/-!
# Source smoothness through a faithfully flat etale cover

The etale presentation lift compares first cotangent homology.
Faithful flatness descends vanishing of this homology and flatness of differentials.
Source finite presentation makes the descended differential module projective.
-/

noncomputable section

open MvPolynomial TensorProduct

local notation:50 x " IN " s:50 => Membership.mem s x
local infixr:35 " AND " => And

namespace Projective.CommonResidue

def SmoothMap {A B : Type} [CommRing A] [CommRing B] (f : RingHom A B) : Prop :=
  let : Algebra A B := f.toAlgebra
  Algebra.Smooth A B

def EtaleMap {A B : Type} [CommRing A] [CommRing B] (f : RingHom A B) : Prop :=
  let : Algebra A B := f.toAlgebra
  Algebra.Etale A B

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_etale_lift_of_surjective
    {A P Q : Type} [CommRing A] [CommRing P] [CommRing Q]
    (pi : RingHom A P) (phi : RingHom P Q)
    (hpi : Function.Surjective pi) (hphi : EtaleMap phi) :
    exists (E : Type) (_ : CommRing E) (eta : RingHom A E) (tau : RingHom E Q),
      EtaleMap eta AND Function.Surjective tau AND tau.comp eta = phi.comp pi AND
      RingHom.ker tau = Ideal.map eta (RingHom.ker pi) := by
  classical
  let : Algebra A P := pi.toAlgebra
  let : Algebra P Q := phi.toAlgebra
  let : Algebra A Q := (phi.comp pi).toAlgebra
  have : IsScalarTower A P Q := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale P Q := hphi
  have hpres := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp
    (show Algebra.Etale P Q from inferInstance)).out
  let vars := hpres.choose
  let rels := hpres.choose_spec.choose
  have := hpres.choose_spec.choose_spec.choose
  have := hpres.choose_spec.choose_spec.choose_spec.choose
  let pres := hpres.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hdim := hpres.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let := Fintype.ofFinite rels
  have : pres.HasCoeffs A := { coeffs_subset_range := fun a _ => hpi a }
  let B := pres.ModelOfHasCoeffs A
  let pp := pres.toPreSubmersivePresentation.ofHasCoeffs A
  let E := Localization.Away pp.jacobian
  let qq := Algebra.PreSubmersivePresentation.localizationAway E pp.jacobian
  let ppE := qq.comp pp
  have hunit : IsUnit ppE.jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian]
    rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    simpa only [Algebra.smul_def] using
      (IsLocalization.Away.algebraMap_isUnit pp.jacobian).mul
        (IsLocalization.Away.algebraMap_isUnit pp.jacobian)
  let ss : Algebra.SubmersivePresentation A E (Sum Unit vars) (Sum Unit rels) :=
    { toPreSubmersivePresentation := ppE, jacobian_isUnit := hunit }
  have hdim0 : ss.dimension = 0 := by
    change (qq.comp pp).dimension = 0
    rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
    have hdq : qq.dimension = 0 := Algebra.Presentation.localizationAway_dimension_zero _
    rw [hdq, zero_add]
    exact hdim
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A E :=
    ss.isStandardSmoothOfRelativeDimension hdim0
  have he : Algebra.Etale A E := inferInstance
  let gamma : RingHom B Q :=
    Ideal.Quotient.lift _ (MvPolynomial.aeval pres.val).toRingHom (by
      change Ideal.span (Set.range (pres.toPresentation.relationOfHasCoeffs A)) <=
        RingHom.ker (MvPolynomial.aeval pres.val).toRingHom
      rw [Ideal.span_le]
      intro a ha
      let i := ha.choose
      have hi := ha.choose_spec
      rw [<- hi]
      exact RingHom.mem_ker.mpr (pres.toPresentation.aeval_val_relationOfHasCoeffs A i))
  have hjac : gamma pp.jacobian = pres.jacobian := by
    rw [pp.jacobian_eq_jacobiMatrix_det]
    change MvPolynomial.aeval pres.val (pres.jacobianOfHasCoeffs A) = pres.jacobian
    exact pres.aeval_jacobianOfHasCoeffs A
  have hgamma : Function.Surjective gamma := by
    intro q
    let g := (pres.algebraMap_surjective q).choose
    have hg := (pres.algebraMap_surjective q).choose_spec
    let g0 := (MvPolynomial.map_surjective pi hpi g).choose
    have hg0 := (MvPolynomial.map_surjective pi hpi g).choose_spec
    refine Exists.intro (Ideal.Quotient.mk _ g0) ?_
    change MvPolynomial.aeval pres.val g0 = q
    change (algebraMap pres.Ring Q) g = q at hg
    change MvPolynomial.map pi g0 = g at hg0
    rw [<- hg]
    rw [Algebra.Generators.algebraMap_apply]
    rw [<- hg0]
    exact (MvPolynomial.aeval_map_algebraMap P pres.val g0).symm
  let tau : RingHom E Q :=
    IsLocalization.Away.lift (g := gamma) pp.jacobian (by
      change IsUnit (gamma pp.jacobian)
      rw [hjac]
      exact pres.jacobian_isUnit)
  have hkerGamma : RingHom.ker gamma =
      Ideal.map (algebraMap A B) (RingHom.ker pi) := by
    let F : RingHom (MvPolynomial vars A) (MvPolynomial vars P) := MvPolynomial.map pi
    let I : Ideal (MvPolynomial vars A) :=
      Ideal.span (Set.range (pres.toPresentation.relationOfHasCoeffs A))
    let mk : RingHom (MvPolynomial vars A) B := Ideal.Quotient.mk I
    have hF : Function.Surjective F := MvPolynomial.map_surjective pi hpi
    have hcomp : gamma.comp mk =
        (algebraMap pres.Ring Q).comp F := by
      apply RingHom.ext
      intro g
      change MvPolynomial.aeval pres.val g = (algebraMap pres.Ring Q) (F g)
      rw [Algebra.Generators.algebraMap_apply]
      exact (MvPolynomial.aeval_map_algebraMap P pres.val g).symm
    have hrel : Ideal.map F I = pres.ker := by
      rw [<- pres.span_range_relation_eq_ker]
      dsimp only [I]
      rw [Ideal.map_span, <- Set.range_comp]
      congr 1
      congr 1
      funext i
      exact pres.toPresentation.map_relationOfHasCoeffs A i
    have hmap : (algebraMap A B) = mk.comp MvPolynomial.C := rfl
    apply Ideal.comap_injective_of_surjective mk Ideal.Quotient.mk_surjective
    rw [RingHom.comap_ker, hcomp, <- RingHom.comap_ker]
    change Ideal.comap F pres.ker = _
    rw [<- hrel, Ideal.comap_map_of_surjective F hF,
      hmap, <- Ideal.map_map, Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change max I (RingHom.ker F) =
      max (Ideal.map MvPolynomial.C (RingHom.ker pi)) (RingHom.ker mk)
    rw [show RingHom.ker mk = I from Ideal.mk_ker]
    rw [show RingHom.ker F = Ideal.map MvPolynomial.C (RingHom.ker pi) from MvPolynomial.ker_map pi]
    exact sup_comm _ _
  have htau : tau.comp (algebraMap B E) = gamma := IsLocalization.Away.lift_comp _ _
  have hsurj : Function.Surjective tau := by
    intro q
    let b := (hgamma q).choose
    have hb := (hgamma q).choose_spec
    exact Exists.intro (algebraMap B E b) ((RingHom.congr_fun htau b).trans hb)
  have hcomp : tau.comp (algebraMap A E) = phi.comp pi := by
    rw [IsScalarTower.algebraMap_eq A B E, <- RingHom.comp_assoc, htau]
    ext a
    change MvPolynomial.aeval pres.val (MvPolynomial.C a) = algebraMap A Q a
    exact MvPolynomial.aeval_C pres.val a
  have hker : RingHom.ker tau = Ideal.map (algebraMap A E) (RingHom.ker pi) := by
    rw [IsScalarTower.algebraMap_eq A B E, <- Ideal.map_map, <- hkerGamma]
    rw [<- htau, <- RingHom.comap_ker]
    exact (IsLocalization.map_under (Submonoid.powers pp.jacobian) E (RingHom.ker tau)).symm
  exact Exists.intro E (Exists.intro inferInstance (Exists.intro (algebraMap A E)
    (Exists.intro tau (And.intro ((RingHom.etale_algebraMap (R := A) (S := E)).mpr he)
      (And.intro hsurj (And.intro hcomp hker))))))

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem extension_mapKer_liftBaseChange_bijective
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {P : Algebra.Extension R S} {Q : Algebra.Extension R T}
    (f : P.Hom Q) [Algebra P.Ring Q.Ring]
    (halg : algebraMap P.Ring Q.Ring = f.toRingHom)
    [Module.Flat P.Ring Q.Ring]
    (hker : Q.ker = Ideal.map (algebraMap P.Ring Q.Ring) P.ker) :
    Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring) := by
  let m : LinearMap (RingHom.id Q.Ring) (TensorProduct P.Ring Q.Ring P.ker) Q.Ring :=
    (AlgebraTensorModule.rid _ _ _).toLinearMap.comp
      (AlgebraTensorModule.lTensor Q.Ring Q.Ring P.ker.subtype)
  have hm : Function.Injective m :=
    (AlgebraTensorModule.rid P.Ring Q.Ring Q.Ring).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap
        (M := Q.Ring) P.ker.subtype P.ker.injective_subtype)
  have hrange : Ideal.map (algebraMap P.Ring Q.Ring) P.ker = LinearMap.range m := by
    apply le_antisymm
    next =>
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      refine Exists.intro (TensorProduct.tmul P.Ring 1 (Subtype.mk x hx)) ?_
      simp [m, Algebra.smul_def]
    next =>
      intro a ha
      refine Exists.elim ha (fun x hx => ?_)
      rw [<- hx]
      clear hx ha a
      induction x with
      | add x y hx hy => simpa only [map_add] using Ideal.add_mem _ hx hy
      | tmul s x =>
        have hh : m (TensorProduct.tmul P.Ring s x) =
            s * m (TensorProduct.tmul P.Ring 1 x) := by simp [m]
        rw [hh]
        apply Ideal.mul_mem_left
        simpa [m, Algebra.smul_def] using Ideal.mem_map_of_mem (algebraMap P.Ring Q.Ring) x.2
  let F := (f.mapKer halg).liftBaseChange Q.Ring
  have hF : Q.ker.subtype.comp F = m := by
    ext x
    simp [F, m, Algebra.Extension.Hom.mapKer_apply_coe, <- halg, Algebra.smul_def]
  constructor
  next =>
    intro x y hxy
    apply hm
    rw [<- hF]
    exact congrArg Q.ker.subtype hxy
  next =>
    intro x
    have hx : x.1 IN LinearMap.range m := by rw [<- hrange, <- hker]; exact x.2
    let y := hx.choose
    have hy := hx.choose_spec
    refine Exists.intro y (Subtype.ext ?_)
    change (Q.ker.subtype.comp F) y = x.1
    rwa [hF]

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem nonempty_tensorH1CotangentEquiv_of_etale
    {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra.Etale P Q] :
    Nonempty (LinearEquiv (RingHom.id Q)
      (TensorProduct P Q (Algebra.H1Cotangent R P)) (Algebra.H1Cotangent R Q)) := by
  let A : Algebra.Extension R P := (Algebra.Generators.self R P).toExtension
  have hlift := exists_etale_lift_of_surjective (algebraMap A.Ring P) (algebraMap P Q)
    A.algebraMap_surjective ((RingHom.etale_algebraMap (R := P) (S := Q)).mpr inferInstance)
  let E := hlift.choose
  let := hlift.choose_spec.choose
  let eta := hlift.choose_spec.choose_spec.choose
  let tau := hlift.choose_spec.choose_spec.choose_spec.choose
  have heta := hlift.choose_spec.choose_spec.choose_spec.choose_spec.1
  have htau := hlift.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hcomp := hlift.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hker := hlift.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
  let : Algebra A.Ring E := eta.toAlgebra
  let : Algebra R E := (eta.comp (algebraMap R A.Ring)).toAlgebra
  have : IsScalarTower R A.Ring E := IsScalarTower.of_algebraMap_eq' rfl
  let tauA : AlgHom R E Q := {
    tau with
    commutes' := by
      intro r
      change tau (eta (algebraMap R A.Ring r)) = algebraMap R Q r
      have hc := RingHom.congr_fun hcomp (algebraMap R A.Ring r)
      change tau (eta (algebraMap R A.Ring r)) =
        algebraMap P Q (algebraMap A.Ring P (algebraMap R A.Ring r)) at hc
      rw [<- IsScalarTower.algebraMap_apply R A.Ring P,
        <- IsScalarTower.algebraMap_apply R P Q] at hc
      exact hc }
  let B : Algebra.Extension R Q := .ofSurjective tauA htau
  let f : A.Hom B := {
    toRingHom := eta
    toRingHom_algebraMap := by intro r; rfl
    algebraMap_toRingHom := RingHom.congr_fun hcomp }
  have : Algebra.Etale A.Ring E := heta
  have : Algebra.FormallySmooth R A.Ring :=
    inferInstanceAs (Algebra.FormallySmooth R (MvPolynomial P R))
  have : Algebra.FormallySmooth R B.Ring := Algebra.FormallySmooth.comp R A.Ring E
  let : Algebra A.Ring B.Ring := (inferInstance : Algebra A.Ring E)
  have : Module.Flat A.Ring B.Ring := (inferInstance : Module.Flat A.Ring E)
  have hker' : B.ker = Ideal.map (algebraMap A.Ring B.Ring) A.ker := hker
  let e := Algebra.Extension.tensorH1CotangentOfFormallyEtale f rfl
    ((RingHom.formallyEtale_algebraMap (R := A.Ring) (S := E)).mpr inferInstance)
    (extension_mapKer_liftBaseChange_bijective f rfl hker')
  exact Nonempty.intro (e.trans B.equivH1CotangentOfFormallySmooth)

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem smooth_of_faithfullyFlat_etale_of_finitePresentation
    {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Module.FaithfullyFlat P Q] [Algebra.Etale P Q]
    [Algebra.Smooth R Q] [Algebra.FinitePresentation R P] :
    Algebra.Smooth R P := by
  have he := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P Q
  have : Module.Flat Q (TensorProduct P Q (KaehlerDifferential R P)) :=
    Module.Flat.of_linearEquiv he
  have : Module.Flat P (KaehlerDifferential R P) :=
    Module.Flat.of_flat_tensorProduct _ _ Q
  have hp : Module.Projective P (KaehlerDifferential R P) :=
    Module.Flat.projective_of_finitePresentation
  have : Subsingleton (TensorProduct P Q (Algebra.H1Cotangent R P)) :=
    (Classical.choice
      (nonempty_tensorH1CotangentEquiv_of_etale (R := R) (P := P) (Q := Q))).subsingleton
  have h1 : Subsingleton (Algebra.H1Cotangent R P) :=
    Module.FaithfullyFlat.lTensor_reflects_triviality P Q _
  refine Algebra.Smooth.mk ?_ inferInstance
  rw [Algebra.formallySmooth_iff]
  exact And.intro hp h1


theorem smooth_of_faithfullyFlat_etale
    {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Module.FaithfullyFlat P Q] [Algebra.Etale P Q] [Algebra.Smooth R Q] :
    Algebra.Smooth R P := by
  have : Algebra.FinitePresentation R P :=
    finitePresentation_of_faithfullyFlat_etale_comp (Q := Q)
  exact smooth_of_faithfullyFlat_etale_of_finitePresentation (Q := Q)

theorem smoothMap_of_faithfullyFlat_etale
    {R P Q : Type}
    [CommRing R] [CommRing P] [CommRing Q]
    (rho : RingHom R P) (phi : RingHom P Q)
    (hphi : EtaleMap phi)
    (hff : letI : Algebra P Q := phi.toAlgebra
      Module.FaithfullyFlat P Q)
    (hcomp : SmoothMap (phi.comp rho)) : SmoothMap rho := by
  let : Algebra R P := rho.toAlgebra
  let : Algebra P Q := phi.toAlgebra
  let : Algebra R Q := (phi.comp rho).toAlgebra
  have : IsScalarTower R P Q := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale P Q := hphi
  have : Module.FaithfullyFlat P Q := hff
  have : Algebra.Smooth R Q := hcomp
  exact smooth_of_faithfullyFlat_etale (Q := Q)

end Projective.CommonResidue
