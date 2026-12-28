import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartTransport
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarExtension
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicPrincipalPartDifferential

/-! The intrinsic residue and differential on smooth logarithmic charts. -/

noncomputable section

attribute [local irreducible] Projective.CommonResidue.Intrinsic.residueEquiv
  Projective.CommonResidue.Intrinsic.resL

namespace Projective.CommonResidue.GeometricSNC

local notation:50 x " IN " s:50 => Membership.mem s x
local infixl:68 " JOIN " => Max.max

attribute [local irreducible] classOf logGenerator logPullback logFormMap
  Intrinsic.dP logWedgeLeft

variable {R : Type} [CommRing R] (C : SmoothLogChart R)

def localED (q : Nat) : LinearMap (RingHom.id R) (LocalE C q) (LocalE C (q + 1)) :=
  Intrinsic.dP R (Localization.Away C.t)
    (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) q

def localND (q : Nat) : LinearMap (RingHom.id R) (LocalN C q) (LocalN C (q + 1)) :=
  Intrinsic.dP R (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
    (fun i => algebraMap C.P _ (C.y i)) q

def localRes (q : Nat) : LinearMap (RingHom.id R) (LocalL C (q + 1)) (LocalN C q) :=
  Intrinsic.resL R C.P (Localization.Away C.t) C.y C.t C.hy C.transverseRegular q

theorem localED_logWedge (q : Nat) (w : LocalM C q) :
    localED C (q + 1) (logWedge R C.P (Localization.Away C.t) C.y C.t q w) =
      logWedge R C.P (Localization.Away C.t) C.y C.t (q + 1)
        (-(Intrinsic.dP R C.P C.y q w)) := by
  have hd : Intrinsic.dP R C.P C.y (q + 1)
      (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w) =
      -(logWedgeLeft R C.P C.y (q + 1) (LogCotangent.d R C.P C.y C.t)
        (Intrinsic.dP R C.P C.y q w)) :=
    dP_wedge_generator R C.P C.y q (.inl C.t) w
  have hn : Intrinsic.differentialNumerator R C.P C.y C.t (q + 1) 1
      (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w) =
      HSMul.hSMul C.t (logWedgeLeft R C.P C.y (q + 1)
        (LogCotangent.d R C.P C.y C.t) (-(Intrinsic.dP R C.P C.y q w))) := by
    simp only [Intrinsic.differentialNumerator, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, hd, logWedgeLeft_self, one_smul, sub_zero, map_neg]
  change Intrinsic.dP R _ _ (q + 1)
    (divide R C.P (Localization.Away C.t) C.y C.t (q + 1) 1
      (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w)) = _
  rw [Intrinsic.dE_divide R C.P (Localization.Away C.t) C.y C.t, hn, divide_succ_mul]
  rfl

theorem localED_mem_L (q : Nat) (a : LocalE C q) (ha : a IN L R C.P
    (Localization.Away C.t) C.y C.t q) :
    localED C q a IN L R C.P (Localization.Away C.t) C.y C.t (q + 1) := by
  cases q with
  | zero =>
      cases ha with
      | intro w hw =>
        have hr : reg R C.P (Localization.Away C.t) C.y 0 w = a := by
          simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
        rw [<- hr]
        apply Submodule.mem_sup_left
        exact Exists.intro (Intrinsic.dP R C.P C.y 0 w)
          (Intrinsic.logFormMap_dP R C.P C.y (Localization.Away C.t) 0 w)
  | succ q =>
      cases Submodule.mem_sup.mp ha with
      | intro a hParts67 =>
        cases hParts67 with
        | intro ha hParts67 =>
          cases hParts67 with
          | intro b hParts67 =>
            cases hParts67 with
            | intro hb hx =>
              cases ha with
              | intro a hParts68 =>
                rcases hParts68 with rfl
                cases hb with
                | intro b hParts69 =>
                  rcases hParts69 with rfl
                  rw [<- hx, map_add, localED_logWedge C]
                  apply Submodule.add_mem
                  next =>
                    apply Submodule.mem_sup_left
                    exact Exists.intro (Intrinsic.dP R C.P C.y (q + 1) a)
                      (Intrinsic.logFormMap_dP R C.P C.y (Localization.Away C.t) (q + 1) a)
                  next =>
                    exact Submodule.mem_sup_right (Exists.intro _ rfl)

def localLogD (q : Nat) : LinearMap (RingHom.id R) (LocalL C q) (LocalL C (q + 1)) :=
  ((localED C q).comp
    ((L R C.P (Localization.Away C.t) C.y C.t q).subtype.restrictScalars R)).codRestrict
      ((L R C.P (Localization.Away C.t) C.y C.t (q + 1)).restrictScalars R)
      (fun a => localED_mem_L C q a.val a.property)

theorem localLogD_val (q : Nat) (x : LocalL C q) :
    (localLogD C q x).val = localED C q x.val := rfl

attribute [local irreducible] localLogD localRes

theorem classOf_regular (q : Nat) (w : LocalM C q) :
    classOf R C.P (Localization.Away C.t) C.y q
      (reg R C.P (Localization.Away C.t) C.y q w) = 0 :=
  by
    unfold classOf
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Exists.intro w rfl)

theorem classOf_regular_add (q : Nat) (w : LocalM C q) (a : LocalE C q) :
    classOf R C.P (Localization.Away C.t) C.y q
      (reg R C.P (Localization.Away C.t) C.y q w + a) =
        classOf R C.P (Localization.Away C.t) C.y q a := by
  exact ((classOf R C.P (Localization.Away C.t) C.y q).map_add _ a).trans
    ((congrArg (fun z => z + classOf R C.P (Localization.Away C.t) C.y q a)
      (classOf_regular C q w)).trans (zero_add _))

theorem localRes_eq_logFormMap (q : Nat) (a : LocalL C (q + 1)) (w : LocalM C q)
    (hw : classOf R C.P (Localization.Away C.t) C.y (q + 1) a.val =
      logGenerator R C.P (Localization.Away C.t) C.y C.t q w) :
    localRes C q a = logFormMap R C.P C.y
      (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) q w := by
  have h : logClass R C.P (Localization.Away C.t) C.y C.t q a =
      logGeneratorInRange R C.P (Localization.Away C.t) C.y C.t q w := Subtype.ext hw
  unfold localRes Intrinsic.resL
  change Intrinsic.residueEquiv R C.P (Localization.Away C.t) C.y C.t
    C.hy C.transverseRegular q (logClass R C.P (Localization.Away C.t) C.y C.t q a) = _
  exact (congrArg (Intrinsic.residueEquiv R C.P (Localization.Away C.t) C.y C.t
    C.hy C.transverseRegular q) h).trans
      (Intrinsic.residue_generator R C.P (Localization.Away C.t) C.y C.t
        C.hy C.transverseRegular q w)

theorem localQuotientD_logGenerator (q : Nat) (w : LocalM C q) :
    Intrinsic.quotientD R C.P (Localization.Away C.t) C.y (q + 1)
      (logGenerator R C.P (Localization.Away C.t) C.y C.t q w) =
      logGenerator R C.P (Localization.Away C.t) C.y C.t (q + 1)
        (-(Intrinsic.dP R C.P C.y q w)) := by
  unfold logGenerator
  simp only [LinearMap.comp_apply, Intrinsic.quotientD_classOf]
  exact congrArg (classOf R C.P (Localization.Away C.t) C.y (q + 2))
    (localED_logWedge C q w)

theorem local_residue_d (q : Nat) (x : LocalL C (q + 1)) :
    localRes C (q + 1) (localLogD C (q + 1) x) =
      -localND C q (localRes C q x) := by
  have hh : Exists (fun w : LocalM C q =>
      logGenerator R C.P (Localization.Away C.t) C.y C.t q w =
        classOf R C.P (Localization.Away C.t) C.y (q + 1) x.val) :=
    (mem_L_iff R C.P (Localization.Away C.t) C.y C.t q x.val).mp x.property
  cases hh with
  | intro w hw =>
    have hd : classOf R C.P (Localization.Away C.t) C.y (q + 2)
        (localLogD C (q + 1) x).val =
          logGenerator R C.P (Localization.Away C.t) C.y C.t (q + 1)
            (-(Intrinsic.dP R C.P C.y q w)) := by
      rw [localLogD_val C]
      exact (Intrinsic.quotientD_classOf R C.P (Localization.Away C.t) C.y
        (q + 1) x.val).symm.trans
          ((congrArg (Intrinsic.quotientD R C.P (Localization.Away C.t) C.y (q + 1))
            hw.symm).trans (localQuotientD_logGenerator C q w))
    have hn : logFormMap R C.P C.y
        (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) (q + 1)
        (-(Intrinsic.dP R C.P C.y q w)) =
        -(localND C q (logFormMap R C.P C.y
          (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) q w)) :=
      ((logFormMap R C.P C.y
        (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) (q + 1)).map_neg _).trans
          (congrArg Neg.neg (Intrinsic.logFormMap_dP R C.P C.y
            (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) q w))
    exact (localRes_eq_logFormMap C (q + 1) _ _ hd).trans
      (hn.trans (congrArg (fun a => -(localND C q a))
        (localRes_eq_logFormMap C q x w hw.symm).symm))

theorem local_residue_d_zero (x : LocalL C 0) :
    localRes C 0 (localLogD C 0 x) = 0 := by
  have hmem : x.val IN pole R C.P (Localization.Away C.t) C.y C.t 0 0 := x.property
  cases hmem with
  | intro w hw =>
    have hr : reg R C.P (Localization.Away C.t) C.y 0 w = x.val := by
      simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
    have hc : classOf R C.P (Localization.Away C.t) C.y 1 (localLogD C 0 x).val =
        logGenerator R C.P (Localization.Away C.t) C.y C.t 0 0 := by
      rw [localLogD_val C 0 x]
      have hd : localED C 0 (reg R C.P (Localization.Away C.t) C.y 0 w) =
          reg R C.P (Localization.Away C.t) C.y 1 (Intrinsic.dP R C.P C.y 0 w) :=
        (Intrinsic.logFormMap_dP R C.P C.y (Localization.Away C.t) 0 w).symm
      exact (congrArg (fun a => classOf R C.P (Localization.Away C.t) C.y 1
        (localED C 0 a)) hr).symm.trans
          ((congrArg (classOf R C.P (Localization.Away C.t) C.y 1) hd).trans
            ((classOf_regular C 1 _).trans
              (map_zero (logGenerator R C.P (Localization.Away C.t) C.y C.t 0)).symm))
    exact (localRes_eq_logFormMap C 0 _ _ hc).trans
      (map_zero (logFormMap R C.P C.y
        (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) 0))



theorem localL_decomposition (q : Nat) (x : LocalL C (q + 1)) :
    Exists (fun a : LocalM C (q + 1) => Exists (fun w : LocalM C q =>
      reg R C.P (Localization.Away C.t) C.y (q + 1) a +
        logWedge R C.P (Localization.Away C.t) C.y C.t q w = x.val)) := by
  cases Submodule.mem_sup.mp x.property with
  | intro a hParts185 =>
    cases hParts185 with
    | intro ha hParts185 =>
      cases hParts185 with
      | intro b hParts185 =>
        cases hParts185 with
        | intro hb hx =>
          cases ha with
          | intro a hParts186 =>
            rcases hParts186 with rfl
            cases hb with
            | intro w hParts187 =>
              rcases hParts187 with rfl
              exact Exists.intro a (Exists.intro w hx)

namespace LocalChartMap

variable {C C' : SmoothLogChart R} (f : LocalChartMap C C')

theorem pullE_reg (q : Nat) (w : LocalM C q) :
    f.pullE q (reg R C.P (Localization.Away C.t) C.y q w) =
      reg R C'.P (Localization.Away C'.t) C'.y q (f.pullM q w) := by
  let yA := fun i => algebraMap C.P (Localization.Away C.t) (C.y i)
  let zA := fun i => algebraMap C'.P (Localization.Away C'.t) (C'.y i)
  let alpha := IsScalarTower.toAlgHom R C.P (Localization.Away C.t)
  let beta := IsScalarTower.toAlgHom R C'.P (Localization.Away C'.t)
  let theta := f.onLocalization.comp alpha
  have htheta : forall i, IsBoundaryMultiple zA (theta (C.y i)) :=
    fun i => f.boundaryLocalization.boundaryMultiple i
  have hcomp : theta = beta.comp f.phi := by
    apply AlgHom.ext
    exact f.onLocalization_algebraMap
  have h1 := logPullback_comp C.y yA zA alpha f.onLocalization theta
    (fun i => isBoundaryMultiple_self yA i) f.boundaryLocalization.boundaryMultiple
    htheta rfl C'.localization_boundary_regular q w
  have h2 := logPullback_comp C.y C'.y zA f.phi beta theta
    f.boundary.boundaryMultiple (fun i => isBoundaryMultiple_self zA i) htheta hcomp
    C'.localization_boundary_regular q w
  have hs := logPullback_algebraMap (R := R) (B := Localization.Away C.t) C.y
    C.localization_boundary_regular q w
  have ht := logPullback_algebraMap (R := R) (B := Localization.Away C'.t) C'.y
    C'.localization_boundary_regular q (f.pullM q w)
  exact (congrArg (f.pullE q) hs.symm).trans (h1.trans (h2.symm.trans ht))

theorem pullN_logFormMap (q : Nat) (w : LocalM C q) :
    f.pullN q (logFormMap R C.P C.y
      (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) q w) =
      logFormMap R C'.P C'.y
        (HasQuotient.Quotient C'.P (Ideal.span ({C'.t} : Set C'.P))) q (f.pullM q w) := by
  let A := HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))
  let B := HasQuotient.Quotient C'.P (Ideal.span ({C'.t} : Set C'.P))
  let yA := fun i => algebraMap C.P A (C.y i)
  let zA := fun i => algebraMap C'.P B (C'.y i)
  let alpha := IsScalarTower.toAlgHom R C.P A
  let beta := IsScalarTower.toAlgHom R C'.P B
  let theta := f.onQuotient.comp alpha
  have htheta : forall i, IsBoundaryMultiple zA (theta (C.y i)) :=
    fun i => f.boundaryQuotient.boundaryMultiple i
  have hcomp : theta = beta.comp f.phi := by
    apply AlgHom.ext
    exact f.onQuotient_algebraMap
  have h1 := logPullback_comp C.y yA zA alpha f.onQuotient theta
    (fun i => isBoundaryMultiple_self yA i) f.boundaryQuotient.boundaryMultiple
    htheta rfl C'.quotient_boundary_regular q w
  have h2 := logPullback_comp C.y C'.y zA f.phi beta theta
    f.boundary.boundaryMultiple (fun i => isBoundaryMultiple_self zA i) htheta hcomp
    C'.quotient_boundary_regular q w
  have hs := logPullback_algebraMap (R := R) (B := A) C.y
    C.quotient_boundary_regular q w
  have ht := logPullback_algebraMap (R := R) (B := B) C'.y
    C'.quotient_boundary_regular q (f.pullM q w)
  exact (congrArg (f.pullN q) hs.symm).trans (h1.trans (h2.symm.trans ht))

theorem pullE_smul (q : Nat) (a : C.P) (w : LocalE C q) :
    f.pullE q (HSMul.hSMul a w) = HSMul.hSMul (f.phi a) (f.pullE q w) := by
  let yA := fun i => algebraMap C.P (Localization.Away C.t) (C.y i)
  let zA := fun i => algebraMap C'.P (Localization.Away C'.t) (C'.y i)
  have hm := logPullback_smul yA zA f.onLocalization
    f.boundaryLocalization.boundaryMultiple q (algebraMap C.P (Localization.Away C.t) a) w
  rw [f.onLocalization_algebraMap a] at hm
  exact (congrArg (f.pullE q)
    (IsScalarTower.algebraMap_smul (Localization.Away C.t) a w).symm).trans
      (hm.trans (IsScalarTower.algebraMap_smul (Localization.Away C'.t) (f.phi a) _))

theorem pullM_wedge_d (q : Nat) (a : C.P) (w : LocalM C q) :
    f.pullM (q + 1) (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y a) w) =
      logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y (f.phi a))
        (f.pullM q w) :=
  logPullback_wedge_d _ _ _ _ q a w

theorem transverse_logWedge_relation (q : Nat) (w : LocalM C q) : HSMul.hSMul (f.phi C.t)
      (logWedge R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) +
        reg R C'.P (Localization.Away C'.t) C'.y (q + 1)
          (HSMul.hSMul ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)
            (logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y f.transverseUnit.val) (f.pullM
              q w)))) =
      reg R C'.P (Localization.Away C'.t) C'.y (q + 1)
        (logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y (f.phi C.t)) (f.pullM q w)) := by
  have hden' : HSMul.hSMul C'.t
      (logWedge R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w)) =
      reg R C'.P (Localization.Away C'.t) C'.y (q + 1)
        (logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y C'.t) (f.pullM q w)) := by
    simpa only [logWedge, LinearMap.comp_apply, pow_one] using
      divide_denom R C'.P (Localization.Away C'.t) C'.y C'.t (q + 1) 1
        (logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y C'.t) (f.pullM q w))
  simp only [f.transverseEquation, Derivation.leibniz, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, mul_smul]
  have hc : f.transverseUnit.val *
      (C'.t * ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)) = C'.t := by
    calc
      _ = C'.t * (f.transverseUnit.val *
          ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)) := by ring
      _ = C'.t := by rw [Units.mul_inv, mul_one]
  congr 1
  next =>
    exact congrArg (fun a : LocalE C' (q + 1) => HSMul.hSMul f.transverseUnit.val a) hden'
  next =>
    simp only [smul_smul, hc]

theorem pullE_logWedge (q : Nat) (w : LocalM C q) :
    f.pullE (q + 1) (logWedge R C.P (Localization.Away C.t) C.y C.t q w) =
      logWedge R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) +
        reg R C'.P (Localization.Away C'.t) C'.y (q + 1)
          (HSMul.hSMul ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)
            (logWedgeLeft R C'.P C'.y q
              (LogCotangent.d R C'.P C'.y f.transverseUnit.val) (f.pullM q w))) := by
  let v := f.transverseUnit
  let z := f.pullM q w
  have hden : HSMul.hSMul C.t
      (logWedge R C.P (Localization.Away C.t) C.y C.t q w) =
      reg R C.P (Localization.Away C.t) C.y (q + 1)
        (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w) := by
    simpa only [logWedge, LinearMap.comp_apply, pow_one] using
      divide_denom R C.P (Localization.Away C.t) C.y C.t (q + 1) 1
        (logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w)
  have hmul := f.transverse_logWedge_relation q w
  have hinj : IsSMulRegular (LocalE C' (q + 1)) (f.phi C.t) :=
    (isSMulRegular_algebraMap_iff (Localization.Away C'.t)).mp
      ((localizationTransport_isUnit f.phi C.t C'.t v f.transverseEquation).isSMulRegular _)
  apply hinj
  exact (f.pullE_smul (q + 1) C.t
    (logWedge R C.P (Localization.Away C.t) C.y C.t q w)).symm.trans
      ((congrArg (f.pullE (q + 1)) hden).trans
        ((f.pullE_reg (q + 1) _).trans
          ((congrArg (reg R C'.P (Localization.Away C'.t) C'.y (q + 1))
            (f.pullM_wedge_d q C.t w)).trans hmul.symm)))

theorem pullE_mem_L (q : Nat) (a : LocalE C q)
    (ha : a IN L R C.P (Localization.Away C.t) C.y C.t q) :
    f.pullE q a IN L R C'.P (Localization.Away C'.t) C'.y C'.t q := by
  cases q with
  | zero =>
      cases ha with
      | intro w hw =>
        have hr : reg R C.P (Localization.Away C.t) C.y 0 w = a := by
          simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
        refine Exists.intro (f.pullM 0 w) ?_
        simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul,
          <- hr] using (f.pullE_reg 0 w).symm
  | succ q =>
      cases Submodule.mem_sup.mp ha with
      | intro a hParts332 =>
        cases hParts332 with
        | intro ha hParts332 =>
          cases hParts332 with
          | intro b hParts332 =>
            cases hParts332 with
            | intro hb hx =>
              cases ha with
              | intro a hParts333 =>
                rcases hParts333 with rfl
                cases hb with
                | intro w hParts334 =>
                  rcases hParts334 with rfl
                  rw [<- hx, map_add]
                  apply Submodule.add_mem
                  next =>
                    rw [f.pullE_reg (q + 1) a]
                    exact Submodule.mem_sup_left (Exists.intro _ rfl)
                  next =>
                    have hm : logWedge R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) +
                        reg R C'.P (Localization.Away C'.t) C'.y (q + 1)
                          (HSMul.hSMul ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)
                            (logWedgeLeft R C'.P C'.y q
                              (LogCotangent.d R C'.P C'.y f.transverseUnit.val) (f.pullM q w)))  IN
                          L R C'.P (Localization.Away C'.t) C'.y C'.t (q + 1) :=
                      Submodule.add_mem _ (Submodule.mem_sup_right (Exists.intro _ rfl))
                        (Submodule.mem_sup_left (Exists.intro _ rfl))
                    exact (congrArg (fun a : LocalE C' (q + 1) =>
                      a IN L R C'.P (Localization.Away C'.t) C'.y C'.t (q + 1))
                        (f.pullE_logWedge q w)).mpr hm

def pullLog (q : Nat) : LinearMap (RingHom.id R) (LocalL C q) (LocalL C' q) :=
  ((f.pullE q).comp
    ((L R C.P (Localization.Away C.t) C.y C.t q).subtype.restrictScalars R)).codRestrict
      ((L R C'.P (Localization.Away C'.t) C'.y C'.t q).restrictScalars R)
      (fun a => f.pullE_mem_L q a.val a.property)

theorem classOf_pullE_logWedge (q : Nat) (w : LocalM C q) :
    classOf R C'.P (Localization.Away C'.t) C'.y (q + 1)
      (f.pullE (q + 1) (logWedge R C.P (Localization.Away C.t) C.y C.t q w)) =
      logGenerator R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) := by
  let cls := classOf R C'.P (Localization.Away C'.t) C'.y (q + 1)
  let normal := logWedge R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w)
  let correction := HSMul.hSMul ((Inv.inv f.transverseUnit : Units C'.P) : C'.P)
    (logWedgeLeft R C'.P C'.y q (LogCotangent.d R C'.P C'.y f.transverseUnit.val)
      (f.pullM q w))
  have hn : cls normal = logGenerator R C'.P (Localization.Away C'.t) C'.y C'.t q
      (f.pullM q w) := by unfold logGenerator; rfl
  exact (congrArg cls (f.pullE_logWedge q w)).trans
    ((cls.map_add normal (reg R C'.P (Localization.Away C'.t) C'.y (q + 1) correction)).trans
      ((congrArg (fun a => cls normal + a) (classOf_regular C' (q + 1) correction)).trans
        ((add_zero _).trans hn)))

theorem classOf_pullE_decomposed (q : Nat) (a : LocalM C (q + 1)) (w : LocalM C q) :
    classOf R C'.P (Localization.Away C'.t) C'.y (q + 1)
      (f.pullE (q + 1) (reg R C.P (Localization.Away C.t) C.y (q + 1) a +
        logWedge R C.P (Localization.Away C.t) C.y C.t q w)) =
      logGenerator R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) := by
  let cls := classOf R C'.P (Localization.Away C'.t) C'.y (q + 1)
  have ha := congrArg (fun a : LocalE C' (q + 1) => a +
    f.pullE (q + 1) (logWedge R C.P (Localization.Away C.t) C.y C.t q w))
      (f.pullE_reg (q + 1) a)
  exact (congrArg cls ((f.pullE (q + 1)).map_add _ _)).trans
    ((congrArg cls ha).trans
      ((classOf_regular_add C' (q + 1) (f.pullM (q + 1) a) _).trans
        (f.classOf_pullE_logWedge q w)))

theorem pullLog_val (q : Nat) (a : LocalL C q) :
    (f.pullLog q a).val = f.pullE q a.val := rfl

attribute [local irreducible] pullLog

end LocalChartMap

variable {C C' : SmoothLogChart R} (f : LocalChartMap C C')

theorem local_residue_natural (q : Nat) (x : LocalL C (q + 1)) :
    localRes C' q (f.pullLog (q + 1) x) = f.pullN q (localRes C q x) := by
  have hh : Exists (fun a : LocalM C (q + 1) => Exists (fun w : LocalM C q =>
      reg R C.P (Localization.Away C.t) C.y (q + 1) a +
        logWedge R C.P (Localization.Away C.t) C.y C.t q w = x.val)) :=
    localL_decomposition C q x
  cases hh with
  | intro a hh =>
    cases hh with
    | intro w hx =>
      have hc : classOf R C.P (Localization.Away C.t) C.y (q + 1) x.val =
          logGenerator R C.P (Localization.Away C.t) C.y C.t q w := by
        rw [<- hx, classOf_regular_add C (q + 1) a]
        unfold logGenerator
        rfl
      have hd : classOf R C'.P (Localization.Away C'.t) C'.y (q + 1)
          (f.pullLog (q + 1) x).val =
            logGenerator R C'.P (Localization.Away C'.t) C'.y C'.t q (f.pullM q w) :=
        (congrArg (classOf R C'.P (Localization.Away C'.t) C'.y (q + 1))
          (f.pullLog_val (q + 1) x)).trans ((congrArg (fun a : LocalE C (q + 1) =>
          classOf R C'.P (Localization.Away C'.t) C'.y (q + 1) (f.pullE (q + 1) a))
            hx.symm).trans (f.classOf_pullE_decomposed q a w))
      exact (localRes_eq_logFormMap C' q _ _ hd).trans
        ((f.pullN_logFormMap q w).symm.trans
          (congrArg (f.pullN q) (localRes_eq_logFormMap C q x w hc).symm))

end Projective.CommonResidue.GeometricSNC
