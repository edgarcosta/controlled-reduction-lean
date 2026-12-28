import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartData
import PoleReduction.DifferentialForms.CommonResidue.LogChartHom
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicDifferential

/-! Intrinsic pullback for boundary frames on smooth chart rings. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

variable {R P Q T I J H : Type} [CommRing R] [CommRing P] [CommRing Q] [CommRing T]
  [Algebra R P] [Algebra R Q] [Algebra R T]

structure BoundaryFrameMap (y : I -> P) (z : J -> Q) (phi : AlgHom R P Q) where
  target : I -> Option J
  unit : I -> Units Q
  equation : forall i, phi (y i) = (unit i).val *
    (match target i with | none => 1 | some j => z j)

variable {y : I -> P} {z : J -> Q} {w : H -> T} {phi : AlgHom R P Q}

namespace BoundaryFrameMap

theorem boundaryMultiple (F : BoundaryFrameMap y z phi) (i : I) :
    IsBoundaryMultiple z (phi (y i)) := by
  cases h : F.target i with
  | none =>
      apply Or.inl
      rw [F.equation i, h, mul_one]
      exact (F.unit i).isUnit
  | some j => exact Or.inr (Exists.intro j
      (Exists.intro (F.unit i) ((F.equation i).trans (by rw [h]))))

end BoundaryFrameMap

def wedgeFin (q : Nat) (s : Fin q -> LogCotangent R Q z) : LogForms R Q z q :=
  (exteriorPower.alternatingMapLinearEquiv.symm
    (LinearMap.id : LinearMap (RingHom.id Q) (LogForms R Q z q) (LogForms R Q z q))) s

def slot (F : BoundaryFrameMap y z phi) : Sum P I -> LogCotangent R Q z
  | .inl a => LogCotangent.d R Q z (phi a)
  | .inr i =>
      (match F.target i with | none => 0 | some j => LogCotangent.dlog R Q z j) +
        HSMul.hSMul ((Inv.inv (F.unit i) : Units Q) : Q)
          (LogCotangent.d R Q z (F.unit i).val)

def pull (F : BoundaryFrameMap y z phi) (q : Nat) :
    LinearMap (RingHom.id R) (LogForms R P y q) (LogForms R Q z q) :=
  logPullback y z phi F.boundaryMultiple q

theorem slot_boundarySymbol (F : BoundaryFrameMap y z phi)
    (hz : forall j, IsSMulRegular (LogCotangent R Q z) (z j)) (i : I) :
    slot F (.inr i) = boundarySymbol (R := R) z (phi (y i)) := by
  apply boundarySymbol_unique z hz _ (F.boundaryMultiple i)
  rw [F.equation i]
  cases h : F.target i with
  | none =>
      simp only [slot, h, zero_add, mul_one, smul_smul, Units.mul_inv, one_smul]
  | some j =>
      simpa only [slot, h] using unit_mul_boundary_relation (R := R) z (F.unit i) j

theorem pull_generator (F : BoundaryFrameMap y z phi)
    (hz : forall j, IsSMulRegular (LogCotangent R Q z) (z j))
    (q : Nat) (a : P) (v : Fin q -> Sum P I) :
    pull F q (weightedLogWedge R P y q a v) =
      HSMul.hSMul (phi a) (wedgeFin q (fun k => slot F (v k))) := by
  rw [pull, logPullback_weightedLogWedge]
  congr 2
  funext k
  cases v k with
  | inl b => rfl
  | inr i => exact (slot_boundarySymbol F hz i).symm

def identityFrameMap (y : I -> P) : BoundaryFrameMap y y (AlgHom.id R P) where
  target := Option.some
  unit := fun _ => 1
  equation := fun _ => (one_mul _).symm

def composeFrameMaps (F : BoundaryFrameMap y z phi) {psi : AlgHom R Q T}
    (F' : BoundaryFrameMap z w psi) : BoundaryFrameMap y w (psi.comp phi) where
  target := fun i => (F.target i).bind F'.target
  unit := fun i => Units.map psi.toMonoidHom (F.unit i) *
    (match F.target i with | none => 1 | some j => F'.unit j)
  equation := by
    intro i
    change psi (phi (y i)) = _
    rw [F.equation, map_mul]
    cases h : F.target i with
    | none => simp
    | some j => simp [F'.equation, mul_assoc]

theorem pull_comp (F : BoundaryFrameMap y z phi) (psi : AlgHom R Q T)
    (F' : BoundaryFrameMap z w psi)
    (hw : forall j, IsSMulRegular (LogCotangent R T w) (w j)) (q : Nat) :
    pull (composeFrameMaps F F') q = (pull F' q).comp (pull F q) := by
  apply LinearMap.ext
  intro a
  exact (logPullback_comp y z w phi psi (psi.comp phi)
    F.boundaryMultiple F'.boundaryMultiple (composeFrameMaps F F').boundaryMultiple
    rfl hw q a).symm

theorem pull_id (y : I -> P)
    (hy : forall i, IsSMulRegular (LogCotangent R P y) (y i)) (q : Nat) :
    pull (identityFrameMap (R := R) y) q = LinearMap.id := by
  apply LinearMap.ext
  intro a
  change pull (identityFrameMap (R := R) y) q a = a
  induction a using logForms_induction R P y q with
  | hz => exact map_zero _
  | ha a b ha hb => simp only [map_add, ha, hb]
  | hv a v =>
      rw [pull_generator _ hy]
      change HSMul.hSMul a (wedgeFin q (fun k => slot (identityFrameMap y) (v k))) = _
      have hs : (fun k => slot (identityFrameMap (R := R) y) (v k)) =
          Function.comp (logDifferentialGenerator R P y) v := by
        funext k
        change slot (identityFrameMap (R := R) y) (v k) =
          logDifferentialGenerator R P y (v k)
        cases v k <;> simp [slot, identityFrameMap, logDifferentialGenerator]
      rw [hs]
      rfl

variable (phi : AlgHom R P Q) (t : P) (t' : Q) (v : Units Q)
  (ht : phi t = v.val * t')

def quotientTransport : AlgHom R
    (HasQuotient.Quotient P (Ideal.span ({t} : Set P)))
    (HasQuotient.Quotient Q (Ideal.span ({t'} : Set Q))) :=
  { toRingHom := Ideal.Quotient.lift (Ideal.span {t})
      ((algebraMap Q (HasQuotient.Quotient Q (Ideal.span ({t'} : Set Q)))).comp
        phi.toRingHom) (by
          intro a ha
          change Ideal.Quotient.mk (Ideal.span {t'}) (phi a) = 0
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          match Ideal.mem_span_singleton.mp ha with
          | Exists.intro b hb =>
            rw [hb, map_mul, ht]
            apply Ideal.mem_span_singleton.mpr
            exact Exists.intro (v.val * phi b) (by ring))
    commutes' := by
      intro r
      change algebraMap Q (HasQuotient.Quotient Q (Ideal.span ({t'} : Set Q)))
        (phi (algebraMap R P r)) = _
      rw [phi.commutes]
      rfl }

theorem quotientTransport_mk (a : P) :
    quotientTransport phi t t' v ht (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (phi a) := rfl

include ht in
theorem localizationTransport_isUnit :
    IsUnit (((IsScalarTower.toAlgHom R Q (Localization.Away t')).comp phi) t) := by
  change IsUnit (algebraMap Q (Localization.Away t') (phi t))
  rw [ht, map_mul]
  exact (v.isUnit.map (algebraMap Q (Localization.Away t'))).mul
    (IsLocalization.Away.algebraMap_isUnit t')

def localizationTransport : AlgHom R (Localization.Away t) (Localization.Away t') :=
  IsLocalization.Away.liftAlgHom t (localizationTransport_isUnit phi t t' v ht)

theorem localizationTransport_algebraMap (a : P) :
    localizationTransport phi t t' v ht (algebraMap P (Localization.Away t) a) =
      algebraMap Q (Localization.Away t') (phi a) :=
  IsLocalization.Away.lift_eq t (localizationTransport_isUnit phi t t' v ht) a

theorem localizationTransport_inv :
    localizationTransport phi t t' v ht (IsLocalization.Away.invSelf t) =
      algebraMap Q (Localization.Away t') ((Inv.inv v : Units Q) : Q) *
        IsLocalization.Away.invSelf t' := by
  have hm := congrArg (localizationTransport phi t t' v ht)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away t) t)
  rw [map_mul, map_one, localizationTransport_algebraMap, ht, map_mul] at hm
  have hu := (v.isUnit.map (algebraMap Q (Localization.Away t'))).mul
    (IsLocalization.Away.algebraMap_isUnit t')
  apply hu.mul_left_cancel
  rw [hm]
  symm
  calc
    _ = (algebraMap Q (Localization.Away t') v.val *
        algebraMap Q (Localization.Away t') ((Inv.inv v : Units Q) : Q)) *
        (algebraMap Q (Localization.Away t') t' * IsLocalization.Away.invSelf t') := by ring
    _ = 1 := by rw [<- map_mul, Units.mul_inv, map_one,
      IsLocalization.Away.mul_invSelf, mul_one]


theorem boundary_regular_of_smooth (y : I -> P)
    [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
    [Algebra.Smooth (MvPolynomial I R) P]
    (hy : forall i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
    (i : I) : IsSMulRegular (LogCotangent R P y) (y i) := by
  have he : (fun i => algebraMap (MvPolynomial I R) P (MvPolynomial.X i)) = y :=
    funext hy
  let : Module.Projective P (LogCotangent R P y) := by
    rw [<- he]
    exact logCotangent_projective_of_formallySmooth
  let : Module.Flat P (LogCotangent R P y) := Module.Flat.of_projective
  let : Module.Flat (MvPolynomial I R) (LogCotangent R P y) :=
    Module.Flat.trans (MvPolynomial I R) P (LogCotangent R P y)
  have h := Module.Flat.isSMulRegular_of_isRegular
    (M := LogCotangent R P y) (MvPolynomial.isRegular_X (R := R) (n := i))
  have hs : (fun a : LogCotangent R P y => HSMul.hSMul (MvPolynomial.X i : MvPolynomial I R) a) =
      (fun a : LogCotangent R P y => HSMul.hSMul (y i) a) := by
    funext a
    rw [<- hy i, IsScalarTower.algebraMap_smul]
  change Function.Injective _ at h
  change Function.Injective _
  rw [hs] at h
  exact h

theorem SmoothLogChart.boundary_regular (C : SmoothLogChart R) (i : C.I) :
    IsSMulRegular (LogCotangent R C.P C.y) (C.y i) := by
  let := C.ambientSmooth
  exact boundary_regular_of_smooth C.y C.hy i


variable {phi}

section IntrinsicDifferential

variable (R P : Type) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type} (y : I -> P)

theorem wedgeFin_cons (q : Nat) (s : LogCotangent R P y)
    (v : Fin q -> LogCotangent R P y) :
    logWedgeLeft R P y q s (wedgeFin q v) = wedgeFin (q + 1) (Fin.cons s v) := by
  simp [wedgeFin, logWedgeLeft, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

theorem dP_wedge_generator (q : Nat) (v : Sum P I) (a : LogForms R P y q) :
    Intrinsic.dP R P y (q + 1)
      (logWedgeLeft R P y q (logDifferentialGenerator R P y v) a) =
      -(logWedgeLeft R P y (q + 1) (logDifferentialGenerator R P y v)
        (Intrinsic.dP R P y q a)) := by
  induction a using logForms_induction R P y q with
  | hz => simp only [map_zero, neg_zero]
  | ha a b ha hb => simp only [map_add, ha, hb, neg_add]
  | hv a u =>
      rw [logWedgeLeft_weightedLogWedge, Intrinsic.dP_generator,
        Intrinsic.dP_generator, logWedgeLeft_weightedLogWedge]
      simp only [weightedLogWedge, one_smul, Fin.comp_cons]
      exact Projective.ExteriorCons.iotaMulti_cons_cons_swap P q
        (LogCotangent.d R P y a) (logDifferentialGenerator R P y v)
        (Function.comp (logDifferentialGenerator R P y) u)

def IntrinsicClosed (s : LogCotangent R P y) : Prop :=
  forall (q : Nat) (a : LogForms R P y q),
    Intrinsic.dP R P y (q + 1) (logWedgeLeft R P y q s a) =
      -(logWedgeLeft R P y (q + 1) s (Intrinsic.dP R P y q a))

theorem intrinsicClosed_generator (v : Sum P I) :
    IntrinsicClosed R P y (logDifferentialGenerator R P y v) :=
  fun q a => dP_wedge_generator R P y q v a

theorem intrinsicClosed_add (s t : LogCotangent R P y)
    (hs : IntrinsicClosed R P y s) (ht : IntrinsicClosed R P y t) :
    IntrinsicClosed R P y (s + t) := by
  intro q a
  simp only [map_add, LinearMap.add_apply, hs q a, ht q a, neg_add]

theorem intrinsicClosed_unit (v : Units P) :
    IntrinsicClosed R P y
      (HSMul.hSMul ((Inv.inv v : Units P) : P) (LogCotangent.d R P y v.val)) := by
  intro q a
  have hd : Intrinsic.dP R P y (q + 1)
      (logWedgeLeft R P y q (LogCotangent.d R P y v.val) a) =
      -(logWedgeLeft R P y (q + 1) (LogCotangent.d R P y v.val)
        (Intrinsic.dP R P y q a)) :=
    dP_wedge_generator R P y q (.inl v.val) a
  simp only [map_smul, LinearMap.smul_apply]
  rw [Intrinsic.dP_smul, logCotangent_d_unit_inv, hd]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    logWedgeLeft_self, smul_zero, neg_zero, zero_add, smul_neg]

theorem dP_wedgeFin_closed (q : Nat) (s : Fin q -> LogCotangent R P y)
    (hs : forall j, IntrinsicClosed R P y (s j)) :
    Intrinsic.dP R P y q (wedgeFin q s) = 0 := by
  induction q with
  | zero =>
      have hw : weightedLogWedge R P y 0 1 Fin.elim0 = wedgeFin 0 s := by
        simp only [weightedLogWedge, one_smul]
        congr 1
        funext j
        exact Fin.elim0 j
      rw [<- hw, Intrinsic.dP_generator]
      simp only [weightedLogWedge, one_smul]
      apply (exteriorPower.alternatingMapLinearEquiv.symm
        (LinearMap.id : LinearMap (RingHom.id P)
          (LogForms R P y 1) (LogForms R P y 1))).map_coord_zero 0
      exact Derivation.map_one_eq_zero _
  | succ q ih =>
      have ht := ih (Fin.tail s) (fun j => hs j.succ)
      rw [<- Fin.cons_self_tail s, <- wedgeFin_cons, hs 0, ht, map_zero, neg_zero]

theorem dP_weighted_wedgeFin_closed (q : Nat) (a : P)
    (s : Fin q -> LogCotangent R P y)
    (hs : forall j, IntrinsicClosed R P y (s j)) :
    Intrinsic.dP R P y q (HSMul.hSMul a (wedgeFin q s)) =
      logWedgeLeft R P y q (LogCotangent.d R P y a) (wedgeFin q s) := by
  rw [Intrinsic.dP_smul, dP_wedgeFin_closed R P y q s hs, smul_zero, add_zero]

end IntrinsicDifferential

theorem slot_closed (F : BoundaryFrameMap y z phi) (v : Sum P I) :
    IntrinsicClosed R Q z (slot F v) := by
  cases v with
  | inl a => exact intrinsicClosed_generator R Q z (.inl (phi a))
  | inr i =>
      apply intrinsicClosed_add
      case hs =>
        cases F.target i with
        | none => intro q a; simp only [map_zero, LinearMap.zero_apply, neg_zero]
        | some j => exact intrinsicClosed_generator R Q z (.inr j)
      case ht => exact intrinsicClosed_unit R Q z (F.unit i)

theorem pull_d (F : BoundaryFrameMap y z phi)
    (hz : forall j, IsSMulRegular (LogCotangent R Q z) (z j))
    (q : Nat) (a : LogForms R P y q) :
    pull F (q + 1) (Intrinsic.dP R P y q a) =
      Intrinsic.dP R Q z q (pull F q a) := by
  induction a using logForms_induction R P y q with
  | hz => simp only [map_zero]
  | ha a b ha hb => simp only [map_add, ha, hb]
  | hv a v =>
      rw [Intrinsic.dP_generator, pull_generator F hz, pull_generator F hz]
      rw [dP_weighted_wedgeFin_closed R Q z q (phi a) _ (fun j => slot_closed F (v j))]
      rw [map_one, one_smul, wedgeFin_cons]
      congr 1
      funext k
      exact Fin.cases rfl (fun _ => rfl) k


instance SmoothLogChart.ambientSmoothInst (C : SmoothLogChart R) :
    Algebra.Smooth (MvPolynomial C.I R) C.P := C.ambientSmooth

instance SmoothLogChart.transverseSmoothInst (C : SmoothLogChart R) :
    Algebra.Smooth (MvPolynomial C.I R)
      (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) := C.transverseSmooth

theorem SmoothLogChart.localization_boundary_regular (C : SmoothLogChart R) (i : C.I) :
    IsSMulRegular (LogCotangent R (Localization.Away C.t)
      (fun j => algebraMap C.P (Localization.Away C.t) (C.y j)))
      (algebraMap C.P (Localization.Away C.t) (C.y i)) := by
  let : Algebra.Smooth (MvPolynomial C.I R) (Localization.Away C.t) :=
    Algebra.Smooth.comp (MvPolynomial C.I R) C.P (Localization.Away C.t)
  apply boundary_regular_of_smooth
  intro j
  rw [IsScalarTower.algebraMap_apply (MvPolynomial C.I R) C.P, C.hy]

theorem SmoothLogChart.quotient_boundary_regular (C : SmoothLogChart R) (i : C.I) :
    IsSMulRegular (LogCotangent R
      (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
      (fun j => algebraMap C.P _ (C.y j)))
      (algebraMap C.P
        (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) (C.y i)) := by
  apply boundary_regular_of_smooth
  intro j
  rw [IsScalarTower.algebraMap_apply (MvPolynomial C.I R) C.P, C.hy]

structure LocalChartMap (C C' : SmoothLogChart R) where
  phi : AlgHom R C.P C'.P
  boundary : BoundaryFrameMap C.y C'.y phi
  transverseUnit : Units C'.P
  transverseEquation : phi C.t = transverseUnit.val * C'.t

namespace LocalChartMap

variable {C C' : SmoothLogChart R} (f : LocalChartMap C C')

def onLocalization : AlgHom R (Localization.Away C.t) (Localization.Away C'.t) :=
  localizationTransport f.phi C.t C'.t f.transverseUnit f.transverseEquation

def onQuotient : AlgHom R
    (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
    (HasQuotient.Quotient C'.P (Ideal.span ({C'.t} : Set C'.P))) :=
  quotientTransport f.phi C.t C'.t f.transverseUnit f.transverseEquation

theorem onLocalization_algebraMap (a : C.P) :
    f.onLocalization (algebraMap C.P (Localization.Away C.t) a) =
      algebraMap C'.P (Localization.Away C'.t) (f.phi a) :=
  localizationTransport_algebraMap _ _ _ _ _ a

theorem onQuotient_algebraMap (a : C.P) :
    f.onQuotient (algebraMap C.P _ a) = algebraMap C'.P _ (f.phi a) := rfl

def boundaryLocalization : BoundaryFrameMap
    (fun i => algebraMap C.P (Localization.Away C.t) (C.y i))
    (fun i => algebraMap C'.P (Localization.Away C'.t) (C'.y i)) f.onLocalization where
  target := f.boundary.target
  unit := fun i => Units.map (algebraMap C'.P (Localization.Away C'.t)).toMonoidHom
    (f.boundary.unit i)
  equation := by
    intro i
    rw [f.onLocalization_algebraMap, f.boundary.equation, map_mul]
    cases f.boundary.target i <;> simp

def boundaryQuotient : BoundaryFrameMap
    (fun i => algebraMap C.P _ (C.y i))
    (fun i => algebraMap C'.P
      (HasQuotient.Quotient C'.P (Ideal.span ({C'.t} : Set C'.P))) (C'.y i))
    f.onQuotient where
  target := f.boundary.target
  unit := fun i => Units.map (algebraMap C'.P
    (HasQuotient.Quotient C'.P (Ideal.span ({C'.t} : Set C'.P)))).toMonoidHom
    (f.boundary.unit i)
  equation := by
    intro i
    rw [f.onQuotient_algebraMap, f.boundary.equation, map_mul]
    cases f.boundary.target i <;> simp

def pullM (q : Nat) : LinearMap (RingHom.id R) (LocalM C q) (LocalM C' q) :=
  pull f.boundary q

def pullE (q : Nat) : LinearMap (RingHom.id R) (LocalE C q) (LocalE C' q) :=
  pull f.boundaryLocalization q

def pullN (q : Nat) : LinearMap (RingHom.id R) (LocalN C q) (LocalN C' q) :=
  pull f.boundaryQuotient q

end LocalChartMap


section UnitChange

variable (y : I -> P) (t : P) (u : Units P)

theorem unitChangeEquation :
    (AlgHom.id R P) t = ((Inv.inv u : Units P) : P) * (u.val * t) := by
  simp [<- mul_assoc]

def normalUnitFrame : BoundaryFrameMap (fun i : Option I => i.elim t y)
    (fun i : Option I => i.elim (u.val * t) y) (AlgHom.id R P) where
  target := Option.some
  unit := fun i => i.elim (Inv.inv u) (fun _ => 1)
  equation := by
    intro i
    cases i with
    | none => exact unitChangeEquation (R := R) t u
    | some i => simp

theorem normalUnitFrame_slot :
    slot (normalUnitFrame (R := R) y t u) (.inr none) =
      LogCotangent.dlog R P (fun i : Option I => i.elim (u.val * t) y) none -
        HSMul.hSMul ((Inv.inv u : Units P) : P)
          (LogCotangent.d R P (fun i : Option I => i.elim (u.val * t) y) u.val) := by
  simp only [slot, normalUnitFrame, Option.elim_none, inv_inv]
  rw [logCotangent_d_unit_inv]
  simp only [smul_neg, smul_smul]
  rw [<- mul_assoc, Units.mul_inv, one_mul, sub_eq_add_neg]

theorem unitChange_quotient_mk (a : P) :
    quotientTransport (AlgHom.id R P) t (u.val * t) (Inv.inv u)
      (unitChangeEquation (R := R) t u) (Ideal.Quotient.mk _ a) =
        Ideal.Quotient.mk _ a := rfl

end UnitChange

end Projective.CommonResidue.GeometricSNC
