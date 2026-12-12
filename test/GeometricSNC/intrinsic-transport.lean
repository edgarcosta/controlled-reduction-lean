import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartResidue
import Mathlib.Data.ZMod.Basic

/-! Public transport formulas, including empty divisors and changing boundary labels. -/

noncomputable section

open Projective.CommonResidue Projective.CommonResidue.GeometricSNC

section RingMaps

variable {R P Q T I J H : Type} [CommRing R] [CommRing P] [CommRing Q] [CommRing T]
  [Algebra R P] [Algebra R Q] [Algebra R T]
  {y : I -> P} {z : J -> Q} {w : H -> T} {phi : AlgHom R P Q}
  (F : BoundaryFrameMap y z phi)
  (hz : forall j, IsSMulRegular (LogCotangent R Q z) (z j))

example (q : Nat) (a : P) (v : Fin q -> Sum P I) :
    pull F q (weightedLogWedge R P y q a v) =
      HSMul.hSMul (phi a) (wedgeFin q (fun k => slot F (v k))) :=
  pull_generator F hz q a v

example (q : Nat) (a : LogForms R P y q) :
    pull F (q + 1) (Intrinsic.dP R P y q a) = Intrinsic.dP R Q z q (pull F q a) :=
  pull_d F hz q a

example (hy : forall i, IsSMulRegular (LogCotangent R P y) (y i)) (q : Nat) :
    pull (identityFrameMap (R := R) y) q = LinearMap.id := pull_id y hy q

example (psi : AlgHom R Q T) (F' : BoundaryFrameMap z w psi)
    (hw : forall j, IsSMulRegular (LogCotangent R T w) (w j)) (q : Nat) :
    pull (composeFrameMaps F F') q = (pull F' q).comp (pull F q) :=
  pull_comp F psi F' hw q

variable (phi : AlgHom R P Q) (t : P) (t' : Q) (v : Units Q)
  (ht : phi t = v.val * t')

example (a : P) :
    quotientTransport phi t t' v ht (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (phi a) := quotientTransport_mk phi t t' v ht a

example :
    localizationTransport phi t t' v ht (IsLocalization.Away.invSelf t) =
      algebraMap Q (Localization.Away t') ((Inv.inv v : Units Q) : Q) *
        IsLocalization.Away.invSelf t' := localizationTransport_inv phi t t' v ht

end RingMaps

section SmoothCharts

variable {R : Type} [CommRing R] (C C' : SmoothLogChart R) (f : LocalChartMap C C')

example (i : C.I) : IsSMulRegular (LogCotangent R C.P C.y) (C.y i) := C.boundary_regular i

example (q : Nat) (a : LocalL C (q + 1)) :
    localRes C' q (f.pullLog (q + 1) a) = f.pullN q (localRes C q a) :=
  local_residue_natural f q a

example (q : Nat) (a : LocalL C (q + 1)) :
    localRes C (q + 1) (localLogD C (q + 1) a) = -localND C q (localRes C q a) :=
  local_residue_d C q a

example (a : LocalL C 0) : localRes C 0 (localLogD C 0 a) = 0 := local_residue_d_zero C a

end SmoothCharts

section BoundaryChanges

variable {R P I J : Type} [CommRing R] [CommRing P] [Algebra R P]
  (y : I -> P) (t : P) (u : Units P)

example :
    slot (normalUnitFrame (R := R) y t u) (.inr none) =
      LogCotangent.dlog R P (fun i : Option I => i.elim (u.val * t) y) none -
        HSMul.hSMul ((Inv.inv u : Units P) : P)
          (LogCotangent.d R P (fun i : Option I => i.elim (u.val * t) y) u.val) :=
  normalUnitFrame_slot y t u

example (a : P) :
    quotientTransport (AlgHom.id R P) t (u.val * t) (Inv.inv u)
      (unitChangeEquation (R := R) t u) (Ideal.Quotient.mk _ a) =
        Ideal.Quotient.mk _ a := unitChange_quotient_mk t u a

private def disappearingFrame : BoundaryFrameMap (fun _ : Unit => u.val)
    (PEmpty.elim : PEmpty -> P) (AlgHom.id R P) where
  target := fun _ => none
  unit := fun _ => u
  equation := fun _ => (mul_one _).symm

example : slot (disappearingFrame (R := R) u) (.inr ()) =
    HSMul.hSMul ((Inv.inv u : Units P) : P)
      (LogCotangent.d R P (PEmpty.elim : PEmpty -> P) u.val) := by
  simp only [slot, disappearingFrame, zero_add]

private def relabeledFrame (e : Equiv I J) :
    BoundaryFrameMap y (fun j => y (e.symm j)) (AlgHom.id R P) where
  target := fun i => some (e i)
  unit := fun _ => 1
  equation := by intro i; simp

example (e : Equiv I J) (i : I) :
    slot (relabeledFrame (R := R) y e) (.inr i) =
      LogCotangent.dlog R P (fun j => y (e.symm j)) (e i) := by
  simp [slot, relabeledFrame]

example (a : P) :
    quotientTransport (AlgHom.id R P) 1 1 1 (by simp) (Ideal.Quotient.mk _ a) = 0 := by
  change Ideal.Quotient.mk (Ideal.span ({(1 : P)} : Set P)) a = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (Exists.intro a (by simp))

end BoundaryChanges

example (a : ZMod 6) :
    quotientTransport (AlgHom.id (ZMod 6) (ZMod 6)) 0 0 1 (by simp)
      (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

example : (2 : ZMod 6) * 3 = 0 := by decide
