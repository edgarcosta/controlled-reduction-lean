import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Invertibility of the actual scalar-changing logarithmic pullback

The target boundary may be the geometrically specified boundary. Equality
with the native pulled-back boundary reduces invertibility to the shared
flat base-change theorem for omegaLog.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

universe v

/-- Flat base change remains invertible for an equal, explicitly specified target boundary. -/
theorem omegaLogScalarBaseChange_targetBoundary_isIso
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
    (C : LabelledCartierBoundary.{0, v}
      (Limits.pullback pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))))
    (hC : C = flatPullbackBoundary B
      (Limits.pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))))
    (k : B.J → C.J)
    (hk : HEq k (id : B.J →
      (flatPullbackBoundary B
        (Limits.pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).J))
    (hBC : ∀ j, (C.component (k j)).val = (B.component j).val.comap
      (Limits.pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S)))))
    (q : Nat) :
    IsIso
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (Limits.pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))).homEquiv _ _).symm
        (omegaLogScalarPushforwardTo pX B
          (Limits.pullback.fst pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
          (Limits.pullback.snd pX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
          Limits.pullback.condition C k hBC q)) := by
  subst hC
  cases hk
  rw [← omegaLogBaseChangeHom_adjoint_scalar pX B S q, Equiv.symm_apply_apply]
  exact omegaLogBaseChangeHom_isIso pX B S q

end Projective.CommonResidue.GeometricSNC
