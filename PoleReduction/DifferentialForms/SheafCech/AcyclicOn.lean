import PoleReduction.DifferentialForms.SheafCech.Complexes
import PoleReduction.DifferentialForms.SheafGodement.ExtComparison
import PoleReduction.DifferentialForms.AffineSheafCohomology

/-!
# Acyclicity on an ordered open cover

Acyclicity tests every term on the actual site of each increasing intersection.
The Godement-to-Ext comparison identifies this condition with Ext vanishing.
For base-linear quasicoherent terms, affine vanishing discharges it without any
O-linear origin for the differential.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

/-- Positive intrinsic cohomology vanishes for every term on every indexed intersection. -/
def AcyclicOn (U : FinOpenCover T I) (K : RSheafComplex R T) : Prop :=
  ∀ (q a : Nat) (J : FiniteOrderedCech.Index I a) (n : Nat), 0 < n →
    Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n)

theorem acyclicOn_iff_ext (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn U K ↔ ∀ (q a : Nat) (J : FiniteOrderedCech.Index I a) (n : Nat),
      0 < n → Subsingleton (Sheaf.H.{0}
        ((rSheafToAbelian R (TopCat.of (inter U J))).obj
          (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q))) n) := by
  constructor
  · intro h q a J n hn
    let := h q a J n hn
    exact (godementSheafHComparison (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n).symm.injective.subsingleton
  · intro h q a J n hn
    let := h q a J n hn
    exact (godementSheafHComparison (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n).injective.subsingleton

theorem acyclicOn_of_affine_quasicoherent {X : Scheme.{0}}
    (pX : X ⟶ Spec (CommRingCat.of R)) (U : FinOpenCover (TopCat.of X) I)
    (K : RSheafComplex R (TopCat.of X)) (M : Nat → X.Modules)
    (hK : ∀ q, K.X q = (baseLinear pX).obj (M q))
    (hM : ∀ q, (M q).IsQuasicoherent)
    (hU : ∀ (a : Nat) (J : FiniteOrderedCech.Index I a), IsAffineOpen (inter U J)) :
    AcyclicOn U K := by
  intro q a J n hn
  rw [hK q]
  let V : X.Opens := inter U J
  let e : SheafH (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pX).obj (M q))) n ≃+
      Sheaf.H.{0} ((moduleSheafToAbelian V.toScheme).obj
        ((M q).restrict V.ι)) n :=
    (godementSheafHComparison (R := R) (T := TopCat.of V) _ n).trans
      (sheafHCongr (moduleSheafOpenRestrictIso V (M q)).symm n)
  have := affine_open_quasicoherent_acyclic.{0,0} X V (hU a J) (M q) (hM q) n hn
  exact e.injective.subsingleton

end Projective.GeometricCohomology
