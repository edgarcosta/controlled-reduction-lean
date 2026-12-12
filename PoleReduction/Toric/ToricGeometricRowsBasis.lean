import PoleReduction.Toric.ToricCartierTwist
import PoleReduction.Toric.ToricLogSheaf
import PoleReduction.Toric.ToricNefVanishing
import PoleReduction.Toric.GeometricRowsSupport.CoefficientTensor
import PoleReduction.DifferentialForms.SheafCohomologyAdditive

/-!
# Character wedge bases for the bounded toric rows

The row isomorphism is the inverse character-logarithm isomorphism tensored
with the Cartier/Newton comparison, followed by the character wedge basis
and the finite tensor-biproduct isomorphism in the category of module sheaves.
Every exterior degree and every nonnegative pole order is allowed.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open scoped TensorProduct

namespace Projective.ToricChart.SmoothFan

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

/-- The finite exterior-character basis identifies the twisted logarithmic
sheaf with a biproduct of Newton line sheaves. The index may be empty. -/
def toricLogTwistBiproductIso (j m : Nat) :
    CategoryTheory.Iso
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m))
      (biproduct (fun _ : Set.powersetCard s j =>
        F.lineSheaf (F.newtonSupportData m))) := by
  classical
  exact
    ToricRowsSupport.rowTensorIso (F.characterLogIso j).symm
        (F.poleTwistToNewtonLine m) ≪≫
      ToricRowsSupport.characterExteriorTensorBiproductIso F.schemeBase s j
        (F.lineSheaf (F.newtonSupportData m))

/-- Exterior degrees above the dimension have no character-basis indices,
so both the finite biproduct and the twisted logarithmic sheaf are zero. -/
theorem toricLogTwist_isZero (j m : Nat) (h : Fintype.card s < j) :
    IsZero (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
      (cartierTwist F.toricTwistData m)) := by
  classical
  let := ToricRowsSupport.characterIndex_isEmpty s j h
  have hz : IsZero (biproduct (fun _ : Set.powersetCard s j =>
      F.lineSheaf (F.newtonSupportData m))) := by
    rw [IsZero.iff_id_eq_zero, ← biproduct.total]
    simp
  exact hz.of_iso (F.toricLogTwistBiproductIso j m)

/-- The ordered wedge of `dlog(chi^(e_i))` for the indices in `S`.
The order is the one used by the integral character exterior basis. -/
def toricLogWedge (j : Nat) (S : Set.powersetCard s j) :
    (omegaLog F.schemeBase F.toricLogBoundary j).val.obj (Opposite.op Top.top) :=
  F.characterGlobalWedge j (fun a =>
    (Pi.basisFun ℤ s) (ToricRowsSupport.characterExteriorIndices s j S a))

/-- The empty character wedge is the unit section under `omegaLog_zero`. -/
theorem toricLogWedge_zero (S : Set.powersetCard s 0) :
    (omegaLog_zero F.schemeBase F.toricLogBoundary).hom.val.app (op Top.top)
      (F.toricLogWedge 0 S) =
        (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top)) := by
  exact sheafExteriorZeroIso_section _ _ _

omit [IsDomain R] in
private theorem geometricRows_characterGenerator (j : Nat)
    (v : ToricRowsSupport.characterCoefficientModule R s j) :
    ToricRowsSupport.characterSourceGlobalSection F.schemeBase s j v =
      F.characterExteriorSourceGenerator j v := by
  change ToricRowsSupport.coefficientSheafGenerator F.schemeBase
    (ToricRowsSupport.characterCoefficientModule R s j) v = _
  have h : ToricRowsSupport.coefficientSheafGenerator F.schemeBase
      (ToricRowsSupport.characterCoefficientModule R s j) =
        F.characterExteriorSourceGenerator j := by
    unfold ToricRowsSupport.coefficientSheafGenerator
      ToricRowsSupport.coefficientSheafHomEquiv
    change (tilde.adjunction (R := CommRingCat.of R)).homEquiv
        (ToricRowsSupport.characterCoefficientModule R s j) _
        ((Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase).homEquiv
          ((tilde.functor (CommRingCat.of R)).obj
            (ToricRowsSupport.characterCoefficientModule R s j)) _ (𝟙 _)) = _
    rw [Adjunction.homEquiv_id, Adjunction.homEquiv_unit]
    exact (Adjunction.comp_unit_app
      (tilde.adjunction (R := CommRingCat.of R))
      (Scheme.Modules.pullbackPushforwardAdjunction F.schemeBase) _).symm
  exact ConcreteCategory.congr_hom h v

private theorem geometricRows_characterBasis_image (j : Nat)
    (S : Set.powersetCard s j) :
    (F.characterLogMap j).val.app (op Top.top)
        (ToricRowsSupport.characterSourceGlobalSection F.schemeBase s j
          (ToricRowsSupport.characterCoefficientBasis R s j S)) =
      F.toricLogWedge j S := by
  rw [F.geometricRows_characterGenerator,
    ToricRowsSupport.characterCoefficientBasis_apply,
    ToricRowsSupport.characterIntegralExteriorBasis_apply,
    F.characterLogMap_global_generator, one_smul]
  rfl

/-- On each summand, the inverse row isomorphism tensors the corresponding
restricted logarithmic character wedge with the reciprocal Cartier section. -/
theorem toricLogTwistBiproductIso_inv_injection (j m : Nat)
    (S : Set.powersetCard s j) (U : Opposite F.schemeGlueData.glued.Opens)
    (l : (F.lineSheaf (F.newtonSupportData m)).val.obj U) :
    (F.toricLogTwistBiproductIso j m).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s j =>
          F.lineSheaf (F.newtonSupportData m)) S).val.app U l) =
      sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m) U
        ((omegaLog F.schemeBase F.toricLogBoundary j).val.map (homOfLE le_top).op
          (F.toricLogWedge j S))
        ((F.poleTwistToNewtonLine m).inv.val.app U l) := by
  change (sheafTensorMap (F.characterLogIso j).hom
      (F.poleTwistToNewtonLine m).inv).val.app U
    ((ToricRowsSupport.characterExteriorTensorBiproductIso F.schemeBase s j
      (F.lineSheaf (F.newtonSupportData m))).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s j =>
          F.lineSheaf (F.newtonSupportData m)) S).val.app U l)) = _
  rw [ToricRowsSupport.characterExteriorTensorBiproductIso_inv_injection]
  erw [ToricRowsSupport.rowTensorMap_section]
  apply congrArg (fun w =>
    sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary j)
      (cartierTwist F.toricTwistData m) U w
      ((F.poleTwistToNewtonLine m).inv.val.app U l))
  change (F.characterLogMap j).val.app U
    (ToricRowsSupport.characterBasisSection F.schemeBase s j S U) = _
  rw [ToricRowsSupport.characterBasisSection_eq_restrict]
  exact (PresheafOfModules.naturality_apply (F.characterLogMap j).val
      (homOfLE (show U.unop ≤ Top.top from le_top)).op
      (ToricRowsSupport.characterSourceGlobalSection F.schemeBase s j
        (ToricRowsSupport.characterCoefficientBasis R s j S))).trans
    (congrArg
      ((omegaLog F.schemeBase F.toricLogBoundary j).val.map (homOfLE le_top).op)
      (F.geometricRows_characterBasis_image j S))

/-- Each bounded logarithmic row has zero higher Godement cohomology.
Only the Newton line-sheaf vanishing theorem is used on the summands. -/
theorem toric_bounded_row_vanishing (j r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData j))) r) := by
  classical
  exact sheafH_subsingleton_of_biproductIso F.schemeBase r
    (fun _ : Set.powersetCard s j => F.lineSheaf (F.newtonSupportData j))
    (F.toricLogTwistBiproductIso j j)
    (fun _ => F.toric_line_vanishing (F.newtonSupportData j) r hr)

#print axioms toricLogTwistBiproductIso
#print axioms toricLogTwist_isZero
#print axioms toricLogWedge
#print axioms toricLogWedge_zero
#print axioms toricLogTwistBiproductIso_inv_injection
#print axioms toric_bounded_row_vanishing

end Projective.ToricChart.SmoothFan
