import PoleReduction.Toric.ToricGeometricRows
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Toric sections over the Witt ring

The Cartier, logarithmic, and cohomological comparisons over a domain
specialize to the Witt vectors of a finite field.
-/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Projective.GeometricCohomology

namespace Projective.ToricChart.SmoothFan

attribute [local instance] Abelian.hasFiniteBiproducts

private local instance sectionModule {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

/-- The Witt-vector toric sections corollary, with the Cartier and logarithmic
comparisons and the vanishing of higher cohomology in each bounded row. -/
theorem paper_toric_sections {p : Nat} [Fact p.Prime]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    {s : Type} [Fintype s] [DecidableEq s]
    {f : AddMonoidAlgebra (WittVector p k) (s → Int)} (F : SmoothFan f)
    (_hdim : 1 ≤ Fintype.card s)
    (_hfull : affineSpan Real (Toric.newtonPolytope f) = ⊤)
    (_hvertices : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints Real → IsUnit (f.coeff v))
    (_hgeneric : FaceNondegenerateOver f
      (AlgebraicClosure (FractionRing (WittVector p k))))
    (_hspecial : FaceNondegenerateOver f
      (AlgebraicClosure (IsLocalRing.ResidueField (WittVector p k)))) :
    (∀ m : Nat, Nonempty (Iso (cartierTwist F.toricTwistData m)
      (F.lineSheaf (F.newtonSupportData m)))) ∧
    (∀ (m : Nat) (c : F.Cone) (V : (F.schemeGlueData.U c).Opens)
      (b : (F.schemeGlueData.U c).presheaf.obj (op V)),
      (F.lineChartTrivialization (F.newtonSupportData m) c).hom.val.app (op V)
        (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.poleTwistToNewtonLine m).hom).val.app (op V)
          ((F.poleTwistChartFrame m c).inv.val.app
            (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V))))
            (((F.schemeGlueData.ι c).appIso V).inv b))) = b) ∧
    (∀ (m : Nat) (c : F.Cone)
      (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)),
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplementChart c).appLE
            (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) ⊤
            (F.torusComplementChart_preimage c)
            ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
              F.torusComplementOpen.val
              ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val x))) *
        algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f)
          (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
      algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f) (f ^ m) *
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplement.appIso ⊤).hom
            ((F.poleTwistTorusFrame m).hom.val.app
              (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x))) ∧
    (∀ m : Nat,
      ∃ E : LinearEquiv (RingHom.id (WittVector p k))
        (SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤)
        (F.poleNumerators m), E = F.toric_pole_sections m) ∧
    (∀ (m : Nat) (z : SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤),
      (F.toric_pole_sections m z).val =
        (F.toric_line_sections (F.newtonSupportData m)
          ((F.poleTwistToNewtonLine m).hom.app ⊤ z)).val) ∧
    (∀ m : Nat,
      ((F.toric_pole_sections m)
          ((cartierTwistSection F.toricTwistData m).val.app (op ⊤)
            (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤))) :
        AddMonoidAlgebra (WittVector p k) (s → Int)) = f ^ m) ∧
    (∀ (m : Nat) (sigma : SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤),
      algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f)
          (F.toric_pole_sections m sigma : AddMonoidAlgebra (WittVector p k) (s → Int)) =
        algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f) (f ^ m) *
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
            ((F.torusComplement.appIso ⊤).hom
              ((F.poleTwistTorusFrame m).hom.val.app
                (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
                ((cartierTwist F.toricTwistData m).val.map (homOfLE le_top).op sigma)))) ∧
    (∀ j : Nat, IsIso (F.characterLogMap j)) ∧
    (∀ (j : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
      (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin j → s → Int),
      (F.characterLogMap j).val.app U
        (b • F.characterExteriorSection j U (exteriorPower.ιMulti Int j u)) =
          b • F.characterWedge j U u) ∧
    (∀ j m : Nat, Nonempty (Iso
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m))
      (biproduct (fun _ : Set.powersetCard s j => F.lineSheaf (F.newtonSupportData m))))) ∧
    (∀ (j r : Nat), 0 < r →
      Subsingleton (SheafH ((baseLinear F.schemeBase).obj
        (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
          (cartierTwist F.toricTwistData j))) r)) :=
  ⟨fun m => ⟨F.poleTwistToNewtonLine m⟩,
    F.poleTwistToNewtonLine_reciprocalFrame,
    F.poleTwistToNewtonLine_torusComplement,
    fun m => ⟨F.toric_pole_sections m, rfl⟩,
    F.toric_pole_sections_eq,
    F.toric_pole_sections_one,
    F.toric_pole_sections_torusComplement,
    F.characterLogMap_isIso,
    F.characterLogMap_decomposable,
    fun j m => ⟨F.toricLogTwistBiproductIso j m⟩,
    F.toric_bounded_row_vanishing⟩

end Projective.ToricChart.SmoothFan

#print axioms Projective.ToricChart.SmoothFan.paper_toric_sections
