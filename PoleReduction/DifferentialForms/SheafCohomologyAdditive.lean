import PoleReduction.DifferentialForms.SheafGodement.Core
import PoleReduction.DifferentialForms.SheafBaseLinear

/-!
# Additivity of sheaf cohomology

The Godement cohomology maps preserve addition through flip and totalization.
Applying them to the finite biproduct identity proves vanishing from vanishing of each summand.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Projective.GeometricCohomology

instance godementFlipFunctor_additive (R : Type) [CommRing R] :
    (HomologicalComplex₂.flipFunctor (ModuleCat R)
      (ComplexShape.up Nat) (ComplexShape.up Nat)).Additive where
  map_add := by
    intro K L f g
    ext i j
    rfl

instance godementTotalFunctor_additive (R : Type) [CommRing R] :
    (HomologicalComplex₂.totalFunctor (ModuleCat R)
      (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat)).Additive where
  map_add := by
    intro K L f g
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    change K.ιTotal _ i j n h ≫ (HomologicalComplex₂.total.map (f + g) _).f n =
      K.ιTotal _ i j n h ≫
        ((HomologicalComplex₂.total.map f _).f n + (HomologicalComplex₂.total.map g _).f n)
    simp only [Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
      HomologicalComplex.add_f_apply, Preadditive.add_comp]

instance RGammaFunctor_additive (R : Type) [CommRing R] (T : TopCat.{0}) :
    (RGammaFunctor R T).Additive := by
  unfold RGammaFunctor
  infer_instance

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (n : Nat)

/-- Sheaf cohomology with the degree-zero, Godement, and homology maps. -/
def sheafHFunctor : X.Modules ⥤ ModuleCat R :=
  baseLinear pX ⋙ CochainComplex.single₀ (RSheaf R (TopCat.of X)) ⋙ RGammaFunctor R (TopCat.of X) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n

instance sheafHFunctor_additive : (sheafHFunctor pX n).Additive := by
  unfold sheafHFunctor
  infer_instance

theorem sheafHFunctor_obj (M : X.Modules) :
    (sheafHFunctor pX n).obj M = SheafH ((baseLinear pX).obj M) n := rfl

theorem sheafHFunctor_map {M N : X.Modules} (f : M ⟶ N) :
    (sheafHFunctor pX n).map f =
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).map
        ((RGammaFunctor R (TopCat.of X)).map
          ((CochainComplex.single₀ (RSheaf R (TopCat.of X))).map ((baseLinear pX).map f))) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).map _ = _
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts

theorem sheafH_biproduct_subsingleton {I : Type} [Finite I] (M : I → X.Modules)
    (h : ∀ i, Subsingleton (SheafH ((baseLinear pX).obj (M i)) n)) :
    Subsingleton (SheafH ((baseLinear pX).obj (⨁ M)) n) := by
  classical
  let := Fintype.ofFinite I
  let G := sheafHFunctor pX n
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero (G.obj (⨁ M))).mpr
  rw [← G.map_id, ← biproduct.total, G.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [G.map_comp]
  have hz : IsZero (G.obj (M i)) := ModuleCat.isZero_iff_subsingleton.mpr (h i)
  rw [hz.eq_of_tgt (G.map (biproduct.π M i)) 0, zero_comp]

theorem sheafH_subsingleton_of_biproductIso {I : Type} [Finite I]
    (M : I → X.Modules) {N : X.Modules} (e : N ≅ ⨁ M)
    (h : ∀ i, Subsingleton (SheafH ((baseLinear pX).obj (M i)) n)) :
    Subsingleton (SheafH ((baseLinear pX).obj N) n) := by
  let G := sheafHFunctor pX n
  have hz : IsZero (G.obj (⨁ M)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (sheafH_biproduct_subsingleton pX n M h)
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso (G.mapIso e))

end Projective.GeometricCohomology
