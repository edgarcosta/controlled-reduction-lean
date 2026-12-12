import PoleReduction.DifferentialForms.SheafCohomologyAdditive

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective.GeometricCohomology

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (n : Nat)

example (M : X.Modules) :
    (sheafHFunctor pX n).obj M = SheafH ((baseLinear pX).obj M) n := rfl

example {M N : X.Modules} (f : M ⟶ N) :
    (sheafHFunctor pX n).map f =
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).map
        ((RGammaFunctor R (TopCat.of X)).map
          ((CochainComplex.single₀ (RSheaf R (TopCat.of X))).map ((baseLinear pX).map f))) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n).map _ = _
  rfl

example {M N : X.Modules} (f g : M ⟶ N) :
    (sheafHFunctor pX n).map (f + g) =
      (sheafHFunctor pX n).map f + (sheafHFunctor pX n).map g :=
  Functor.map_add _

example {I : Type} [Finite I] (M : I → X.Modules)
    (h : ∀ i, Subsingleton (SheafH ((baseLinear pX).obj (M i)) n)) :
    Subsingleton (SheafH ((baseLinear pX).obj (⨁ M)) n) :=
  sheafH_biproduct_subsingleton pX n M h

example (M : Fin 0 → X.Modules) :
    Subsingleton (SheafH ((baseLinear pX).obj (⨁ M)) n) :=
  sheafH_biproduct_subsingleton pX n M (fun i => Fin.elim0 i)

example {I : Type} [Finite I] (M : I → X.Modules) (N : X.Modules)
    (e : N ≅ ⨁ M)
    (h : ∀ i, Subsingleton (SheafH ((baseLinear pX).obj (M i)) n)) :
    Subsingleton (SheafH ((baseLinear pX).obj N) n) :=
  sheafH_subsingleton_of_biproductIso pX n M e h
