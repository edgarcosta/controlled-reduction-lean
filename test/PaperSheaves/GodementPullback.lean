import PoleReduction.DifferentialForms.SheafGodement.Pullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective.GeometricCohomology Projective.GeometricCohomology.Godement
open Projective.GeometricCohomology.Godement.MonadResolution

variable {R : Type} [CommRing R] {T S U : TopCat.{0}}

example (g : T ⟶ S) :
    TopCat.Sheaf.pushforward (ModuleCat R) g ⋙ stalkProduct (ModuleCat R) S ⟶
      stalkProduct (ModuleCat R) T ⋙ TopCat.Sheaf.pushforward (ModuleCat R) g :=
  godementPushforwardStep g

example (g : T ⟶ S) (N : RSheaf R T) (V : Opens S) (x : T) (hx : g x ∈ V) :
    ((godementPushforwardStep g).app N).hom.app (op V) ≫
      stalkProductEvaluation N ((Opens.map g).obj V) x hx =
    stalkProductEvaluation ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) V (g x) hx ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat R) g N.obj x :=
  godementPushforwardStepApp_evaluation g N V x hx

example (g : T ⟶ S) (N : RSheaf R T) :
    (stalkMonad (ModuleCat R) S).η.app ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardStep g).app N =
    (TopCat.Sheaf.pushforward (ModuleCat R) g).map ((stalkMonad (ModuleCat R) T).η.app N) :=
  godementPushforwardStep_unit g N

example (g : T ⟶ S) (N : RSheaf R T) :
    (stalkMonad (ModuleCat R) S).μ.app ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardStep g).app N =
    (stalkProduct (ModuleCat R) S).map ((godementPushforwardStep g).app N) ≫
      (godementPushforwardStep g).app ((stalkProduct (ModuleCat R) T).obj N) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((stalkMonad (ModuleCat R) T).μ.app N) :=
  godementPushforwardStep_multiplication g N

example (g : T ⟶ S) (k : Nat) (N : RSheaf R T) :
    (godementPushforwardIterate g (k + 1)).app N =
      (stalkProduct (ModuleCat R) S).map ((godementPushforwardIterate g k).app N) ≫
        (godementPushforwardStep g).app ((iterate (stalkMonad (ModuleCat R) T) k).obj N) := rfl

example (g : T ⟶ S) (n : Nat) (i : Fin (n + 1)) (N : RSheaf R T) :
    (coface (stalkMonad (ModuleCat R) S) n i).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardIterate g (n + 1)).app N =
    (godementPushforwardIterate g n).app N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((coface (stalkMonad (ModuleCat R) T) n i).app N) :=
  godementPushforwardIterate_coface g n i N

example (g : T ⟶ S) (n : Nat) (i : Fin (n + 1)) (N : RSheaf R T) :
    (codegeneracy (stalkMonad (ModuleCat R) S) n i).app
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≫
      (godementPushforwardIterate g (n + 1)).app N =
    (godementPushforwardIterate g (n + 2)).app N ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((codegeneracy (stalkMonad (ModuleCat R) T) n i).app N) :=
  godementPushforwardIterate_codegeneracy g n i N

example (k : Nat) (N : RSheaf R T) :
    (godementPushforwardIterate (𝟙 T) k).app N = 𝟙 _ := godementPushforwardIterate_id k N

example (h : U ⟶ T) (g : T ⟶ S) (k : Nat) (N : RSheaf R U) :
    (godementPushforwardIterate (h ≫ g) k).app N =
    (godementPushforwardIterate g k).app ((TopCat.Sheaf.pushforward (ModuleCat R) h).obj N) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((godementPushforwardIterate h k).app N) :=
  godementPushforwardIterate_comp h g k N

example (g : T ⟶ S) (N : RSheaf R T) :
    (rSections R S).obj ((TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) ≅
      (rSections R T).obj N := pushforwardSectionsIso g N

variable {K K' : RSheafComplex R S} {L L' : RSheafComplex R T} {P : RSheafComplex R U}

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (r q : Nat) :
    ((godementBicomplexPullback g alpha).f r).f q =
    (rSections R S).map
      ((iterate (stalkMonad (ModuleCat R) S) (r + 1)).map (alpha.f q) ≫
        (godementPushforwardIterate g (r + 1)).app (L.X q)) ≫
      (pushforwardSectionsIso g ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).obj (L.X q))).hom :=
  godementBicomplexPullback_f_f g alpha r q

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    rGammaPullback g alpha =
      HomologicalComplex₂.total.map (godementBicomplexPullback g alpha) (ComplexShape.up Nat) := rfl

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (n : Nat) :
    hyperHPullback g alpha n =
      (HomologicalComplex.homologyMap (rGammaPullback g alpha) n).hom := rfl

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (n : Nat) (x y : HyperH K n) (a : R) :
    hyperHPullback g alpha n (x + a • y) =
      hyperHPullback g alpha n x + a • hyperHPullback g alpha n y := by
  simp

example (n : Nat) :
    hyperHPullback (𝟙 S) ((pushforwardComplexIdIso R S).inv.app K) n = LinearMap.id :=
  hyperHPullback_id K n

example (h : U ⟶ T) (g : T ⟶ S)
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) (n : Nat) :
    hyperHPullback (h ≫ g)
      (alpha ≫ (rSheafComplexPushforward R g).map beta ≫
        (pushforwardComplexCompIso R h g).inv.app P) n =
    (hyperHPullback h beta n).comp (hyperHPullback g alpha n) :=
  hyperHPullback_comp h g alpha beta n

example (g : T ⟶ S) (alpha beta : K ⟶ (rSheafComplexPushforward R g).obj L) (n : Nat) :
    hyperHPullback g (alpha + beta) n = hyperHPullback g alpha n + hyperHPullback g beta n :=
  hyperHPullback_add g alpha beta n

example (g : T ⟶ S) (f : K' ⟶ K) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (n : Nat) :
    hyperHPullback g (f ≫ alpha) n = (hyperHPullback g alpha n).comp
      (HomologicalComplex.homologyMap ((RGammaFunctor R S).map f) n).hom :=
  hyperHPullback_precomp g f alpha n

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (f : L ⟶ L')
    (n : Nat) :
    hyperHPullback g (alpha ≫ (rSheafComplexPushforward R g).map f) n =
      (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n).hom.comp
        (hyperHPullback g alpha n) := hyperHPullback_postcomp g alpha f n

example (f : K' ⟶ K) (n : Nat) :
    hyperHPullback (𝟙 S) (f ≫ (pushforwardComplexIdIso R S).inv.app K) n =
      (HomologicalComplex.homologyMap ((RGammaFunctor R S).map f) n).hom :=
  hyperHPullback_sameSpace f n

example : HyperH K 0 ≃ₗ[R] zeroSectionCycles K := hyperHZeroCyclesEquiv K

example (s : zeroSectionCycles K) :
    (hyperHZeroCyclesEquiv K).symm s = (RGamma K).homologyπ 0 (zeroSectionsToCycles K s) := rfl

example : zeroSectionsToCycles K =
    (RGamma K).liftCycles
      (ModuleCat.ofHom (zeroSectionCycles K).subtype ≫
        (rSections R S).map ((unit S).app (K.X 0)) ≫
          (godementBicomplex K).ιTotal (ComplexShape.up Nat) 0 0 0 rfl)
      1 (by simp) (zeroSectionsToTotal_closed K) := rfl

example (g : T ⟶ S) (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (x : HyperH K 0) :
    hyperHZeroCyclesEquiv L (hyperHPullback g alpha 0 x) =
      zeroSectionCyclesMap g alpha (hyperHZeroCyclesEquiv K x) :=
  hyperHPullback_zero_sections g alpha x

example (g : T ⟶ S) {M : RSheaf R S} {N : RSheaf R T}
    (alpha : degreeZero M ⟶ (rSheafComplexPushforward R g).obj (degreeZero N)) (x : SheafH M 0) :
    degreeZeroClosedSectionsEquiv N
      (hyperHZeroCyclesEquiv (degreeZero N) (hyperHPullback g alpha 0 x)) =
    (pushforwardSectionsIso g N).hom ((rSections R S).map (alpha.f 0)
      (degreeZeroClosedSectionsEquiv M (hyperHZeroCyclesEquiv (degreeZero M) x))) :=
  hyperHPullback_degreeZero_sections g alpha x

example (K : RSheafComplex R S) (q : Nat) (V : (Opens S)ᵒᵖ) :
    (((pushforwardComplexIdIso R S).hom.app K).f q).hom.app V =
      (TopCat.Presheaf.Pushforward.id (K.X q).obj).hom.app V := rfl

example (h : U ⟶ T) (g : T ⟶ S) (P : RSheafComplex R U) (q : Nat) (V : (Opens S)ᵒᵖ) :
    (((pushforwardComplexCompIso R h g).hom.app P).f q).hom.app V =
      (TopCat.Presheaf.Pushforward.comp h g (P.X q).obj).hom.app V := rfl
