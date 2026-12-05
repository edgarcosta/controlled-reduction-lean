import PoleReduction.DifferentialForms.SheafGodement.Core

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite
open Projective.GeometricCohomology

section Monad
open Godement.MonadResolution
variable {D : Type*} [Category* D] (A : Monad D)

example (n : Nat) : D ⥤ D := iterate A n
example (n : Nat) (i : Fin (n + 1)) : iterate A n ⟶ iterate A (n + 1) := coface A n i
example (n : Nat) (i : Fin (n + 1)) : iterate A (n + 2) ⟶ iterate A (n + 1) :=
  codegeneracy A n i
example (n : Nat) (X : D) : (coface A n 0).app X = A.η.app ((iterate A n).obj X) :=
  coface_zero A n X
example (n : Nat) (i : Fin (n + 1)) (X : D) :
    (coface A (n + 1) i.succ).app X = A.map ((coface A n i).app X) := coface_succ A n i X
example (n : Nat) (X : D) : (codegeneracy A n 0).app X = A.μ.app ((iterate A n).obj X) :=
  codegeneracy_zero A n X
example (n : Nat) (i : Fin (n + 1)) (X : D) :
    (codegeneracy A (n + 1) i.succ).app X = A.map ((codegeneracy A n i).app X) :=
  codegeneracy_succ A n i X
example {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    coface A n i ≫ coface A (n + 1) j.succ =
      coface A n j ≫ coface A (n + 1) i.castSucc := coface_comp_coface A i j h
example {n : Nat} (i : Fin (n + 1)) :
    coface A (n + 1) i.castSucc ≫ codegeneracy A n i = 𝟙 _ :=
  coface_comp_codegeneracy_self A i
example {n : Nat} (i : Fin (n + 1)) :
    coface A (n + 1) i.succ ≫ codegeneracy A n i = 𝟙 _ :=
  coface_comp_codegeneracy_succ A i
example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i ≤ j.castSucc) :
    coface A (n + 2) i.castSucc ≫ codegeneracy A (n + 1) j.succ =
      codegeneracy A n j ≫ coface A (n + 1) i := coface_comp_codegeneracy_of_le A i j h
example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.castSucc < i) :
    coface A (n + 2) i.succ ≫ codegeneracy A (n + 1) j.castSucc =
      codegeneracy A n j ≫ coface A (n + 1) i := coface_comp_codegeneracy_of_gt A i j h
example {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    codegeneracy A (n + 1) i.castSucc ≫ codegeneracy A n j =
      codegeneracy A (n + 1) j.succ ≫ codegeneracy A n i :=
  codegeneracy_comp_codegeneracy A i j h
example (X : D) : SimplexCategoryGenRel ⥤ D := cosimplicialPresentation A X
example (X : D) (n : Nat) : (cosimplicialPresentation A X).obj (.mk n) =
    (iterate A (n + 1)).obj X := cosimplicialPresentation_obj A X n
example (X : D) {n : Nat} (i : Fin (n + 2)) :
    (cosimplicialPresentation A X).map (SimplexCategoryGenRel.δ i) =
      (coface A (n + 1) i).app X := cosimplicialPresentation_map_coface A X i
example (X : D) {n : Nat} (i : Fin (n + 1)) :
    (cosimplicialPresentation A X).map (SimplexCategoryGenRel.σ i) =
      (codegeneracy A n i).app X := cosimplicialPresentation_map_codegeneracy A X i
variable [Preadditive D]
example (n : Nat) : iterate A n ⟶ iterate A (n + 1) := differential A n
example (X : D) : (differential A 0).app X = A.η.app X := differential_zero A X
example (n : Nat) (X : D) : (differential A (n + 1)).app X =
    Sub.sub (α := (iterate A (n + 1)).obj X ⟶ (iterate A (n + 2)).obj X)
      (A.η.app ((iterate A (n + 1)).obj X)) (A.map ((differential A n).app X)) :=
  differential_succ A n X
variable [A.toFunctor.Additive]
example (n : Nat) : differential A n ≫ differential A (n + 1) = 0 := differential_squared A n
example (n : Nat) (X : D) : (differential A n).app X =
    ∑ i : Fin (n + 1), (-1 : Int) ^ i.val • (coface A n i).app X := differential_eq_sum A n X
example (X : D) : CochainComplex D Nat := complex A X
example [HasZeroObject D] (X : D) : (CochainComplex.single₀ D).obj X ⟶ complex A X :=
  augmentation A X
example : D ⥤ CochainComplex D Nat := complexFunctor A
example (n : Nat) : (iterate A n).Additive := inferInstance
example : (complexFunctor A).Additive := inferInstance
variable {E : Type*} [Category* E] [Preadditive E] {L : D ⥤ E} {U : E ⥤ D}
  [L.Additive] (adj : L ⊣ U)
example (X : D) (n : Nat) :
    L.obj ((iterate adj.toMonad (n + 1)).obj X) ⟶ L.obj ((iterate adj.toMonad n).obj X) :=
  contraction adj X n
example (X : D) (n : Nat) :
    L.map ((differential adj.toMonad (n + 1)).app X) ≫ contraction adj X (n + 1) +
      contraction adj X n ≫ L.map ((differential adj.toMonad n).app X) = 𝟙 _ :=
  differential_contraction adj X n
end Monad

section Sections
open Godement.MonadResolution
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable (M : RSheaf R T) (K : RSheafComplex R T)

example (r : Nat) : (Godement.resolution M).X r =
    (iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1)).obj M := rfl
example (r q : Nat) : ((godementBicomplex K).X r).X q =
    (rSections R T).obj ((iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1)).obj (K.X q)) := rfl
example (r q : Nat) : ((godementBicomplex K).X r).d q (q + 1) =
    (rSections R T).map ((iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1)).map
      (K.d q (q + 1))) := rfl
example : RGamma K = (godementBicomplex K).total (ComplexShape.up Nat) := rfl
example (n : Nat) : HyperH K n = (RGamma K).homology n := rfl
example (n : Nat) : SheafH M n = HyperH (degreeZero M) n := rfl
example (r q : Nat) :
    ComplexShape.π (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      r + q := rfl
example (r q : Nat) :
    ComplexShape.ε₁ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (1 : Intˣ) := rfl
example (r q : Nat) :
    ComplexShape.ε₂ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (-1 : Intˣ) ^ r := rfl
example (r : Nat) :
    Finite {p : Nat × Nat //
      ComplexShape.π (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) p = r} :=
  inferInstance
example (U : (TopologicalSpace.Opens T)ᵒᵖ) (r : R) (s : M.obj.obj U) :
    (((Godement.resolutionAugmentation M).f 0).hom.app U) (r • s) =
      r • (((Godement.resolutionAugmentation M).f 0).hom.app U) s :=
  ((((Godement.resolutionAugmentation M).f 0).hom.app U).hom).map_smul r s
example (r q : Nat) : ((godementBicomplex K).d r (r + 1)).f q =
    (rSections R T).map
      ((differential (Godement.stalkMonad (ModuleCat R) T) (r + 1)).app (K.X q)) := by
  change (rSections R T).map
    ((complex (Godement.stalkMonad (ModuleCat R) T) (K.X q)).d r (r + 1)) = _
  dsimp only [complex, CochainComplex.of]
  erw [CochainComplex.of_d]
example {L P : RSheafComplex R T} (f : K ⟶ L) (g : L ⟶ P) :
    (RGammaFunctor R T).map (f ≫ g) = (RGammaFunctor R T).map f ≫ (RGammaFunctor R T).map g :=
  (RGammaFunctor R T).map_comp f g
example : (RGammaFunctor R T).map (𝟙 K) = 𝟙 (RGamma K) := (RGammaFunctor R T).map_id K

example : (rSections R T).obj M = M.obj.obj (op ⊤) := rfl

example (n : Nat) : (Godement.augmentedShortComplex M n).Exact :=
  Godement.augmented_exact M n

example (n : Nat) : TopCat.Sheaf.IsFlasque ((Godement.resolution M).X n) :=
  Godement.resolution_isFlasque M n

example : QuasiIso (Godement.resolutionAugmentation M) := inferInstance

example : (Godement.adjunction (ModuleCat R) T).unit = Godement.unit T :=
  Godement.adjunction_unit T

example : (Godement.stalkMonad (ModuleCat R) T).toFunctor =
    Godement.stalkProduct (ModuleCat R) T := rfl

example (x : T) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map ((Godement.unit T).app M).hom ≫
      Godement.stalkRetraction T M x = 𝟙 _ :=
  Godement.stalk_unit_retraction T M x

example (n : Nat) (x : T) :
    ((Godement.stalkFamily (ModuleCat R) T).map
        ((differential ((Godement.adjunction (ModuleCat R) T).toMonad) (n + 1)).app M)) x ≫
      contraction (Godement.adjunction (ModuleCat R) T) M (n + 1) x +
      contraction (Godement.adjunction (ModuleCat R) T) M n x ≫
        ((Godement.stalkFamily (ModuleCat R) T).map
          ((differential ((Godement.adjunction (ModuleCat R) T).toMonad) n).app M)) x = 𝟙 _ :=
  congrArg (fun f => f x)
    (differential_contraction (Godement.adjunction (ModuleCat R) T) M n)

example [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]
    [TopCat.Sheaf.IsFlasque M] (n : Nat) :
    Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1)) :=
  flasque_rSheafH_subsingleton M n

example (r q : Nat) :
    (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q (r + q) rfl ≫
        (RGamma K).d (r + q) (r + q + 1) =
      ((godementBicomplex K).d r (r + 1)).f q ≫
        (godementBicomplex K).ιTotal (ComplexShape.up Nat) (r + 1) q (r + q + 1)
          (by change r + 1 + q = r + q + 1; omega) +
      (-1 : Intˣ) ^ r • (((godementBicomplex K).X r).d q (q + 1) ≫
        (godementBicomplex K).ιTotal (ComplexShape.up Nat) r (q + 1) (r + q + 1)
          (by change r + (q + 1) = r + q + 1; omega)) := by
  change _ ≫ ((godementBicomplex K).D₁ _ _ _ + (godementBicomplex K).D₂ _ _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _
      (show (ComplexShape.up Nat).Rel r (r + 1) from rfl) _ _
      (by change r + 1 + q = r + q + 1; omega),
    HomologicalComplex₂.d₂_eq _ _ _
      (show (ComplexShape.up Nat).Rel q (q + 1) from rfl) _
      (by change r + (q + 1) = r + q + 1; omega)]
  change (1 : Intˣ) • _ + _ = _
  rw [one_smul]
  rfl

end Sections
