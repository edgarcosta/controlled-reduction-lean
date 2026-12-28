import PoleReduction.DifferentialForms.SheafGodement.TotalInvariance

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective.GeometricCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] (T : TopCat.{0})

example : (Godement.stalkProduct (ModuleCat R) T).Additive := inferInstance
example : (Godement.stalkProduct (ModuleCat R) T).PreservesHomology := inferInstance
example (k : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) k).PreservesHomology :=
  inferInstance
example (r : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).PreservesHomology := inferInstance

open Godement Godement.MonadResolution

variable {R T}

example (S : ShortComplex (RSheaf R T)) (h : S.ShortExact) :
    (S.map (stalkProduct (ModuleCat R) T)).ShortExact := by
  have := (stalkProduct (ModuleCat R) T).preservesFiniteLimits_of_preservesHomology
  have := (stalkProduct (ModuleCat R) T).preservesFiniteColimits_of_preservesHomology
  exact h.map_of_exact _
example (S : ShortComplex (RSheaf R T)) (h : S.ShortExact) (k : Nat) :
    (S.map (iterate (stalkMonad (ModuleCat R) T) k)).ShortExact := by
  have := (iterate (stalkMonad (ModuleCat R) T) k).preservesFiniteLimits_of_preservesHomology
  have := (iterate (stalkMonad (ModuleCat R) T) k).preservesFiniteColimits_of_preservesHomology
  exact h.map_of_exact _
example (S : ShortComplex (RSheaf R T)) (h : S.ShortExact) (r : Nat) :
    (S.map (iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙ rSections R T)).ShortExact := by
  have := (iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
    rSections R T).preservesFiniteLimits_of_preservesHomology
  have := (iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
    rSections R T).preservesFiniteColimits_of_preservesHomology
  exact h.map_of_exact _

example (M : RSheaf R T) :
    (rSections R T).obj ((stalkProduct (ModuleCat R) T).obj M) ≅
      ModuleCat.of R (∀ x : T, (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj M.obj) :=
  stalkProductSectionsIso R T M

open Classical in
example (M : RSheaf R T) (x : T) :
    (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (rSections R T).map
        (Pi.π (fun y : T => skyscraperSheaf y
          ((TopCat.Presheaf.stalkFunctor (ModuleCat R) y).obj M.obj)) x) ≫
        (skyscraperSectionsIso R T x _).hom :=
  stalkProductSectionsIso_hom_comp_proj R T M x

example {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R T).map ((stalkProduct (ModuleCat R) T).map f) ≫
        (stalkProductSectionsIso R T N).hom =
      (stalkProductSectionsIso R T M).hom ≫ ModuleCat.ofHom
        (LinearMap.pi (fun x : T =>
          ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map f.hom).hom.comp
            (LinearMap.proj x))) :=
  stalkProductSectionsIso_naturality R T f

variable {K L : RSheafComplex R T} (f : K ⟶ L)

example (r : Nat) :
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r =
    ((iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).mapHomologicalComplex _).map f := rfl

example [QuasiIso f] (r : Nat) :
    QuasiIso (((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r) :=
  godementBicomplex_map_column_quasiIso R T f r

example [QuasiIso f] (r n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (((HomologicalComplex₂.flipFunctor _ _ _).map
        (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f)).f r) n) := by
  have := godementBicomplex_map_column_quasiIso R T f r
  infer_instance

example (r : Nat) : QuasiIso
    (((iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).mapHomologicalComplex _).map
        (𝟙 (HomologicalComplex.zero : RSheafComplex R T))) :=
  inferInstance

example (M : RSheaf R T) (r : Nat) : QuasiIso
    (((iterate (stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).mapHomologicalComplex _).map
        (Godement.resolutionAugmentation M)) := inferInstance

example (K : RSheafComplex R T) (r q : Nat) : ((godementBicomplex K).X r).d q (q + 1) =
    (rSections R T).map ((iterate (stalkMonad (ModuleCat R) T) (r + 1)).map
      (K.d q (q + 1))) := rfl

example (K : RSheafComplex R T) (r q : Nat) :
    ((godementBicomplex K).d r (r + 1)).f q =
      (rSections R T).map
        ((differential (stalkMonad (ModuleCat R) T) (r + 1)).app (K.X q)) := by
  change (rSections R T).map
    ((complex (stalkMonad (ModuleCat R) T) (K.X q)).d r (r + 1)) = _
  dsimp only [complex, CochainComplex.of]
  erw [CochainComplex.of_d]

example (K : RSheafComplex R T) : RGamma K =
    (godementBicomplex K).total (ComplexShape.up Nat) := rfl
example : (RGammaFunctor R T).map f = HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((sectionResolutionFunctor R T).mapHomologicalComplex _).map f))
    (ComplexShape.up Nat) := rfl
example (n : Nat) : Finite {p : Nat × Nat // p.1 + p.2 = n} := inferInstance
example (r q : Nat) :
    ComplexShape.ε₁ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (1 : Intˣ) := rfl
example (r q : Nat) :
    ComplexShape.ε₂ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (-1 : Intˣ) ^ r := rfl

variable (K : RSheafComplex R T)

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

example
    (B C : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (phi : B ⟶ C) (hphi : ∀ r : Nat, QuasiIso (phi.f r)) :
    QuasiIso (HomologicalComplex₂.total.map phi (ComplexShape.up Nat)) :=
  totalMap_quasiIso_of_vertical B C phi hphi

example [QuasiIso f] : QuasiIso ((RGammaFunctor R T).map f) :=
  RGamma_map_quasiIso f

example [QuasiIso f] (n : Nat) :
    IsIso (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n) :=
  hyperHMap_isIso f n

example [QuasiIso f] (n : Nat) :
    letI := hyperHMap_isIso f n
    (asIso (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n)).hom =
      HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n := rfl

example : QuasiIso ((RGammaFunctor R T).map
    (𝟙 (HomologicalComplex.zero : RSheafComplex R T))) :=
  RGamma_map_quasiIso _

example (M : RSheaf R T) :
    QuasiIso ((RGammaFunctor R T).map (resolutionAugmentation M)) :=
  RGamma_map_quasiIso _

example (M : RSheaf R T) :
    IsIso (HomologicalComplex.homologyMap
      ((RGammaFunctor R T).map (resolutionAugmentation M)) 0) :=
  hyperHMap_isIso _ 0

example (M : RSheaf R T) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      ((RGammaFunctor R T).map (resolutionAugmentation M)) (n + 1)) :=
  hyperHMap_isIso _ _

example (M N : RSheaf R T) (g : M ⟶ N) [IsIso g] (m n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      ((RGammaFunctor R T).map ((HomologicalComplex.single _ _ m).map g)) n) :=
  hyperHMap_isIso _ _

example (M : RSheaf R T) (n : Nat) :
    HomologicalComplex.homologyMap ((RGammaFunctor R T).map (𝟙 (degreeZero M))) n = 𝟙 _ := by
  simp

example {J : RSheafComplex R T} (g : L ⟶ J) (n : Nat) :
    HomologicalComplex.homologyMap ((RGammaFunctor R T).map (f ≫ g)) n =
      HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n ≫
        HomologicalComplex.homologyMap ((RGammaFunctor R T).map g) n := by
  simp [HomologicalComplex.homologyMap_comp]
