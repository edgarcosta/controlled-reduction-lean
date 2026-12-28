import PoleReduction.DifferentialForms.SheafGodement

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat} (M : RSheaf R T)

example : RSheafComplex R T := degreeZero M

example : (degreeZero M).X 0 = M := rfl

example : Mono ((Godement.unit (C := ModuleCat R) T).app M) := inferInstance

example : TopCat.Sheaf.IsFlasque ((Godement.stalkProduct (ModuleCat R) T).obj M) :=
  Godement.stalkProduct_isFlasque T M

variable (A : TopCat.Sheaf AddCommGrpCat T)
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]
  [TopCat.Sheaf.IsFlasque A]

example (n : Nat) : Subsingleton (Sheaf.H A (n + 1)) := flasque_sheafH_subsingleton A n

example : Godement.stalkFamily (ModuleCat R) T ⊣ Godement.skyscraperProduct (ModuleCat R) T :=
  Godement.adjunction (ModuleCat R) T

example [TopCat.Sheaf.IsFlasque M] (n : Nat) :
    Subsingleton (Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1)) :=
  flasque_rSheafH_subsingleton M n

example : (Godement.adjunction (ModuleCat R) T).unit = Godement.unit T :=
  Godement.adjunction_unit T

example (x : T) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map ((Godement.unit T).app M).hom ≫
      Godement.stalkRetraction T M x = 𝟙 _ :=
  Godement.stalk_unit_retraction T M x

example {N : RSheaf R T} (f : M ⟶ N) :
    f ≫ (Godement.unit T).app N =
      (Godement.unit T).app M ≫ (Godement.stalkProduct (ModuleCat R) T).map f :=
  (Godement.unit T).naturality f

example (U : (TopologicalSpace.Opens T)ᵒᵖ) (r : R) (s : M.obj.obj U) :
    (((Godement.unit T).app M).hom.app U) (r • s) =
      r • (((Godement.unit T).app M).hom.app U) s :=
  ((((Godement.unit T).app M).hom.app U).hom).map_smul r s

example (n : Nat) : (Godement.augmentedShortComplex M n).Exact :=
  Godement.augmented_exact M n

example (n : Nat) : (Godement.resolution M).ExactAt (n + 1) :=
  Godement.resolution_exactAt M n

example (n : Nat) : TopCat.Sheaf.IsFlasque ((Godement.resolution M).X n) :=
  Godement.resolution_isFlasque M n

example : QuasiIso (Godement.resolutionAugmentation M) := inferInstance

example : (Godement.resolutionAugmentation M).f 0 = (Godement.unit T).app M :=
  Godement.resolutionAugmentation_f_zero M

example (K : RSheafComplex R T) : CochainComplex (ModuleCat R) Nat := RGamma K

example (K : RSheafComplex R T) (n : Nat) : ModuleCat R := HyperH K n

example (n : Nat) : ModuleCat R := SheafH M n

example (K : RSheafComplex R T) (r q : Nat) :
    ((godementBicomplex K).X r).X q =
      (rSections R T).obj
        ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1)).obj
          (K.X q)) := rfl

example (K : RSheafComplex R T) :
    RGamma K = (godementBicomplex K).total (ComplexShape.up Nat) := rfl

example (r q : Nat) :
    ComplexShape.ε₂ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (-1 : Intˣ) ^ r := rfl

example (n : Nat) : Finite {p : Nat × Nat // p.1 + p.2 = n} := inferInstance

example (n : Nat) :
    (Godement.MonadResolution.cosimplicialPresentation
      (Godement.stalkMonad (ModuleCat R) T) M).obj (.mk n) =
      (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).obj M :=
  Godement.MonadResolution.cosimplicialPresentation_obj _ M n

set_option backward.isDefEq.respectTransparency false

open Godement

example (M : RSheaf R T) (s : (rSections R T).obj M) :
    (hyperHZeroCyclesEquiv (degreeZero M)).symm
      ((degreeZeroClosedSectionsEquiv M).symm s) = germClass M s := by
  have hc : ModuleCat.ofHom (degreeZeroClosedSectionsEquiv M).symm.toLinearMap ≫
      zeroSectionsToCycles (degreeZero M) = germCycle M := by
    apply (cancel_mono ((RGamma (degreeZero M)).iCycles 0)).mp
    rw [Category.assoc, germCycle_i]
    dsimp only [zeroSectionsToCycles]
    rw [HomologicalComplex.liftCycles_i]
    rfl
  rw [hyperHZeroCyclesEquiv_symm, germClass_eq_cycle]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f ≫ (RGamma (degreeZero M)).homologyπ 0) hc) s

example (M : RSheaf R T) (x : SheafH M 0) :
    degreeZeroClosedSectionsEquiv M (hyperHZeroCyclesEquiv (degreeZero M) x) =
      ((godementSheafHComparison M 0).trans
        (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop)) x := by
  rw [godementSheafHComparison_trans_equiv0]
  have hi (s : (rSections R T).obj M) :
      (hyperHZeroCyclesEquiv (degreeZero M)).symm
        ((degreeZeroClosedSectionsEquiv M).symm s) = germClass M s := by
    have hc : ModuleCat.ofHom (degreeZeroClosedSectionsEquiv M).symm.toLinearMap ≫
        zeroSectionsToCycles (degreeZero M) = germCycle M := by
      apply (cancel_mono ((RGamma (degreeZero M)).iCycles 0)).mp
      rw [Category.assoc, germCycle_i]
      dsimp only [zeroSectionsToCycles]
      rw [HomologicalComplex.liftCycles_i]
      rfl
    rw [hyperHZeroCyclesEquiv_symm, germClass_eq_cycle]
    exact ConcreteCategory.congr_hom
      (congrArg (fun f => f ≫ (RGamma (degreeZero M)).homologyπ 0) hc) s
  apply (godementSheafHZeroSections M).symm.injective
  calc
    _ = x := by
      rw [godementSheafHZeroSections_symm, ← hi]
      simp only [LinearEquiv.symm_apply_apply]
    _ = _ := ((godementSheafHZeroSections M).symm_apply_apply x).symm

example {K L : RSheafComplex R T} (f : K ⟶ L) :
    rGammaPullback (𝟙 T) (f ≫ (pushforwardComplexIdIso R T).inv.app L) =
      (RGammaFunctor R T).map f := rGammaPullback_sameSpace f

example {K L : RSheafComplex R T} (f : K ⟶ L) (n : Nat) :
    hyperHPullback (𝟙 T) (f ≫ (pushforwardComplexIdIso R T).inv.app L) n =
      (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n).hom :=
  hyperHPullback_sameSpace f n

section AssembledCosimplicial
open scoped Simplicial

example : CosimplicialObject (RSheaf R T) := godement M

example (n : Nat) : (godement M).obj ⦋n⦌ =
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).obj M :=
  godement_obj M n

example {n : Nat} (i : Fin (n + 2)) : (godement M).δ i =
    (Godement.MonadResolution.coface (Godement.stalkMonad (ModuleCat R) T) (n + 1) i).app M :=
  godement_coface M i

example {n : Nat} (i : Fin (n + 1)) : (godement M).σ i =
    (Godement.MonadResolution.codegeneracy (Godement.stalkMonad (ModuleCat R) T) n i).app M :=
  godement_codegeneracy M i

example : (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M) ≅
    Godement.resolution M := godementAlternatingIso M

example : godement M = Godement.SimplexPresentation.fromSimplex ⋙
    Godement.MonadResolution.cosimplicialPresentation (Godement.stalkMonad (ModuleCat R) T) M := rfl

example {N : RSheaf R T} (f : M ⟶ N) (n : Nat) :
    (godementFunctor.map f).app ⦋n⦌ =
      (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (n + 1)).map f :=
  godementFunctor_map_app f n

example {n : Nat} (i j : Fin (n + 2)) (h : i ≤ j) :
    (godement M).δ i ≫ (godement M).δ j.succ =
      (godement M).δ j ≫ (godement M).δ i.castSucc := (godement M).δ_comp_δ h

example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i ≤ j.castSucc) :
    (godement M).δ i.castSucc ≫ (godement M).σ j.succ =
      (godement M).σ j ≫ (godement M).δ i := (godement M).δ_comp_σ_of_le h

example {n : Nat} (i : Fin (n + 1)) :
    (godement M).δ i.castSucc ≫ (godement M).σ i = 𝟙 _ := (godement M).δ_comp_σ_self

example {n : Nat} (i : Fin (n + 1)) :
    (godement M).δ i.succ ≫ (godement M).σ i = 𝟙 _ := (godement M).δ_comp_σ_succ

example {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.castSucc < i) :
    (godement M).δ i.succ ≫ (godement M).σ j.castSucc =
      (godement M).σ j ≫ (godement M).δ i := (godement M).δ_comp_σ_of_gt h

example {n : Nat} (i j : Fin (n + 1)) (h : i ≤ j) :
    (godement M).σ i.castSucc ≫ (godement M).σ j =
      (godement M).σ j.succ ≫ (godement M).σ i := (godement M).σ_comp_σ h

example (n : Nat) :
    ((AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).obj (godement M)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : Int) ^ i.val •
        (Godement.MonadResolution.coface
          (Godement.stalkMonad (ModuleCat R) T) (n + 1) i).app M := by
  rw [godement_alternating_d, Godement.resolution_d, Godement.MonadResolution.differential_eq_sum]

example (n : Nat) : (godementAlternatingIso M).hom.f n = 𝟙 _ :=
  godementAlternatingIso_hom_f M n

example (n : Nat) : (godementAlternatingIso M).inv.f n = 𝟙 _ :=
  godementAlternatingIso_inv_f M n

example {N : RSheaf R T} (f : M ⟶ N) :
    (AlgebraicTopology.alternatingCofaceMapComplex (RSheaf R T)).map (godementFunctor.map f) ≫
      (godementAlternatingIso N).hom = (godementAlternatingIso M).hom ≫
        (Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)).map f :=
  godementAlternatingIso_naturality f

example : (godementAugmentation M).f 0 = (Godement.unit T).app M :=
  godementAugmentation_f_zero M

example : godementAugmentation M ≫ (godementAlternatingIso M).hom =
    Godement.resolutionAugmentation M := godementAugmentation_alternatingIso M

end AssembledCosimplicial

section AssembledTotal
open Godement.MonadResolution
variable {K L : RSheafComplex R T} (f : K ⟶ L)

example : (Godement.stalkProduct (ModuleCat R) T).PreservesHomology := inferInstance

example (k : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) k).PreservesHomology :=
  inferInstance

example (r : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) (r + 1) ⋙
      rSections R T).PreservesHomology := inferInstance

example (M : RSheaf R T) :
    (rSections R T).obj ((stalkProduct (ModuleCat R) T).obj M) ≅
      ModuleCat.of R (∀ x : T, (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj M.obj) :=
  stalkProductSectionsIso R T M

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

example (r q : Nat) :
    ComplexShape.ε₁ (ComplexShape.up Nat) (ComplexShape.up Nat) (ComplexShape.up Nat) (r, q) =
      (1 : Intˣ) := rfl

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

example [QuasiIso f] : QuasiIso ((RGammaFunctor R T).map f) :=
  RGamma_map_quasiIso f

example [QuasiIso f] (n : Nat) :
    IsIso (HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n) :=
  hyperHMap_isIso f n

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

end AssembledTotal

section AssembledExt
open TopologicalSpace

example (M : RSheaf R T) :
    RGamma (degreeZero M) ≅ (sectionResolutionFunctor R T).obj M :=
  Godement.degreeZeroTotalIso M

example (M : RSheaf R T) (n : Nat) :
    ((Godement.augmentedShortComplex M n).map (rSheafToAbelian R T)).Exact :=
  Godement.rSheafToAbelian_exact _ (Godement.augmented_exact M n)

example (a : R) (M : RSheaf R T) (V : (Opens T)ᵒᵖ) (s : M.obj.obj V) :
    (rSheafScalar a M).hom.app V s = a • s := rfl

example (M : RSheaf R T) (n : Nat) :
    SheafH M n ≃+ Sheaf.H ((rSheafToAbelian R T).obj M) n :=
  godementSheafHComparison M n

example (M : RSheaf R T) (n : Nat) :
    SheafH M (n + 1) ≃+ Sheaf.H ((rSheafToAbelian R T).obj M) (n + 1) :=
  godementSheafHComparison M (n + 1)

example {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) (x : SheafH M n) :
    godementSheafHComparison N n
        (HomologicalComplex.homologyMap
          ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) n x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) n (godementSheafHComparison M n x) :=
  godementSheafHComparison_naturality f n x

example (M : RSheaf R T) (a : R) (n : Nat) (x : SheafH M n) :
    godementSheafHComparison M n (a • x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (rSheafScalar a M)) n
        (godementSheafHComparison M n x) :=
  godementSheafHComparison_smul M a n x

example (M : RSheaf R T) (a : R) (n : Nat) (x : SheafH M (n + 1)) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map (rSheafScalar a M))) (n + 1) x =
      a • x := godementSheafHMap_scalar M a (n + 1) x

example (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    (godementSheafHComparison M 0).symm ((Sheaf.H.equiv₀ _ isTerminalTop).symm s) =
      Godement.germClass M s := by
  apply (godementSheafHComparison M 0).injective
  rw [AddEquiv.apply_symm_apply]
  apply (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop).injective
  rw [AddEquiv.apply_symm_apply, godementSheafHComparison_sections]

example (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop
      (godementSheafHComparison M 0 (Godement.germClass M s)) = s :=
  godementSheafHComparison_sections M s

example (M : RSheaf R T) :
    (godementSheafHComparison M 0).trans (Sheaf.H.equiv₀ _ isTerminalTop) =
      godementSheafHZeroSections M := godementSheafHComparison_trans_equiv0 M

example (M : RSheaf R T) (n : Nat)
    (x : ((sectionResolutionFunctor R T).obj M).cycles (n + 1)) :
    godementSheafHComparison M (n + 1)
      ((HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) (n + 1)).inv
        (((sectionResolutionFunctor R T).obj M).homologyπ (n + 1) x)) =
      Godement.cycleExtMap M n x := godementSheafHComparison_cycle M n x

end AssembledExt

section AssembledPullback
open TopologicalSpace Godement.MonadResolution
variable {S U : TopCat.{0}}
variable {K K' : RSheafComplex R S} {L L' : RSheafComplex R T} {P : RSheafComplex R U}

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

end AssembledPullback

example {M N : RSheaf R T} (f : M ⟶ N) (n : Nat) (x : SheafH M n) :
    godementSheafHComparison N n
      (hyperHPullback (𝟙 T)
        ((CochainComplex.single₀ _).map f ≫
          (pushforwardComplexIdIso R T).inv.app (degreeZero N)) n x) =
    Sheaf.H.map ((rSheafToAbelian R T).map f) n (godementSheafHComparison M n x) := by
  rw [hyperHPullback_sameSpace]
  exact godementSheafHComparison_naturality f n x

example (M : RSheaf R T) (a : R) (n : Nat) :
    hyperHPullback (𝟙 T)
      ((CochainComplex.single₀ _).map (rSheafScalar a M) ≫
        (pushforwardComplexIdIso R T).inv.app (degreeZero M)) n = a • LinearMap.id := by
  rw [hyperHPullback_sameSpace]
  ext x
  exact godementSheafHMap_scalar M a n x
