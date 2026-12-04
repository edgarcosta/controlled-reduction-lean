import PoleReduction.DifferentialForms.SheafGodement.ExtComparison

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective.GeometricCohomology

noncomputable section

variable {R : Type} [CommRing R] {T : TopCat.{0}}

example (M : RSheaf R T) :
    RGamma (degreeZero M) ≅ (sectionResolutionFunctor R T).obj M :=
  Godement.degreeZeroTotalIso M

example {M N : RSheaf R T} (f : M ⟶ N) :
    (RGammaFunctor R T).map ((CochainComplex.single₀ _).map f) ≫
        (Godement.degreeZeroTotalIso N).hom =
      (Godement.degreeZeroTotalIso M).hom ≫ (sectionResolutionFunctor R T).map f :=
  Godement.degreeZeroTotalIso_naturality f

example (M : RSheaf R T) (n : Nat) :
    (Godement.degreeZeroTotalIso M).inv.f n =
      (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) n 0 n (by simp) :=
  Godement.degreeZeroTotalIso_inv_f M n

example (M : RSheaf R T) (n : Nat) :
    (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) n 0 n (by simp) ≫
      (Godement.degreeZeroTotalIso M).hom.f n = 𝟙 _ :=
  Godement.degreeZeroTotalIso_ι_hom M n

example (M : RSheaf R T) (n : Nat) :
    ((sectionResolutionFunctor R T).obj M).d n (n + 1) ≫
        (Godement.degreeZeroTotalIso M).inv.f (n + 1) =
      (Godement.degreeZeroTotalIso M).inv.f n ≫ (RGamma (degreeZero M)).d n (n + 1) :=
  ((Godement.degreeZeroTotalIso M).inv.comm n (n + 1)).symm

example (M : RSheaf R T) (n : Nat) :
    ((Godement.augmentedShortComplex M n).map (rSheafToAbelian R T)).Exact :=
  Godement.rSheafToAbelian_exact _ (Godement.augmented_exact M n)

example (M : RSheaf R T) (n : Nat) :
    (Godement.forgottenCycleShortComplex M n).ShortExact :=
  Godement.forgottenCycleShortComplex_shortExact M n

example (M : RSheaf R T) (n : Nat) :
    IsColimit (CokernelCofork.ofπ (Godement.cycleShortComplex M n).g
      (Godement.cycleShortComplex M n).zero) :=
  (Godement.cycleShortComplex_shortExact M n).exact.gIsCokernel

example (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    (godementSheafHZeroSections M).symm s = Godement.germClass M s :=
  godementSheafHZeroSections_symm M s

example (M : RSheaf R T) :
    Godement.germClass M = Godement.germCycle M ≫ (RGamma (degreeZero M)).homologyπ 0 :=
  Godement.germClass_eq_cycle M

example (M : RSheaf R T) :
    Godement.germCycle M ≫ (RGamma (degreeZero M)).iCycles 0 =
      (rSections R T).map ((Godement.unit T).app M) ≫
        (godementBicomplex (degreeZero M)).ιTotal (ComplexShape.up Nat) 0 0 0 (by simp) :=
  Godement.germCycle_i M

example (a : R) (M : RSheaf R T) (V : (Opens T)ᵒᵖ) (s : M.obj.obj V) :
    (rSheafScalar a M).hom.app V s = a • s := rfl

set_option backward.isDefEq.respectTransparency false

variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})]

example (M : RSheaf R T) :
    SheafH M 0 ≃+ Sheaf.H ((rSheafToAbelian R T).obj M) 0 :=
  godementSheafHComparisonZero M

example {M N : RSheaf R T} (f : M ⟶ N) (x : SheafH M 0) :
    godementSheafHComparisonZero N
        (HomologicalComplex.homologyMap
          ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map f)) 0 x) =
      Sheaf.H.map ((rSheafToAbelian R T).map f) 0 (godementSheafHComparisonZero M x) :=
  godementSheafHComparisonZero_naturality f x

example (M : RSheaf R T) (s : M.obj.obj (op ⊤)) :
    Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop
      (godementSheafHComparisonZero M (Godement.germClass M s)) = s :=
  godementSheafHComparisonZero_sections M s

example (M : RSheaf R T) (a : R) (x : SheafH M 0) :
    godementSheafHComparisonZero M (a • x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (rSheafScalar a M)) 0
        (godementSheafHComparisonZero M x) :=
  godementSheafHComparisonZero_smul M a x

example (M : RSheaf R T) (j n : Nat) :
    Function.Surjective
      (Sheaf.H.δ (Godement.forgottenCycleShortComplex_shortExact M j) n (n + 1) rfl) :=
  Godement.cycleConnecting_surjective M j n

example (M : RSheaf R T) (j n : Nat) :
    Sheaf.H (Godement.forgottenCycleShortComplex M j).X₃ (n + 1) ≃+
      Sheaf.H (Godement.forgottenCycleShortComplex M j).X₁ (n + 2) :=
  Godement.cycleConnectingEquiv M j n

example (M : RSheaf R T) (j : Nat)
    (s : (Godement.forgottenCycleShortComplex M j).X₃.obj.obj (op ⊤)) :
    Sheaf.H.δ (Godement.forgottenCycleShortComplex_shortExact M j) 0 1 rfl
        ((Sheaf.H.equiv₀ _ isTerminalTop).symm s) = 0 ↔
      ∃ t : (Godement.forgottenCycleShortComplex M j).X₂.obj.obj (op ⊤),
        (Godement.forgottenCycleShortComplex M j).g.hom.app (op ⊤) t = s :=
  Godement.cycleConnecting_zero_iff M j s

example {M N : RSheaf R T} (f : M ⟶ N) (j n : Nat)
    (x : Sheaf.H (Godement.forgottenCycleShortComplex M j).X₃ n) :
    Sheaf.H.δ (Godement.forgottenCycleShortComplex_shortExact N j) n (n + 1) rfl
        (Sheaf.H.map ((rSheafToAbelian R T).map (Godement.cycleShortComplexMap f j).τ₃) n x) =
      Sheaf.H.map ((rSheafToAbelian R T).map (Godement.cycleShortComplexMap f j).τ₁) (n + 1)
        (Sheaf.H.δ (Godement.forgottenCycleShortComplex_shortExact M j) n (n + 1) rfl x) :=
  Godement.cycleConnecting_naturality f j n x

example (M : RSheaf R T) (a : R) (x : SheafH M 0) :
    HomologicalComplex.homologyMap
        ((RGammaFunctor R T).map ((CochainComplex.single₀ _).map (rSheafScalar a M))) 0 x =
      a • x :=
  godementSheafHMap_scalar_zero M a x

example (M : RSheaf R T) :
    (godementSheafHComparisonZero M).trans
        (Sheaf.H.equiv₀ ((rSheafToAbelian R T).obj M) isTerminalTop) =
      godementSheafHZeroSections M :=
  godementSheafHComparisonZero_trans_equiv0 M
