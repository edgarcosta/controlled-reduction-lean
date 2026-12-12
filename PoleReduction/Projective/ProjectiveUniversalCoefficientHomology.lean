import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology coefficient maps without an exactness hypothesis

A coefficient map of complexes first induces a map on homology after restriction
of scalars.  The tensor/restriction adjunction then gives its scalar extension.
This construction does not require the coefficient algebra to be flat.  In
particular, existence and naturality of the map are kept separate from the
question whether that map is an isomorphism.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace Projective.GeometricCohomology.ProjectiveUniversalCoefficientHomology

variable {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)

private def restrictionHomologyIso (C : CochainComplex (ModuleCat S) Nat) (m : Nat) :
    (((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C).homology m ≅
        (ModuleCat.restrictScalars rho).obj (C.homology m) :=
  (C.sc m).mapHomologyIso (ModuleCat.restrictScalars rho)

private theorem restrictionHomology_naturality
    {C D : CochainComplex (ModuleCat S) Nat} (f : C ⟶ D) (m : Nat) :
    HomologicalComplex.homologyMap
        (((ModuleCat.restrictScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).map f) m ≫
        (restrictionHomologyIso rho D m).hom =
      (restrictionHomologyIso rho C m).hom ≫
        (ModuleCat.restrictScalars rho).map (HomologicalComplex.homologyMap f m) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat S) (ComplexShape.up Nat) m).map f)
    (ModuleCat.restrictScalars rho)

/-- The actual coefficient map on homology, transposed along scalar extension. -/
def map (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D) (m : Nat) :
    (ModuleCat.extendScalars rho).obj (C.homology m) ⟶ D.homology m :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (HomologicalComplex.homologyMap f m ≫
      (restrictionHomologyIso rho D m).hom)

theorem homEquiv_map (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _ (map rho C D f m) =
      HomologicalComplex.homologyMap f m ≫
        (restrictionHomologyIso rho D m).hom :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).apply_symm_apply _

/-- Characterization on the unit of the tensor/restriction adjunction. -/
theorem adjunction (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D) (m : Nat) :
    (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map (map rho C D f m) =
      HomologicalComplex.homologyMap f m ≫
        (restrictionHomologyIso rho D m).hom := by
  simpa only [Adjunction.homEquiv_unit] using homEquiv_map rho C D f m

/-- The adjunction characterizes the coefficient map uniquely. -/
theorem map_eq_of_adjunction (C : CochainComplex (ModuleCat R) Nat)
    (D : CochainComplex (ModuleCat S) Nat)
    (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D) (m : Nat)
    (k : (ModuleCat.extendScalars rho).obj (C.homology m) ⟶ D.homology m)
    (hk : (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map k =
      HomologicalComplex.homologyMap f m ≫
        (restrictionHomologyIso rho D m).hom) :
    map rho C D f m = k := by
  apply ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).injective
  rw [homEquiv_map, Adjunction.homEquiv_unit]
  exact hk.symm

/-- A commuting coefficient square of complexes induces its tensor homology square. -/
theorem naturality
    {C C' : CochainComplex (ModuleCat R) Nat}
    {D D' : CochainComplex (ModuleCat S) Nat}
    (f : C ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D)
    (f' : C' ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj D')
    (a : C ⟶ C') (b : D ⟶ D')
    (h : f ≫ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).map b = a ≫ f') (m : Nat) :
    map rho C D f m ≫ HomologicalComplex.homologyMap b m =
      (ModuleCat.extendScalars rho).map (HomologicalComplex.homologyMap a m) ≫
        map rho C' D' f' m := by
  apply ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    homEquiv_map, homEquiv_map]
  rw [Category.assoc, ← restrictionHomology_naturality,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp, h,
    HomologicalComplex.homologyMap_comp, Category.assoc]


private def homologyTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (ModuleCat.extendScalars rho).obj (C.homology m) ≅
      (((ModuleCat.extendScalars rho).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).homology m :=
  ((C.sc m).mapHomologyIso (ModuleCat.extendScalars rho)).symm

private def cyclesTensorIso (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (ModuleCat.extendScalars rho).obj (C.cycles m) ≅
      (((ModuleCat.extendScalars rho).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C).cycles m :=
  ((C.sc m).mapCyclesIso (ModuleCat.extendScalars rho)).symm

private theorem cyclesTensorIso_iCycles
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (cyclesTensorIso rho C m).hom ≫
        (((ModuleCat.extendScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).iCycles m =
      (ModuleCat.extendScalars rho).map (C.iCycles m) := by
  let E := ModuleCat.extendScalars rho
  let T := C.sc m
  change (T.mapCyclesIso E).inv ≫ (T.map E).iCycles = E.map T.iCycles
  rw [← T.mapCyclesIso_hom_iCycles E, Iso.inv_hom_id_assoc]

private theorem preservedHomologyπ
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] (T : ShortComplex A)
    [F.PreservesLeftHomologyOf T] :
    F.map T.homologyπ ≫ (T.mapHomologyIso F).inv =
      (T.mapCyclesIso F).inv ≫ (T.map F).homologyπ := by
  rw [T.leftHomologyData.mapHomologyIso_eq F, T.leftHomologyData.mapCyclesIso_eq F]
  change F.map T.homologyπ ≫
      (F.map T.leftHomologyData.homologyIso.hom ≫
        (T.leftHomologyData.map F).homologyIso.inv) =
    (F.map T.leftHomologyData.cyclesIso.hom ≫
        (T.leftHomologyData.map F).cyclesIso.inv) ≫ (T.map F).homologyπ
  erw [Category.assoc (F.map T.leftHomologyData.cyclesIso.hom)]
  erw [← Category.assoc, ← F.map_comp,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    F.map_comp, Category.assoc]
  congr 1
  exact (T.leftHomologyData.map F).π_comp_homologyIso_inv

private theorem preservedHomologyπ_forward
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] (T : ShortComplex A)
    [F.PreservesLeftHomologyOf T] :
    (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
  apply (cancel_epi (T.mapCyclesIso F).inv).mp
  rw [← Category.assoc, ← preservedHomologyπ,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

private theorem homologyTensorIso_homologyπ
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (ModuleCat.extendScalars rho).map (C.homologyπ m) ≫
        (homologyTensorIso rho C m).hom =
      (cyclesTensorIso rho C m).hom ≫
        (((ModuleCat.extendScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).obj C).homologyπ m :=
  preservedHomologyπ (ModuleCat.extendScalars rho) (C.sc m)

private theorem homologyTensorIso_unit
    (C : CochainComplex (ModuleCat R) Nat) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map
          (homologyTensorIso rho C m).hom =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj rho).unit
          (ComplexShape.up Nat)).app C) m ≫
        (restrictionHomologyIso rho
          (((ModuleCat.extendScalars rho).mapHomologicalComplex
            (ComplexShape.up Nat)).obj C) m).hom := by
  let E := ModuleCat.extendScalars rho
  let F := ModuleCat.restrictScalars rho
  let CE := (E.mapHomologicalComplex (ComplexShape.up Nat)).obj C
  let η := (ModuleCat.extendRestrictScalarsAdj rho).unit
  let u : C ⟶ (F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE :=
    (NatTrans.mapHomologicalComplex η (ComplexShape.up Nat)).app C
  let zE := cyclesTensorIso rho C m
  let zF : ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).cycles m ≅
      F.obj (CE.cycles m) := (CE.sc m).mapCyclesIso F
  have hz : HomologicalComplex.cyclesMap u m ≫ zF.hom =
      η.app (C.cycles m) ≫ F.map zE.hom := by
    apply (cancel_mono (F.map (CE.iCycles m))).mp
    have hF : zF.hom ≫ F.map (CE.iCycles m) =
        ((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).iCycles m :=
      (CE.sc m).mapCyclesIso_hom_iCycles F
    have hE : zE.hom ≫ CE.iCycles m = E.map (C.iCycles m) :=
      cyclesTensorIso_iCycles rho C m
    rw [Category.assoc, hF, HomologicalComplex.cyclesMap_i,
      Category.assoc, ← F.map_comp, hE]
    exact η.naturality (C.iCycles m)
  apply (cancel_epi (C.homologyπ m)).mp
  change C.homologyπ m ≫ (η.app (C.homology m) ≫ F.map _) =
    C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫ _)
  calc
    C.homologyπ m ≫ (η.app (C.homology m) ≫
        F.map (homologyTensorIso rho C m).hom) =
        η.app (C.cycles m) ≫
          F.map (E.map (C.homologyπ m) ≫
            (homologyTensorIso rho C m).hom) := by
      rw [Functor.map_comp, ← Category.assoc]
      exact congrArg (fun k => k ≫ F.map (homologyTensorIso rho C m).hom)
        (η.naturality (C.homologyπ m))
    _ = (η.app (C.cycles m) ≫ F.map zE.hom) ≫ F.map (CE.homologyπ m) := by
      rw [homologyTensorIso_homologyπ, Functor.map_comp, Category.assoc]
    _ = (HomologicalComplex.cyclesMap u m ≫ zF.hom) ≫
        F.map (CE.homologyπ m) := by
      exact congrArg (fun k => k ≫ F.map (CE.homologyπ m)) hz.symm
    _ = HomologicalComplex.cyclesMap u m ≫
        (((F.mapHomologicalComplex (ComplexShape.up Nat)).obj CE).homologyπ m ≫
          (restrictionHomologyIso rho CE m).hom) := by
      rw [Category.assoc]
      exact congrArg (fun k => HomologicalComplex.cyclesMap u m ≫ k)
        (preservedHomologyπ_forward F (CE.sc m)).symm
    _ = C.homologyπ m ≫ (HomologicalComplex.homologyMap u m ≫
        (restrictionHomologyIso rho CE m).hom) := by
      rw [← Category.assoc, ← HomologicalComplex.homologyπ_naturality, Category.assoc]

private theorem homologyTensorIso_adjunction
    (C : CochainComplex (ModuleCat R) Nat) (D : CochainComplex (ModuleCat S) Nat)
    (f : ((ModuleCat.extendScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ⟶ D) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    (ModuleCat.extendRestrictScalarsAdj rho).unit.app (C.homology m) ≫
        (ModuleCat.restrictScalars rho).map
          ((homologyTensorIso rho C m).hom ≫ HomologicalComplex.homologyMap f m) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
            (ModuleCat.extendRestrictScalarsAdj rho).unit
            (ComplexShape.up Nat)).app C ≫
          ((ModuleCat.restrictScalars rho).mapHomologicalComplex
            (ComplexShape.up Nat)).map f) m ≫
        (restrictionHomologyIso rho D m).hom := by
  rw [Functor.map_comp, ← Category.assoc, homologyTensorIso_unit,
    Category.assoc, ← restrictionHomology_naturality,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp]

/-- Local homology preservation suffices for a tensor coefficient isomorphism.
No preservation assumption on unrelated complexes, and no flatness assumption
on the coefficient algebra, is used. -/
theorem map_isIso_of_preservesLeftHomology
    (C : CochainComplex (ModuleCat R) Nat) (D : CochainComplex (ModuleCat S) Nat)
    (e : ((ModuleCat.extendScalars rho).mapHomologicalComplex
      (ComplexShape.up Nat)).obj C ≅ D) (m : Nat)
    [(ModuleCat.extendScalars rho).PreservesLeftHomologyOf (C.sc m)] :
    IsIso (map rho C D
      ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj rho).unit
          (ComplexShape.up Nat)).app C ≫
        ((ModuleCat.restrictScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).map e.hom) m) := by
  have he : map rho C D
      ((NatTrans.mapHomologicalComplex
          (ModuleCat.extendRestrictScalarsAdj rho).unit
          (ComplexShape.up Nat)).app C ≫
        ((ModuleCat.restrictScalars rho).mapHomologicalComplex
          (ComplexShape.up Nat)).map e.hom) m =
      (homologyTensorIso rho C m).hom ≫ HomologicalComplex.homologyMap e.hom m := by
    apply map_eq_of_adjunction
    exact homologyTensorIso_adjunction rho C D e.hom m
  rw [he]
  infer_instance

end Projective.GeometricCohomology.ProjectiveUniversalCoefficientHomology
