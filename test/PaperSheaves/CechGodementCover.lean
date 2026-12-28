import PoleReduction.DifferentialForms.SheafCech.GodementCover

noncomputable section

attribute [local instance 100] Classical.propDecidable

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
open Projective.GeometricCohomology
open Projective.GeometricCohomology.GodementCover

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

example (M : RSheaf R T) (V : Opens T) :
    sections ((Godement.stalkProduct (ModuleCat R) T).obj M) V ≅
      ModuleCat.of R (∀ x : V, (TopCat.Presheaf.stalkFunctor (ModuleCat R) x.val).obj M.obj) :=
  stalkProductSectionsAtIso M V

example (opens : I → Opens T) (M : RSheaf R T) (r : Nat)
    (s : sections ((Godement.resolution M).X r) ⊤) :
    rawDelta opens ((Godement.resolution M).X r) 0
      (rawAugment opens ((Godement.resolution M).X r) s) = 0 :=
  rawDelta_augment opens _ s

example (opens : I → Opens T) (hcover : iSup opens = ⊤) (M : RSheaf R T) (r : Nat) :
    Function.Injective (rawAugment opens ((Godement.resolution M).X r)) :=
  rawAugment_injective opens hcover _

example (opens : I → Opens T) (hcover : iSup opens = ⊤) (M : RSheaf R T) (r : Nat)
    (z : rawCochains opens ((Godement.resolution M).X r) 0)
    (hz : rawDelta opens ((Godement.resolution M).X r) 0 z = 0) :
    ∃ s, rawAugment opens ((Godement.resolution M).X r) s = z :=
  rawAugment_exact opens hcover _ z hz

example (opens : I → Opens T) (hcover : iSup opens = ⊤) (M : RSheaf R T) (r a : Nat)
    (z : rawCochains opens ((Godement.resolution M).X r) (a + 1))
    (hz : rawDelta opens ((Godement.resolution M).X r) (a + 1) z = 0) :
    ∃ y, rawDelta opens ((Godement.resolution M).X r) a y = z :=
  rawDelta_exact opens hcover M r a z hz

example (M : RSheaf R T) : IsZero (sections M ⊥) := sections_bottom_isZero M

example (M : RSheaf R T) :
    sections ((Godement.stalkProduct (ModuleCat R) T).obj M) ⊥ ≅
      ModuleCat.of R (∀ x : (⊥ : Opens T), (stalkFunctor (ModuleCat R) x.val).obj M.obj) :=
  stalkProductSectionsAtIso M ⊥

example (M : RSheaf R T) (V : Opens T) (x : V) :
    (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (Pi.π (fun y : T => skyscraperSheaf y
        ((stalkFunctor (ModuleCat R) y).obj M.obj)) x.val).hom.app (op V) ≫
          (skyscraperSectionsAtIso x.val _ V x.property).hom :=
  stalkProductSectionsAtIso_hom_comp_proj M V x

example (M : RSheaf R T) {U V : Opens T} (h : V ≤ U) :
    ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.map (homOfLE h).op ≫
      (stalkProductSectionsAtIso M V).hom =
        (stalkProductSectionsAtIso M U).hom ≫ ModuleCat.ofHom
          (LinearMap.pi (fun x : V => LinearMap.proj (⟨x.val, h x.property⟩ : U))) :=
  stalkProductSectionsAtIso_restriction M h

example {M N : RSheaf R T} (f : M ⟶ N) (V : Opens T) :
    ((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
      (stalkProductSectionsAtIso N V).hom =
        (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom
          (LinearMap.pi (fun x : V =>
            ((stalkFunctor (ModuleCat R) x.val).map f.hom).hom.comp (LinearMap.proj x))) :=
  stalkProductSectionsAtIso_naturality f V

example (M : RSheaf R T) :
    (stalkProductSectionsAtIso M ⊤).hom ≫ (topStalkProductsIso M).hom =
      (Godement.stalkProductSectionsIso R T M).hom := stalkProductSectionsAtIso_top M

example (M : RSheaf R T) (r : Nat) :
    (Godement.resolution M).X r = (Godement.stalkProduct (ModuleCat R) T).obj
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) r).obj M) :=
  resolution_term M r

example (opens : I → Opens T) {M N : RSheaf R T} (f : M ⟶ N) :
    f.hom.app (op ⊤) ≫ rawAugment opens N = rawAugment opens M ≫ rawMap opens f 0 :=
  rawAugment_naturality opens f

example (opens : I → Opens T) {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    rawMap opens f a ≫ rawDelta opens N a = rawDelta opens M a ≫ rawMap opens f (a + 1) :=
  rawDelta_naturality opens f a

example (opens : I → Opens T) (M : RSheaf R T) (a : Nat) :
    rawDelta opens M a ≫ rawDelta opens M (a + 1) = 0 := rawDelta_comp opens M a

example (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a) (x : T) :
    pointCochain opens M (a + 1) (rawDelta opens _ a z) x =
      Projective.FiniteOrderedCech.commonDelta R ((stalkFunctor (ModuleCat R) x).obj M.obj) a
        (pointCochain opens M a z x) := pointCochain_delta opens M a z x

example [IsEmpty T] (opens : Fin 0 → Opens T) (M : RSheaf R T) (r : Nat) :
    Function.Injective (rawAugment opens ((Godement.resolution M).X r)) := by
  apply rawAugment_injective
  ext x
  exact isEmptyElim x

example [IsEmpty T] (opens : Fin 0 → Opens T) (M : RSheaf R T) (r : Nat)
    (z : rawCochains opens ((Godement.resolution M).X r) 0)
    (hz : rawDelta opens ((Godement.resolution M).X r) 0 z = 0) :
    ∃ s, rawAugment opens ((Godement.resolution M).X r) s = z := by
  apply rawAugment_exact opens _ _ z hz
  ext x
  exact isEmptyElim x

example [IsEmpty T] (opens : Fin 0 → Opens T) (M : RSheaf R T) (r a : Nat)
    (z : rawCochains opens ((Godement.resolution M).X r) (a + 1))
    (hz : rawDelta opens ((Godement.resolution M).X r) (a + 1) z = 0) :
    ∃ y, rawDelta opens ((Godement.resolution M).X r) a y = z := by
  apply rawDelta_exact opens _ M r a z hz
  ext x
  exact isEmptyElim x
