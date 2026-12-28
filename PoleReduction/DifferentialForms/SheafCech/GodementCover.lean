import PoleReduction.DifferentialForms.SheafGodement.TotalInvariance
import PoleReduction.Projective.FiniteOrderedCechStarContraction

/-!
# Godement sections on finite ordered covers

Evaluation of the stalk-product sheaf gives pointwise stalks on each open.
At each point, the covering charts form a nonempty ordered subtype.
Its signed insertion contraction gives primitives for positive cocycles.
Sheaf uniqueness and gluing give exactness at the augmentation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopologicalSpace
  TopCat.Presheaf
open scoped BigOperators

attribute [local instance 100] Classical.propDecidable

namespace Projective.GeometricCohomology.GodementCover

variable {R : Type} [CommRing R] {T : TopCat.{0}}

abbrev sections (M : RSheaf R T) (V : Opens T) : ModuleCat R := M.obj.obj (op V)

private def sectionsFunctor (V : Opens T) : RSheaf R T ⥤ ModuleCat R :=
  TopCat.Sheaf.forget (ModuleCat R) T ⋙ (evaluation _ (ModuleCat R)).obj (op V)

private instance (V : Opens T) : PreservesLimits (sectionsFunctor (R := R) V) := by
  have : PreservesLimits ((evaluation _ (ModuleCat R)).obj (op V)) :=
    evaluationPreservesLimits _
  exact comp_preservesLimits _ _

def skyscraperSectionsAtIso (x : T) (A : ModuleCat R) (V : Opens T) (hx : x ∈ V) :
    sections (skyscraperSheaf x A) V ≅ A :=
  eqToIso (by change (if x ∈ V then A else _) = A; simp [hx])

private def sectionProductIso (M : RSheaf R T) (V : Opens T) :
    sections ((Godement.stalkProduct (ModuleCat R) T).obj M) V ≅
      ModuleCat.of R (∀ x : T, sections
        (skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)) V) :=
  PreservesProduct.iso (sectionsFunctor V) _ ≪≫ ModuleCat.piIsoPi _

private def supportedProductEquiv (M : RSheaf R T) (V : Opens T) :
    (∀ x : T, sections (skyscraperSheaf x
      ((stalkFunctor (ModuleCat R) x).obj M.obj)) V) ≃ₗ[R]
        (∀ x : V, (stalkFunctor (ModuleCat R) x.val).obj M.obj) where
  toFun s x := (skyscraperSectionsAtIso x.val _ V x.property).hom (s x.val)
  invFun s x := if hx : x ∈ V then
    (skyscraperSectionsAtIso x _ V hx).inv (s ⟨x, hx⟩) else 0
  left_inv s := by
    funext x
    dsimp only
    split_ifs with hx
    · exact ConcreteCategory.congr_hom (skyscraperSectionsAtIso x _ V hx).hom_inv_id (s x)
    · have ht : IsTerminal (sections
          (skyscraperSheaf x ((stalkFunctor (ModuleCat R) x).obj M.obj)) V) := by
        simpa only [sections, skyscraperSheaf, skyscraperPresheaf_obj, hx, ↓reduceIte] using
          (terminalIsTerminal (C := ModuleCat R))
      exact (ModuleCat.subsingleton_of_isZero (IsZero.of_iso (isZero_zero (ModuleCat R))
        (ht.uniqueUpToIso (isZero_zero (ModuleCat R)).isTerminal))).elim _ _
  right_inv s := by
    funext x
    dsimp only
    rw [dite_eq_left x.property]
    exact ConcreteCategory.congr_hom (skyscraperSectionsAtIso x.val _ V x.property).inv_hom_id
      (s x)
  map_add' s t := by funext x; exact map_add _ _ _
  map_smul' c s := by funext x; exact map_smul _ _ _

def stalkProductSectionsAtIso (M : RSheaf R T) (V : Opens T) :
    sections ((Godement.stalkProduct (ModuleCat R) T).obj M) V ≅
      ModuleCat.of R (∀ x : V, (stalkFunctor (ModuleCat R) x.val).obj M.obj) :=
  sectionProductIso M V ≪≫ (supportedProductEquiv M V).toModuleIso

@[reassoc] theorem stalkProductSectionsAtIso_hom_comp_proj (M : RSheaf R T)
    (V : Opens T) (x : V) :
    (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (Pi.π (fun y : T => skyscraperSheaf y
        ((stalkFunctor (ModuleCat R) y).obj M.obj)) x.val).hom.app (op V) ≫
          (skyscraperSectionsAtIso x.val _ V x.property).hom := by
  unfold stalkProductSectionsAtIso
  rw [Iso.trans_hom, Category.assoc]
  have h : (supportedProductEquiv M V).toModuleIso.hom ≫
      ModuleCat.ofHom (LinearMap.proj x) =
        ModuleCat.ofHom (LinearMap.proj x.val) ≫
          (skyscraperSectionsAtIso x.val _ V x.property).hom := rfl
  rw [h, ← Category.assoc]
  simp only [sectionProductIso, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (ModuleCat.piIsoPi _).hom,
    ModuleCat.piIsoPi_hom_ker_subtype]
  exact piComparison_comp_π_assoc (sectionsFunctor V) _ x.val _

@[reassoc] theorem skyscraperSectionsAtIso_restriction (x : T) (A : ModuleCat R)
    {U V : Opens T} (h : V ≤ U) (hx : x ∈ V) :
    (skyscraperSheaf x A).obj.map (homOfLE h).op ≫
      (skyscraperSectionsAtIso x A V hx).hom =
        (skyscraperSectionsAtIso x A U (h hx)).hom := by
  simp [skyscraperSectionsAtIso, skyscraperSheaf, skyscraperPresheaf_map, hx, h hx, eqToHom_trans]

@[reassoc] theorem stalkProductSectionsAtIso_restriction (M : RSheaf R T)
    {U V : Opens T} (h : V ≤ U) :
    ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.map (homOfLE h).op ≫
      (stalkProductSectionsAtIso M V).hom =
        (stalkProductSectionsAtIso M U).hom ≫ ModuleCat.ofHom
          (LinearMap.pi (fun x : V => LinearMap.proj (⟨x.val, h x.property⟩ : U))) := by
  ext s x
  have hπ := (Pi.π (fun y : T => skyscraperSheaf y
    ((stalkFunctor (ModuleCat R) y).obj M.obj)) x.val).hom.naturality (homOfLE h).op
  have rhs := stalkProductSectionsAtIso_hom_comp_proj M U ⟨x.val, h x.property⟩
  have eq := congrArg (fun f => f s) (by
    rw [stalkProductSectionsAtIso_hom_comp_proj,
      ← Category.assoc]
    erw [hπ]
    rw [Category.assoc, skyscraperSectionsAtIso_restriction]
    exact rhs.symm :
      ((Godement.stalkProduct (ModuleCat R) T).obj M).obj.map (homOfLE h).op ≫
        (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
          (stalkProductSectionsAtIso M U).hom ≫
            ModuleCat.ofHom (LinearMap.proj (⟨x.val, h x.property⟩ : U)))
  exact eq

@[reassoc] theorem skyscraperSectionsAtIso_naturality (x : T) {A B : ModuleCat R}
    (f : A ⟶ B) (V : Opens T) (hx : x ∈ V) :
    ((skyscraperSheafFunctor x).map f).hom.app (op V) ≫
      (skyscraperSectionsAtIso x B V hx).hom =
        (skyscraperSectionsAtIso x A V hx).hom ≫ f := by
  change (SkyscraperPresheafFunctor.map' x f).app (op V) ≫ _ = _
  simp [SkyscraperPresheafFunctor.map'_app, skyscraperSectionsAtIso, hx, Category.assoc]

@[reassoc] theorem stalkProductSectionsAtIso_naturality {M N : RSheaf R T}
    (f : M ⟶ N) (V : Opens T) :
    ((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
      (stalkProductSectionsAtIso N V).hom =
        (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom
          (LinearMap.pi (fun x : V =>
            ((stalkFunctor (ModuleCat R) x.val).map f.hom).hom.comp (LinearMap.proj x))) := by
  ext s x
  have hπ : ((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
      (Pi.π (fun y : T => skyscraperSheaf y
        ((stalkFunctor (ModuleCat R) y).obj N.obj)) x.val).hom.app (op V) =
      (Pi.π (fun y : T => skyscraperSheaf y
        ((stalkFunctor (ModuleCat R) y).obj M.obj)) x.val).hom.app (op V) ≫
        ((skyscraperSheafFunctor x.val).map
          ((stalkFunctor (ModuleCat R) x.val).map f.hom)).hom.app (op V) := by
    have hp := congrArg (fun g : (Godement.stalkProduct (ModuleCat R) T).obj M ⟶
        skyscraperSheaf x.val
      ((stalkFunctor (ModuleCat R) x.val).obj N.obj) => g.hom.app (op V))
      (Limits.Pi.map_π (fun y : T => (skyscraperSheafFunctor y).map
        ((stalkFunctor (ModuleCat R) y).map f.hom)) x.val)
    exact hp
  have eq : ((Godement.stalkProduct (ModuleCat R) T).map f).hom.app (op V) ≫
      (stalkProductSectionsAtIso N V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      (stalkProductSectionsAtIso M V).hom ≫ ModuleCat.ofHom (LinearMap.proj x) ≫
        (stalkFunctor (ModuleCat R) x.val).map f.hom := by
    rw [stalkProductSectionsAtIso_hom_comp_proj, ← Category.assoc, hπ,
      Category.assoc, skyscraperSectionsAtIso_naturality,
      ← Category.assoc, ← stalkProductSectionsAtIso_hom_comp_proj]
    exact Category.assoc _ _ _
  exact congrArg (fun f => f s) eq

def topStalkProductsIso (M : RSheaf R T) :
    ModuleCat.of R (∀ x : (⊤ : Opens T), (stalkFunctor (ModuleCat R) x.val).obj M.obj) ≅
      ModuleCat.of R (∀ x : T, (stalkFunctor (ModuleCat R) x).obj M.obj) :=
  (LinearEquiv.piCongrLeft R (fun x : T =>
    (stalkFunctor (ModuleCat R) x).obj M.obj) (Equiv.Set.univ T)).toModuleIso

@[reassoc] theorem stalkProductSectionsAtIso_top (M : RSheaf R T) :
    (stalkProductSectionsAtIso M ⊤).hom ≫ (topStalkProductsIso M).hom =
      (Godement.stalkProductSectionsIso R T M).hom := by
  ext s x
  have h₁ := congrArg (fun f => f s)
    (stalkProductSectionsAtIso_hom_comp_proj M ⊤ ⟨x, trivial⟩)
  have h₂ := congrArg (fun f => f s)
    (Godement.stalkProductSectionsIso_hom_comp_proj R T M x)
  exact h₁.trans h₂.symm

theorem resolution_term (M : RSheaf R T) (r : Nat) :
    (Godement.resolution M).X r = (Godement.stalkProduct (ModuleCat R) T).obj
      ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) r).obj M) := rfl

theorem sections_bottom_isZero (M : RSheaf R T) : IsZero (sections M ⊥) :=
  (isZero_zero (ModuleCat R)).of_iso
    (M.isTerminalOfEmpty.uniqueUpToIso (isZero_zero (ModuleCat R)).isTerminal)

open Projective.FiniteOrderedCech

variable {I : Type} [LinearOrder I]

abbrev rawCoefficients (opens : I → Opens T) (N : RSheaf R T) (J : NonemptySet I) : Type :=
  sections N (J.val.inf opens)

abbrev rawCochains (opens : I → Opens T) (N : RSheaf R T) (a : Nat) :=
  Cochains (rawCoefficients opens N) a

def rawRestriction (opens : I → Opens T) (N : RSheaf R T)
    {J L : NonemptySet I} (h : J.val ⊆ L.val) :
    rawCoefficients opens N J →ₗ[R] rawCoefficients opens N L :=
  (N.obj.map (homOfLE (Finset.inf_mono h)).op).hom

omit [LinearOrder I] in
theorem rawRestriction_comp (opens : I → Opens T) (N : RSheaf R T)
    {J L H : NonemptySet I} (h : J.val ⊆ L.val) (k : L.val ⊆ H.val) :
    (rawRestriction opens N k).comp (rawRestriction opens N h) =
      rawRestriction opens N (h.trans k) := by
  change (N.obj.map _ ≫ N.obj.map _).hom = _
  rw [← N.obj.map_comp]
  rfl

def rawDelta (opens : I → Opens T) (N : RSheaf R T) (a : Nat) :
    ModuleCat.of R (rawCochains opens N a) ⟶
      ModuleCat.of R (rawCochains opens N (a + 1)) :=
  ModuleCat.ofHom (delta R (rawCoefficients opens N) (rawRestriction opens N) a)

theorem rawDelta_comp (opens : I → Opens T) (N : RSheaf R T) (a : Nat) :
    rawDelta opens N a ≫ rawDelta opens N (a + 1) = 0 := by
  apply ModuleCat.hom_ext
  exact delta_comp R _ _ (rawRestriction_comp opens N) a

def rawAugment (opens : I → Opens T) (N : RSheaf R T) :
    sections N ⊤ ⟶ ModuleCat.of R (rawCochains opens N 0) :=
  ModuleCat.ofHom (LinearMap.pi (fun J => (N.obj.map (homOfLE
    (show J.val.val.inf opens ≤ ⊤ from le_top)).op).hom))

omit [LinearOrder I] in
@[simp] theorem rawAugment_singleton (opens : I → Opens T) (N : RSheaf R T)
    (s : sections N ⊤) (i : I) :
    rawAugment opens N s (Index.singleton i) = N.obj.map (homOfLE le_top).op s := by
  simp [rawAugment, Index.singleton]

private theorem index_one_pair (J : Index I 1) :
    ∃ i j : I, ∃ hij : i < j, J = Index.pair i j hij := by
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp J.property
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, j, h, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext k
    simpa [Index.pair] using congrArg (fun s => k ∈ s) he
  · refine ⟨j, i, h, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext k
    simpa [Index.pair, Finset.pair_comm] using congrArg (fun s => k ∈ s) he

omit [LinearOrder I] in
private theorem rawRestriction_augment (opens : I → Opens T) (N : RSheaf R T)
    (s : sections N ⊤) (J : Index I 0) (L : NonemptySet I) (h : J.val.val ⊆ L.val) :
    rawRestriction opens N h (rawAugment opens N s J) =
      N.obj.map (homOfLE (show L.val.inf opens ≤ ⊤ from le_top)).op s := by
  change (N.obj.map _ ≫ N.obj.map _) s = _
  rw [← N.obj.map_comp]
  rfl

theorem rawDelta_augment (opens : I → Opens T) (N : RSheaf R T)
    (s : sections N ⊤) : rawDelta opens N 0 (rawAugment opens N s) = 0 := by
  funext J
  obtain ⟨i, j, hij, rfl⟩ := index_one_pair J
  change delta R _ _ 0 _ _ = 0
  rw [delta_zero_pair, rawRestriction_augment, rawRestriction_augment, sub_self]

def rawMap (opens : I → Opens T) {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    ModuleCat.of R (rawCochains opens M a) ⟶ ModuleCat.of R (rawCochains opens N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R _ _
    (fun J => (f.hom.app (op (J.val.inf opens))).hom) a)

omit [LinearOrder I] in
@[reassoc] theorem rawAugment_naturality (opens : I → Opens T)
    {M N : RSheaf R T} (f : M ⟶ N) :
    f.hom.app (op ⊤) ≫ rawAugment opens N = rawAugment opens M ≫ rawMap opens f 0 := by
  ext s J
  exact ConcreteCategory.congr_hom (f.hom.naturality _).symm s

@[reassoc] theorem rawDelta_naturality (opens : I → Opens T)
    {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    rawMap opens f a ≫ rawDelta opens N a = rawDelta opens M a ≫ rawMap opens f (a + 1) := by
  apply ModuleCat.hom_ext
  apply delta_map
  intro J L h s
  exact ConcreteCategory.congr_hom (f.hom.naturality _).symm s

def singletonSectionsIso (opens : I → Opens T) (N : RSheaf R T) (i : I) :
    sections N ((Index.singleton i).val.val.inf opens) ≅ sections N (opens i) :=
  N.obj.mapIso (eqToIso (by simp [Index.singleton])).op

omit [LinearOrder I] in
@[reassoc] theorem rawAugment_singleton_comp (opens : I → Opens T) (N : RSheaf R T)
    (i : I) :
    rawAugment opens N ≫ ModuleCat.ofHom (LinearMap.proj (Index.singleton i)) ≫
      (singletonSectionsIso opens N i).hom = N.obj.map (homOfLE le_top).op := by
  change (N.obj.map _ ≫ N.obj.map _) = _
  rw [← N.obj.map_comp]
  rfl

omit [LinearOrder I] in
theorem rawAugment_injective (opens : I → Opens T) (hcover : iSup opens = ⊤)
    (N : RSheaf R T) : Function.Injective (rawAugment opens N) := by
  intro s t hst
  apply N.eq_of_locally_eq' opens ⊤ (fun _ => homOfLE le_top) (by rw [hcover])
  intro i
  have he := congrArg (fun u => (singletonSectionsIso opens N i).hom (u (Index.singleton i))) hst
  change ((rawAugment opens N ≫ ModuleCat.ofHom (LinearMap.proj (Index.singleton i)) ≫
    (singletonSectionsIso opens N i).hom) s) =
    ((rawAugment opens N ≫ ModuleCat.ofHom (LinearMap.proj (Index.singleton i)) ≫
    (singletonSectionsIso opens N i).hom) t) at he
  rw [rawAugment_singleton_comp] at he
  exact he

private theorem cocycle_singletons (opens : I → Opens T) (N : RSheaf R T)
    (z : rawCochains opens N 0) (hz : rawDelta opens N 0 z = 0) (i j : I) :
    N.obj.map (homOfLE inf_le_left).op
        ((singletonSectionsIso opens N i).hom (z (Index.singleton i))) =
      N.obj.map (homOfLE inf_le_right).op
        ((singletonSectionsIso opens N j).hom (z (Index.singleton j))) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hp := congrFun hz (Index.pair i j hij)
    change delta R _ _ 0 z (Index.pair i j hij) = 0 at hp
    rw [delta_zero_pair, sub_eq_zero] at hp
    have he : (Index.pair i j hij).val.val.inf opens = opens i ⊓ opens j := by
      simp [Index.pair]
    apply (ConcreteCategory.bijective_of_isIso (N.obj.map (eqToHom he).op)).1
    change ((singletonSectionsIso opens N i).hom ≫ N.obj.map _ ≫ N.obj.map _) _ =
      ((singletonSectionsIso opens N j).hom ≫ N.obj.map _ ≫ N.obj.map _) _
    simp only [singletonSectionsIso, Functor.mapIso_hom, ← N.obj.map_comp]
    exact hp.symm
  · rfl
  · have hp := congrFun hz (Index.pair j i hji)
    change delta R _ _ 0 z (Index.pair j i hji) = 0 at hp
    rw [delta_zero_pair, sub_eq_zero] at hp
    have he : (Index.pair j i hji).val.val.inf opens = opens i ⊓ opens j := by
      simp [Index.pair, inf_comm]
    apply (ConcreteCategory.bijective_of_isIso (N.obj.map (eqToHom he).op)).1
    change ((singletonSectionsIso opens N i).hom ≫ N.obj.map _ ≫ N.obj.map _) _ =
      ((singletonSectionsIso opens N j).hom ≫ N.obj.map _ ≫ N.obj.map _) _
    simp only [singletonSectionsIso, Functor.mapIso_hom, ← N.obj.map_comp]
    exact hp

theorem rawAugment_exact (opens : I → Opens T) (hcover : iSup opens = ⊤)
    (N : RSheaf R T) (z : rawCochains opens N 0) (hz : rawDelta opens N 0 z = 0) :
    ∃ s, rawAugment opens N s = z := by
  obtain ⟨s, hs, _⟩ := N.existsUnique_gluing' opens ⊤ (fun _ => homOfLE le_top)
    (by rw [hcover]) (fun i => (singletonSectionsIso opens N i).hom (z (Index.singleton i)))
    (cocycle_singletons opens N z hz)
  refine ⟨s, funext fun J => ?_⟩
  obtain ⟨i, hi⟩ := J.val.property
  obtain rfl := Index.eq_singleton_of_mem J i hi
  apply (ConcreteCategory.bijective_of_isIso (singletonSectionsIso opens N i).hom).1
  change ((rawAugment opens N ≫ ModuleCat.ofHom (LinearMap.proj (Index.singleton i)) ≫
    (singletonSectionsIso opens N i).hom) s) = _
  rw [rawAugment_singleton_comp]
  exact hs i

abbrev PointCharts (opens : I → Opens T) (x : T) := {i : I // x ∈ opens i}

def pointIndex (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) a) : Index I a :=
  ⟨⟨J.val.val.map (Function.Embedding.subtype _), J.val.property.map⟩,
    by rw [Finset.card_map, J.property]⟩

private theorem mem_finset_inf (opens : I → Opens T) (x : T) (s : Finset I) :
    x ∈ s.inf opens ↔ ∀ i ∈ s, x ∈ opens i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.inf_insert, ih]

theorem pointIndex_mem (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) a) : x ∈ (pointIndex opens x J).val.val.inf opens := by
  apply (mem_finset_inf opens x _).mpr
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.property

def atPointIndex (opens : I → Opens T) {a : Nat} (J : Index I a)
    (x : (J.val.val.inf opens : Opens T)) : Index (PointCharts opens x.val) a :=
  ⟨⟨J.val.val.subtype (fun i => x.val ∈ opens i), by
      obtain ⟨i, hi⟩ := J.val.property
      exact ⟨⟨i, (show J.val.val.inf opens ≤ opens i from Finset.inf_le hi) x.property⟩,
        Finset.mem_subtype.mpr hi⟩⟩,
    by rw [Finset.card_subtype, Finset.filter_true_of_mem (fun i hi =>
      (show J.val.val.inf opens ≤ opens i from Finset.inf_le hi) x.property), J.property]⟩

omit [LinearOrder I] in
@[simp] theorem pointIndex_atPointIndex (opens : I → Opens T) {a : Nat}
    (J : Index I a) (x : (J.val.val.inf opens : Opens T)) :
    pointIndex opens x.val (atPointIndex opens J x) = J := by
  apply Subtype.ext; apply Subtype.ext
  exact Finset.subtype_map_of_mem (fun i hi =>
    (show J.val.val.inf opens ≤ opens i from Finset.inf_le hi) x.property)

@[simp] theorem atPointIndex_pointIndex (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) a) :
    atPointIndex opens (pointIndex opens x J) ⟨x, pointIndex_mem opens x J⟩ = J := by
  apply Subtype.ext; apply Subtype.ext; ext i
  simp only [atPointIndex, pointIndex, Finset.mem_subtype, Finset.mem_map,
    Function.Embedding.subtype_apply, Subtype.val_inj, exists_eq_right]

private def pointFaceEquiv (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) a) : J.val.val ≃ (pointIndex opens x J).val.val where
  toFun i := ⟨i.val.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  invFun i := ⟨⟨i.val, Finset.property_of_mem_map_subtype
      (p := fun i => x ∈ opens i) J.val.val i.property⟩,
    by
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp i.property
      have hj' : (⟨i.val, Finset.property_of_mem_map_subtype
          (p := fun i => x ∈ opens i) J.val.val i.property⟩ : PointCharts opens x) = j :=
        Subtype.ext he.symm
      exact hj' ▸ hj⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pointIndex_face (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) (a + 1)) (i : J.val.val) :
    pointIndex opens x (J.face i) =
      (pointIndex opens x J).face (pointFaceEquiv opens x J i) := by
  apply Subtype.ext; apply Subtype.ext
  exact Finset.map_erase _ _ _

theorem pointIndex_sign (opens : I → Opens T) (x : T) {a : Nat}
    (J : Index (PointCharts opens x) a) (i : J.val.val) :
    sign R (pointIndex opens x J).val.val i.val.val = sign R J.val.val i.val := by
  unfold sign pointIndex
  rw [Finset.filter_map, Finset.card_map]
  rfl

def pointCochain (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a)
    (x : T) : CommonCochains (ι := PointCharts opens x)
      ((stalkFunctor (ModuleCat R) x).obj M.obj) a := fun J =>
  (stalkProductSectionsAtIso M _).hom (z (pointIndex opens x J))
    ⟨x, pointIndex_mem opens x J⟩

def fromPointCochain (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : ∀ x : T, CommonCochains (ι := PointCharts opens x)
      ((stalkFunctor (ModuleCat R) x).obj M.obj) a) :
      rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a := fun J =>
  (stalkProductSectionsAtIso M _).inv (fun x => z x.val (atPointIndex opens J x))

theorem pointCochain_fromPointCochain (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : ∀ x : T, CommonCochains (ι := PointCharts opens x)
      ((stalkFunctor (ModuleCat R) x).obj M.obj) a) :
    pointCochain opens M a (fromPointCochain opens M a z) = z := by
  funext x J
  simp only [pointCochain, fromPointCochain, ← ConcreteCategory.comp_apply,
    Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [atPointIndex_pointIndex]

theorem fromPointCochain_pointCochain (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a) :
    fromPointCochain opens M a (pointCochain opens M a z) = z := by
  funext J
  apply (ConcreteCategory.bijective_of_isIso (stalkProductSectionsAtIso M _).hom).1
  ext x
  simp only [pointCochain, fromPointCochain, ← ConcreteCategory.comp_apply,
    Iso.inv_hom_id, ConcreteCategory.id_apply]
  have aux (L : Index I a) (hx : x.val ∈ L.val.val.inf opens) (hL : L = J) :
      (stalkProductSectionsAtIso M _).hom (z L) ⟨x.val, hx⟩ =
        (stalkProductSectionsAtIso M _).hom (z J) x := by
    subst L
    rfl
  exact aux _ _ (pointIndex_atPointIndex opens J x)

omit [LinearOrder I] in
private theorem sectionValue_congr (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a)
    (x : T) (J L : Index I a) (hJ : x ∈ J.val.val.inf opens)
    (hL : x ∈ L.val.val.inf opens) (he : J = L) :
    (stalkProductSectionsAtIso M _).hom (z J) ⟨x, hJ⟩ =
      (stalkProductSectionsAtIso M _).hom (z L) ⟨x, hL⟩ := by
  subst L
  rfl

omit [LinearOrder I] in
theorem stalkProductSectionsAtIso_rawRestriction (opens : I → Opens T) (M : RSheaf R T)
    {J L : NonemptySet I} (h : J.val ⊆ L.val)
    (s : sections ((Godement.stalkProduct (ModuleCat R) T).obj M) (J.val.inf opens))
    (x : (L.val.inf opens : Opens T)) :
    (stalkProductSectionsAtIso M _).hom (rawRestriction opens _ h s) x =
      (stalkProductSectionsAtIso M _).hom s
        ⟨x.val, (show L.val.inf opens ≤ J.val.inf opens from Finset.inf_mono h) x.property⟩ := by
  exact congrFun (ConcreteCategory.congr_hom
    (stalkProductSectionsAtIso_restriction M (Finset.inf_mono h)) s) x

private theorem pointCochain_face (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a)
    (x : T) (J : Index (PointCharts opens x) (a + 1)) (i : J.val.val) :
    (stalkProductSectionsAtIso M _).hom
      (rawRestriction opens _ ((pointIndex opens x J).face_subset
        (pointFaceEquiv opens x J i))
        (z ((pointIndex opens x J).face (pointFaceEquiv opens x J i))))
      ⟨x, pointIndex_mem opens x J⟩ = pointCochain opens M a z x (J.face i) := by
  rw [stalkProductSectionsAtIso_rawRestriction]
  exact sectionValue_congr opens M a z x _ _ _ _ (pointIndex_face opens x J i).symm

theorem pointCochain_delta (opens : I → Opens T) (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) a) (x : T) :
    pointCochain opens M (a + 1) (rawDelta opens _ a z) x =
      commonDelta R ((stalkFunctor (ModuleCat R) x).obj M.obj) a
        (pointCochain opens M a z x) := by
  funext J
  change (stalkProductSectionsAtIso M _).hom
    (delta R _ _ a z (pointIndex opens x J)) ⟨x, pointIndex_mem opens x J⟩ =
      ∑ i : J.val.val, sign R J.val.val i.val • pointCochain opens M a z x (J.face i)
  simp only [delta_apply, _root_.map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply]
  symm
  apply Fintype.sum_equiv (pointFaceEquiv opens x J)
  intro i
  rw [pointCochain_face]
  change sign R J.val.val i.val • _ =
    sign R (pointIndex opens x J).val.val i.val.val • _
  rw [pointIndex_sign]

theorem pointCochain_injective (opens : I → Opens T) (M : RSheaf R T) (a : Nat) :
    Function.Injective (pointCochain opens M a) := by
  intro z w h
  simpa only [fromPointCochain_pointCochain] using congrArg (fromPointCochain opens M a) h

theorem rawDelta_exact_stalkProduct (opens : I → Opens T) (hcover : iSup opens = ⊤)
    (M : RSheaf R T) (a : Nat)
    (z : rawCochains opens ((Godement.stalkProduct (ModuleCat R) T).obj M) (a + 1))
    (hz : rawDelta opens _ (a + 1) z = 0) :
    ∃ y, rawDelta opens _ a y = z := by
  have hnonempty (x : T) : Nonempty (PointCharts opens x) := by
    have hx : x ∈ iSup opens := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨⟨i, hi⟩⟩
  let j (x : T) : PointCharts opens x := Classical.choice (hnonempty x)
  let y := fromPointCochain opens M a (fun x =>
    starPrimitive R ((stalkFunctor (ModuleCat R) x).obj M.obj) (j x) a
      (pointCochain opens M (a + 1) z x))
  refine ⟨y, pointCochain_injective opens M (a + 1) ?_⟩
  funext x
  rw [pointCochain_delta]
  have hy := congrFun (pointCochain_fromPointCochain opens M a (fun x =>
    starPrimitive R ((stalkFunctor (ModuleCat R) x).obj M.obj) (j x) a
      (pointCochain opens M (a + 1) z x))) x
  change commonDelta R ((stalkFunctor (ModuleCat R) x).obj M.obj) a
    (pointCochain opens M a y x) = _
  rw [hy]
  apply commonDelta_starPrimitive_of_cocycle
  rw [← pointCochain_delta, hz]
  funext J
  change (stalkProductSectionsAtIso M _).hom 0 _ = 0
  exact congrFun (stalkProductSectionsAtIso M _).hom.hom.map_zero _

theorem rawDelta_exact (opens : I → Opens T) (hcover : iSup opens = ⊤)
    (M : RSheaf R T) (r a : Nat)
    (z : rawCochains opens ((Godement.resolution M).X r) (a + 1))
    (hz : rawDelta opens ((Godement.resolution M).X r) (a + 1) z = 0) :
    ∃ y, rawDelta opens ((Godement.resolution M).X r) a y = z :=
  rawDelta_exact_stalkProduct opens hcover
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) r).obj M) a z hz


end Projective.GeometricCohomology.GodementCover
