import PoleReduction.DifferentialForms.SheafGodement.Core
import PoleReduction.DifferentialForms.FiniteOrderedCech.Basic

/-!
# Ordered section complexes

Sections on increasing finite intersections carry the alternating restriction differential.
Functoriality of restriction proves square-zero and compatibility with sheaf morphisms.
The finite totals put Cech degree first, resolution degree second, and complex degree last.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped BigOperators

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

structure FinOpenCover (T : TopCat.{0}) (I : Type) [Fintype I] [LinearOrder I] where
  opens : I → Opens T
  covers : iSup opens = ⊤

def inter (U : FinOpenCover T I) {a : Nat} (J : FiniteOrderedCech.Index I a) : Opens T :=
  J.val.val.inf U.opens

abbrev sections (M : RSheaf R T) (V : Opens T) : ModuleCat R := M.obj.obj (op V)

theorem sections_bottom_isZero (M : RSheaf R T) : IsZero (sections M ⊥) :=
  (M.isTerminalOfEmpty).isZero

namespace OrderedSections

variable (U : FinOpenCover T I)

abbrev coefficients (M : RSheaf R T) (J : FiniteOrderedCech.NonemptySet I) : Type :=
  sections M (J.val.inf U.opens)

theorem inter_le {J L : FiniteOrderedCech.NonemptySet I} (h : J.val ⊆ L.val) :
    L.val.inf U.opens ≤ J.val.inf U.opens :=
  Finset.inf_mono h

def restrict (M : RSheaf R T) {J L : FiniteOrderedCech.NonemptySet I}
    (h : J.val ⊆ L.val) : coefficients U M J →ₗ[R] coefficients U M L :=
  (M.obj.map (homOfLE (inter_le U h)).op).hom

theorem restrict_comp (M : RSheaf R T) {J L P : FiniteOrderedCech.NonemptySet I}
    (h : J.val ⊆ L.val) (k : L.val ⊆ P.val) :
    (restrict U M k).comp (restrict U M h) = restrict U M (h.trans k) := by
  change (M.obj.map _ ≫ M.obj.map _).hom = (M.obj.map _).hom
  rw [← M.obj.map_comp]
  rfl

abbrev cochains (M : RSheaf R T) (a : Nat) := FiniteOrderedCech.Cochains (coefficients U M) a

def delta (M : RSheaf R T) (a : Nat) :
    ModuleCat.of R (cochains U M a) ⟶ ModuleCat.of R (cochains U M (a + 1)) :=
  ModuleCat.ofHom (FiniteOrderedCech.delta R (coefficients U M) (restrict U M) a)

theorem delta_comp (M : RSheaf R T) (a : Nat) :
    delta U M a ≫ delta U M (a + 1) = 0 := by
  apply ModuleCat.hom_ext
  exact FiniteOrderedCech.delta_comp R (coefficients U M) (restrict U M) (restrict_comp U M) a

def map {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    ModuleCat.of R (cochains U M a) ⟶ ModuleCat.of R (cochains U N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R (coefficients U M) (coefficients U N)
    (fun J => (f.hom.app (op (J.val.inf U.opens))).hom) a)

@[simp] theorem map_apply {M N : RSheaf R T} (f : M ⟶ N) (a : Nat)
    (z : cochains U M a) (J : FiniteOrderedCech.Index I a) :
    map U f a z J = f.hom.app (op (inter U J)) (z J) := rfl

theorem delta_map {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    map U f a ≫ delta U N a = delta U M a ≫ map U f (a + 1) := by
  apply ModuleCat.hom_ext
  apply FiniteOrderedCech.delta_map
  intro J L h z
  exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (inter_le U h)).op).symm z

def functor (a : Nat) : RSheaf R T ⥤ ModuleCat R where
  obj M := ModuleCat.of R (cochains U M a)
  map f := map U f a
  map_id M := by ext z; rfl
  map_comp f g := by ext z; rfl

instance functor_additive (a : Nat) : (functor (R := R) U a).Additive where
  map_add := by intros; ext z; rfl

def differential (a : Nat) : functor (R := R) U a ⟶ functor U (a + 1) where
  app M := delta U M a
  naturality _ _ f := delta_map U f a

def complex (M : RSheaf R T) : CochainComplex (ModuleCat R) Nat :=
  CochainComplex.of (fun a => (functor U a).obj M) (delta U M) (delta_comp U M)

def complexFunctor : RSheaf R T ⥤ CochainComplex (ModuleCat R) Nat where
  obj := complex U
  map f := CochainComplex.ofHom (map U f) (by
    intro a
    dsimp only [complex, CochainComplex.of]
    erw [CochainComplex.of_d, CochainComplex.of_d]
    exact delta_map U f a)
  map_id M := by ext a z; rfl
  map_comp f g := by ext a z; rfl

instance complexFunctor_additive : (complexFunctor (R := R) U).Additive where
  map_add := by intros; ext a z; rfl

end OrderedSections

abbrev coverTerm (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat) :=
  OrderedSections.cochains U M a

abbrev doubleTerm (U : FinOpenCover T I) (K : RSheafComplex R T) (a q : Nat) :=
  coverTerm U (K.X q) a

abbrev tripleTerm (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q : Nat) :=
  coverTerm U ((Godement.resolution (K.X q)).X r) a

def cechBicomplex (U : FinOpenCover T I) (K : RSheafComplex R T) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  HomologicalComplex₂.flip
    (((OrderedSections.complexFunctor U).mapHomologicalComplex (ComplexShape.up Nat)).obj K)

def cech (U : FinOpenCover T I) (K : RSheafComplex R T) : CochainComplex (ModuleCat R) Nat :=
  (cechBicomplex U K).total (ComplexShape.up Nat)

def cechInject (U : FinOpenCover T I) (K : RSheafComplex R T) (a q n : Nat)
    (h : a + q = n) : ModuleCat.of R (doubleTerm U K a q) ⟶ (cech U K).X n :=
  (cechBicomplex U K).ιTotal (ComplexShape.up Nat) a q n h

def cechCechPart (U : FinOpenCover T I) (K : RSheafComplex R T) (a q n : Nat)
    (h : a + q = n) : ModuleCat.of R (doubleTerm U K a q) ⟶ (cech U K).X (n + 1) :=
  OrderedSections.delta U (K.X q) a ≫ cechInject U K (a + 1) q (n + 1) (by omega)

def cechKPart (U : FinOpenCover T I) (K : RSheafComplex R T) (a q n : Nat)
    (h : a + q = n) : ModuleCat.of R (doubleTerm U K a q) ⟶ (cech U K).X (n + 1) :=
  OrderedSections.map U (K.d q (q + 1)) a ≫ cechInject U K a (q + 1) (n + 1) (by omega)



private theorem totalInject_d
    (B : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (a q n : Nat) (h : a + q = n) :
    B.ιTotal (ComplexShape.up Nat) a q n h ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
      (B.d a (a + 1)).f q ≫ B.ιTotal (ComplexShape.up Nat) (a + 1) q (n + 1) (by
        change a + 1 + q = n + 1
        omega) +
      (-1 : Int) ^ a • ((B.X a).d q (q + 1) ≫
        B.ιTotal (ComplexShape.up Nat) a (q + 1) (n + 1) (by
          change a + (q + 1) = n + 1
          omega)) := by
  change _ ≫ (B.D₁ _ _ _ + B.D₂ _ _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show a + 1 = a + 1 from rfl) q (n + 1) (by
        change a + 1 + q = n + 1
        omega),
    HomologicalComplex₂.d₂_eq _ _ a (show q + 1 = q + 1 from rfl) (n + 1) (by
          change a + (q + 1) = n + 1
          omega)]
  change (1 : Intˣ) • _ + (-1 : Intˣ) ^ a • _ = _
  simp only [one_smul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem cechInject_d (U : FinOpenCover T I) (K : RSheafComplex R T) (a q n : Nat)
    (h : a + q = n) :
    cechInject U K a q n h ≫ (cech U K).d n (n + 1) =
      cechCechPart U K a q n h + (-1 : Int) ^ a • cechKPart U K a q n h := by
  unfold cechInject cech cechCechPart cechKPart
  rw [totalInject_d]
  congr 2
  dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
    OrderedSections.complexFunctor, OrderedSections.complex,
    CochainComplex.of]
  erw [CochainComplex.of_d]


def resolvedColumn (U : FinOpenCover T I) (K : RSheafComplex R T) (a : Nat) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  HomologicalComplex₂.flip
    ((((Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)) ⋙
      (OrderedSections.functor U a).mapHomologicalComplex
        (ComplexShape.up Nat)).mapHomologicalComplex
        (ComplexShape.up Nat)).obj K)

def resolvedDelta (U : FinOpenCover T I) (K : RSheafComplex R T) (a : Nat) :
    resolvedColumn U K a ⟶ resolvedColumn U K (a + 1) :=
  HomologicalComplex₂.homMk (fun ⟨r, q⟩ =>
    OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a)
    (by
      intro r s q _
      exact (OrderedSections.delta_map U ((Godement.resolution (K.X q)).d r s) a).symm)
    (by
      intro r q p _
      exact (OrderedSections.delta_map U
        (((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map (K.d q p)).f r) a).symm)

theorem resolvedDelta_comp (U : FinOpenCover T I) (K : RSheafComplex R T) (a : Nat) :
    resolvedDelta U K a ≫ resolvedDelta U K (a + 1) = 0 := by
  ext r q : 2
  exact OrderedSections.delta_comp U ((Godement.resolution (K.X q)).X r) a

def tripleBicomplex (U : FinOpenCover T I) (K : RSheafComplex R T) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  CochainComplex.of (fun a => (resolvedColumn U K a).total (ComplexShape.up Nat))
    (fun a => HomologicalComplex₂.total.map (resolvedDelta U K a) (ComplexShape.up Nat))
    (by
      intro a
      ext n : 1
      apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
      intro r q h
      simp only [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ιTotal_map, HomologicalComplex.zero_f, comp_zero]
      rw [← Category.assoc]
      change (OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a ≫
        OrderedSections.delta U _ (a + 1)) ≫ _ = 0
      rw [OrderedSections.delta_comp, zero_comp])

def cechGodement (U : FinOpenCover T I) (K : RSheafComplex R T) :
    CochainComplex (ModuleCat R) Nat :=
  (tripleBicomplex U K).total (ComplexShape.up Nat)

def tripleInject (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) : ModuleCat.of R (tripleTerm U K a r q) ⟶ (cechGodement U K).X n :=
  (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q (r + q) rfl ≫
    (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a (r + q) n h



def tripleCechPart (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) : ModuleCat.of R (tripleTerm U K a r q) ⟶ (cechGodement U K).X (n + 1) :=
  OrderedSections.delta U ((Godement.resolution (K.X q)).X r) a ≫
    tripleInject U K (a + 1) r q (n + 1) (by omega)

def tripleGodementPart (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) : ModuleCat.of R (tripleTerm U K a r q) ⟶ (cechGodement U K).X (n + 1) :=
  OrderedSections.map U ((Godement.resolution (K.X q)).d r (r + 1)) a ≫
    tripleInject U K a (r + 1) q (n + 1) (by omega)

def tripleKPart (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) : ModuleCat.of R (tripleTerm U K a r q) ⟶ (cechGodement U K).X (n + 1) :=
  OrderedSections.map U (((Godement.MonadResolution.complexFunctor
    (Godement.stalkMonad (ModuleCat R) T)).map (K.d q (q + 1))).f r) a ≫
    tripleInject U K a r (q + 1) (n + 1) (by omega)

theorem tripleInject_via (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q m n : Nat) (h : r + q = m) (k : a + m = n) :
    (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q m h ≫
      (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a m n k =
        tripleInject U K a r q n (by omega) := by
  subst m
  rfl

theorem tripleInject_d (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat)
    (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodement U K).d n (n + 1) =
      tripleCechPart U K a r q n h +
        (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
        (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h := by
  unfold tripleInject cechGodement
  rw [Category.assoc, totalInject_d, Preadditive.comp_add, Preadditive.comp_zsmul,
    ← Category.assoc]
  have hd : (tripleBicomplex U K).d a (a + 1) =
      HomologicalComplex₂.total.map (resolvedDelta U K a) (ComplexShape.up Nat) := by
    dsimp only [tripleBicomplex, CochainComplex.of]
    erw [CochainComplex.of_d]
  rw [hd, HomologicalComplex₂.ιTotal_map]
  change _ + (-1 : Int) ^ a •
    ((resolvedColumn U K a).ιTotal _ r q (r + q) rfl ≫
      ((resolvedColumn U K a).total _).d (r + q) (r + q + 1) ≫ _) = _
  rw [← Category.assoc, totalInject_d, Preadditive.add_comp, Preadditive.zsmul_comp,
    smul_add, smul_smul, ← pow_add, ← add_assoc]
  simp only [Category.assoc, tripleInject_via]
  rfl



def germComponent (U : FinOpenCover T I) (K : RSheafComplex R T) (a q : Nat) :
    ModuleCat.of R (doubleTerm U K a q) ⟶ ModuleCat.of R (tripleTerm U K a 0 q) :=
  OrderedSections.map U ((Godement.unit T).app (K.X q)) a

@[simp] theorem germComponent_apply (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q : Nat) (z : doubleTerm U K a q) (J : FiniteOrderedCech.Index I a) :
    germComponent U K a q z J =
      ((Godement.unit T).app (K.X q)).hom.app (op (inter U J)) (z J) := rfl

theorem germ_d (M : RSheaf R T) :
    (Godement.unit T).app M ≫ (Godement.resolution M).d 0 1 = 0 := by
  have h := (Godement.resolutionAugmentation M).comm 0 1
  simpa only [Godement.resolutionAugmentation_f_zero, degreeZero,
    HomologicalComplex.single_obj_d, zero_comp] using h

theorem germComponent_d (U : FinOpenCover T I) (K : RSheafComplex R T) (a q : Nat) :
    germComponent U K a q ≫ OrderedSections.map U ((Godement.resolution (K.X q)).d 0 1) a = 0 := by
  change (OrderedSections.functor U a).map _ ≫ (OrderedSections.functor U a).map _ = 0
  rw [← Functor.map_comp, germ_d, Functor.map_zero]

private def germColumn (U : FinOpenCover T I) (K : RSheafComplex R T) (a : Nat) :
    (cechBicomplex U K).X a ⟶ (resolvedColumn U K a).total (ComplexShape.up Nat) :=
  CochainComplex.ofHom (fun q => germComponent U K a q ≫
    (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) 0 q q (Nat.zero_add q)) (by
      intro q
      rw [Category.assoc, totalInject_d, Preadditive.comp_add, ← Category.assoc]
      change (germComponent U K a q ≫
        OrderedSections.map U ((Godement.resolution (K.X q)).d 0 1) a) ≫ _ + _ = _
      rw [germComponent_d, zero_comp, zero_add]
      simp only [pow_zero, one_smul]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      change (OrderedSections.functor U a).map _ ≫ (OrderedSections.functor U a).map _ =
        (OrderedSections.functor U a).map _ ≫ (OrderedSections.functor U a).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((OrderedSections.functor U a).map)
        ((Godement.unit T).naturality (K.d q (q + 1))).symm)



private def germBicomplex (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechBicomplex U K ⟶ tripleBicomplex U K :=
  HomologicalComplex₂.homMk (fun ⟨a, q⟩ => (germColumn U K a).f q)
    (by
      rintro a b q rfl
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d]
      dsimp only [germColumn, CochainComplex.ofHom, HomologicalComplex₂.homMk]
      rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc]
      change (germComponent U K a q ≫ OrderedSections.delta U _ a) ≫ _ =
        (OrderedSections.complex U (K.X q)).d a (a + 1) ≫ _
      dsimp only [OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d]
      unfold germComponent
      erw [OrderedSections.delta_map U ((Godement.unit T).app (K.X q)) a]
      rw [Category.assoc]
      rfl)
    (by intro a q p _; exact (germColumn U K a).comm q p)

def cechUnit (U : FinOpenCover T I) (K : RSheafComplex R T) : cech U K ⟶ cechGodement U K :=
  HomologicalComplex₂.total.map (germBicomplex U K) (ComplexShape.up Nat)

theorem cechInject_unit (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechUnit U K).f n =
      germComponent U K a q ≫ tripleInject U K a 0 q n (by omega) := by
  unfold cechInject cechUnit
  rw [HomologicalComplex₂.ιTotal_map]
  change (germComponent U K a q ≫ _) ≫ _ = _
  rw [Category.assoc, tripleInject_via]



namespace OrderedSections

variable (U : FinOpenCover T I)

def augment (M : RSheaf R T) : sections M ⊤ ⟶ ModuleCat.of R (cochains U M 0) :=
  ModuleCat.ofHom
    { toFun := fun z J => M.obj.map (homOfLE (le_top : inter U J ≤ ⊤)).op z
      map_add' := by intro x y; funext J; exact map_add _ x y
      map_smul' := by intro c z; funext J; exact map_smul _ c z }

@[simp] theorem augment_apply (M : RSheaf R T) (z : sections M ⊤)
    (J : FiniteOrderedCech.Index I 0) :
    augment U M z J = M.obj.map (homOfLE (le_top : inter U J ≤ ⊤)).op z := rfl

theorem augment_naturality {M N : RSheaf R T} (f : M ⟶ N) :
    (rSections R T).map f ≫ augment U N = augment U M ≫ map U f 0 := by
  ext z J
  exact (ConcreteCategory.congr_hom
    (f.hom.naturality (homOfLE (le_top : inter U J ≤ ⊤)).op) z).symm

theorem augment_delta (M : RSheaf R T) : augment U M ≫ delta U M 0 = 0 := by
  ext z J
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp J.property
  have aux (i j : I) (hij : i < j) (hs : J.val.val = {i, j}) :
      delta U M 0 (augment U M z) J = 0 := by
    have hJ : J = FiniteOrderedCech.Index.pair i j hij :=
      Subtype.ext (Subtype.ext hs)
    subst J
    change FiniteOrderedCech.delta R (coefficients U M) (restrict U M) 0 _ _ = 0
    rw [FiniteOrderedCech.delta_zero_pair]
    change M.obj.map _ (M.obj.map _ z) - M.obj.map _ (M.obj.map _ z) = 0
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← M.obj.map_comp, ← M.obj.map_comp]
    exact sub_self _
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h hs
  · exact aux j i h (hs.trans (Finset.pair_comm i j))

end OrderedSections

abbrev globalTerm (K : RSheafComplex R T) (r q : Nat) : ModuleCat R :=
  (rSections R T).obj ((Godement.resolution (K.X q)).X r)

def restrictionComponent (U : FinOpenCover T I) (K : RSheafComplex R T) (r q : Nat) :
    globalTerm K r q ⟶ ModuleCat.of R (tripleTerm U K 0 r q) :=
  OrderedSections.augment U ((Godement.resolution (K.X q)).X r)

@[simp] theorem restrictionComponent_apply (U : FinOpenCover T I) (K : RSheafComplex R T)
    (r q : Nat) (z : globalTerm K r q) (J : FiniteOrderedCech.Index I 0) :
    restrictionComponent U K r q z J =
      ((Godement.resolution (K.X q)).X r).obj.map
        (homOfLE (le_top : inter U J ≤ ⊤)).op z := rfl

private def restrictionBicomplex (U : FinOpenCover T I) (K : RSheafComplex R T) :
    godementBicomplex K ⟶ resolvedColumn U K 0 :=
  HomologicalComplex₂.homMk (fun ⟨r, q⟩ => restrictionComponent U K r q)
    (by intro r s q _; exact (OrderedSections.augment_naturality U
      ((Godement.resolution (K.X q)).d r s)).symm)
    (by intro r q p _; exact (OrderedSections.augment_naturality U
      (((Godement.MonadResolution.complexFunctor
        (Godement.stalkMonad (ModuleCat R) T)).map (K.d q p)).f r)).symm)

private def restrictionColumn (U : FinOpenCover T I) (K : RSheafComplex R T) :
    RGamma K ⟶ (resolvedColumn U K 0).total (ComplexShape.up Nat) :=
  HomologicalComplex₂.total.map (restrictionBicomplex U K) (ComplexShape.up Nat)

private theorem restrictionColumn_delta (U : FinOpenCover T I) (K : RSheafComplex R T) :
    restrictionColumn U K ≫ (tripleBicomplex U K).d 0 1 = 0 := by
  dsimp only [tripleBicomplex, CochainComplex.of]
  erw [CochainComplex.of_d]
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  simp only [HomologicalComplex.comp_f, restrictionColumn,
    HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map,
    HomologicalComplex.zero_f, comp_zero]
  rw [← Category.assoc]
  change (OrderedSections.augment U ((Godement.resolution (K.X q)).X r) ≫
    OrderedSections.delta U _ 0) ≫ _ = 0
  rw [OrderedSections.augment_delta, zero_comp]

def godementRestriction (U : FinOpenCover T I) (K : RSheafComplex R T) :
    RGamma K ⟶ cechGodement U K :=
  CochainComplex.ofHom (fun n => (restrictionColumn U K).f n ≫
    (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) 0 n n (Nat.zero_add n)) (by
      intro n
      dsimp only [cechGodement]
      rw [Category.assoc, totalInject_d, Preadditive.comp_add, ← Category.assoc]
      change ((restrictionColumn U K).f n ≫ ((tripleBicomplex U K).d 0 1).f n) ≫ _ + _ = _
      have hz := congrArg (fun f => f.f n) (restrictionColumn_delta U K)
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hz
      rw [hz, zero_comp, zero_add]
      simp only [pow_zero, one_smul]
      rw [← Category.assoc]
      erw [(restrictionColumn U K).comm n (n + 1)]
      rw [Category.assoc])

def rgInject (K : RSheafComplex R T) (r q n : Nat) (h : r + q = n) :
    globalTerm K r q ⟶ (RGamma K).X n :=
  (godementBicomplex K).ιTotal (ComplexShape.up Nat) r q n h

theorem rgInject_restriction (U : FinOpenCover T I) (K : RSheafComplex R T)
    (r q n : Nat) (h : r + q = n) :
    rgInject K r q n h ≫ (godementRestriction U K).f n =
      restrictionComponent U K r q ≫ tripleInject U K 0 r q n (by omega) := by
  unfold rgInject godementRestriction
  change _ ≫ (restrictionColumn U K).f n ≫ _ = _
  unfold restrictionColumn
  rw [HomologicalComplex₂.ιTotal_map_assoc, tripleInject_via]
  rfl



@[simp] theorem inter_singleton (U : FinOpenCover T I) (i : I) :
    inter U (FiniteOrderedCech.Index.singleton i) = U.opens i := by
  simp [inter, FiniteOrderedCech.Index.singleton]

theorem sections_inter_isZero (U : FinOpenCover T I) (M : RSheaf R T)
    {a : Nat} (J : FiniteOrderedCech.Index I a) (h : inter U J = ⊥) :
    IsZero (sections M (inter U J)) := by
  rw [h]
  exact sections_bottom_isZero M

theorem coverTerm_isZero_of_empty (U : FinOpenCover T I) (M : RSheaf R T)
    (a : Nat) [IsEmpty I] : IsZero (ModuleCat.of R (coverTerm U M a)) := by
  have : IsEmpty (FiniteOrderedCech.Index I a) := ⟨fun J => by
    obtain ⟨i, _⟩ := J.val.property
    exact isEmptyElim i⟩
  exact ModuleCat.isZero_of_subsingleton _

def cechXIso (U : FinOpenCover T I) (K : RSheafComplex R T) (n : Nat) :
    (cech U K).X n ≅ ∐ (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
      ModuleCat.of R (doubleTerm U K p.val.1 p.val.2)) := Iso.refl _

def tripleXIso (U : FinOpenCover T I) (K : RSheafComplex R T) (n : Nat) :
    (cechGodement U K).X n ≅ ∐ (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
      ∐ (fun t : {t : Nat × Nat // t.1 + t.2 = p.val.2} =>
        ModuleCat.of R (tripleTerm U K p.val.1 t.val.1 t.val.2))) := Iso.refl _

def tripleDiagonalEquiv (n : Nat) :
    (Σ p : {p : Nat × Nat // p.1 + p.2 = n}, {t : Nat × Nat // t.1 + t.2 = p.val.2}) ≃
      {t : Nat × Nat × Nat // t.1 + (t.2.1 + t.2.2) = n} where
  toFun x := ⟨(x.1.val.1, x.2.val.1, x.2.val.2), by
    change x.1.val.1 + (x.2.val.1 + x.2.val.2) = n
    rw [x.2.property]
    exact x.1.property⟩
  invFun t := ⟨⟨(t.val.1, t.val.2.1 + t.val.2.2), t.property⟩, ⟨t.val.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨a, m⟩, h⟩, ⟨⟨r, q⟩, k⟩⟩
    dsimp at k
    subst m
    rfl
  right_inv := by intro t; rfl

instance finite_tripleDiagonal (n : Nat) :
    Finite {t : Nat × Nat × Nat // t.1 + (t.2.1 + t.2.2) = n} :=
  Finite.of_equiv _ (tripleDiagonalEquiv n)

theorem cechInject_XIso (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechXIso U K n).hom =
      Sigma.ι (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
        ModuleCat.of R (doubleTerm U K p.val.1 p.val.2)) ⟨(a, q), h⟩ := by
  exact Category.comp_id _

theorem tripleInject_XIso (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (tripleXIso U K n).hom =
      Sigma.ι (fun t : {t : Nat × Nat // t.1 + t.2 = r + q} =>
        ModuleCat.of R (tripleTerm U K a t.val.1 t.val.2)) ⟨(r, q), rfl⟩ ≫
      Sigma.ι (fun p : {p : Nat × Nat // p.1 + p.2 = n} =>
        ∐ (fun t : {t : Nat × Nat // t.1 + t.2 = p.val.2} =>
          ModuleCat.of R (tripleTerm U K p.val.1 t.val.1 t.val.2))) ⟨(a, r + q), h⟩ := by
  exact Category.comp_id _

@[simp] theorem orderedDelta_apply (U : FinOpenCover T I) (M : RSheaf R T)
    (a : Nat) (z : coverTerm U M a) (J : FiniteOrderedCech.Index I (a + 1)) :
    OrderedSections.delta U M a z J = ∑ i : J.val.val,
      FiniteOrderedCech.sign R J.val.val i.val •
        M.obj.map (homOfLE (OrderedSections.inter_le U (J.face_subset i))).op (z (J.face i)) := rfl



theorem restrictionComponent_delta (U : FinOpenCover T I) (K : RSheafComplex R T)
    (r q : Nat) : restrictionComponent U K r q ≫
      OrderedSections.delta U ((Godement.resolution (K.X q)).X r) 0 = 0 :=
  OrderedSections.augment_delta U _

end Projective.GeometricCohomology
