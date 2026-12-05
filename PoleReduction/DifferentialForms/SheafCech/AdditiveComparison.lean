import PoleReduction.DifferentialForms.SheafCech.OpenResolution
import PoleReduction.DifferentialForms.SheafCech.AcyclicOn
import PoleReduction.DifferentialForms.SheafCech.GodementRestriction

/-!
# Additive comparison on an acyclic ordered cover

The local germ augmentation is a quasi-isomorphism on each acyclic intersection.
Finite products combine these augmentations without imposing a bound on the complex.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

namespace CechAdditiveComparison

variable (U : FinOpenCover T I)

private abbrev localResolution (M : RSheaf R T) (a : Nat) :=
  ((OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)).obj
    (Godement.resolution M)

private def localProjection (M : RSheaf R T) (a : Nat)
    (J : FiniteOrderedCech.Index I a) :
    localResolution U M a ⟶ CechOpenResolution.ambientSectionResolution (inter U J) M where
  f r := ModuleCat.ofHom (LinearMap.proj J)
  comm' r s _ := by ext z; rfl

private def localFan (M : RSheaf R T) (a : Nat) :
    Fan (fun J : FiniteOrderedCech.Index I a =>
      CechOpenResolution.ambientSectionResolution (inter U J) M) :=
  Fan.mk _ (localProjection U M a)

private def localIsLimit (M : RSheaf R T) (a : Nat) :
    IsLimit (localFan U M a) := by
  apply HomologicalComplex.isLimitOfEval
  intro r
  refine (Fan.isLimitMapConeEquiv
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up Nat) r) _
    (localFan U M a)).symm ?_
  exact ModuleCat.productConeIsLimit _

private def localIso (M : RSheaf R T) (a : Nat) :
    localResolution U M a ≅ ∏ᶜ (fun J : FiniteOrderedCech.Index I a =>
      CechOpenResolution.ambientSectionResolution (inter U J) M) :=
  (localIsLimit U M a).conePointUniqueUpToIso (productIsProduct _)

private theorem localIso_projection (M : RSheaf R T) (a : Nat)
    (J : FiniteOrderedCech.Index I a) :
    (localIso U M a).hom ≫ Pi.π _ J = localProjection U M a J :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk J)

private def localAugmentation (M : RSheaf R T) (a : Nat) :
    (CochainComplex.single₀ _).obj (ModuleCat.of R (coverTerm U M a)) ⟶
      localResolution U M a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨OrderedSections.map U ((Godement.unit T).app M) a, by
      change (OrderedSections.functor U a).map _ ≫
        (OrderedSections.functor U a).map ((Godement.resolution M).d 0 1) = 0
      rw [← Functor.map_comp, germ_d, Functor.map_zero]⟩

private def sourceIso (M : RSheaf R T) (a : Nat) :
    (CochainComplex.single₀ _).obj (ModuleCat.of R (coverTerm U M a)) ≅
      ∏ᶜ (fun J : FiniteOrderedCech.Index I a =>
        (CochainComplex.single₀ (ModuleCat R)).obj (sections M (inter U J))) :=
  (CochainComplex.single₀ _).mapIso (ModuleCat.piIsoPi _).symm ≪≫
    PreservesProduct.iso (CochainComplex.single₀ _) _

private theorem finiteAugmentation_identification (M : RSheaf R T) (a : Nat) :
    localAugmentation U M a ≫ (localIso U M a).hom =
      (sourceIso U M a).hom ≫ Limits.Pi.map (fun J : FiniteOrderedCech.Index I a =>
        CechOpenResolution.ambientSectionAugmentation (inter U J) M) := by
  apply Pi.hom_ext
  intro J
  rw [Category.assoc, localIso_projection, Category.assoc, Limits.Pi.map_π]
  have hs : (sourceIso U M a).hom ≫ Pi.π _ J =
      (CochainComplex.single₀ _).map
        (ModuleCat.ofHom (LinearMap.proj J)) := by
    simp only [sourceIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      PreservesProduct.iso_hom]
    rw [Category.assoc]
    erw [piComparison_comp_π]
    rw [← Functor.map_comp, ModuleCat.piIsoPi_inv_kernel_ι]
  rw [← Category.assoc, hs]
  apply HomologicalComplex.from_single_hom_ext
  rfl

private theorem finiteProduct_quasiIso
    {J : Type} [Finite J] {S D : J → CochainComplex (ModuleCat R) Nat}
    (f : ∀ j, S j ⟶ D j) (h : ∀ j, QuasiIso (f j)) :
    QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) n
  have (j : J) : IsIso (H.map (f j)) := by
    have := h j
    change IsIso (HomologicalComplex.homologyMap (f j) n)
    infer_instance
  have eq : H.map (Limits.Pi.map f) =
      piComparison H S ≫ Limits.Pi.map (fun j => H.map (f j)) ≫ inv (piComparison H D) := by
    apply (cancel_mono (piComparison H D)).mp
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [piComparison_comp_π, ← H.map_comp, Limits.Pi.map_π, H.map_comp,
      Limits.Pi.map_π, piComparison_comp_π_assoc]
  change IsIso (H.map _)
  rw [eq]
  infer_instance

private theorem localAugmentation_quasiIso (K : RSheafComplex R T)
    (h : AcyclicOn U K) (a q : Nat) : QuasiIso (localAugmentation U (K.X q) a) := by
  have := finiteProduct_quasiIso
    (fun J : FiniteOrderedCech.Index I a =>
      CechOpenResolution.ambientSectionAugmentation (inter U J) (K.X q))
    (fun J => CechOpenResolution.ambientSectionAugmentation_quasiIso _ _ (h q a J))
  have : QuasiIso (localAugmentation U (K.X q) a ≫ (localIso U (K.X q) a).hom) := by
    rw [finiteAugmentation_identification]
    infer_instance
  exact quasiIso_of_comp_right _ (localIso U (K.X q) a).hom

private def augmentationTransformation (a : Nat) :
    OrderedSections.functor (R := R) U a ⋙ CochainComplex.single₀ _ ⟶
      Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T) ⋙
        (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat) where
  app M := localAugmentation U M a
  naturality M N f := by
    apply HomologicalComplex.from_single_hom_ext
    change (OrderedSections.functor U a).map f ≫
      (OrderedSections.functor U a).map ((Godement.unit T).app N) =
        (OrderedSections.functor U a).map ((Godement.unit T).app M) ≫
          (OrderedSections.functor U a).map
            ((Godement.stalkMonad (ModuleCat R) T).toFunctor.map f)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg ((OrderedSections.functor U a).map) ((Godement.unit T).naturality f)

private def singleColumns (K : RSheafComplex R T) (a : Nat) :
    HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat) :=
  ((CochainComplex.single₀ _).mapHomologicalComplex (ComplexShape.up Nat)).obj
    ((cechBicomplex U K).X a)

private def innerComparison (K : RSheafComplex R T) (a : Nat) :
    singleColumns U K a ⟶ (resolvedColumn U K a).flip :=
  ((augmentationTransformation U a).mapHomologicalComplex (ComplexShape.up Nat)).app K

private theorem innerComparison_quasiIso (K : RSheafComplex R T)
    (h : AcyclicOn U K) (a : Nat) :
    QuasiIso (HomologicalComplex₂.total.map (innerComparison U K a) (ComplexShape.up Nat)) :=
  Godement.totalMap_quasiIso_of_vertical _ _ _ (fun q =>
    localAugmentation_quasiIso U K h a q)

private theorem totalInject_d
    (B : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (q r n : Nat) (h : q + r = n) :
    B.ιTotal (ComplexShape.up Nat) q r n h ≫ (B.total (ComplexShape.up Nat)).d n (n + 1) =
      (B.d q (q + 1)).f r ≫ B.ιTotal (ComplexShape.up Nat) (q + 1) r (n + 1) (by
        change q + 1 + r = n + 1; omega) +
      (-1 : Int) ^ q • ((B.X q).d r (r + 1) ≫
        B.ιTotal (ComplexShape.up Nat) q (r + 1) (n + 1) (by
          change q + (r + 1) = n + 1; omega)) := by
  change _ ≫ (B.D₁ _ _ _ + B.D₂ _ _ _) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show q + 1 = q + 1 from rfl) r (n + 1) (by
      change q + 1 + r = n + 1; omega),
    HomologicalComplex₂.d₂_eq _ _ q (show r + 1 = r + 1 from rfl) (n + 1) (by
      change q + (r + 1) = n + 1; omega)]
  change (1 : Intˣ) • _ + (-1 : Intˣ) ^ q • _ = _
  simp only [one_smul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

private def sourceEmbedding (K : RSheafComplex R T) (a : Nat) :
    (cechBicomplex U K).X a ⟶ (singleColumns U K a).total (ComplexShape.up Nat) :=
  CochainComplex.ofHom (fun q =>
    (singleColumns U K a).ιTotal (ComplexShape.up Nat) q 0 q (Nat.add_zero q)) (by
      intro q
      rw [totalInject_d]
      simp [singleColumns, HomologicalComplex.single_obj_d])

private def sourceRetraction (K : RSheafComplex R T) (a n : Nat) :
    ((singleColumns U K a).total (ComplexShape.up Nat)).X n ⟶
      ((cechBicomplex U K).X a).X n :=
  (singleColumns U K a).totalDesc (fun q r h => if hr : r = 0 then by
    subst r
    exact (((cechBicomplex U K).X a).XIsoOfEq (by simpa using h)).hom
    else 0)

private theorem sourceEmbedding_retraction (K : RSheafComplex R T) (a n : Nat) :
    (sourceEmbedding U K a).f n ≫ sourceRetraction U K a n = 𝟙 _ := by
  change (singleColumns U K a).ιTotal _ n 0 n _ ≫
    (singleColumns U K a).totalDesc _ = _
  rw [HomologicalComplex₂.ι_totalDesc]
  simp

private theorem sourceRetraction_embedding (K : RSheafComplex R T) (a n : Nat) :
    sourceRetraction U K a n ≫ (sourceEmbedding U K a).f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro q r h
  change (singleColumns U K a).ιTotal _ q r n h ≫
    (singleColumns U K a).totalDesc _ ≫ _ = _
  rw [HomologicalComplex₂.ι_totalDesc_assoc]
  by_cases hr : r = 0
  · subst r
    have hq : q = n := by simpa using h
    subst q
    simp only [sourceEmbedding, CochainComplex.ofHom, dite_true,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ r hr).eq_of_src _ _

private theorem sourceEmbedding_isIso (K : RSheafComplex R T) (a : Nat) :
    IsIso (sourceEmbedding U K a) := by
  have (n : Nat) : IsIso ((sourceEmbedding U K a).f n) :=
    ⟨⟨sourceRetraction U K a n, sourceEmbedding_retraction U K a n,
      sourceRetraction_embedding U K a n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

attribute [local instance] GodementRestriction.nonnegativeSymmetry

private def germColumn (K : RSheafComplex R T) (a : Nat) :
    (cechBicomplex U K).X a ⟶ (resolvedColumn U K a).total (ComplexShape.up Nat) :=
  sourceEmbedding U K a ≫
    HomologicalComplex₂.total.map (innerComparison U K a) (ComplexShape.up Nat) ≫
      ((resolvedColumn U K a).totalFlipIso (ComplexShape.up Nat)).hom

private theorem germColumn_f (K : RSheafComplex R T) (a q : Nat) :
    (germColumn U K a).f q = germComponent U K a q ≫
      (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) 0 q q (Nat.zero_add q) := by
  change (singleColumns U K a).ιTotal _ q 0 q _ ≫
    (HomologicalComplex₂.total.map (innerComparison U K a) _).f q ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  change (localAugmentation U (K.X q) a).f 0 ≫ _ ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  simp only [show ComplexShape.σ (ComplexShape.up Nat) (ComplexShape.up Nat)
    (ComplexShape.up Nat) 0 q = 1 by change (-1 : Intˣ) ^ (0 * q) = 1; simp, one_smul]
  rfl

private theorem germColumn_quasiIso (K : RSheafComplex R T)
    (h : AcyclicOn U K) (a : Nat) : QuasiIso (germColumn U K a) := by
  have := sourceEmbedding_isIso U K a
  have := innerComparison_quasiIso U K h a
  unfold germColumn
  infer_instance

private def germBicomplex (K : RSheafComplex R T) :
    cechBicomplex U K ⟶ tripleBicomplex U K :=
  HomologicalComplex₂.homMk (fun ⟨a, q⟩ => (germColumn U K a).f q)
    (by
      rintro a b q rfl
      change (germColumn U K a).f q ≫ ((tripleBicomplex U K).d a (a + 1)).f q =
        ((cechBicomplex U K).d a (a + 1)).f q ≫ (germColumn U K (a + 1)).f q
      rw [germColumn_f, germColumn_f]
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d]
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

private theorem germBicomplex_eq (K : RSheafComplex R T) :
    HomologicalComplex₂.total.map (germBicomplex U K) (ComplexShape.up Nat) = cechUnit U K := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  rw [HomologicalComplex₂.ιTotal_map]
  change (germColumn U K a).f q ≫ _ = cechInject U K a q n h ≫ (cechUnit U K).f n
  rw [germColumn_f, Category.assoc, tripleInject_via, cechInject_unit]

end CechAdditiveComparison

theorem cechUnit_isQIso (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) :
    QuasiIso (cechUnit U K) := by
  rw [← CechAdditiveComparison.germBicomplex_eq U K]
  exact Godement.totalMap_quasiIso_of_vertical _ _ _
    (CechAdditiveComparison.germColumn_quasiIso U K h)

attribute [local instance] godementRestriction_isQIso

def cechComparison (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (n : Nat) : (cech U K).homology n ≅ HyperH K n := by
  have := cechUnit_isQIso U K h
  exact asIso (HomologicalComplex.homologyMap (cechUnit U K) n) ≪≫
    (asIso (HomologicalComplex.homologyMap (godementRestriction U K) n)).symm

theorem cechComparison_hom (U : FinOpenCover T I) (K : RSheafComplex R T)
    (h : AcyclicOn U K) (n : Nat) :
    (cechComparison U K h n).hom = HomologicalComplex.homologyMap (cechUnit U K) n ≫
      inv (HomologicalComplex.homologyMap (godementRestriction U K) n) := rfl

theorem cechComparison_inv (U : FinOpenCover T I) (K : RSheafComplex R T)
    (h : AcyclicOn U K) (n : Nat) :
    (cechComparison U K h n).inv = (by
      have := cechUnit_isQIso U K h
      exact HomologicalComplex.homologyMap (godementRestriction U K) n ≫
        inv (HomologicalComplex.homologyMap (cechUnit U K) n)) := rfl

def cechMap (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cech U K ⟶ cech U L :=
  HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((OrderedSections.complexFunctor U).mapHomologicalComplex
        (ComplexShape.up Nat)).map f)) (ComplexShape.up Nat)

theorem cechInject_map (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L)
    (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechMap U f).f n =
      OrderedSections.map U (f.f q) a ≫ cechInject U L a q n h := by
  unfold cechInject cechMap
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

namespace CechAdditiveComparison

private def resolvedMap (U : FinOpenCover T I) {K L : RSheafComplex R T}
    (f : K ⟶ L) (a : Nat) : resolvedColumn U K a ⟶ resolvedColumn U L a :=
  (HomologicalComplex₂.flipFunctor _ _ _).map
    ((((Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)) ⋙
      (OrderedSections.functor U a).mapHomologicalComplex
        (ComplexShape.up Nat)).mapHomologicalComplex (ComplexShape.up Nat)).map f)

private def tripleMap (U : FinOpenCover T I) {K L : RSheafComplex R T}
    (f : K ⟶ L) : tripleBicomplex U K ⟶ tripleBicomplex U L :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedMap U f a) (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact OrderedSections.delta_map U
        (((Godement.MonadResolution.complexFunctor
          (Godement.stalkMonad (ModuleCat R) T)).map (f.f q)).f r) a)

end CechAdditiveComparison

def cechGodementMap (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodement U K ⟶ cechGodement U L :=
  HomologicalComplex₂.total.map (CechAdditiveComparison.tripleMap U f) (ComplexShape.up Nat)

theorem tripleInject_map (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L)
    (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodementMap U f).f n =
      OrderedSections.map U (((Godement.MonadResolution.complexFunctor
        (Godement.stalkMonad (ModuleCat R) T)).map (f.f q)).f r) a ≫
          tripleInject U L a r q n h := by
  unfold tripleInject cechGodementMap
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map
    (CechAdditiveComparison.resolvedMap U f a) _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

theorem cechUnit_naturality (U : FinOpenCover T I) {K L : RSheafComplex R T}
    (f : K ⟶ L) : cechMap U f ≫ cechUnit U L = cechUnit U K ≫ cechGodementMap U f := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_map, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, tripleInject_map]
  simp only [← Category.assoc]
  congr 1
  change (OrderedSections.functor U a).map (f.f q) ≫
    (OrderedSections.functor U a).map ((Godement.unit T).app (L.X q)) =
      (OrderedSections.functor U a).map ((Godement.unit T).app (K.X q)) ≫
        (OrderedSections.functor U a).map
          ((Godement.stalkMonad (ModuleCat R) T).toFunctor.map (f.f q))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((OrderedSections.functor U a).map) ((Godement.unit T).naturality (f.f q))

theorem cechMap_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechMap U (𝟙 K) = 𝟙 _ := by
  exact (((OrderedSections.complexFunctor U).mapHomologicalComplex (ComplexShape.up Nat) ⋙
    HomologicalComplex₂.flipFunctor _ _ _ ⋙
      HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map_id K)

theorem cechMap_comp (U : FinOpenCover T I) {K L M : RSheafComplex R T}
    (f : K ⟶ L) (g : L ⟶ M) : cechMap U (f ≫ g) = cechMap U f ≫ cechMap U g := by
  exact (((OrderedSections.complexFunctor U).mapHomologicalComplex (ComplexShape.up Nat) ⋙
    HomologicalComplex₂.flipFunctor _ _ _ ⋙
      HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map_comp f g)

namespace CechAdditiveComparison

private theorem tripleMap_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    tripleMap U (𝟙 K) = 𝟙 _ := by
  ext a : 1
  change HomologicalComplex₂.total.map (resolvedMap U (𝟙 K) a) _ = 𝟙 _
  exact ((((Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)) ⋙
    (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)).mapHomologicalComplex
      (ComplexShape.up Nat) ⋙ HomologicalComplex₂.flipFunctor _ _ _ ⋙
        HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map_id K)

private theorem tripleMap_comp (U : FinOpenCover T I) {K L M : RSheafComplex R T}
    (f : K ⟶ L) (g : L ⟶ M) : tripleMap U (f ≫ g) = tripleMap U f ≫ tripleMap U g := by
  ext a : 1
  change HomologicalComplex₂.total.map (resolvedMap U (f ≫ g) a) _ =
    HomologicalComplex₂.total.map (resolvedMap U f a) _ ≫
      HomologicalComplex₂.total.map (resolvedMap U g a) _
  exact ((((Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T)) ⋙
    (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat)).mapHomologicalComplex
      (ComplexShape.up Nat) ⋙ HomologicalComplex₂.flipFunctor _ _ _ ⋙
        HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map_comp f g)

end CechAdditiveComparison

theorem cechGodementMap_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechGodementMap U (𝟙 K) = 𝟙 _ := by
  unfold cechGodementMap
  rw [CechAdditiveComparison.tripleMap_id, HomologicalComplex₂.total.map_id]
  rfl

theorem cechGodementMap_comp (U : FinOpenCover T I) {K L M : RSheafComplex R T}
    (f : K ⟶ L) (g : L ⟶ M) :
    cechGodementMap U (f ≫ g) = cechGodementMap U f ≫ cechGodementMap U g := by
  unfold cechGodementMap
  rw [CechAdditiveComparison.tripleMap_comp, HomologicalComplex₂.total.map_comp]

theorem godementRestriction_naturality (U : FinOpenCover T I) {K L : RSheafComplex R T}
    (f : K ⟶ L) :
    (RGammaFunctor R T).map f ≫ godementRestriction U L =
      godementRestriction U K ≫ cechGodementMap U f := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n h ≫ _ ≫ _ = rgInject K r q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  change ((godementBicomplex K).ιTotal _ r q n h ≫
    (HomologicalComplex₂.total.map _ _).f n) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map]
  change ((rSections R T).map (((Godement.MonadResolution.complexFunctor
    (Godement.stalkMonad (ModuleCat R) T)).map (f.f q)).f r) ≫
      rgInject L r q n h) ≫ _ = _
  rw [Category.assoc, rgInject_restriction, rgInject_restriction]
  rw [Category.assoc, tripleInject_map]
  simp only [← Category.assoc]
  congr 1
  exact OrderedSections.augment_naturality U _

theorem cechComparison_naturality (U : FinOpenCover T I) {K L : RSheafComplex R T}
    (f : K ⟶ L) (hK : AcyclicOn U K) (hL : AcyclicOn U L) (n : Nat) :
    HomologicalComplex.homologyMap (cechMap U f) n ≫ (cechComparison U L hL n).hom =
      (cechComparison U K hK n).hom ≫
        HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n := by
  apply (cancel_mono (HomologicalComplex.homologyMap (godementRestriction U L) n)).mp
  simp only [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (godementRestriction_naturality U f)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (cechUnit_naturality U f)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

def FinOpenCover.restrict (U : FinOpenCover T I) (V : Opens T) :
    FinOpenCover (TopCat.of V) I where
  opens i := (Opens.map (CechOpenResolution.inclusion V)).obj (U.opens i)
  covers := by
    ext x
    have hx : x.val ∈ iSup U.opens := by rw [U.covers]; trivial
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨i, hi⟩

theorem inter_restrict (U : FinOpenCover T I) (V : Opens T) (a : Nat)
    (J : FiniteOrderedCech.Index I a) :
    inter (U.restrict V) J = (Opens.map (CechOpenResolution.inclusion V)).obj (inter U J) := by
  exact (map_finset_inf (CechOpenResolution.inclusion V).frameHom J.val.val U.opens).symm

def FinOpenCover.reindex (U : FinOpenCover T I)
    {J : Type} [Fintype J] [LinearOrder J] (e : I ≃o J) : FinOpenCover T J where
  opens j := U.opens (e.symm j)
  covers := by
    calc
      (⨆ j, U.opens (e.symm j)) = ⨆ i, U.opens i := e.symm.toEquiv.iSup_comp
      _ = ⊤ := U.covers

namespace CechAdditiveComparison

private theorem inf_restrict (U : FinOpenCover T I) (V : Opens T) (J : Finset I) :
    J.inf (U.restrict V).opens =
      (Opens.map (CechOpenResolution.inclusion V)).obj (J.inf U.opens) :=
  (map_finset_inf (CechOpenResolution.inclusion V).frameHom J U.opens).symm

private def sectionPullback (U : FinOpenCover T I) (V : Opens T)
    {M : RSheaf R T} {N : RSheaf R (TopCat.of V)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N)
    (J : FiniteOrderedCech.NonemptySet I) :
    ModuleCat.of R (OrderedSections.coefficients U M J) ⟶
      ModuleCat.of R (OrderedSections.coefficients (U.restrict V) N J) :=
  f.hom.app (op (J.val.inf U.opens)) ≫ N.obj.map (eqToHom (inf_restrict U V J.val)).op

private def orderedPullback (U : FinOpenCover T I) (V : Opens T)
    {M : RSheaf R T} {N : RSheaf R (TopCat.of V)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N)
    (a : Nat) : ModuleCat.of R (coverTerm U M a) ⟶
      ModuleCat.of R (coverTerm (U.restrict V) N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R (OrderedSections.coefficients U M)
    (OrderedSections.coefficients (U.restrict V) N)
      (fun J => (sectionPullback U V f J).hom) a)

private theorem orderedPullback_delta (U : FinOpenCover T I) (V : Opens T)
    {M : RSheaf R T} {N : RSheaf R (TopCat.of V)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N)
    (a : Nat) : orderedPullback U V f a ≫ OrderedSections.delta (U.restrict V) N a =
      OrderedSections.delta U M a ≫ orderedPullback U V f (a + 1) := by
  apply ModuleCat.hom_ext
  apply FiniteOrderedCech.delta_map
  intro J L h z
  have hs : ModuleCat.ofHom (OrderedSections.restrict U M h) ≫ sectionPullback U V f L =
      sectionPullback U V f J ≫ ModuleCat.ofHom (OrderedSections.restrict (U.restrict V) N h) := by
    change M.obj.map _ ≫ (f.hom.app _ ≫ N.obj.map _) =
      (f.hom.app _ ≫ N.obj.map _) ≫ N.obj.map _
    rw [← Category.assoc, f.hom.naturality]
    simp only [Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs.symm z

private theorem orderedPullback_naturality (U : FinOpenCover T I) (V : Opens T)
    {M M' : RSheaf R T} {N N' : RSheaf R (TopCat.of V)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).map c)
    (a : Nat) : OrderedSections.map U b a ≫ orderedPullback U V f' a =
      orderedPullback U V f a ≫ OrderedSections.map (U.restrict V) c a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  have hs := congrArg (fun k => k.hom.app (op (inter U J))) h
  change b.hom.app _ ≫ f'.hom.app _ = f.hom.app _ ≫ c.hom.app _ at hs
  have hc := c.hom.naturality (eqToHom (inf_restrict U V J.val.val)).op
  have ht : b.hom.app (op (inter U J)) ≫ sectionPullback U V f' J.val =
      sectionPullback U V f J.val ≫ c.hom.app (op (inter (U.restrict V) J)) := by
    change b.hom.app _ ≫ (f'.hom.app _ ≫
      N'.obj.map (eqToHom (inf_restrict U V J.val.val)).op) =
        (f.hom.app _ ≫ N.obj.map (eqToHom (inf_restrict U V J.val.val)).op) ≫ c.hom.app _
    rw [← Category.assoc]
    erw [hs]
    rw [Category.assoc]
    erw [← hc]
    rw [← Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom ht (z J)

private def restrictionFunctor (V : Opens T) : RSheaf R T ⥤ RSheaf R (TopCat.of V) :=
  V.sheafRestrict (C := ModuleCat R)

private instance restriction_additive (V : Opens T) :
    (restrictionFunctor (R := R) V).Additive where
  map_add := by intros; rfl

private def orderedRestriction (U : FinOpenCover T I) (V : Opens T) :
    OrderedSections.complexFunctor (R := R) U ⟶
      restrictionFunctor V ⋙ OrderedSections.complexFunctor (U.restrict V) where
  app M := CochainComplex.ofHom
    (orderedPullback U V (CechOpenResolution.restrictionUnit V M)) (by
      intro a
      change orderedPullback U V (CechOpenResolution.restrictionUnit V M) a ≫
        (OrderedSections.complex (U.restrict V) (V.sheafRestrict.obj M)).d a (a + 1) =
          (OrderedSections.complex U M).d a (a + 1) ≫
            orderedPullback U V (CechOpenResolution.restrictionUnit V M) (a + 1)
      dsimp only [OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact orderedPullback_delta U V _ a)
  naturality M N f := by
    ext a : 1
    exact orderedPullback_naturality U V _ _ f (V.sheafRestrict.map f)
      (CechOpenResolution.restrictionUnit_naturality V f) a

end CechAdditiveComparison

attribute [local instance] CechAdditiveComparison.restriction_additive

abbrev restrictComplex (V : Opens T) (K : RSheafComplex R T) :
    RSheafComplex R (TopCat.of V) :=
  ((CechAdditiveComparison.restrictionFunctor V).mapHomologicalComplex (ComplexShape.up Nat)).obj K

def cechRestrict (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cech U K ⟶ cech (U.restrict V) (restrictComplex V K) :=
  HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor _ _ _).map
      (((CechAdditiveComparison.orderedRestriction U V).mapHomologicalComplex
        (ComplexShape.up Nat)).app K)) (ComplexShape.up Nat)

namespace CechAdditiveComparison

private def resolutionRestriction (U : FinOpenCover T I) (V : Opens T) (a : Nat) :
    Godement.MonadResolution.complexFunctor (Godement.stalkMonad (ModuleCat R) T) ⋙
      (OrderedSections.functor U a).mapHomologicalComplex (ComplexShape.up Nat) ⟶
    restrictionFunctor V ⋙ Godement.MonadResolution.complexFunctor
      (Godement.stalkMonad (ModuleCat R) (TopCat.of V)) ⋙
        (OrderedSections.functor (U.restrict V) a).mapHomologicalComplex (ComplexShape.up Nat) where
  app M :=
    { f r := orderedPullback U V (CechOpenResolution.iterateRestriction V M (r + 1)) a
      comm' r s h := by
        obtain rfl : r + 1 = s := h
        dsimp only [Functor.comp_obj, Functor.mapHomologicalComplex, Godement.resolution,
          Godement.MonadResolution.complexFunctor, Godement.MonadResolution.complex]
        erw [CochainComplex.of_d, CochainComplex.of_d]
        exact (orderedPullback_naturality U V _ _ _ _
          (CechOpenResolution.iterateRestriction_differential V M (r + 1)) a).symm }
  naturality M N f := by
    ext r : 1
    exact orderedPullback_naturality U V _ _ _ _
      (CechOpenResolution.iterateRestriction_naturality V f (r + 1)) a

private def resolvedRestriction (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) (a : Nat) :
    resolvedColumn U K a ⟶ resolvedColumn (U.restrict V) (restrictComplex V K) a :=
  (HomologicalComplex₂.flipFunctor _ _ _).map
    (((resolutionRestriction U V a).mapHomologicalComplex (ComplexShape.up Nat)).app K)

private def tripleRestriction (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) :
    tripleBicomplex U K ⟶ tripleBicomplex (U.restrict V) (restrictComplex V K) :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedRestriction U V K a) (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact orderedPullback_delta U V (CechOpenResolution.iterateRestriction V (K.X q) (r + 1)) a)

end CechAdditiveComparison

def cechGodementRestrict (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechGodement U K ⟶ cechGodement (U.restrict V) (restrictComplex V K) :=
  HomologicalComplex₂.total.map (CechAdditiveComparison.tripleRestriction U V K)
    (ComplexShape.up Nat)

theorem cechInject_restrict (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T)
    (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechRestrict U V K).f n =
      CechAdditiveComparison.orderedPullback U V
        (CechOpenResolution.restrictionUnit V (K.X q)) a ≫
          cechInject (U.restrict V) (restrictComplex V K) a q n h := by
  unfold cechInject cechRestrict
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem tripleInject_restrict (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T)
    (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodementRestrict U V K).f n =
      CechAdditiveComparison.orderedPullback U V
        (CechOpenResolution.iterateRestriction V (K.X q) (r + 1)) a ≫
          tripleInject (U.restrict V) (restrictComplex V K) a r q n h := by
  unfold tripleInject cechGodementRestrict
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map
    (CechAdditiveComparison.resolvedRestriction U V K a) _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

theorem cechUnit_restrict (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechRestrict U V K ≫ cechUnit (U.restrict V) (restrictComplex V K) =
      cechUnit U K ≫ cechGodementRestrict U V K := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_restrict, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, tripleInject_restrict]
  simp only [← Category.assoc]
  congr 1
  symm
  exact CechAdditiveComparison.orderedPullback_naturality U V
    (CechOpenResolution.restrictionUnit V (K.X q))
    (CechOpenResolution.iterateRestriction V (K.X q) 1)
    ((Godement.unit T).app (K.X q))
    ((Godement.unit (TopCat.of V)).app (CechOpenResolution.restrictedSheaf V (K.X q))) (by
    have h := CechOpenResolution.iterateRestriction_differential V (K.X q) 0
    change (Godement.adjunction (ModuleCat R) T).unit.app (K.X q) ≫ _ =
      CechOpenResolution.iterateRestriction V (K.X q) 0 ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).map
          ((Godement.adjunction (ModuleCat R) (TopCat.of V)).unit.app
            (CechOpenResolution.restrictedSheaf V (K.X q))) at h
    simpa only [Godement.adjunction_unit,
      CechOpenResolution.iterateRestriction_zero] using h) a

def restrictionUnitComplex (V : Opens T) (K : RSheafComplex R T) :
    K ⟶ (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).obj
      (restrictComplex V K) where
  f q := CechOpenResolution.restrictionUnit V (K.X q)
  comm' q p _ := (CechOpenResolution.restrictionUnit_naturality V (K.d q p)).symm

namespace CechAdditiveComparison

private theorem augment_pullback (U : FinOpenCover T I) (V : Opens T)
    {M : RSheaf R T} {N : RSheaf R (TopCat.of V)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.inclusion V)).obj N) :
    (rSections R T).map f ≫ (Godement.pushforwardSectionsIso
      (CechOpenResolution.inclusion V) N).hom ≫ OrderedSections.augment (U.restrict V) N =
        OrderedSections.augment U M ≫ orderedPullback U V f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext J
  have hs : (rSections R T).map f ≫ (Godement.pushforwardSectionsIso
      (CechOpenResolution.inclusion V) N).hom ≫
        N.obj.map (homOfLE (le_top : inter (U.restrict V) J ≤ ⊤)).op =
      M.obj.map (homOfLE (le_top : inter U J ≤ ⊤)).op ≫ sectionPullback U V f J.val := by
    change f.hom.app (op ⊤) ≫ N.obj.map _ ≫ N.obj.map _ =
      M.obj.map _ ≫ f.hom.app (op (inter U J)) ≫ N.obj.map _
    rw [← Category.assoc (M.obj.map _), f.hom.naturality, Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs z

end CechAdditiveComparison

theorem godementRestriction_restrict (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      godementRestriction (U.restrict V) (restrictComplex V K) =
        godementRestriction U K ≫ cechGodementRestrict U V K := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n h ≫ _ ≫ _ = rgInject K r q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  change ((godementBicomplex K).ιTotal _ r q n h ≫
    (HomologicalComplex₂.total.map _ _).f n) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map]
  change (((Godement.godementBicomplexPullback
    (CechOpenResolution.inclusion V) (restrictionUnitComplex V K)).f r).f q ≫
      rgInject (restrictComplex V K) r q n h) ≫ _ = _
  rw [Category.assoc, rgInject_restriction, rgInject_restriction,
    Category.assoc, tripleInject_restrict]
  rw [Godement.godementBicomplexPullback_f_f]
  change ((rSections R T).map
    (CechOpenResolution.iterateRestriction V (K.X q) (r + 1)) ≫ _) ≫ _ = _
  simp only [← Category.assoc]
  congr 1
  exact CechAdditiveComparison.augment_pullback U V
    (CechOpenResolution.iterateRestriction V (K.X q) (r + 1))

theorem cechComparison_restrict (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) (hK : AcyclicOn U K)
    (hV : AcyclicOn (U.restrict V) (restrictComplex V K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) n ≫
      (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom =
        (cechComparison U K hK n).hom ≫ ModuleCat.ofHom
          (hyperHPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n) := by
  apply (cancel_mono (HomologicalComplex.homologyMap
    (godementRestriction (U.restrict V) (restrictComplex V K)) n)).mp
  simp only [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (godementRestriction_restrict U V K)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (cechUnit_restrict U V K)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  change _ = HomologicalComplex.homologyMap (cechUnit U K) n ≫
    inv (HomologicalComplex.homologyMap (godementRestriction U K) n) ≫
      HomologicalComplex.homologyMap
        (Godement.rGammaPullback (CechOpenResolution.inclusion V)
          (restrictionUnitComplex V K)) n ≫ _
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

end Projective.GeometricCohomology
