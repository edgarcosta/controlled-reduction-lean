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

abbrev restrictComplexMap (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    restrictComplex V K ⟶ restrictComplex V L :=
  ((CechAdditiveComparison.restrictionFunctor V).mapHomologicalComplex (ComplexShape.up Nat)).map f

theorem restrictionUnitComplex_naturality (V : Opens T) {K L : RSheafComplex R T}
    (f : K ⟶ L) :
    f ≫ restrictionUnitComplex V L = restrictionUnitComplex V K ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).map
        (restrictComplexMap V f) := by
  ext q : 1
  exact CechOpenResolution.restrictionUnit_naturality V (f.f q)

theorem cechRestrict_naturality (U : FinOpenCover T I) (V : Opens T)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap U f ≫ cechRestrict U V L =
      cechRestrict U V K ≫ cechMap (U.restrict V) (restrictComplexMap V f) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_map, cechInject_restrict]
  simp only [Category.assoc]
  rw [cechInject_restrict, cechInject_map]
  simp only [← Category.assoc]
  congr 1
  exact CechAdditiveComparison.orderedPullback_naturality U V _ _ (f.f q)
    (V.sheafRestrict.map (f.f q)) (CechOpenResolution.restrictionUnit_naturality V (f.f q)) a

theorem cechGodementRestrict_naturality (U : FinOpenCover T I) (V : Opens T)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodementMap U f ≫ cechGodementRestrict U V L =
      cechGodementRestrict U V K ≫ cechGodementMap (U.restrict V) (restrictComplexMap V f) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n (by omega) ≫ _ ≫ _ =
    tripleInject U K a r q n (by omega) ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [tripleInject_map, tripleInject_restrict]
  simp only [Category.assoc]
  rw [tripleInject_restrict, tripleInject_map]
  simp only [← Category.assoc]
  congr 1
  exact CechAdditiveComparison.orderedPullback_naturality U V _ _ _ _
    (CechOpenResolution.iterateRestriction_naturality V (f.f q) (r + 1)) a
namespace CechAdditiveComparison

variable {J : Type} [Fintype J] [LinearOrder J]

/-- Relabelling retains increasing finite subsets and their cardinality. -/
def indexReindex (e : I ≃o J) (a : Nat) :
    FiniteOrderedCech.Index I a ≃ FiniteOrderedCech.Index J a where
  toFun s := ⟨⟨s.val.val.map e.toEquiv.toEmbedding, by simpa using s.val.property⟩,
    by simpa using s.property⟩
  invFun s := ⟨⟨s.val.val.map e.symm.toEquiv.toEmbedding, by simpa using s.val.property⟩,
    by simpa using s.property⟩
  left_inv s := by ext; simp
  right_inv s := by ext; simp

omit [Fintype I] [Fintype J] in
theorem indexReindex_face (e : I ≃o J) (a : Nat)
    (s : FiniteOrderedCech.Index I (a + 1)) (i : s.val.val) :
    indexReindex e a (s.face i) = (indexReindex e (a + 1) s).face
      ⟨e i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.map_erase e.toEquiv.toEmbedding _ _

omit [Fintype I] [Fintype J] in
theorem reindex_sign (e : I ≃o J) (s : Finset I) (i : I) :
    FiniteOrderedCech.sign R (s.map e.toEquiv.toEmbedding) (e i) =
      FiniteOrderedCech.sign R s i := by
  simp [FiniteOrderedCech.sign, Finset.filter_map]

theorem inter_reindex (U : FinOpenCover T I) (e : I ≃o J) (a : Nat)
    (s : FiniteOrderedCech.Index I a) :
    inter (U.reindex e) (indexReindex e a s) = inter U s := by
  simp [inter, indexReindex, FinOpenCover.reindex, Finset.inf_map, Function.comp_def]

private theorem reindex_inter (U : FinOpenCover T I) (e : I ≃o J) (a : Nat)
    (s : FiniteOrderedCech.Index J a) :
    inter (U.reindex e) s = inter U ((indexReindex e a).symm s) := by
  simpa using inter_reindex U e a ((indexReindex e a).symm s)

private def reindexTermIso (U : FinOpenCover T I) (e : I ≃o J)
    (M : RSheaf R T) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ≅ ModuleCat.of R (coverTerm (U.reindex e) M a) :=
  (LinearEquiv.piCongrLeft' R (fun s : FiniteOrderedCech.Index I a =>
    sections M (inter U s)) (indexReindex e a) |>.trans
      (LinearEquiv.piCongrRight fun s =>
        (M.obj.mapIso (eqToIso (reindex_inter U e a s)).op).toLinearEquiv)).toModuleIso

private def reindexTerm (U : FinOpenCover T I) (e : I ≃o J)
    (M : RSheaf R T) (a : Nat) := (reindexTermIso U e M a).hom

private theorem reindexTerm_apply (U : FinOpenCover T I) (e : I ≃o J)
    (M : RSheaf R T) (a : Nat) (z : coverTerm U M a) (s : FiniteOrderedCech.Index I a) :
    reindexTerm U e M a z (indexReindex e a s) =
      M.obj.map (eqToHom (inter_reindex U e a s)).op (z s) := by
  have aux (s t : FiniteOrderedCech.Index I a) (h : t = s)
      (A : Opens T) (ht : A = inter U t) (hs : A = inter U s) :
      M.obj.map (eqToHom ht).op (z t) = M.obj.map (eqToHom hs).op (z s) := by
    subst t
    rfl
  exact aux s _ ((indexReindex e a).symm_apply_apply s) _
    (reindex_inter U e a ((indexReindex e a) s)) (inter_reindex U e a s)

private def indexPoints (e : I ≃o J) (a : Nat) (s : FiniteOrderedCech.Index I a) :
    s.val.val ≃ (indexReindex e a s).val.val where
  toFun i := ⟨e i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
  invFun i := ⟨e.symm i, by
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp i.property
    rw [← he]
    change e.symm (e x) ∈ s.val.val
    simpa using hx⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

private theorem reindexTerm_delta (U : FinOpenCover T I) (e : I ≃o J)
    (M : RSheaf R T) (a : Nat) :
    reindexTerm U e M a ≫ OrderedSections.delta (U.reindex e) M a =
      OrderedSections.delta U M a ≫ reindexTerm U e M (a + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex e (a + 1)).surjective s
  change (OrderedSections.delta (U.reindex e) M a) (reindexTerm U e M a z) _ =
    reindexTerm U e M (a + 1) (OrderedSections.delta U M a z) _
  rw [reindexTerm_apply]
  change (∑ i : (indexReindex e (a + 1) s).val.val,
      FiniteOrderedCech.sign R _ i.val • OrderedSections.restrict (U.reindex e) M _
        (reindexTerm U e M a z ((indexReindex e (a + 1) s).face i))) =
    M.obj.map (eqToHom (inter_reindex U e (a + 1) s)).op
      (∑ i : s.val.val, FiniteOrderedCech.sign R _ i.val •
        OrderedSections.restrict U M _ (z (s.face i)))
  simp only [map_sum, map_smul]
  rw [← (indexPoints e (a + 1) s).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change FiniteOrderedCech.sign R (s.val.val.map e.toEquiv.toEmbedding) (e i) • _ = _
  rw [reindex_sign]
  congr 1
  have aux (t : FiniteOrderedCech.Index J a)
      (ht : t = indexReindex e a (s.face i))
      (hsub : t.val.val ⊆ (indexReindex e (a + 1) s).val.val) :
      OrderedSections.restrict (U.reindex e) M hsub (reindexTerm U e M a z t) =
        M.obj.map (eqToHom (inter_reindex U e (a + 1) s)).op
          (OrderedSections.restrict U M (s.face_subset i) (z (s.face i))) := by
    subst t
    rw [reindexTerm_apply]
    change (M.obj.map _ ≫ M.obj.map _) (z (s.face i)) =
      (M.obj.map _ ≫ M.obj.map _) (z (s.face i))
    rw [← M.obj.map_comp, ← M.obj.map_comp]
    rfl
  exact aux _ (indexReindex_face e a s i).symm _

private theorem reindexTerm_naturality (U : FinOpenCover T I) (e : I ≃o J)
    {M N : RSheaf R T} (f : M ⟶ N) (a : Nat) :
    OrderedSections.map U f a ≫ reindexTerm U e N a =
      reindexTerm U e M a ≫ OrderedSections.map (U.reindex e) f a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex e a).surjective s
  change reindexTerm U e N a (OrderedSections.map U f a z) _ =
    f.hom.app _ (reindexTerm U e M a z _)
  rw [reindexTerm_apply, reindexTerm_apply]
  exact ConcreteCategory.congr_hom
    (f.hom.naturality (eqToHom (inter_reindex U e a s)).op).symm (z s)

private def orderedReindex (U : FinOpenCover T I) (e : I ≃o J) :
    OrderedSections.complexFunctor (R := R) U ⟶ OrderedSections.complexFunctor (U.reindex e) where
  app M := CochainComplex.ofHom (reindexTerm U e M) (by
    intro a
    dsimp only [OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
    erw [CochainComplex.of_d, CochainComplex.of_d]
    exact reindexTerm_delta U e M a)
  naturality M N f := by
    ext a : 1
    change OrderedSections.map U f a ≫ reindexTerm U e N a = _
    exact reindexTerm_naturality U e f a

private def orderedReindexIso (U : FinOpenCover T I) (e : I ≃o J) :
    OrderedSections.complexFunctor (R := R) U ≅ OrderedSections.complexFunctor (U.reindex e) := by
  have (M : RSheaf R T) (a : Nat) : IsIso (((orderedReindex U e).app M).f a) :=
    inferInstanceAs (IsIso (reindexTermIso U e M a).hom)
  have (M : RSheaf R T) : IsIso ((orderedReindex U e).app M) :=
    HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (orderedReindex (R := R) U e) := NatIso.isIso_of_isIso_app _
  exact asIso (orderedReindex U e)

private def resolvedReindexIso (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) (a : Nat) :
    resolvedColumn U K a ≅ resolvedColumn (U.reindex e) K a :=
  (HomologicalComplex₂.flipFunctor _ _ _).mapIso
    ((NatIso.mapHomologicalComplex
      (Functor.isoWhiskerLeft (Godement.MonadResolution.complexFunctor
        (Godement.stalkMonad (ModuleCat R) T))
          (NatIso.mapHomologicalComplex
            (NatIso.ofComponents (fun M => reindexTermIso U e M a)
              (fun f => reindexTerm_naturality U e f a)) (ComplexShape.up Nat)))
      (ComplexShape.up Nat)).app K)

private def tripleReindex (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) : tripleBicomplex U K ⟶ tripleBicomplex (U.reindex e) K :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedReindexIso U e K a).hom (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact reindexTerm_delta U e ((Godement.resolution (K.X q)).X r) a)

private def tripleReindexIso (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) : tripleBicomplex U K ≅ tripleBicomplex (U.reindex e) K := by
  have (a : Nat) : IsIso ((tripleReindex U e K).f a) :=
    inferInstanceAs (IsIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map
      (resolvedReindexIso U e K a).hom))
  have : IsIso (tripleReindex U e K) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (tripleReindex U e K)

end CechAdditiveComparison

variable {J : Type} [Fintype J] [LinearOrder J]

def cechReindexIso (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    cech U K ≅ cech (U.reindex e) K :=
  (HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).mapIso
    ((HomologicalComplex₂.flipFunctor _ _ _).mapIso
      ((NatIso.mapHomologicalComplex (CechAdditiveComparison.orderedReindexIso U e)
        (ComplexShape.up Nat)).app K))

def cechGodementReindexIso (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    cechGodement U K ≅ cechGodement (U.reindex e) K :=
  (HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).mapIso
    (CechAdditiveComparison.tripleReindexIso U e K)

theorem cechInject_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cechReindexIso U e K).hom.f n =
      CechAdditiveComparison.reindexTerm U e (K.X q) a ≫
        cechInject (U.reindex e) K a q n h := by
  unfold cechInject cechReindexIso
  simp only [Functor.mapIso_hom]
  change _ ≫ (HomologicalComplex₂.total.map _ _).f n = _
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem tripleInject_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodementReindexIso U e K).hom.f n =
      CechAdditiveComparison.reindexTerm U e ((Godement.resolution (K.X q)).X r) a ≫
        tripleInject (U.reindex e) K a r q n h := by
  unfold tripleInject cechGodementReindexIso
  simp only [Functor.mapIso_hom]
  change (resolvedColumn U K a).ιTotal (ComplexShape.up Nat) r q (r + q) rfl ≫
    (tripleBicomplex U K).ιTotal (ComplexShape.up Nat) a (r + q) n h ≫
      (HomologicalComplex₂.total.map (CechAdditiveComparison.tripleReindex U e K)
        (ComplexShape.up Nat)).f n = _
  rw [HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map
    (CechAdditiveComparison.resolvedReindexIso U e K a).hom _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

theorem acyclicOn_reindex_iff (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) : AcyclicOn (U.reindex e) K ↔ AcyclicOn U K := by
  constructor
  · intro h q a s n hn
    exact Eq.mp (congrArg (fun A : Opens T => Subsingleton
      (SheafH (R := R) (T := TopCat.of A)
        ((A.sheafRestrict (C := ModuleCat R)).obj (K.X q)) n))
      (CechAdditiveComparison.inter_reindex U e a s))
        (h q a (CechAdditiveComparison.indexReindex e a s) n hn)
  · intro h q a s n hn
    obtain ⟨s, rfl⟩ := (CechAdditiveComparison.indexReindex e a).surjective s
    exact Eq.mpr (congrArg (fun A : Opens T => Subsingleton
      (SheafH (R := R) (T := TopCat.of A)
        ((A.sheafRestrict (C := ModuleCat R)).obj (K.X q)) n))
      (CechAdditiveComparison.inter_reindex U e a s)) (h q a s n hn)

theorem cechUnit_reindex (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ cechUnit (U.reindex e) K =
      cechUnit U K ≫ (cechGodementReindexIso U e K).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_reindex, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, tripleInject_reindex]
  simp only [← Category.assoc]
  congr 1
  exact (CechAdditiveComparison.reindexTerm_naturality U e ((Godement.unit T).app (K.X q)) a).symm

namespace CechAdditiveComparison

private theorem augment_reindex (U : FinOpenCover T I) (e : I ≃o J) (M : RSheaf R T) :
    OrderedSections.augment U M ≫ reindexTerm U e M 0 =
      OrderedSections.augment (U.reindex e) M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex e 0).surjective s
  change reindexTerm U e M 0 (OrderedSections.augment U M z) _ = _
  rw [reindexTerm_apply]
  change (M.obj.map _ ≫ M.obj.map _) z = M.obj.map _ z
  rw [← M.obj.map_comp]
  rfl

end CechAdditiveComparison

theorem godementRestriction_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) :
    godementRestriction U K ≫ (cechGodementReindexIso U e K).hom =
      godementRestriction (U.reindex e) K := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q h
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n h ≫ _ ≫ _ = rgInject K r q n h ≫ _
  rw [← Category.assoc, rgInject_restriction, Category.assoc, tripleInject_reindex]
  unfold restrictionComponent
  rw [← Category.assoc, CechAdditiveComparison.augment_reindex]
  exact (rgInject_restriction (U.reindex e) K r q n h).symm

theorem cechComparison_reindex (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) (hK : AcyclicOn U K) (n : Nat) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom n ≫
      (cechComparison (U.reindex e) K ((acyclicOn_reindex_iff U e K).2 hK) n).hom =
        (cechComparison U K hK n).hom := by
  apply (cancel_mono (HomologicalComplex.homologyMap
    (godementRestriction (U.reindex e) K) n)).mp
  simp only [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (godementRestriction_reindex U e K)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k n) (cechUnit_reindex U e K)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [← hG, IsIso.inv_hom_id_assoc]
  exact hC

theorem FinOpenCover.reindex_refl (U : FinOpenCover T I) :
    U.reindex (OrderIso.refl I) = U := rfl

theorem FinOpenCover.reindex_trans {L : Type} [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) :
    (U.reindex e).reindex f = U.reindex (e.trans f) := rfl

namespace CechAdditiveComparison

omit [Fintype I] [Fintype J] in
theorem indexReindex_refl (a : Nat) :
    indexReindex (OrderIso.refl I) a = Equiv.refl _ := by
  ext s : 1
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.map_refl

omit [Fintype I] [Fintype J] in
theorem indexReindex_trans {L : Type} [LinearOrder L]
    (e : I ≃o J) (f : J ≃o L) (a : Nat) :
    (indexReindex e a).trans (indexReindex f a) = indexReindex (e.trans f) a := by
  ext s : 1
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.map_map _ _ _

private theorem reindexTerm_refl (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat) :
    reindexTerm U (OrderIso.refl I) M a = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have aux (t : FiniteOrderedCech.Index I a) (he : t = s)
      (hA : inter U t = inter U s)
      (hh : reindexTerm U (OrderIso.refl I) M a z t =
        M.obj.map (eqToHom hA).op (z s)) :
      reindexTerm U (OrderIso.refl I) M a z s = z s := by
    subst t
    change _ = (M.obj.map (𝟙 _)) (z s) at hh
    simpa only [CategoryTheory.Functor.map_id, ModuleCat.id_apply] using hh
  exact aux _ (congrArg (fun E : FiniteOrderedCech.Index I a ≃ _ => E s)
    (indexReindex_refl a)) _ (reindexTerm_apply U (OrderIso.refl I) M a z s)

private theorem reindexTerm_trans {L : Type} [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) (M : RSheaf R T) (a : Nat) :
    reindexTerm U e M a ≫ reindexTerm (U.reindex e) f M a =
      reindexTerm U (e.trans f) M a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex (e.trans f) a).surjective s
  have he : indexReindex (e.trans f) a s = indexReindex f a (indexReindex e a s) :=
    congrArg (fun E : FiniteOrderedCech.Index I a ≃ FiniteOrderedCech.Index L a => E s)
      (indexReindex_trans e f a).symm
  change reindexTerm (U.reindex e) f M a (reindexTerm U e M a z) _ =
    reindexTerm U (e.trans f) M a z _
  rw [reindexTerm_apply]
  have aux (t : FiniteOrderedCech.Index L a)
      (ht : t = indexReindex f a (indexReindex e a s))
      (hA : inter (U.reindex (e.trans f)) t = inter U s) :
      reindexTerm (U.reindex e) f M a (reindexTerm U e M a z) t =
        M.obj.map (eqToHom hA).op (z s) := by
    subst t
    rw [reindexTerm_apply, reindexTerm_apply]
    change (M.obj.map _ ≫ M.obj.map _) (z s) = M.obj.map _ (z s)
    rw [← M.obj.map_comp]
    rfl
  exact aux _ he _

end CechAdditiveComparison

theorem cechReindex_refl (U : FinOpenCover T I) (K : RSheafComplex R T) :
    (cechReindexIso U (OrderIso.refl I) K).hom = 𝟙 _ := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  change cechInject U K a q n h ≫ _ = cechInject U K a q n h ≫ 𝟙 _
  rw [cechInject_reindex, CechAdditiveComparison.reindexTerm_refl,
    Category.id_comp, Category.comp_id]
  rfl

theorem cechReindex_trans {L : Type} [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ (cechReindexIso (U.reindex e) f K).hom =
      (cechReindexIso U (e.trans f) K).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _
  rw [← Category.assoc, cechInject_reindex, Category.assoc, cechInject_reindex,
    cechInject_reindex, ← Category.assoc, CechAdditiveComparison.reindexTerm_trans]
  rfl

theorem cechGodementReindex_refl (U : FinOpenCover T I) (K : RSheafComplex R T) :
    (cechGodementReindexIso U (OrderIso.refl I) K).hom = 𝟙 _ := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  change tripleInject U K a r q n ha ≫ _ = tripleInject U K a r q n ha ≫ 𝟙 _
  rw [tripleInject_reindex, CechAdditiveComparison.reindexTerm_refl,
    Category.id_comp, Category.comp_id]
  rfl

theorem cechGodementReindex_trans {L : Type} [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) (K : RSheafComplex R T) :
    (cechGodementReindexIso U e K).hom ≫ (cechGodementReindexIso (U.reindex e) f K).hom =
      (cechGodementReindexIso U (e.trans f) K).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _
  rw [← Category.assoc, tripleInject_reindex, Category.assoc, tripleInject_reindex,
    tripleInject_reindex, ← Category.assoc, CechAdditiveComparison.reindexTerm_trans]
  rfl

theorem cechReindex_naturality (U : FinOpenCover T I) (e : I ≃o J)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap U f ≫ (cechReindexIso U e L).hom =
      (cechReindexIso U e K).hom ≫ cechMap (U.reindex e) f := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q h
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n h ≫ _ ≫ _ = cechInject U K a q n h ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_map, cechInject_reindex]
  simp only [Category.assoc]
  rw [cechInject_reindex, cechInject_map]
  simp only [← Category.assoc]
  rw [CechAdditiveComparison.reindexTerm_naturality]

theorem cechGodementReindex_naturality (U : FinOpenCover T I) (e : I ≃o J)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodementMap U f ≫ (cechGodementReindexIso U e L).hom =
      (cechGodementReindexIso U e K).hom ≫ cechGodementMap (U.reindex e) f := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [tripleInject_map, tripleInject_reindex]
  simp only [Category.assoc]
  rw [tripleInject_reindex, tripleInject_map]
  simp only [← Category.assoc]
  erw [CechAdditiveComparison.reindexTerm_naturality]
  rfl

theorem rGammaRestrict_naturality (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    (RGammaFunctor R T).map f ≫
      Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V L) =
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      (RGammaFunctor R (TopCat.of V)).map (restrictComplexMap V f) := by
  rw [← Godement.rGammaPullback_precomp, restrictionUnitComplex_naturality,
    Godement.rGammaPullback_postcomp]

theorem hyperHRestrict_naturality (V : Opens T) {K L : RSheafComplex R T}
    (f : K ⟶ L) (n : Nat) :
    HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n ≫
      ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion V)
        (restrictionUnitComplex V L) n) =
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V K) n) ≫
        HomologicalComplex.homologyMap
          ((RGammaFunctor R (TopCat.of V)).map (restrictComplexMap V f)) n := by
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun k => HomologicalComplex.homologyMap k n)
      (rGammaRestrict_naturality V f)).trans (HomologicalComplex.homologyMap_comp _ _ n))

namespace CechAdditiveComparison

private def pullbackCover {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T) :
    FinOpenCover S I where
  opens i := (Opens.map g).obj (U.opens i)
  covers := by
    ext x
    have hx : g x ∈ iSup U.opens := by rw [U.covers]; trivial
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨i, hi⟩

private theorem pullback_inf {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    (s : Finset I) :
    s.inf (pullbackCover U g).opens = (Opens.map g).obj (s.inf U.opens) :=
  (map_finset_inf g.frameHom s U.opens).symm

private def pullbackTerm {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ⟶ ModuleCat.of R (coverTerm (pullbackCover U g) N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R (OrderedSections.coefficients U M)
    (OrderedSections.coefficients (pullbackCover U g) N)
      (fun s => (f.hom.app (op (s.val.inf U.opens)) ≫
        N.obj.map (eqToHom (pullback_inf U g s.val)).op).hom) a)

private theorem pullbackTerm_delta {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    pullbackTerm U g f a ≫ OrderedSections.delta (pullbackCover U g) N a =
      OrderedSections.delta U M a ≫ pullbackTerm U g f (a + 1) := by
  apply ModuleCat.hom_ext
  apply FiniteOrderedCech.delta_map
  intro s t h z
  have hs : ModuleCat.ofHom (OrderedSections.restrict U M h) ≫
      (f.hom.app (op (t.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g t.val)).op) =
    (f.hom.app (op (s.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val)).op) ≫
      ModuleCat.ofHom (OrderedSections.restrict (pullbackCover U g) N h) := by
    change M.obj.map _ ≫ (f.hom.app _ ≫ N.obj.map _) =
      (f.hom.app _ ≫ N.obj.map _) ≫ N.obj.map _
    rw [← Category.assoc, f.hom.naturality]
    simp only [Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs.symm z

private theorem pullbackTerm_naturality {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (a : Nat) :
    OrderedSections.map U b a ≫ pullbackTerm U g f' a =
      pullbackTerm U g f a ≫ OrderedSections.map (pullbackCover U g) c a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs := congrArg (fun k => k.hom.app (op (inter U s))) h
  change b.hom.app _ ≫ f'.hom.app _ = f.hom.app _ ≫ c.hom.app _ at hs
  change (b.hom.app _ ≫ f'.hom.app _ ≫ N'.obj.map _) (z s) =
    (f.hom.app _ ≫ N.obj.map _ ≫ c.hom.app _) (z s)
  rw [← Category.assoc]
  erw [hs]
  simp only [Category.assoc]
  erw [← c.hom.naturality]
  rfl

private def cechBicomplexPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechBicomplex U K ⟶ cechBicomplex (pullbackCover U g) L :=
  HomologicalComplex₂.homMk
    (fun ⟨a, q⟩ => pullbackTerm U g (alpha.f q) a)
    (by
      rintro a b q rfl
      dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact pullbackTerm_delta U g (alpha.f q) a)
    (by
      rintro a q p h
      exact (pullbackTerm_naturality U g _ _ _ _ (alpha.comm q p).symm a).symm)

private def cechPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cech U K ⟶ cech (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (cechBicomplexPullback U g alpha) (ComplexShape.up Nat)

end CechAdditiveComparison

namespace CechAdditiveComparison

private def iteratePullback {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :=
  (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map f ≫
    (Godement.godementPushforwardIterate g n).app N

private theorem iteratePullback_naturality {S : TopCat.{0}} (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (n : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map b ≫
      iteratePullback g f' n = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) S) n).map c) := by
  unfold iteratePullback
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

private theorem iteratePullback_differential {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :
    (Godement.MonadResolution.differential (Godement.stalkMonad (ModuleCat R) T) n).app M ≫
      iteratePullback g f (n + 1) = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.differential
            (Godement.stalkMonad (ModuleCat R) S) n).app N) := by
  unfold iteratePullback
  rw [← Category.assoc, ← (Godement.MonadResolution.differential
    (Godement.stalkMonad (ModuleCat R) T) n).naturality f, Category.assoc,
    Godement.godementPushforwardIterate_differential, ← Category.assoc]

private def resolvedPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (a : Nat) :
    resolvedColumn U K a ⟶ resolvedColumn (pullbackCover U g) L a :=
  HomologicalComplex₂.homMk
    (fun ⟨r, q⟩ => pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a)
    (by
      rintro r s q rfl
      dsimp only [resolvedColumn, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        Functor.comp_obj, Godement.MonadResolution.complexFunctor, Godement.MonadResolution.complex]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_differential g (alpha.f q) (r + 1)) a).symm)
    (by
      intro r q p h
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_naturality g _ _ _ _ (alpha.comm q p).symm (r + 1)) a).symm)

private def triplePullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    tripleBicomplex U K ⟶ tripleBicomplex (pullbackCover U g) L :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedPullback U g alpha a) (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact pullbackTerm_delta U g (iteratePullback g (alpha.f q) (r + 1)) a)

private def tripleTotalPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechGodement U K ⟶ cechGodement (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (triplePullback U g alpha) (ComplexShape.up Nat)

end CechAdditiveComparison

namespace CechAdditiveComparison

private theorem pullbackTerm_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (a : Nat) :
    pullbackTerm U g f a ≫ pullbackTerm (pullbackCover U g) h k a =
      pullbackTerm U (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  change (f.hom.app _ ≫ N.obj.map _ ≫ k.hom.app _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  erw [k.hom.naturality_assoc]
  change (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  rw [← P.obj.map_comp]
  rfl

private theorem iteratePullback_comp {S Z : TopCat.{0}}
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (n : Nat) :
    iteratePullback (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) n =
      iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (iteratePullback h k n) := by
  unfold iteratePullback
  rw [Functor.map_comp, Godement.godementPushforwardIterate_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).map k))]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

private theorem cechPullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a q n : Nat) (hn : a + q = n) :
    cechInject U K a q n hn ≫ (cechPullback U g alpha).f n =
      pullbackTerm U g (alpha.f q) a ≫ cechInject (pullbackCover U g) L a q n hn := by
  unfold cechInject cechPullback
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

private theorem triplePullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a r q n : Nat) (hn : a + (r + q) = n) :
    tripleInject U K a r q n hn ≫ (tripleTotalPullback U g alpha).f n =
      pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a ≫
        tripleInject (pullbackCover U g) L a r q n hn := by
  unfold tripleInject tripleTotalPullback
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map (resolvedPullback U g alpha a) _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

private theorem cechPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    cechPullback U g alpha ≫ cechPullback (pullbackCover U g) h beta =
      cechPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _
  rw [← Category.assoc, cechPullback_inject, Category.assoc, cechPullback_inject,
    cechPullback_inject, ← Category.assoc, pullbackTerm_comp]
  rfl

private theorem tripleTotalPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    tripleTotalPullback U g alpha ≫ tripleTotalPullback (pullbackCover U g) h beta =
      tripleTotalPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _
  rw [← Category.assoc, triplePullback_inject, Category.assoc, triplePullback_inject,
    triplePullback_inject, ← Category.assoc, pullbackTerm_comp, ← iteratePullback_comp]
  rfl

end CechAdditiveComparison

namespace CechAdditiveComparison

private theorem nestedUnit_naturality (V W : Opens T) (h : W ≤ V)
    {M N : RSheaf R T} (f : M ⟶ N) :
    (V.sheafRestrict (C := ModuleCat R)).map f ≫
      CechOpenResolution.nestedRestrictionUnit V W h N =
    CechOpenResolution.nestedRestrictionUnit V W h M ≫
      (TopCat.Sheaf.pushforward (ModuleCat R)
        (CechOpenResolution.nestedInclusion V W h)).map
          ((W.sheafRestrict (C := ModuleCat R)).map f) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change f.hom.app _ ≫ N.obj.map _ = M.obj.map _ ≫ f.hom.app _
  exact (f.hom.naturality _).symm

end CechAdditiveComparison

def nestedRestrictionUnitComplex (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    restrictComplex V K ⟶
      (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion V W h)).obj
        (restrictComplex W K) where
  f q := CechOpenResolution.nestedRestrictionUnit V W h (K.X q)
  comm' q p _ := (CechAdditiveComparison.nestedUnit_naturality V W h (K.d q p)).symm

def cechNestedRestrict (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cech (U.restrict V) (restrictComplex V K) ⟶ cech (U.restrict W) (restrictComplex W K) :=
  CechAdditiveComparison.cechPullback (U.restrict V)
    (CechOpenResolution.nestedInclusion V W h) (nestedRestrictionUnitComplex V W h K)

def cechGodementNestedRestrict (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodement (U.restrict V) (restrictComplex V K) ⟶
      cechGodement (U.restrict W) (restrictComplex W K) :=
  CechAdditiveComparison.tripleTotalPullback (U.restrict V)
    (CechOpenResolution.nestedInclusion V W h) (nestedRestrictionUnitComplex V W h K)

theorem restrictionUnitComplex_comp (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    restrictionUnitComplex V K ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).map
        (nestedRestrictionUnitComplex V W h K) = restrictionUnitComplex W K := by
  ext q : 1
  exact (CechOpenResolution.restrictionUnit_comp V W h (K.X q)).symm

namespace CechAdditiveComparison

private theorem cechRestrict_eq (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechRestrict U V K = cechPullback U (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V K) := by
  rfl

private theorem cechGodementRestrict_eq (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) :
    cechGodementRestrict U V K = tripleTotalPullback U (CechOpenResolution.inclusion V)
      (restrictionUnitComplex V K) := by
  rfl

end CechAdditiveComparison

theorem cechRestrict_comp (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechRestrict U V K ≫ cechNestedRestrict U V W h K = cechRestrict U W K := by
  rw [CechAdditiveComparison.cechRestrict_eq, CechAdditiveComparison.cechRestrict_eq]
  unfold cechNestedRestrict
  erw [CechAdditiveComparison.cechPullback_comp]
  exact congrArg (fun alpha : K ⟶
    (rSheafComplexPushforward R (CechOpenResolution.inclusion W)).obj (restrictComplex W K) =>
      CechAdditiveComparison.cechPullback U (CechOpenResolution.inclusion W) alpha)
        (restrictionUnitComplex_comp V W h K)

theorem cechGodementRestrict_comp (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodementRestrict U V K ≫ cechGodementNestedRestrict U V W h K =
      cechGodementRestrict U W K := by
  rw [CechAdditiveComparison.cechGodementRestrict_eq,
    CechAdditiveComparison.cechGodementRestrict_eq]
  unfold cechGodementNestedRestrict
  erw [CechAdditiveComparison.tripleTotalPullback_comp]
  exact congrArg (fun alpha : K ⟶
    (rSheafComplexPushforward R (CechOpenResolution.inclusion W)).obj (restrictComplex W K) =>
      CechAdditiveComparison.tripleTotalPullback U (CechOpenResolution.inclusion W) alpha)
        (restrictionUnitComplex_comp V W h K)

namespace CechAdditiveComparison

private theorem pullbackTerm_id (U : FinOpenCover T I) (M : RSheaf R T) (a : Nat) :
    pullbackTerm U (𝟙 T) (𝟙 M) a = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  change (𝟙 (sections M (inter U s)) ≫ M.obj.map (𝟙 _)) (z s) = z s
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, ModuleCat.id_apply]

private theorem cechPullback_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechPullback U (𝟙 T) (𝟙 K) = 𝟙 _ := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  change cechInject U K a q n hn ≫ _ = cechInject U K a q n hn ≫ 𝟙 _
  rw [cechPullback_inject]
  simp only [HomologicalComplex.id_f]
  rw [pullbackTerm_id, Category.id_comp, Category.comp_id]
  rfl

private theorem tripleTotalPullback_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    tripleTotalPullback U (𝟙 T) (𝟙 K) = 𝟙 _ := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  change tripleInject U K a r q n ha ≫ _ = tripleInject U K a r q n ha ≫ 𝟙 _
  rw [triplePullback_inject]
  unfold iteratePullback
  simp only [HomologicalComplex.id_f]
  rw [CategoryTheory.Functor.map_id, Godement.godementPushforwardIterate_id, Category.id_comp]
  erw [pullbackTerm_id]
  rw [Category.id_comp, Category.comp_id]
  rfl

end CechAdditiveComparison

theorem nestedRestrictionUnitComplex_id (V : Opens T) (K : RSheafComplex R T) :
    nestedRestrictionUnitComplex V V le_rfl K = 𝟙 (restrictComplex V K) := by
  ext q : 1
  exact CechOpenResolution.nestedRestrictionUnit_self V (K.X q)

theorem cechNestedRestrict_id (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechNestedRestrict U V V le_rfl K = 𝟙 _ := by
  unfold cechNestedRestrict
  rw [nestedRestrictionUnitComplex_id]
  exact CechAdditiveComparison.cechPullback_id (U.restrict V) (restrictComplex V K)

theorem cechGodementNestedRestrict_id (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) : cechGodementNestedRestrict U V V le_rfl K = 𝟙 _ := by
  unfold cechGodementNestedRestrict
  rw [nestedRestrictionUnitComplex_id]
  exact CechAdditiveComparison.tripleTotalPullback_id (U.restrict V) (restrictComplex V K)

namespace CechAdditiveComparison

private theorem cechUnit_pullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechPullback U g alpha ≫ cechUnit (pullbackCover U g) L =
      cechUnit U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechPullback_inject, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, triplePullback_inject]
  simp only [← Category.assoc]
  congr 1
  exact (pullbackTerm_naturality U g _ _ _ _ (by
    have h := iteratePullback_differential g (alpha.f q) 0
    change (Godement.adjunction (ModuleCat R) T).unit.app (K.X q) ≫ _ =
      alpha.f q ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((Godement.adjunction (ModuleCat R) S).unit.app (L.X q)) at h
    simpa only [Godement.adjunction_unit] using h) a).symm

private theorem augment_pullback_generic {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) :
    (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      OrderedSections.augment (pullbackCover U g) N =
        OrderedSections.augment U M ≫ pullbackTerm U g f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs : (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      N.obj.map (homOfLE (le_top : inter (pullbackCover U g) s ≤ ⊤)).op =
    M.obj.map (homOfLE (le_top : inter U s ≤ ⊤)).op ≫
      f.hom.app (op (inter U s)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val.val)).op := by
    change f.hom.app (op ⊤) ≫ N.obj.map _ ≫ N.obj.map _ =
      M.obj.map _ ≫ f.hom.app _ ≫ N.obj.map _
    rw [← Category.assoc (M.obj.map _), f.hom.naturality, Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs z

private theorem godementRestriction_pullback {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    Godement.rGammaPullback g alpha ≫ godementRestriction (pullbackCover U g) L =
      godementRestriction U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hn
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n hn ≫ _ ≫ _ = rgInject K r q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  change ((godementBicomplex K).ιTotal _ r q n hn ≫
    (HomologicalComplex₂.total.map _ _).f n) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map]
  change (((Godement.godementBicomplexPullback g alpha).f r).f q ≫
    rgInject L r q n hn) ≫ _ = _
  rw [Category.assoc, rgInject_restriction, rgInject_restriction,
    Category.assoc, triplePullback_inject]
  rw [Godement.godementBicomplexPullback_f_f]
  simp only [← Category.assoc]
  congr 1
  exact augment_pullback_generic U g (iteratePullback g (alpha.f q) (r + 1))

end CechAdditiveComparison

theorem nestedRestrictionUnitComplex_comp (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    nestedRestrictionUnitComplex V W hWV K ≫
      (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion V W hWV)).map
        (nestedRestrictionUnitComplex W Z hZW K) =
      nestedRestrictionUnitComplex V Z (hZW.trans hWV) K := by
  ext q : 1
  exact (CechOpenResolution.nestedRestrictionUnit_comp V W Z hWV hZW (K.X q)).symm

theorem cechNestedRestrict_comp (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    cechNestedRestrict U V W hWV K ≫ cechNestedRestrict U W Z hZW K =
      cechNestedRestrict U V Z (hZW.trans hWV) K := by
  unfold cechNestedRestrict
  erw [CechAdditiveComparison.cechPullback_comp]
  exact congrArg (fun alpha : restrictComplex V K ⟶
    (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion V Z (hZW.trans hWV))).obj
      (restrictComplex Z K) => CechAdditiveComparison.cechPullback (U.restrict V)
        (CechOpenResolution.nestedInclusion V Z (hZW.trans hWV)) alpha)
          (nestedRestrictionUnitComplex_comp V W Z hWV hZW K)

theorem cechGodementNestedRestrict_comp (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    cechGodementNestedRestrict U V W hWV K ≫ cechGodementNestedRestrict U W Z hZW K =
      cechGodementNestedRestrict U V Z (hZW.trans hWV) K := by
  unfold cechGodementNestedRestrict
  erw [CechAdditiveComparison.tripleTotalPullback_comp]
  exact congrArg (fun alpha : restrictComplex V K ⟶
    (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion V Z (hZW.trans hWV))).obj
      (restrictComplex Z K) => CechAdditiveComparison.tripleTotalPullback (U.restrict V)
        (CechOpenResolution.nestedInclusion V Z (hZW.trans hWV)) alpha)
          (nestedRestrictionUnitComplex_comp V W Z hWV hZW K)

theorem cechUnit_nestedRestrict (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechNestedRestrict U V W h K ≫ cechUnit (U.restrict W) (restrictComplex W K) =
      cechUnit (U.restrict V) (restrictComplex V K) ≫ cechGodementNestedRestrict U V W h K :=
  CechAdditiveComparison.cechUnit_pullback (U.restrict V)
    (CechOpenResolution.nestedInclusion V W h) (nestedRestrictionUnitComplex V W h K)

theorem godementRestriction_nestedRestrict (U : FinOpenCover T I)
    (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) ≫
        godementRestriction (U.restrict W) (restrictComplex W K) =
    godementRestriction (U.restrict V) (restrictComplex V K) ≫
      cechGodementNestedRestrict U V W h K :=
  CechAdditiveComparison.godementRestriction_pullback (U.restrict V)
    (CechOpenResolution.nestedInclusion V W h) (nestedRestrictionUnitComplex V W h K)

namespace CechAdditiveComparison

private theorem pullbackTerm_isIso {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat)
    (h : ∀ s : FiniteOrderedCech.Index I a, IsIso (f.hom.app (op (inter U s)))) :
    IsIso (pullbackTerm U g f a) := by
  let E (s : FiniteOrderedCech.Index I a) :
      sections M (inter U s) ≅ sections N (inter (pullbackCover U g) s) := by
    have := h s
    exact asIso (f.hom.app (op (inter U s))) ≪≫
      N.obj.mapIso (eqToIso (pullback_inf U g s.val.val)).op
  let F := (LinearEquiv.piCongrRight fun s => (E s).toLinearEquiv).toModuleIso
  have he : pullbackTerm U g f a = F.hom := by rfl
  rw [he]
  infer_instance

end CechAdditiveComparison

theorem cechRestrict_top_isIso (U : FinOpenCover T I) (K : RSheafComplex R T) :
    IsIso (cechRestrict U ⊤ K) := by
  have (a q : Nat) : IsIso (((CechAdditiveComparison.cechBicomplexPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)).f a).f q) :=
    CechAdditiveComparison.pullbackTerm_isIso U _ _ a (fun s =>
      CechOpenResolution.restrictionUnit_isIso ⊤ (K.X q) (inter U s) le_top)
  have (a : Nat) : IsIso ((CechAdditiveComparison.cechBicomplexPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)).f a) :=
    HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (CechAdditiveComparison.cechBicomplexPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)) :=
    HomologicalComplex.Hom.isIso_of_components _
  rw [CechAdditiveComparison.cechRestrict_eq]
  unfold CechAdditiveComparison.cechPullback
  change IsIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map _)
  infer_instance

theorem cechGodementRestrict_top_isIso (U : FinOpenCover T I) (K : RSheafComplex R T) :
    IsIso (cechGodementRestrict U ⊤ K) := by
  have (a r q : Nat) : IsIso (((CechAdditiveComparison.resolvedPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K) a).f r).f q) :=
    CechAdditiveComparison.pullbackTerm_isIso U _ _ a (fun s =>
      CechOpenResolution.iterateRestriction_isIso ⊤ (K.X q) (r + 1) (inter U s) le_top)
  have (a r : Nat) : IsIso ((CechAdditiveComparison.resolvedPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K) a).f r) :=
    HomologicalComplex.Hom.isIso_of_components _
  have (a : Nat) : IsIso (CechAdditiveComparison.resolvedPullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K) a) :=
    HomologicalComplex.Hom.isIso_of_components _
  have (a : Nat) : IsIso ((CechAdditiveComparison.triplePullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)).f a) := by
    change IsIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map
      (CechAdditiveComparison.resolvedPullback U _ _ a))
    infer_instance
  have : IsIso (CechAdditiveComparison.triplePullback U
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)) :=
    HomologicalComplex.Hom.isIso_of_components _
  rw [CechAdditiveComparison.cechGodementRestrict_eq]
  unfold CechAdditiveComparison.tripleTotalPullback
  change IsIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map _)
  infer_instance

/-- The top-open transport is the inverse of literal section restriction. -/
def cechRestrictTopIso (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cech U K ≅ cech (U.restrict ⊤) (restrictComplex ⊤ K) := by
  have := cechRestrict_top_isIso U K
  exact asIso (cechRestrict U ⊤ K)

def cechGodementRestrictTopIso (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechGodement U K ≅ cechGodement (U.restrict ⊤) (restrictComplex ⊤ K) := by
  have := cechGodementRestrict_top_isIso U K
  exact asIso (cechGodementRestrict U ⊤ K)

theorem cechRestrict_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechRestrict U ⊤ K ≫ (cechRestrictTopIso U K).inv = 𝟙 _ :=
  (cechRestrictTopIso U K).hom_inv_id

theorem cechGodementRestrict_id (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechGodementRestrict U ⊤ K ≫ (cechGodementRestrictTopIso U K).inv = 𝟙 _ :=
  (cechGodementRestrictTopIso U K).hom_inv_id

namespace CechAdditiveComparison

private theorem reindex_pullbackTerm {J S : Type} [Fintype J] [LinearOrder J]
    [TopologicalSpace S] (U : FinOpenCover T I) (e : I ≃o J) (g : TopCat.of S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R (TopCat.of S)}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    reindexTerm U e M a ≫ pullbackTerm (U.reindex e) g f a =
      pullbackTerm U g f a ≫ reindexTerm (pullbackCover U g) e N a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  obtain ⟨s, rfl⟩ := (indexReindex e a).surjective s
  change (f.hom.app _ ≫ N.obj.map _) (reindexTerm U e M a z _) =
    reindexTerm (pullbackCover U g) e N a (pullbackTerm U g f a z) _
  rw [reindexTerm_apply, reindexTerm_apply]
  change (M.obj.map _ ≫ f.hom.app _ ≫ N.obj.map _) (z s) =
    (f.hom.app _ ≫ N.obj.map _ ≫ N.obj.map _) (z s)
  rw [← Category.assoc]
  erw [f.hom.naturality]
  simp only [Category.assoc]
  change (f.hom.app _ ≫ N.obj.map _ ≫ N.obj.map _) (z s) =
    (f.hom.app _ ≫ N.obj.map _ ≫ N.obj.map _) (z s)
  rw [← N.obj.map_comp, ← N.obj.map_comp]
  rfl

end CechAdditiveComparison

theorem cechReindex_restrict (U : FinOpenCover T I) (e : I ≃o J) (V : Opens T)
    (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ cechRestrict (U.reindex e) V K =
      cechRestrict U V K ≫ (cechReindexIso (U.restrict V) e (restrictComplex V K)).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_reindex, cechInject_restrict]
  simp only [Category.assoc]
  rw [cechInject_restrict, cechInject_reindex]
  simp only [← Category.assoc]
  congr 1
  exact CechAdditiveComparison.reindex_pullbackTerm U e (CechOpenResolution.inclusion V)
    (CechOpenResolution.restrictionUnit V (K.X q)) a

theorem cechGodementReindex_restrict (U : FinOpenCover T I) (e : I ≃o J) (V : Opens T)
    (K : RSheafComplex R T) :
    (cechGodementReindexIso U e K).hom ≫ cechGodementRestrict (U.reindex e) V K =
      cechGodementRestrict U V K ≫
        (cechGodementReindexIso (U.restrict V) e (restrictComplex V K)).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [tripleInject_reindex, tripleInject_restrict]
  simp only [Category.assoc]
  rw [tripleInject_restrict, tripleInject_reindex]
  simp only [← Category.assoc]
  congr 1
  exact CechAdditiveComparison.reindex_pullbackTerm U e (CechOpenResolution.inclusion V)
    (CechOpenResolution.iterateRestriction V (K.X q) (r + 1)) a

theorem rGammaRestrict_comp (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      Godement.rGammaPullback (CechOpenResolution.nestedInclusion V W h)
        (nestedRestrictionUnitComplex V W h K) =
    Godement.rGammaPullback (CechOpenResolution.inclusion W) (restrictionUnitComplex W K) := by
  have hu : restrictionUnitComplex V K ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).map
        (nestedRestrictionUnitComplex V W h K) ≫
      (Godement.pushforwardComplexCompIso R (CechOpenResolution.nestedInclusion V W h)
        (CechOpenResolution.inclusion V)).inv.app (restrictComplex W K) =
      restrictionUnitComplex W K := by
    change restrictionUnitComplex V K ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).map
        (nestedRestrictionUnitComplex V W h K) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact restrictionUnitComplex_comp V W h K
  exact (Godement.rGammaPullback_comp (CechOpenResolution.nestedInclusion V W h)
    (CechOpenResolution.inclusion V) (restrictionUnitComplex V K)
      (nestedRestrictionUnitComplex V W h K)).symm.trans
        (congrArg (fun alpha : K ⟶ (rSheafComplexPushforward R
          (CechOpenResolution.nestedInclusion V W h ≫ CechOpenResolution.inclusion V)).obj
            (restrictComplex W K) => Godement.rGammaPullback
              (CechOpenResolution.nestedInclusion V W h ≫ CechOpenResolution.inclusion V) alpha) hu)

theorem hyperHRestrict_comp (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) (n : Nat) :
    (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) n).comp
        (hyperHPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n) =
      hyperHPullback (CechOpenResolution.inclusion W) (restrictionUnitComplex W K) n := by
  exact congrArg ModuleCat.Hom.hom ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun f => HomologicalComplex.homologyMap f n) (rGammaRestrict_comp V W h K)))

theorem cechComparison_nestedRestrict (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) (hV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechNestedRestrict U V W h K) n ≫
      (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom ≫
      ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
        (nestedRestrictionUnitComplex V W h K) n) := by
  apply (cancel_mono (HomologicalComplex.homologyMap
    (godementRestriction (U.restrict W) (restrictComplex W K)) n)).mp
  simp only [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (godementRestriction_nestedRestrict U V W h K)
  have hC := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (cechUnit_nestedRestrict U V W h K)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  change _ = HomologicalComplex.homologyMap (cechUnit (U.restrict V) (restrictComplex V K)) n ≫
    inv (HomologicalComplex.homologyMap
      (godementRestriction (U.restrict V) (restrictComplex V K)) n) ≫
      HomologicalComplex.homologyMap
        (Godement.rGammaPullback (CechOpenResolution.nestedInclusion V W h)
          (nestedRestrictionUnitComplex V W h K)) n ≫ _
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

namespace CechAdditiveComparison

private def openEmbeddingUnit {S : TopCat.{0}} (g : S ⟶ T)
    (hg : Topology.IsOpenEmbedding g) (M : RSheaf R T) :
    M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((hg.sheafPullback (ModuleCat R)).obj M) where
  hom :=
    { app A := M.obj.map (homOfLE (by rintro x ⟨y, hy, rfl⟩; exact hy)).op
      naturality := by
        intro A B f
        change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← M.obj.map_comp, ← M.obj.map_comp]
        congr 1 }

end CechAdditiveComparison

theorem nestedRestrictionUnit_transport (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    CechOpenResolution.nestedRestrictionUnit V W h M =
      CechAdditiveComparison.openEmbeddingUnit (CechOpenResolution.nestedInclusion V W h)
        (CechOpenResolution.nestedInclusion_isOpenEmbedding V W h)
        ((V.sheafRestrict (C := ModuleCat R)).obj M) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (CechOpenResolution.nestedInclusion V W h)).map
        (CechOpenResolution.restrictedSheafCompIso V W h M).hom := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change M.obj.map _ = M.obj.map _ ≫ M.obj.map _
  rw [← M.obj.map_comp]
  congr 1

namespace CechAdditiveComparison

/-- The nested open and its image carry the same intrinsic site. -/
def openImageIso (V : Opens T) (W : Opens (TopCat.of V)) :
    TopCat.of W ≅ TopCat.of (V.isOpenEmbedding.functor.obj W) :=
  TopCat.isoOfHomeo (V.isOpenEmbedding.isEmbedding.homeomorphImage (W : Set V))

private theorem openImage_sections (V : Opens T) (W : Opens (TopCat.of V))
    (B : Opens (TopCat.of (V.isOpenEmbedding.functor.obj W))) :
    (V.isOpenEmbedding.functor.obj W).isOpenEmbedding.functor.obj B =
      V.isOpenEmbedding.functor.obj (W.isOpenEmbedding.functor.obj
        ((Opens.map (openImageIso V W).hom).obj B)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, he⟩ := y.property
    refine ⟨v, ⟨⟨v, hv⟩, ?_, rfl⟩, he⟩
    change (openImageIso V W).hom ⟨v, hv⟩ ∈ B
    have heq : (openImageIso V W).hom ⟨v, hv⟩ = y :=
      Subtype.ext (show v.val = y.val from he)
    rw [heq]
    exact hy
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(openImageIso V W).hom w, hw, rfl⟩

/-- The site identification transports literal successive restriction to image restriction. -/
def openImageSheafIso (V : Opens T) (W : Opens (TopCat.of V)) (M : RSheaf R T) :
    (TopCat.Sheaf.pushforward (ModuleCat R) (openImageIso V W).hom).obj
      ((W.sheafRestrict (C := ModuleCat R)).obj
        ((V.sheafRestrict (C := ModuleCat R)).obj M)) ≅
      (((V.isOpenEmbedding.functor.obj W).sheafRestrict (C := ModuleCat R)).obj M) := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso ?_
  refine NatIso.ofComponents (fun B =>
    M.obj.mapIso (eqToIso (openImage_sections V W B.unop)).op) ?_
  intro A B f
  change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
  rw [← M.obj.map_comp, ← M.obj.map_comp]
  congr 1

def openImageCohomologyEquiv (V : Opens T) (W : Opens (TopCat.of V))
    (M : RSheaf R T) (n : Nat) :
    SheafH (R := R) (T := TopCat.of W)
      ((W.sheafRestrict (C := ModuleCat R)).obj
        ((V.sheafRestrict (C := ModuleCat R)).obj M)) n ≃+
    SheafH (R := R) (T := TopCat.of (V.isOpenEmbedding.functor.obj W))
      (((V.isOpenEmbedding.functor.obj W).sheafRestrict (C := ModuleCat R)).obj M) n :=
  (godementSheafHComparison (R := R) (T := TopCat.of W) _ n).trans
    ((sheafHCohomologyIso.{0,0} (openImageIso V W) _ n).trans
      ((sheafHCongr ((rSheafToAbelian R _).mapIso (openImageSheafIso V W M)) n).trans
        (godementSheafHComparison (R := R)
          (T := TopCat.of (V.isOpenEmbedding.functor.obj W)) _ n).symm))

end CechAdditiveComparison

/-- This transports the restricted intersections to their image sites inside the ambient space. -/
theorem acyclicOn_restrict_iff (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    AcyclicOn (U.restrict V) (restrictComplex V K) ↔
      ∀ (q a : Nat) (s : FiniteOrderedCech.Index I a) (n : Nat), 0 < n →
        Subsingleton (SheafH (R := R)
          (T := TopCat.of (V.isOpenEmbedding.functor.obj (inter (U.restrict V) s)))
          (((V.isOpenEmbedding.functor.obj (inter (U.restrict V) s)).sheafRestrict
            (C := ModuleCat R)).obj (K.X q)) n) := by
  constructor
  · intro h q a s n hn
    let : Subsingleton (SheafH (R := R) (T := TopCat.of (inter (U.restrict V) s))
        (((inter (U.restrict V) s).sheafRestrict (C := ModuleCat R)).obj
          ((V.sheafRestrict (C := ModuleCat R)).obj (K.X q))) n) := h q a s n hn
    exact (CechAdditiveComparison.openImageCohomologyEquiv V
      (inter (U.restrict V) s) (K.X q) n).symm.injective.subsingleton
  · intro h q a s n hn
    let := h q a s n hn
    exact (CechAdditiveComparison.openImageCohomologyEquiv V
      (inter (U.restrict V) s) (K.X q) n).injective.subsingleton


theorem inter_restrict_image (U : FinOpenCover T I) (V : Opens T) (a : Nat)
    (s : FiniteOrderedCech.Index I a) :
    V.isOpenEmbedding.functor.obj (inter (U.restrict V) s) = V ⊓ inter U s := by
  refine (congrArg V.isOpenEmbedding.functor.obj (inter_restrict U V a s)).trans ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨x, hx⟩, hy, rfl⟩

theorem acyclicOn_restrict_top_iff (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn (U.restrict ⊤) (restrictComplex ⊤ K) ↔ AcyclicOn U K := by
  rw [acyclicOn_restrict_iff]
  have he (a : Nat) (s : FiniteOrderedCech.Index I a) :
      (⊤ : Opens T).isOpenEmbedding.functor.obj (inter (U.restrict ⊤) s) = inter U s :=
    (inter_restrict_image U ⊤ a s).trans (top_inf_eq _)
  constructor
  · intro h q a s n hn
    exact Eq.mp (congrArg (fun A : Opens T => Subsingleton
      (SheafH (R := R) (T := TopCat.of A)
        ((A.sheafRestrict (C := ModuleCat R)).obj (K.X q)) n)) (he a s)) (h q a s n hn)
  · intro h q a s n hn
    exact Eq.mpr (congrArg (fun A : Opens T => Subsingleton
      (SheafH (R := R) (T := TopCat.of A)
        ((A.sheafRestrict (C := ModuleCat R)).obj (K.X q)) n)) (he a s)) (h q a s n hn)

theorem rGammaRestrict_top_isIso (K : RSheafComplex R T) :
    IsIso (Godement.rGammaPullback (CechOpenResolution.inclusion ⊤)
      (restrictionUnitComplex ⊤ K)) := by
  have (r q : Nat) : IsIso (((Godement.godementBicomplexPullback
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)).f r).f q) := by
    rw [Godement.godementBicomplexPullback_f_f]
    change IsIso ((CechOpenResolution.iterateRestriction ⊤ (K.X q) (r + 1)).hom.app (op ⊤) ≫ _)
    have := CechOpenResolution.iterateRestriction_isIso ⊤ (K.X q) (r + 1) ⊤ le_top
    infer_instance
  have (r : Nat) : IsIso ((Godement.godementBicomplexPullback
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)).f r) :=
    HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (Godement.godementBicomplexPullback
      (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K)) :=
    HomologicalComplex.Hom.isIso_of_components _
  unfold Godement.rGammaPullback
  change IsIso ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up Nat)).map _)
  infer_instance

def rGammaRestrictTopIso (K : RSheafComplex R T) : RGamma K ≅ RGamma (restrictComplex ⊤ K) := by
  have := rGammaRestrict_top_isIso K
  exact asIso (Godement.rGammaPullback (CechOpenResolution.inclusion ⊤)
    (restrictionUnitComplex ⊤ K))

def hyperHRestrictTopIso (K : RSheafComplex R T) (n : Nat) :
    HyperH K n ≅ HyperH (restrictComplex ⊤ K) n :=
  HomologicalComplex.homologyMapIso (rGammaRestrictTopIso K) n

theorem rGammaRestrict_id (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion ⊤) (restrictionUnitComplex ⊤ K) ≫
      (rGammaRestrictTopIso K).inv = 𝟙 _ := (rGammaRestrictTopIso K).hom_inv_id

theorem hyperHRestrict_id (K : RSheafComplex R T) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion ⊤)
      (restrictionUnitComplex ⊤ K) n) ≫ (hyperHRestrictTopIso K n).inv = 𝟙 _ :=
  (hyperHRestrictTopIso K n).hom_inv_id

theorem cechComparison_restrict_id (U : FinOpenCover T I) (K : RSheafComplex R T)
    (hK : AcyclicOn U K) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U ⊤ K) n ≫
      (cechComparison (U.restrict ⊤) (restrictComplex ⊤ K)
        ((acyclicOn_restrict_top_iff U K).2 hK) n).hom ≫
          (hyperHRestrictTopIso K n).inv = (cechComparison U K hK n).hom := by
  rw [← Category.assoc, cechComparison_restrict U ⊤ K hK
    ((acyclicOn_restrict_top_iff U K).2 hK) n]
  change _ ≫ (hyperHRestrictTopIso K n).hom ≫ (hyperHRestrictTopIso K n).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

namespace CechAdditiveComparison

private def nestedRestrictionFunctor (V W : Opens T) (h : W ≤ V) :
    RSheaf R (TopCat.of V) ⥤ RSheaf R (TopCat.of W) :=
  (CechOpenResolution.nestedInclusion_isOpenEmbedding V W h).sheafPullback (ModuleCat R)

private instance nestedRestriction_additive (V W : Opens T) (h : W ≤ V) :
    (nestedRestrictionFunctor (R := R) V W h).Additive where
  map_add := by intros; rfl

end CechAdditiveComparison

attribute [local instance] CechAdditiveComparison.nestedRestriction_additive

abbrev nestedRestrictComplex (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :=
  ((CechAdditiveComparison.nestedRestrictionFunctor V W h).mapHomologicalComplex
    (ComplexShape.up Nat)).obj (restrictComplex V K)

/-- The complex transport applies literal image-open restriction in each degree. -/
def restrictComplexCompIso (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    nestedRestrictComplex V W h K ≅ restrictComplex W K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => CechOpenResolution.restrictedSheafCompIso V W h (K.X q)) (by
      intro q p hqp
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext A
      change (K.X q).obj.map _ ≫ (K.d q p).hom.app _ =
        (K.d q p).hom.app _ ≫ (K.X p).obj.map _
      exact (K.d q p).hom.naturality _)

theorem FinOpenCover.restrict_nested_opens (U : FinOpenCover T I)
    (V W : Opens T) (h : W ≤ V) (i : I) :
    (Opens.map (CechOpenResolution.nestedInclusion V W h)).obj ((U.restrict V).opens i) =
      (U.restrict W).opens i := rfl

theorem cechComparison_restrict_comp (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) (hK : AcyclicOn U K)
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) n ≫
      HomologicalComplex.homologyMap (cechNestedRestrict U V W h K) n ≫
        (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison U K hK n).hom ≫ ModuleCat.ofHom
      (hyperHPullback (CechOpenResolution.inclusion W) (restrictionUnitComplex W K) n) := by
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, cechRestrict_comp]
  exact cechComparison_restrict U W K hK hW n

theorem cechUnit_reindex_inv (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    (cechReindexIso U e K).inv ≫ cechUnit U K =
      cechUnit (U.reindex e) K ≫ (cechGodementReindexIso U e K).inv := by
  apply (cancel_mono (cechGodementReindexIso U e K).hom).mp
  rw [Category.assoc, ← cechUnit_reindex, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem godementRestriction_reindex_inv (U : FinOpenCover T I) (e : I ≃o J)
    (K : RSheafComplex R T) :
    godementRestriction (U.reindex e) K ≫ (cechGodementReindexIso U e K).inv =
      godementRestriction U K := by
  rw [← godementRestriction_reindex, Category.assoc, Iso.hom_inv_id, Category.comp_id]

namespace CechAdditiveComparison

abbrev restrictionPreimage (V W : Opens T) : Opens (TopCat.of V) :=
  (Opens.map (CechOpenResolution.inclusion V)).obj W

/-- Flatten the two subtype inclusions of a smaller open. -/
def restrictionSiteIso (V W : Opens T) (h : W ≤ V) :
    TopCat.of (restrictionPreimage V W) ≅ TopCat.of W :=
  TopCat.isoOfHomeo
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, h x.property⟩, x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

private theorem flattenOpen (V W : Opens T) (h : W ≤ V)
    (A : Opens (TopCat.of (restrictionPreimage V W))) :
    V.isOpenEmbedding.functor.obj ((restrictionPreimage V W).isOpenEmbedding.functor.obj A) =
      W.isOpenEmbedding.functor.obj ((Opens.map (restrictionSiteIso V W h).inv).obj A) := by
  ext x
  constructor
  · rintro ⟨v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨⟨b.val.val, b.property⟩, hb, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w.val, h w.property⟩, ⟨(restrictionSiteIso V W h).inv w, hw, rfl⟩, rfl⟩

private theorem unflattenOpen (V W : Opens T) (h : W ≤ V)
    (A : Opens (TopCat.of W)) :
    W.isOpenEmbedding.functor.obj A =
      V.isOpenEmbedding.functor.obj ((restrictionPreimage V W).isOpenEmbedding.functor.obj
        ((Opens.map (restrictionSiteIso V W h).hom).obj A)) := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w.val, h w.property⟩, ⟨(restrictionSiteIso V W h).inv w, hw, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨(restrictionSiteIso V W h).hom b, hb, rfl⟩

private def flattenSheaf (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    ((restrictionPreimage V W).sheafRestrict (C := ModuleCat R)).obj
      ((V.sheafRestrict (C := ModuleCat R)).obj M) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) (restrictionSiteIso V W h).inv).obj
      ((W.sheafRestrict (C := ModuleCat R)).obj M) where
  hom :=
    { app A := M.obj.map (eqToHom (flattenOpen V W h A.unop).symm).op
      naturality := by
        intro A B f
        change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← M.obj.map_comp, ← M.obj.map_comp]
        congr 1 }

private def unflattenSheaf (V W : Opens T) (h : W ≤ V) (M : RSheaf R T) :
    ((W.sheafRestrict (C := ModuleCat R)).obj M) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) (restrictionSiteIso V W h).hom).obj
      (((restrictionPreimage V W).sheafRestrict (C := ModuleCat R)).obj
        ((V.sheafRestrict (C := ModuleCat R)).obj M)) where
  hom :=
    { app A := M.obj.map (eqToHom (unflattenOpen V W h A.unop).symm).op
      naturality := by
        intro A B f
        change M.obj.map _ ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← M.obj.map_comp, ← M.obj.map_comp]
        congr 1 }

def restrictionFlattenComplex (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    restrictComplex (restrictionPreimage V W) (restrictComplex V K) ⟶
      (rSheafComplexPushforward R (restrictionSiteIso V W h).inv).obj (restrictComplex W K) where
  f q := flattenSheaf V W h (K.X q)
  comm' q p _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext A
    exact (K.d q p).hom.naturality _

private def restrictionUnflattenComplex (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    restrictComplex W K ⟶
      (rSheafComplexPushforward R (restrictionSiteIso V W h).hom).obj
        (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) where
  f q := unflattenSheaf V W h (K.X q)
  comm' q p _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext A
    exact (K.d q p).hom.naturality _

end CechAdditiveComparison

namespace CechAdditiveComparison

private theorem flatten_unflatten (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    restrictionFlattenComplex V W h K ≫
      (rSheafComplexPushforward R (restrictionSiteIso V W h).inv).map
        (restrictionUnflattenComplex V W h K) =
      𝟙 (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) := by
  ext q : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change (K.X q).obj.map _ ≫ (K.X q).obj.map _ = 𝟙 _
  rw [← (K.X q).obj.map_comp]
  exact (K.X q).obj.map_id _

private theorem unflatten_flatten (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    restrictionUnflattenComplex V W h K ≫
      (rSheafComplexPushforward R (restrictionSiteIso V W h).hom).map
        (restrictionFlattenComplex V W h K) = 𝟙 (restrictComplex W K) := by
  ext q : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change (K.X q).obj.map _ ≫ (K.X q).obj.map _ = 𝟙 _
  rw [← (K.X q).obj.map_comp]
  exact (K.X q).obj.map_id _

private theorem restrictionFlatten_unit (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    restrictionUnitComplex (restrictionPreimage V W) (restrictComplex V K) ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion (restrictionPreimage V W))).map
        (restrictionFlattenComplex V W h K) = nestedRestrictionUnitComplex V W h K := by
  ext q : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change (K.X q).obj.map _ ≫ (K.X q).obj.map _ = (K.X q).obj.map _
  rw [← (K.X q).obj.map_comp]
  congr 1

end CechAdditiveComparison

/-- Transport the literal double restriction by flattening its subtype and section maps. -/
def cechRestrictCompIso (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cech ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W) (restrictComplex V K)) ≅
        cech (U.restrict W) (restrictComplex W K) where
  hom := CechAdditiveComparison.cechPullback _
    (CechAdditiveComparison.restrictionSiteIso V W h).inv
      (CechAdditiveComparison.restrictionFlattenComplex V W h K)
  inv := CechAdditiveComparison.cechPullback _
    (CechAdditiveComparison.restrictionSiteIso V W h).hom
      (CechAdditiveComparison.restrictionUnflattenComplex V W h K)
  hom_inv_id := by
    erw [CechAdditiveComparison.cechPullback_comp]
    rw [CechAdditiveComparison.flatten_unflatten]
    exact CechAdditiveComparison.cechPullback_id _ _
  inv_hom_id := by
    erw [CechAdditiveComparison.cechPullback_comp]
    rw [CechAdditiveComparison.unflatten_flatten]
    exact CechAdditiveComparison.cechPullback_id _ _

/-- Transport the Godement total along the same site and literal sheaf maps. -/
def cechGodementRestrictCompIso (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodement ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W) (restrictComplex V K)) ≅
        cechGodement (U.restrict W) (restrictComplex W K) where
  hom := CechAdditiveComparison.tripleTotalPullback _
    (CechAdditiveComparison.restrictionSiteIso V W h).inv
      (CechAdditiveComparison.restrictionFlattenComplex V W h K)
  inv := CechAdditiveComparison.tripleTotalPullback _
    (CechAdditiveComparison.restrictionSiteIso V W h).hom
      (CechAdditiveComparison.restrictionUnflattenComplex V W h K)
  hom_inv_id := by
    erw [CechAdditiveComparison.tripleTotalPullback_comp]
    rw [CechAdditiveComparison.flatten_unflatten]
    exact CechAdditiveComparison.tripleTotalPullback_id _ _
  inv_hom_id := by
    erw [CechAdditiveComparison.tripleTotalPullback_comp]
    rw [CechAdditiveComparison.unflatten_flatten]
    exact CechAdditiveComparison.tripleTotalPullback_id _ _

theorem cechRestrict_literal_comp (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V W)
      (restrictComplex V K) ≫ (cechRestrictCompIso U V W h K).hom =
        cechNestedRestrict U V W h K := by
  rw [CechAdditiveComparison.cechRestrict_eq]
  change CechAdditiveComparison.cechPullback _ _ _ ≫
    CechAdditiveComparison.cechPullback _ _ _ = _
  erw [CechAdditiveComparison.cechPullback_comp]
  rw [CechAdditiveComparison.restrictionFlatten_unit]
  rfl

theorem cechGodementRestrict_literal_comp (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) (K : RSheafComplex R T) :
    cechGodementRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V W)
      (restrictComplex V K) ≫ (cechGodementRestrictCompIso U V W h K).hom =
        cechGodementNestedRestrict U V W h K := by
  rw [CechAdditiveComparison.cechGodementRestrict_eq]
  change CechAdditiveComparison.tripleTotalPullback _ _ _ ≫
    CechAdditiveComparison.tripleTotalPullback _ _ _ = _
  erw [CechAdditiveComparison.tripleTotalPullback_comp]
  rw [CechAdditiveComparison.restrictionFlatten_unit]
  rfl

/-- Derived sections use the Godement pullback along the same subtype identification. -/
def rGammaRestrictCompIso (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    RGamma (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
      (restrictComplex V K)) ≅ RGamma (restrictComplex W K) where
  hom := Godement.rGammaPullback (CechAdditiveComparison.restrictionSiteIso V W h).inv
    (CechAdditiveComparison.restrictionFlattenComplex V W h K)
  inv := Godement.rGammaPullback (CechAdditiveComparison.restrictionSiteIso V W h).hom
    (CechAdditiveComparison.restrictionUnflattenComplex V W h K)
  hom_inv_id := by
    have he := Godement.rGammaPullback_comp
      (CechAdditiveComparison.restrictionSiteIso V W h).hom
      (CechAdditiveComparison.restrictionSiteIso V W h).inv
      (CechAdditiveComparison.restrictionFlattenComplex V W h K)
      (CechAdditiveComparison.restrictionUnflattenComplex V W h K)
    have hi : (Godement.pushforwardComplexCompIso R
        (CechAdditiveComparison.restrictionSiteIso V W h).hom
        (CechAdditiveComparison.restrictionSiteIso V W h).inv).inv.app
          (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
            (restrictComplex V K)) =
        𝟙 (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
          (restrictComplex V K)) := rfl
    erw [hi, Category.comp_id, CechAdditiveComparison.flatten_unflatten] at he
    exact he.symm.trans (Godement.rGammaPullback_id _)
  inv_hom_id := by
    have he := Godement.rGammaPullback_comp
      (CechAdditiveComparison.restrictionSiteIso V W h).inv
      (CechAdditiveComparison.restrictionSiteIso V W h).hom
      (CechAdditiveComparison.restrictionUnflattenComplex V W h K)
      (CechAdditiveComparison.restrictionFlattenComplex V W h K)
    have hi : (Godement.pushforwardComplexCompIso R
        (CechAdditiveComparison.restrictionSiteIso V W h).inv
        (CechAdditiveComparison.restrictionSiteIso V W h).hom).inv.app
          (restrictComplex W K) = 𝟙 (restrictComplex W K) := rfl
    erw [hi, Category.comp_id, CechAdditiveComparison.unflatten_flatten] at he
    exact he.symm.trans (Godement.rGammaPullback_id _)

theorem cechUnit_restrictCompIso (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechRestrictCompIso U V W h K).hom ≫ cechUnit (U.restrict W) (restrictComplex W K) =
      cechUnit ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
        (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
          (restrictComplex V K)) ≫ (cechGodementRestrictCompIso U V W h K).hom :=
  CechAdditiveComparison.cechUnit_pullback _ _ _

theorem godementRestriction_restrictCompIso (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) (K : RSheafComplex R T) :
    (rGammaRestrictCompIso V W h K).hom ≫
      godementRestriction (U.restrict W) (restrictComplex W K) =
    godementRestriction
      ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K)) ≫ (cechGodementRestrictCompIso U V W h K).hom :=
  CechAdditiveComparison.godementRestriction_pullback
    ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
    (CechAdditiveComparison.restrictionSiteIso V W h).inv
    (CechAdditiveComparison.restrictionFlattenComplex V W h K)

theorem cechRestrict_literal_id (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) :
    cechRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V V)
      (restrictComplex V K) ≫ (cechRestrictCompIso U V V le_rfl K).hom = 𝟙 _ := by
  rw [cechRestrict_literal_comp, cechNestedRestrict_id]

theorem cechGodementRestrict_literal_id (U : FinOpenCover T I) (V : Opens T)
    (K : RSheafComplex R T) :
    cechGodementRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V V)
      (restrictComplex V K) ≫ (cechGodementRestrictCompIso U V V le_rfl K).hom = 𝟙 _ := by
  rw [cechGodementRestrict_literal_comp, cechGodementNestedRestrict_id]

theorem cechRestrict_literal_trans (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    (cechRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V W)
      (restrictComplex V K) ≫ (cechRestrictCompIso U V W hWV K).hom) ≫
      (cechRestrict (U.restrict W) (CechAdditiveComparison.restrictionPreimage W Z)
        (restrictComplex W K) ≫ (cechRestrictCompIso U W Z hZW K).hom) =
    cechRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V Z)
      (restrictComplex V K) ≫ (cechRestrictCompIso U V Z (hZW.trans hWV) K).hom := by
  rw [cechRestrict_literal_comp, cechRestrict_literal_comp, cechRestrict_literal_comp,
    cechNestedRestrict_comp]

theorem cechGodementRestrict_literal_trans (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    (cechGodementRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V W)
      (restrictComplex V K) ≫ (cechGodementRestrictCompIso U V W hWV K).hom) ≫
      (cechGodementRestrict (U.restrict W) (CechAdditiveComparison.restrictionPreimage W Z)
        (restrictComplex W K) ≫ (cechGodementRestrictCompIso U W Z hZW K).hom) =
    cechGodementRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V Z)
      (restrictComplex V K) ≫ (cechGodementRestrictCompIso U V Z (hZW.trans hWV) K).hom := by
  rw [cechGodementRestrict_literal_comp, cechGodementRestrict_literal_comp,
    cechGodementRestrict_literal_comp, cechGodementNestedRestrict_comp]

namespace CechAdditiveComparison

private theorem cechPullback_naturality {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K K' : RSheafComplex R T} {L L' : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (alpha' : K' ⟶ (rSheafComplexPushforward R g).obj L')
    (b : K ⟶ K') (c : L ⟶ L')
    (h : b ≫ alpha' = alpha ≫ (rSheafComplexPushforward R g).map c) :
    cechMap U b ≫ cechPullback U g alpha' =
      cechPullback U g alpha ≫ cechMap (pullbackCover U g) c := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_map, cechPullback_inject]
  simp only [Category.assoc]
  rw [cechPullback_inject, cechInject_map]
  simp only [← Category.assoc]
  congr 1
  exact pullbackTerm_naturality U g _ _ _ _ (congrArg (fun f => f.f q) h) a

private theorem triplePullback_naturality {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {K K' : RSheafComplex R T} {L L' : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (alpha' : K' ⟶ (rSheafComplexPushforward R g).obj L')
    (b : K ⟶ K') (c : L ⟶ L')
    (h : b ≫ alpha' = alpha ≫ (rSheafComplexPushforward R g).map c) :
    cechGodementMap U b ≫ tripleTotalPullback U g alpha' =
      tripleTotalPullback U g alpha ≫ cechGodementMap (pullbackCover U g) c := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [tripleInject_map, triplePullback_inject]
  simp only [Category.assoc]
  rw [triplePullback_inject, tripleInject_map]
  simp only [← Category.assoc]
  congr 1
  exact pullbackTerm_naturality U g _ _ _ _
    (iteratePullback_naturality g _ _ _ _ (congrArg (fun f => f.f q) h) (r + 1)) a

private theorem flatten_naturality (V W : Opens T) (h : W ≤ V)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    restrictComplexMap (restrictionPreimage V W) (restrictComplexMap V f) ≫
      restrictionFlattenComplex V W h L = restrictionFlattenComplex V W h K ≫
        (rSheafComplexPushforward R (restrictionSiteIso V W h).inv).map
          (restrictComplexMap W f) := by
  ext q : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change (f.f q).hom.app _ ≫ (L.X q).obj.map _ =
    (K.X q).obj.map _ ≫ (f.f q).hom.app _
  exact ((f.f q).hom.naturality _).symm

end CechAdditiveComparison

theorem cechRestrictCompIso_naturality (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplexMap (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplexMap V f)) ≫ (cechRestrictCompIso U V W h L).hom =
      (cechRestrictCompIso U V W h K).hom ≫
        cechMap (U.restrict W) (restrictComplexMap W f) :=
  CechAdditiveComparison.cechPullback_naturality _ _ _ _ _ _
    (CechAdditiveComparison.flatten_naturality V W h f)

theorem cechGodementRestrictCompIso_naturality (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodementMap ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplexMap (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplexMap V f)) ≫ (cechGodementRestrictCompIso U V W h L).hom =
      (cechGodementRestrictCompIso U V W h K).hom ≫
        cechGodementMap (U.restrict W) (restrictComplexMap W f) :=
  CechAdditiveComparison.triplePullback_naturality _ _ _ _ _ _
    (CechAdditiveComparison.flatten_naturality V W h f)

theorem rGammaRestrictCompIso_naturality (V W : Opens T) (h : W ≤ V)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    (RGammaFunctor R _).map
      (restrictComplexMap (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplexMap V f)) ≫ (rGammaRestrictCompIso V W h L).hom =
      (rGammaRestrictCompIso V W h K).hom ≫
        (RGammaFunctor R _).map (restrictComplexMap W f) := by
  unfold rGammaRestrictCompIso
  rw [← Godement.rGammaPullback_precomp, CechAdditiveComparison.flatten_naturality,
    Godement.rGammaPullback_postcomp]

namespace CechAdditiveComparison

private theorem cechPullback_reindex {J : Type} [Fintype J] [LinearOrder J]
    {S : TopCat.{0}} (U : FinOpenCover T I) (e : I ≃o J) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    (cechReindexIso U e K).hom ≫ cechPullback (U.reindex e) g alpha =
      cechPullback U g alpha ≫ (cechReindexIso (pullbackCover U g) e L).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechInject_reindex U e K a q n hn, cechPullback_inject U g alpha a q n hn]
  simp only [Category.assoc]
  erw [cechPullback_inject (U.reindex e) g alpha a q n hn,
    cechInject_reindex (pullbackCover U g) e L a q n hn]
  simp only [← Category.assoc]
  congr 1
  exact reindex_pullbackTerm U e g (alpha.f q) a

private theorem triplePullback_reindex {J : Type} [Fintype J] [LinearOrder J]
    {S : TopCat.{0}} (U : FinOpenCover T I) (e : I ≃o J) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    (cechGodementReindexIso U e K).hom ≫ tripleTotalPullback (U.reindex e) g alpha =
      tripleTotalPullback U g alpha ≫ (cechGodementReindexIso (pullbackCover U g) e L).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [tripleInject_reindex U e K a r q n ha, triplePullback_inject U g alpha a r q n ha]
  simp only [Category.assoc]
  erw [triplePullback_inject (U.reindex e) g alpha a r q n ha,
    tripleInject_reindex (pullbackCover U g) e L a r q n ha]
  simp only [← Category.assoc]
  congr 1
  exact reindex_pullbackTerm U e g (iteratePullback g (alpha.f q) (r + 1)) a

end CechAdditiveComparison

theorem cechRestrictCompIso_reindex {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechReindexIso
      ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)) e
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K))).hom ≫ (cechRestrictCompIso (U.reindex e) V W h K).hom =
      (cechRestrictCompIso U V W h K).hom ≫
        (cechReindexIso (U.restrict W) e (restrictComplex W K)).hom :=
  CechAdditiveComparison.cechPullback_reindex
    ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)) e
    (CechAdditiveComparison.restrictionSiteIso V W h).inv
    (CechAdditiveComparison.restrictionFlattenComplex V W h K)

theorem cechGodementRestrictCompIso_reindex {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechGodementReindexIso
      ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)) e
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K))).hom ≫ (cechGodementRestrictCompIso (U.reindex e) V W h K).hom =
      (cechGodementRestrictCompIso U V W h K).hom ≫
        (cechGodementReindexIso (U.restrict W) e (restrictComplex W K)).hom :=
  CechAdditiveComparison.triplePullback_reindex
    ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)) e
    (CechAdditiveComparison.restrictionSiteIso V W h).inv
    (CechAdditiveComparison.restrictionFlattenComplex V W h K)

theorem cechComparison_restrictCompIso (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T)
    (hB : AcyclicOn
      ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K)))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrictCompIso U V W h K).hom n ≫
      (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison
      ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
      (restrictComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K)) hB n).hom ≫
          HomologicalComplex.homologyMap (rGammaRestrictCompIso V W h K).hom n := by
  apply (cancel_mono (HomologicalComplex.homologyMap
    (godementRestriction (U.restrict W) (restrictComplex W K)) n)).mp
  simp only [cechComparison_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (godementRestriction_restrictCompIso U V W h K)
  have hC := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (cechUnit_restrictCompIso U V W h K)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

namespace CechAdditiveComparison

private theorem flatten_nested (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    nestedRestrictionUnitComplex (restrictionPreimage V W) (restrictionPreimage V Z)
      (fun _ hx => hZW hx) (restrictComplex V K) ≫
      (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion
        (restrictionPreimage V W) (restrictionPreimage V Z) (fun _ hx => hZW hx))).map
          (restrictionFlattenComplex V Z (hZW.trans hWV) K) =
    restrictionFlattenComplex V W hWV K ≫
      (rSheafComplexPushforward R (restrictionSiteIso V W hWV).inv).map
        (nestedRestrictionUnitComplex W Z hZW K) := by
  ext q : 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  change (K.X q).obj.map _ ≫ (K.X q).obj.map _ =
    (K.X q).obj.map _ ≫ (K.X q).obj.map _
  rw [← (K.X q).obj.map_comp, ← (K.X q).obj.map_comp]
  congr 1

end CechAdditiveComparison

theorem cechRestrictCompIso_nested (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    cechNestedRestrict (U.restrict V)
      (CechAdditiveComparison.restrictionPreimage V W)
      (CechAdditiveComparison.restrictionPreimage V Z) (fun _ hx => hZW hx)
        (restrictComplex V K) ≫ (cechRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechRestrictCompIso U V W hWV K).hom ≫ cechNestedRestrict U W Z hZW K := by
  unfold cechNestedRestrict cechRestrictCompIso
  erw [CechAdditiveComparison.cechPullback_comp, CechAdditiveComparison.cechPullback_comp]
  rw [CechAdditiveComparison.flatten_nested V W Z hWV hZW K]
  rfl

theorem cechGodementRestrictCompIso_nested (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    cechGodementNestedRestrict (U.restrict V)
      (CechAdditiveComparison.restrictionPreimage V W)
      (CechAdditiveComparison.restrictionPreimage V Z) (fun _ hx => hZW hx)
        (restrictComplex V K) ≫ (cechGodementRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechGodementRestrictCompIso U V W hWV K).hom ≫
      cechGodementNestedRestrict U W Z hZW K := by
  unfold cechGodementNestedRestrict cechGodementRestrictCompIso
  erw [CechAdditiveComparison.tripleTotalPullback_comp,
    CechAdditiveComparison.tripleTotalPullback_comp]
  rw [CechAdditiveComparison.flatten_nested V W Z hWV hZW K]
  rfl

namespace CechAdditiveComparison

private theorem rGammaPullback_comp_plain {S Z : TopCat.{0}} (g : S ⟶ T) (j : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R j).obj P) :
    Godement.rGammaPullback g alpha ≫ Godement.rGammaPullback j beta =
      Godement.rGammaPullback (j ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  have hi : alpha ≫ (rSheafComplexPushforward R g).map beta ≫
      (Godement.pushforwardComplexCompIso R j g).inv.app P =
    alpha ≫ (rSheafComplexPushforward R g).map beta := by
    ext q : 1
    change alpha.f q ≫ ((rSheafComplexPushforward R g).map beta).f q ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  have he := Godement.rGammaPullback_comp j g alpha beta
  rw [hi] at he
  exact he.symm

end CechAdditiveComparison

theorem rGammaRestrict_literal_comp (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    Godement.rGammaPullback
      (CechOpenResolution.inclusion (CechAdditiveComparison.restrictionPreimage V W))
      (restrictionUnitComplex (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K)) ≫ (rGammaRestrictCompIso V W h K).hom =
    Godement.rGammaPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) := by
  unfold rGammaRestrictCompIso
  rw [CechAdditiveComparison.rGammaPullback_comp_plain,
    CechAdditiveComparison.restrictionFlatten_unit]
  rfl

theorem rGammaRestrictCompIso_nested (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    Godement.rGammaPullback
      (CechOpenResolution.nestedInclusion (CechAdditiveComparison.restrictionPreimage V W)
        (CechAdditiveComparison.restrictionPreimage V Z) (fun _ hx => hZW hx))
      (nestedRestrictionUnitComplex (CechAdditiveComparison.restrictionPreimage V W)
        (CechAdditiveComparison.restrictionPreimage V Z) (fun _ hx => hZW hx)
        (restrictComplex V K)) ≫ (rGammaRestrictCompIso V Z (hZW.trans hWV) K).hom =
    (rGammaRestrictCompIso V W hWV K).hom ≫
      Godement.rGammaPullback (CechOpenResolution.nestedInclusion W Z hZW)
        (nestedRestrictionUnitComplex W Z hZW K) := by
  unfold rGammaRestrictCompIso
  rw [CechAdditiveComparison.rGammaPullback_comp_plain,
    CechAdditiveComparison.rGammaPullback_comp_plain,
    CechAdditiveComparison.flatten_nested V W Z hWV hZW K]
  rfl

theorem cechComparison_restrict_literal (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) (hV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap
      (cechRestrict (U.restrict V) (CechAdditiveComparison.restrictionPreimage V W)
        (restrictComplex V K)) n ≫
      HomologicalComplex.homologyMap (cechRestrictCompIso U V W h K).hom n ≫
        (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom ≫
      ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
        (nestedRestrictionUnitComplex V W h K) n) := by
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, cechRestrict_literal_comp]
  exact cechComparison_nestedRestrict U V W h K hV hW n

section LiteralRestrictionCoherence

open CechAdditiveComparison

theorem cechRestrictCompIso_assoc (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    (cechRestrict ((U.restrict V).restrict (restrictionPreimage V W))
      (restrictionPreimage (restrictionPreimage V W) (restrictionPreimage V Z))
      (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) ≫
      (cechRestrictCompIso (U.restrict V) (restrictionPreimage V W) (restrictionPreimage V Z)
        (fun _ hx => hZW hx) (restrictComplex V K)).hom) ≫
          (cechRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechRestrictCompIso U V W hWV K).hom ≫
      (cechRestrict (U.restrict W) (restrictionPreimage W Z) (restrictComplex W K) ≫
        (cechRestrictCompIso U W Z hZW K).hom) := by
  rw [cechRestrict_literal_comp, cechRestrict_literal_comp]
  exact cechRestrictCompIso_nested U V W Z hWV hZW K

theorem cechGodementRestrictCompIso_assoc (U : FinOpenCover T I) (V W Z : Opens T)
    (hWV : W ≤ V) (hZW : Z ≤ W) (K : RSheafComplex R T) :
    (cechGodementRestrict ((U.restrict V).restrict (restrictionPreimage V W))
      (restrictionPreimage (restrictionPreimage V W) (restrictionPreimage V Z))
      (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) ≫
      (cechGodementRestrictCompIso (U.restrict V)
        (restrictionPreimage V W) (restrictionPreimage V Z)
        (fun _ hx => hZW hx) (restrictComplex V K)).hom) ≫
          (cechGodementRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechGodementRestrictCompIso U V W hWV K).hom ≫
      (cechGodementRestrict (U.restrict W) (restrictionPreimage W Z) (restrictComplex W K) ≫
        (cechGodementRestrictCompIso U W Z hZW K).hom) := by
  rw [cechGodementRestrict_literal_comp, cechGodementRestrict_literal_comp]
  exact cechGodementRestrictCompIso_nested U V W Z hWV hZW K

theorem rGammaRestrict_literal_id (V : Opens T) (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion (restrictionPreimage V V))
      (restrictionUnitComplex (restrictionPreimage V V) (restrictComplex V K)) ≫
      (rGammaRestrictCompIso V V le_rfl K).hom = 𝟙 _ := by
  rw [rGammaRestrict_literal_comp, nestedRestrictionUnitComplex_id]
  exact Godement.rGammaPullback_id _

theorem hyperHRestrict_literal_comp (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion (restrictionPreimage V W))
      (restrictionUnitComplex (restrictionPreimage V W) (restrictComplex V K)) n) ≫
      HomologicalComplex.homologyMap (rGammaRestrictCompIso V W h K).hom n =
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) n) := by
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun f => HomologicalComplex.homologyMap f n)
      (rGammaRestrict_literal_comp V W h K))

theorem cechUnit_restrictCompIso_inv (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechRestrictCompIso U V W h K).inv ≫
      cechUnit ((U.restrict V).restrict (restrictionPreimage V W))
        (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) =
    cechUnit (U.restrict W) (restrictComplex W K) ≫
      (cechGodementRestrictCompIso U V W h K).inv := by
  apply (cancel_mono (cechGodementRestrictCompIso U V W h K).hom).mp
  rw [Category.assoc, ← cechUnit_restrictCompIso, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem godementRestriction_restrictCompIso_inv (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) (K : RSheafComplex R T) :
    (rGammaRestrictCompIso V W h K).inv ≫
      godementRestriction ((U.restrict V).restrict (restrictionPreimage V W))
        (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) =
    godementRestriction (U.restrict W) (restrictComplex W K) ≫
      (cechGodementRestrictCompIso U V W h K).inv := by
  apply (cancel_mono (cechGodementRestrictCompIso U V W h K).hom).mp
  rw [Category.assoc, ← godementRestriction_restrictCompIso, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end LiteralRestrictionCoherence

namespace CechAdditiveComparison

theorem restrictionPreimage_image (V W : Opens T) (h : W ≤ V) :
    V.isOpenEmbedding.functor.obj (restrictionPreimage V W) = W := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    exact ⟨⟨x, h hx⟩, hx, rfl⟩

private theorem opensEqToHom_val {A B : Opens T} (h : A = B) (x : A) :
    (eqToHom (congrArg (fun C : Opens T => TopCat.of C) h) x).val = x.val := by
  subst B
  rfl

/-- Flattening is the image-site homeomorphism followed by its actual open identification. -/
theorem restrictionSiteIso_image (V W : Opens T) (h : W ≤ V) :
    (restrictionSiteIso V W h).hom =
      (openImageIso V (restrictionPreimage V W)).hom ≫
        eqToHom (congrArg (fun A : Opens T => TopCat.of A) (restrictionPreimage_image V W h)) := by
  ext x
  change x.val.val =
    (eqToHom (congrArg (fun A : Opens T => TopCat.of A) (restrictionPreimage_image V W h))
      ((openImageIso V (restrictionPreimage V W)).hom x)).val
  rw [opensEqToHom_val (restrictionPreimage_image V W h)]
  rfl

end CechAdditiveComparison

theorem FinOpenCover.restrictComp_opens (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) (i : I) :
    (Opens.map (CechAdditiveComparison.restrictionSiteIso V W h).inv).obj
      (((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)).opens i) =
        (U.restrict W).opens i := rfl

theorem inter_restrictComp (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (a : Nat) (s : FiniteOrderedCech.Index I a) :
    inter (U.restrict W) s =
      (Opens.map (CechAdditiveComparison.restrictionSiteIso V W h).inv).obj
        (inter ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W)) s) :=
  CechAdditiveComparison.pullback_inf
    ((U.restrict V).restrict (CechAdditiveComparison.restrictionPreimage V W))
    (CechAdditiveComparison.restrictionSiteIso V W h).inv s.val.val

section LiteralRestrictionComposition

open CechAdditiveComparison

theorem cechRestrict_comp_literal (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechRestrict U V K ≫
      (cechRestrict (U.restrict V) (restrictionPreimage V W) (restrictComplex V K) ≫
        (cechRestrictCompIso U V W h K).hom) = cechRestrict U W K := by
  rw [cechRestrict_literal_comp, cechRestrict_comp]

theorem cechGodementRestrict_comp_literal (U : FinOpenCover T I) (V W : Opens T)
    (h : W ≤ V) (K : RSheafComplex R T) :
    cechGodementRestrict U V K ≫
      (cechGodementRestrict (U.restrict V) (restrictionPreimage V W) (restrictComplex V K) ≫
        (cechGodementRestrictCompIso U V W h K).hom) = cechGodementRestrict U W K := by
  rw [cechGodementRestrict_literal_comp, cechGodementRestrict_comp]

theorem rGammaRestrict_comp_literal (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      (Godement.rGammaPullback (CechOpenResolution.inclusion (restrictionPreimage V W))
        (restrictionUnitComplex (restrictionPreimage V W) (restrictComplex V K)) ≫
          (rGammaRestrictCompIso V W h K).hom) =
    Godement.rGammaPullback (CechOpenResolution.inclusion W) (restrictionUnitComplex W K) := by
  rw [rGammaRestrict_literal_comp, rGammaRestrict_comp]

end LiteralRestrictionComposition

end Projective.GeometricCohomology
