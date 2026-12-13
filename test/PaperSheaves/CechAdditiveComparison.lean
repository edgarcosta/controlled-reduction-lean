import PoleReduction.DifferentialForms.SheafCech.AdditiveComparison

/-!
# Additive Cech comparison

The comparison uses the actual germ and restriction maps in every degree.
Its acyclicity hypothesis concerns the intrinsic site of each intersection.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) :
    QuasiIso (cechUnit U K) := cechUnit_isQIso U K h

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) (n : Nat) :
    (cech U K).homology n ≅ HyperH K n := cechComparison U K h n

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) :
    IsIso (HomologicalComplex.homologyMap (cechUnit U K) 0) := by
  have := cechUnit_isQIso U K h
  infer_instance

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (cechUnit U K) (n + 1)) := by
  have := cechUnit_isQIso U K h
  infer_instance

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) (n : Nat) :
    (cechComparison U K h n).hom ≫ (cechComparison U K h n).inv = 𝟙 _ :=
  (cechComparison U K h n).hom_inv_id

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) (n : Nat) :
    (cechComparison U K h n).inv ≫ (cechComparison U K h n).hom = 𝟙 _ :=
  (cechComparison U K h n).inv_hom_id

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (a q : Nat) (J : Projective.FiniteOrderedCech.Index I a) :
    QuasiIso (CechOpenResolution.ambientSectionAugmentation (inter U J) (K.X q)) :=
  CechOpenResolution.ambientSectionAugmentation_quasiIso _ _ (h q a J)

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (n : Nat) (c : R) (z : (cech U K).homology n) :
    (cechComparison U K h n).hom (c • z) = c • (cechComparison U K h n).hom z :=
  map_smul (cechComparison U K h n).hom.hom c z

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (n : Nat) (c : R) (z : HyperH K n) :
    (cechComparison U K h n).inv (c • z) = c • (cechComparison U K h n).inv z :=
  map_smul (cechComparison U K h n).inv.hom c z

example (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L)
    (hK : AcyclicOn U K) (hL : AcyclicOn U L) (n : Nat) :
    HomologicalComplex.homologyMap (cechMap U f) n ≫ (cechComparison U L hL n).hom =
      (cechComparison U K hK n).hom ≫
        HomologicalComplex.homologyMap ((RGammaFunctor R T).map f) n :=
  cechComparison_naturality U f hK hL n

example (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap U f ≫ cechUnit U L = cechUnit U K ≫ cechGodementMap U f :=
  cechUnit_naturality U f

example (U : FinOpenCover T I) {K L : RSheafComplex R T} (f : K ⟶ L) :
    (RGammaFunctor R T).map f ≫ godementRestriction U L =
      godementRestriction U K ≫ cechGodementMap U f := godementRestriction_naturality U f

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechMap U (𝟙 K) = 𝟙 _ ∧ cechGodementMap U (𝟙 K) = 𝟙 _ :=
  ⟨cechMap_id U K, cechGodementMap_id U K⟩

example (U : FinOpenCover T I) {K L M : RSheafComplex R T} (f : K ⟶ L) (g : L ⟶ M) :
    cechMap U (f ≫ g) = cechMap U f ≫ cechMap U g ∧
      cechGodementMap U (f ≫ g) = cechGodementMap U f ≫ cechGodementMap U g :=
  ⟨cechMap_comp U f g, cechGodementMap_comp U f g⟩

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechRestrict U V K ≫ cechUnit (U.restrict V) (restrictComplex V K) =
      cechUnit U K ≫ cechGodementRestrict U V K := cechUnit_restrict U V K

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      godementRestriction (U.restrict V) (restrictComplex V K) =
        godementRestriction U K ≫ cechGodementRestrict U V K :=
  godementRestriction_restrict U V K

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T)
    (hK : AcyclicOn U K) (hV : AcyclicOn (U.restrict V) (restrictComplex V K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrict U V K) n ≫
      (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom =
        (cechComparison U K hK n).hom ≫ ModuleCat.ofHom
          (hyperHPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n) :=
  cechComparison_restrict U V K hK hV n

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a q n : Nat) (h : a + q = n) :
    cechInject U K a q n h ≫ (cech U K).d n (n + 1) =
      cechCechPart U K a q n h + (-1 : Int) ^ a • cechKPart U K a q n h :=
  cechInject_d U K a q n h

example (U : FinOpenCover T I) (K : RSheafComplex R T)
    (a r q n : Nat) (h : a + (r + q) = n) :
    tripleInject U K a r q n h ≫ (cechGodement U K).d n (n + 1) =
      tripleCechPart U K a r q n h +
        (-1 : Int) ^ a • tripleGodementPart U K a r q n h +
          (-1 : Int) ^ (a + r) • tripleKPart U K a r q n h := tripleInject_d U K a r q n h

attribute [local instance] GodementRestriction.nonnegativeSymmetry

example (U : FinOpenCover T I) (K : RSheafComplex R T) (a r q n : Nat) (h : q + r = n) :
    (resolvedColumn U K a).flip.ιTotal (ComplexShape.up Nat) q r n h ≫
      ((resolvedColumn U K a).totalFlipIso (ComplexShape.up Nat)).hom.f n =
        (-1 : Int) ^ (r * q) • (resolvedColumn U K a).ιTotal (ComplexShape.up Nat)
          r q n (by change r + q = n; omega) := by
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  change ((-1 : Intˣ) ^ (r * q)) • _ = _
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

example (q : Nat) : (-1 : Int) ^ (0 * q) = 1 := by simp

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (a q : Nat) (J : Projective.FiniteOrderedCech.Index I a) (hJ : inter U J = ⊥) :
    QuasiIso (CechOpenResolution.ambientSectionAugmentation ⊥ (K.X q)) := by
  have hh := CechOpenResolution.ambientSectionAugmentation_quasiIso
    (inter U J) (K.X q) (h q a J)
  rw [hJ] at hh
  exact hh

example [IsEmpty I] (U : FinOpenCover T I) (K : RSheafComplex R T) :
    QuasiIso (cechUnit U K) := by
  apply cechUnit_isQIso U K
  intro q a J n hn
  obtain ⟨i, _⟩ := J.val.property
  exact isEmptyElim i

example [IsEmpty T] (K : RSheafComplex R T) (n : Nat) :
    (cech (⟨Empty.elim, Subsingleton.elim _ _⟩ : FinOpenCover T Empty) K).homology n ≅
      HyperH K n := by
  apply cechComparison
  intro q a J k hk
  obtain ⟨i, _⟩ := J.val.property
  exact Empty.elim i

example (U : FinOpenCover T I) (V : Opens T) (a : Nat)
    (J : Projective.FiniteOrderedCech.Index I a) :
    inter (U.restrict V) J = (Opens.map (CechOpenResolution.inclusion V)).obj (inter U J) :=
  inter_restrict U V a J

namespace CechAdditiveComparisonEndpoint

open AlgebraicGeometry

theorem actual_restriction_homology (U : FinOpenCover T I) (K : RSheafComplex R T) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (godementRestriction U K) n) := by
  have := godementRestriction_isQIso U K
  infer_instance

theorem intrinsic_affine_augmentation {X : Scheme.{0}}
    (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens) (hV : IsAffineOpen V)
    (M : X.Modules) (hM : M.IsQuasicoherent) :
    QuasiIso (Godement.sectionAugmentation (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pX).obj M))) := by
  let N : RSheaf R (TopCat.of V) := V.sheafRestrict.obj ((baseLinear pX).obj M)
  change QuasiIso (Godement.sectionAugmentation N)
  have vanish (n : Nat) (hn : 0 < n) : Subsingleton (SheafH (R := R) (T := TopCat.of V) N n) := by
    let e : SheafH (R := R) (T := TopCat.of V) N n ≃+
        Sheaf.H.{0} ((moduleSheafToAbelian V.toScheme).obj (M.restrict V.ι)) n :=
      (godementSheafHComparison (R := R) (T := TopCat.of V) N n).trans
        (sheafHCongr (moduleSheafOpenRestrictIso V M).symm n)
    have := affine_open_quasicoherent_acyclic.{0,0} X V hV M hM n hn
    exact e.injective.subsingleton
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => infer_instance
  | succ n =>
    have := vanish (n + 1) (by omega)
    have hz : IsZero (((sectionResolutionFunctor R (TopCat.of V)).obj N).homology
        (n + 1)) := IsZero.of_iso (ModuleCat.isZero_of_subsingleton (SheafH N (n + 1)))
          (HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso N) (n + 1)).symm
    apply (quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up Nat) 0 _ _ (by omega))).2
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz

example {X : Scheme.{0}} (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (K : RSheafComplex R (TopCat.of X))
    (M : Nat → X.Modules) (hK : ∀ q, K.X q = (baseLinear pX).obj (M q))
    (hM : ∀ q, (M q).IsQuasicoherent)
    (hU : ∀ (a : Nat) (J : Projective.FiniteOrderedCech.Index I a), IsAffineOpen (inter U J)) :
    QuasiIso (cechUnit U K) :=
  cechUnit_isQIso U K (acyclicOn_of_affine_quasicoherent pX U K M hK hM hU)

end CechAdditiveComparisonEndpoint

example (U : FinOpenCover T I) (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap U f ≫ cechRestrict U V L =
      cechRestrict U V K ≫ cechMap (U.restrict V) (restrictComplexMap V f) :=
  cechRestrict_naturality U V f

example (U : FinOpenCover T I) (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodementMap U f ≫ cechGodementRestrict U V L =
      cechGodementRestrict U V K ≫ cechGodementMap (U.restrict V) (restrictComplexMap V f) :=
  cechGodementRestrict_naturality U V f

example (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    f ≫ restrictionUnitComplex V L = restrictionUnitComplex V K ≫
      (rSheafComplexPushforward R (CechOpenResolution.inclusion V)).map (restrictComplexMap V f) :=
  restrictionUnitComplex_naturality V f

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    cech U K ≅ cech (U.reindex e) K := cechReindexIso U e K

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    cechGodement U K ≅ cechGodement (U.reindex e) K := cechGodementReindexIso U e K

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T)
    (hK : AcyclicOn U K) (n : Nat) :
    HomologicalComplex.homologyMap (cechReindexIso U e K).hom n ≫
      (cechComparison (U.reindex e) K ((acyclicOn_reindex_iff U e K).2 hK) n).hom =
        (cechComparison U K hK n).hom := cechComparison_reindex U e K hK n

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    (cechReindexIso U (OrderIso.refl I) K).hom = 𝟙 _ ∧
      (cechGodementReindexIso U (OrderIso.refl I) K).hom = 𝟙 _ :=
  ⟨cechReindex_refl U K, cechGodementReindex_refl U K⟩

example {J L : Type} [Fintype J] [LinearOrder J] [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ (cechReindexIso (U.reindex e) f K).hom =
      (cechReindexIso U (e.trans f) K).hom := cechReindex_trans U e f K

example {J L : Type} [Fintype J] [LinearOrder J] [Fintype L] [LinearOrder L]
    (U : FinOpenCover T I) (e : I ≃o J) (f : J ≃o L) (K : RSheafComplex R T) :
    (cechGodementReindexIso U e K).hom ≫ (cechGodementReindexIso (U.reindex e) f K).hom =
      (cechGodementReindexIso U (e.trans f) K).hom := cechGodementReindex_trans U e f K

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    AcyclicOn (U.restrict V) (restrictComplex V K) ↔
      ∀ (q a : Nat) (s : Projective.FiniteOrderedCech.Index I a) (n : Nat), 0 < n →
        Subsingleton (SheafH (R := R)
          (T := TopCat.of (V.isOpenEmbedding.functor.obj (inter (U.restrict V) s)))
          (((V.isOpenEmbedding.functor.obj (inter (U.restrict V) s)).sheafRestrict
            (C := ModuleCat R)).obj (K.X q)) n) := acyclicOn_restrict_iff U V K

example {J : Type} [Fintype J] [LinearOrder J] (e : I ≃o J)
    (s : Finset I) (i : I) :
    Projective.FiniteOrderedCech.sign R (s.map e.toEquiv.toEmbedding) (e i) =
      Projective.FiniteOrderedCech.sign R s i := CechAdditiveComparison.reindex_sign e s i

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap U f ≫ (cechReindexIso U e L).hom =
      (cechReindexIso U e K).hom ≫ cechMap (U.reindex e) f := cechReindex_naturality U e f

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechGodementMap U f ≫ (cechGodementReindexIso U e L).hom =
      (cechGodementReindexIso U e K).hom ≫ cechGodementMap (U.reindex e) f :=
  cechGodementReindex_naturality U e f

example (V : Opens T) {K L : RSheafComplex R T} (f : K ⟶ L) :
    (RGammaFunctor R T).map f ≫
      Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V L) =
    Godement.rGammaPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) ≫
      (RGammaFunctor R (TopCat.of V)).map (restrictComplexMap V f) :=
  rGammaRestrict_naturality V f

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    cechRestrict U V K ≫ cechNestedRestrict U V W h K = cechRestrict U W K :=
  cechRestrict_comp U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    cechGodementRestrict U V K ≫ cechGodementNestedRestrict U V W h K =
      cechGodementRestrict U W K := cechGodementRestrict_comp U V W h K

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechNestedRestrict U V V le_rfl K = 𝟙 _ ∧
      cechGodementNestedRestrict U V V le_rfl K = 𝟙 _ :=
  ⟨cechNestedRestrict_id U V K, cechGodementNestedRestrict_id U V K⟩

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (V : Opens T) (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ cechRestrict (U.reindex e) V K =
      cechRestrict U V K ≫ (cechReindexIso (U.restrict V) e (restrictComplex V K)).hom :=
  cechReindex_restrict U e V K

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    (cechReindexIso U e K).hom ≫ (cechReindexIso U e K).inv = 𝟙 _ ∧
      (cechReindexIso U e K).inv ≫ (cechReindexIso U e K).hom = 𝟙 _ :=
  ⟨(cechReindexIso U e K).hom_inv_id, (cechReindexIso U e K).inv_hom_id⟩

example {J : Type} [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (e : I ≃o J) (K : RSheafComplex R T) :
    (cechGodementReindexIso U e K).hom ≫ (cechGodementReindexIso U e K).inv = 𝟙 _ ∧
      (cechGodementReindexIso U e K).inv ≫ (cechGodementReindexIso U e K).hom = 𝟙 _ :=
  ⟨(cechGodementReindexIso U e K).hom_inv_id, (cechGodementReindexIso U e K).inv_hom_id⟩

example (U : FinOpenCover T I) (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    cechNestedRestrict U V W hWV K ≫ cechNestedRestrict U W Z hZW K =
      cechNestedRestrict U V Z (hZW.trans hWV) K := cechNestedRestrict_comp U V W Z hWV hZW K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    cechNestedRestrict U V W h K ≫ cechUnit (U.restrict W) (restrictComplex W K) =
      cechUnit (U.restrict V) (restrictComplex V K) ≫ cechGodementNestedRestrict U V W h K :=
  cechUnit_nestedRestrict U V W h K

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    cechRestrict U ⊤ K ≫ (cechRestrictTopIso U K).inv = 𝟙 _ ∧
      cechGodementRestrict U ⊤ K ≫ (cechGodementRestrictTopIso U K).inv = 𝟙 _ :=
  ⟨cechRestrict_id U K, cechGodementRestrict_id U K⟩

example (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) (n : Nat) :
    (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) n).comp
        (hyperHPullback (CechOpenResolution.inclusion V) (restrictionUnitComplex V K) n) =
      hyperHPullback (CechOpenResolution.inclusion W) (restrictionUnitComplex W K) n :=
  hyperHRestrict_comp V W h K n

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T)
    (hV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechNestedRestrict U V W h K) n ≫
      (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom ≫
      ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
        (nestedRestrictionUnitComplex V W h K) n) := cechComparison_nestedRestrict U V W h K hV hW n

example (V : Opens T) (W : Opens (TopCat.of V)) (M : RSheaf R T) (n : Nat)
    (x : SheafH (R := R) (T := TopCat.of W)
      ((W.sheafRestrict (C := ModuleCat R)).obj ((V.sheafRestrict (C := ModuleCat R)).obj M)) n) :
    (CechAdditiveComparison.openImageCohomologyEquiv V W M n).symm
      (CechAdditiveComparison.openImageCohomologyEquiv V W M n x) = x :=
  (CechAdditiveComparison.openImageCohomologyEquiv V W M n).symm_apply_apply x

example (U : FinOpenCover T I) (V : Opens T) (a : Nat)
    (s : Projective.FiniteOrderedCech.Index I a) :
    V.isOpenEmbedding.functor.obj (inter (U.restrict V) s) = V ⊓ inter U s :=
  inter_restrict_image U V a s

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn (U.restrict ⊤) (restrictComplex ⊤ K) ↔ AcyclicOn U K :=
  acyclicOn_restrict_top_iff U K

example (K : RSheafComplex R T) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion ⊤)
      (restrictionUnitComplex ⊤ K) n) ≫ (hyperHRestrictTopIso K n).inv = 𝟙 _ :=
  hyperHRestrict_id K n

example (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    (restrictComplexCompIso V W h K).hom ≫ (restrictComplexCompIso V W h K).inv = 𝟙 _ ∧
      (restrictComplexCompIso V W h K).inv ≫ (restrictComplexCompIso V W h K).hom = 𝟙 _ :=
  ⟨(restrictComplexCompIso V W h K).hom_inv_id, (restrictComplexCompIso V W h K).inv_hom_id⟩

example {J : Type} [Fintype J] [LinearOrder J] (e : I ≃o J) (a : Nat)
    (s : Projective.FiniteOrderedCech.Index I (a + 1)) (i : s.val.val) :
    CechAdditiveComparison.indexReindex e a (s.face i) =
      (CechAdditiveComparison.indexReindex e (a + 1) s).face
        ⟨e i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩ :=
  CechAdditiveComparison.indexReindex_face e a s i

example [IsEmpty I] (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodementRestrict U V K ≫ cechGodementNestedRestrict U V W h K =
      cechGodementRestrict U W K := cechGodementRestrict_comp U V W h K

example (V : Opens T) (K : RSheafComplex R T) :
    nestedRestrictionUnitComplex V ⊥ bot_le K ≫
      (rSheafComplexPushforward R (CechOpenResolution.nestedInclusion V ⊥ bot_le)).map
        (nestedRestrictionUnitComplex ⊥ ⊥ le_rfl K) =
      nestedRestrictionUnitComplex V ⊥ bot_le K :=
  nestedRestrictionUnitComplex_comp V ⊥ ⊥ bot_le le_rfl K

namespace CechLiteralRestrictionEndpoint

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Projective.GeometricCohomology CechAdditiveComparison

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cech ((U.restrict V).restrict ((Opens.map (CechOpenResolution.inclusion V)).obj W))
      (restrictComplex ((Opens.map (CechOpenResolution.inclusion V)).obj W)
        (restrictComplex V K)) ≅ cech (U.restrict W) (restrictComplex W K) :=
  cechRestrictCompIso U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodement
      ((U.restrict V).restrict ((Opens.map (CechOpenResolution.inclusion V)).obj W))
      (restrictComplex ((Opens.map (CechOpenResolution.inclusion V)).obj W)
        (restrictComplex V K)) ≅ cechGodement (U.restrict W) (restrictComplex W K) :=
  cechGodementRestrictCompIso U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechRestrict (U.restrict V) ((Opens.map (CechOpenResolution.inclusion V)).obj W)
      (restrictComplex V K) ≫ (cechRestrictCompIso U V W h K).hom =
        cechNestedRestrict U V W h K := cechRestrict_literal_comp U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechGodementRestrict (U.restrict V)
      ((Opens.map (CechOpenResolution.inclusion V)).obj W) (restrictComplex V K) ≫
      (cechGodementRestrictCompIso U V W h K).hom =
        cechGodementNestedRestrict U V W h K :=
  cechGodementRestrict_literal_comp U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechRestrictCompIso U V W h K).hom ≫ cechUnit (U.restrict W) (restrictComplex W K) =
      cechUnit
        ((U.restrict V).restrict ((Opens.map (CechOpenResolution.inclusion V)).obj W))
        (restrictComplex ((Opens.map (CechOpenResolution.inclusion V)).obj W)
          (restrictComplex V K)) ≫ (cechGodementRestrictCompIso U V W h K).hom :=
  cechUnit_restrictCompIso U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    {K L : RSheafComplex R T} (f : K ⟶ L) :
    cechMap
      ((U.restrict V).restrict ((Opens.map (CechOpenResolution.inclusion V)).obj W))
      (restrictComplexMap ((Opens.map (CechOpenResolution.inclusion V)).obj W)
        (restrictComplexMap V f)) ≫ (cechRestrictCompIso U V W h L).hom =
      (cechRestrictCompIso U V W h K).hom ≫
        cechMap (U.restrict W) (restrictComplexMap W f) :=
  cechRestrictCompIso_naturality U V W h f

example {J : Type} [Fintype J] [LinearOrder J] (U : FinOpenCover T I)
    (e : I ≃o J) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) :
    (cechReindexIso
      ((U.restrict V).restrict ((Opens.map (CechOpenResolution.inclusion V)).obj W)) e
      (restrictComplex ((Opens.map (CechOpenResolution.inclusion V)).obj W)
        (restrictComplex V K))).hom ≫ (cechRestrictCompIso (U.reindex e) V W h K).hom =
      (cechRestrictCompIso U V W h K).hom ≫
        (cechReindexIso (U.restrict W) e (restrictComplex W K)).hom :=
  cechRestrictCompIso_reindex U e V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (rGammaRestrictCompIso V W h K).hom ≫
      godementRestriction (U.restrict W) (restrictComplex W K) =
    godementRestriction ((U.restrict V).restrict (restrictionPreimage V W))
      (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) ≫
        (cechGodementRestrictCompIso U V W h K).hom :=
  godementRestriction_restrictCompIso U V W h K

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    cechRestrict (U.restrict V) (restrictionPreimage V V) (restrictComplex V K) ≫
      (cechRestrictCompIso U V V le_rfl K).hom = 𝟙 _ :=
  cechRestrict_literal_id U V K

example (U : FinOpenCover T I) (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    (cechRestrict (U.restrict V) (restrictionPreimage V W) (restrictComplex V K) ≫
      (cechRestrictCompIso U V W hWV K).hom) ≫
      (cechRestrict (U.restrict W) (restrictionPreimage W Z) (restrictComplex W K) ≫
        (cechRestrictCompIso U W Z hZW K).hom) =
    cechRestrict (U.restrict V) (restrictionPreimage V Z) (restrictComplex V K) ≫
      (cechRestrictCompIso U V Z (hZW.trans hWV) K).hom :=
  cechRestrict_literal_trans U V W Z hWV hZW K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T)
    (hB : AcyclicOn ((U.restrict V).restrict (restrictionPreimage V W))
      (restrictComplex (restrictionPreimage V W) (restrictComplex V K)))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap (cechRestrictCompIso U V W h K).hom n ≫
      (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison ((U.restrict V).restrict (restrictionPreimage V W))
      (restrictComplex (restrictionPreimage V W) (restrictComplex V K)) hB n).hom ≫
        HomologicalComplex.homologyMap (rGammaRestrictCompIso V W h K).hom n :=
  cechComparison_restrictCompIso U V W h K hB hW n

example (U : FinOpenCover T I) (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    cechNestedRestrict (U.restrict V) (restrictionPreimage V W) (restrictionPreimage V Z)
      (fun _ hx => hZW hx) (restrictComplex V K) ≫
        (cechRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechRestrictCompIso U V W hWV K).hom ≫ cechNestedRestrict U W Z hZW K :=
  cechRestrictCompIso_nested U V W Z hWV hZW K

example (U : FinOpenCover T I) (V W Z : Opens T) (hWV : W ≤ V) (hZW : Z ≤ W)
    (K : RSheafComplex R T) :
    cechGodementNestedRestrict (U.restrict V)
      (restrictionPreimage V W) (restrictionPreimage V Z)
      (fun _ hx => hZW hx) (restrictComplex V K) ≫
        (cechGodementRestrictCompIso U V Z (hZW.trans hWV) K).hom =
    (cechGodementRestrictCompIso U V W hWV K).hom ≫
      cechGodementNestedRestrict U W Z hZW K :=
  cechGodementRestrictCompIso_nested U V W Z hWV hZW K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    cechRestrict U V K ≫
      (cechRestrict (U.restrict V) (restrictionPreimage V W) (restrictComplex V K) ≫
        (cechRestrictCompIso U V W h K).hom) = cechRestrict U W K :=
  cechRestrict_comp_literal U V W h K

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V)
    (K : RSheafComplex R T) :
    (cechRestrictCompIso U V W h K).hom ≫ (cechRestrictCompIso U V W h K).inv = 𝟙 _ ∧
      (cechRestrictCompIso U V W h K).inv ≫ (cechRestrictCompIso U V W h K).hom = 𝟙 _ ∧
    (cechGodementRestrictCompIso U V W h K).hom ≫
      (cechGodementRestrictCompIso U V W h K).inv = 𝟙 _ ∧
    (cechGodementRestrictCompIso U V W h K).inv ≫
      (cechGodementRestrictCompIso U V W h K).hom = 𝟙 _ :=
  ⟨(cechRestrictCompIso U V W h K).hom_inv_id,
    (cechRestrictCompIso U V W h K).inv_hom_id,
    (cechGodementRestrictCompIso U V W h K).hom_inv_id,
    (cechGodementRestrictCompIso U V W h K).inv_hom_id⟩

example (U : FinOpenCover T I) (V : Opens T) (K : RSheafComplex R T) :
    (cechGodementRestrictCompIso U V ⊥ bot_le K).inv ≫
      (cechGodementRestrictCompIso U V ⊥ bot_le K).hom = 𝟙 _ :=
  (cechGodementRestrictCompIso U V ⊥ bot_le K).inv_hom_id

example (V W : Opens T) (h : W ≤ V) (x : restrictionPreimage V W) :
    ((restrictionSiteIso V W h).hom x).val = x.val.val := rfl

example (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) (n : Nat) :
    HomologicalComplex.homologyMap (rGammaRestrictCompIso V W h K).hom n =
      ModuleCat.ofHom (hyperHPullback (restrictionSiteIso V W h).inv
        (restrictionFlattenComplex V W h K) n) := by
  apply ModuleCat.hom_ext
  rfl

example (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T) (n : Nat) :
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.inclusion (restrictionPreimage V W))
      (restrictionUnitComplex (restrictionPreimage V W) (restrictComplex V K)) n) ≫
      HomologicalComplex.homologyMap (rGammaRestrictCompIso V W h K).hom n =
    ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
      (nestedRestrictionUnitComplex V W h K) n) := hyperHRestrict_literal_comp V W h K n

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T)
    (hV : AcyclicOn (U.restrict V) (restrictComplex V K))
    (hW : AcyclicOn (U.restrict W) (restrictComplex W K)) (n : Nat) :
    HomologicalComplex.homologyMap
      (cechRestrict (U.restrict V) (restrictionPreimage V W) (restrictComplex V K)) n ≫
      HomologicalComplex.homologyMap (cechRestrictCompIso U V W h K).hom n ≫
        (cechComparison (U.restrict W) (restrictComplex W K) hW n).hom =
    (cechComparison (U.restrict V) (restrictComplex V K) hV n).hom ≫
      ModuleCat.ofHom (hyperHPullback (CechOpenResolution.nestedInclusion V W h)
        (nestedRestrictionUnitComplex V W h K) n) :=
  cechComparison_restrict_literal U V W h K hV hW n

example (U : FinOpenCover T I) (V W : Opens T) (h : W ≤ V) (K : RSheafComplex R T)
    (n : Nat) (c : R) (x y : (cech (U.restrict W) (restrictComplex W K)).X n) :
    (cechRestrictCompIso U V W h K).inv.f n (x + c • y) =
      (cechRestrictCompIso U V W h K).inv.f n x +
        c • (cechRestrictCompIso U V W h K).inv.f n y := by
  rw [map_add, map_smul]

end CechLiteralRestrictionEndpoint
