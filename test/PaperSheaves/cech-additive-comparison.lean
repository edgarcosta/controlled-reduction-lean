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
