import PoleReduction.DifferentialForms.CommonResidue.GeometricBoundedGeneric
import PoleReduction.DifferentialForms.CommonResidue.GeometricComplementCover
import PoleReduction.DifferentialForms.CommonResidue.GeometricOrdinaryToLog

/-! # Restriction of the bounded pole complex to ordinary forms on the generic complement -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem pairComplement_units (j : (pairAugmentedBoundary G).J) :
    ((flatPullbackBoundary (pairAugmentedBoundary G) (pairComplement G).ι).component j).val =
      ⊤ := by
  rw [flatPullbackBoundary_component_val]
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change ((pairComplement G).ι.base x) ∈
    (((pairAugmentedBoundary G).component j).val.support : Set G.X) ↔ False
  cases j with
  | none =>
    change ((pairComplement G).ι.base x) ∈ G.transverse.support ↔ False
    exact iff_false_intro (fun h => x.property.1 h)
  | some i =>
    change ((pairComplement G).ι.base x) ∈ (G.boundary i).support ↔ False
    exact iff_false_intro (fun h => (Set.mem_iInter.mp x.property.2 i) h)

private theorem pairComplement_missesTransverse (x : G.transverse.subscheme) :
    (closedInclusion G.transverse).base x ∉ pairComplement G := by
  intro hx
  apply hx.1
  change G.transverse.subschemeι x ∈ (G.transverse.support : Set G.X)
  rw [← G.transverse.range_subschemeι]
  exact ⟨x, rfl⟩

private def restrictBaseLinearIso (V : G.X.Opens) (F : G.X.Modules) :
    (V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear G.toBase).obj F) ≅
      (baseLinear (V.ι ≫ G.toBase)).obj (F.restrict V.ι) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U =>
    (baseLinearRestrictSections G.toBase V.ι F U.unop).toModuleIso) (by intros; rfl))

private theorem restrictOrdinaryToLog_isIso (q : Nat) :
    IsIso ((restrictComplexMap (pairComplement G) (ordinaryToAugmentedLog G)).f q) := by
  let V := pairComplement G
  let f := ordinaryToAugmentedLogSheaf G q
  let F := baseLinear (V.ι ≫ G.toBase)
  let : IsIso ((Scheme.Modules.restrictFunctor V.ι).map f) :=
    restrict_exteriorCotangentToLog_isIso G.toBase (pairAugmentedBoundary G) V.ι
      (pairComplement_units G) q
  let e := restrictBaseLinearIso G V (omega G.toBase q)
  let e' := restrictBaseLinearIso G V (L G q)
  let g := (V.sheafRestrict (C := ModuleCat R)).map ((baseLinear G.toBase).map f)
  change IsIso g
  have hg : g = e.hom ≫ F.map ((Scheme.Modules.restrictFunctor V.ι).map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [hg]
  infer_instance

private theorem logToE_injective_open (V : G.X.Opens) (q : Nat) :
    Function.Injective (logToE G V q) := by
  intro a b h
  apply adaptedSections_ext G (L G q) V
  intro c hc
  apply logToE_injective G c.U q
  rw [← logToE_restrict_open G hc, h, logToE_restrict_open]

private theorem restrictLogToMeromorphic_isIso (q : Nat) :
    IsIso ((restrictComplexMap (pairComplement G) (logarithmicToMeromorphic G)).f q) := by
  let V := pairComplement G
  let f := (restrictComplexMap V (logarithmicToMeromorphic G)).f q
  let (U : (Opens (TopCat.of V))ᵒᵖ) : IsIso (f.hom.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let W : G.X.Opens := V.isOpenEmbedding.functor.obj U.unop
    have hWV : W ≤ V := by
      rintro x ⟨y, hy, rfl⟩
      exact y.property
    change Function.Bijective (logToE G W q)
    exact ⟨logToE_injective_open G W q, logToE_surjective_open_of_missesDivisor G W
      (fun x hx => pairComplement_missesTransverse G x (hWV hx)) q⟩
  let : IsIso f.hom := NatIso.isIso_of_isIso_app f.hom
  let e := ObjectProperty.isoMk _ (asIso f.hom)
  change IsIso e.hom
  infer_instance

/-- On the complement the meromorphic complex is the ordinary de Rham complex. -/
def meromorphicComplementIso :
    restrictComplex (pairComplement G) (meromorphicDeRham G) ≅
      deRham ((pairComplement G).ι ≫ G.toBase) := by
  let V := pairComplement G
  letI (q : Nat) : IsIso ((restrictComplexMap V (ordinaryToAugmentedLog G)).f q) :=
    restrictOrdinaryToLog_isIso G q
  letI (q : Nat) : IsIso ((restrictComplexMap V (logarithmicToMeromorphic G)).f q) :=
    restrictLogToMeromorphic_isIso G q
  letI : IsIso (restrictComplexMap V (ordinaryToAugmentedLog G)) :=
    HomologicalComplex.Hom.isIso_of_components _
  letI : IsIso (restrictComplexMap V (logarithmicToMeromorphic G)) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact (asIso (restrictComplexMap V (logarithmicToMeromorphic G))).symm ≪≫
    (asIso (restrictComplexMap V (ordinaryToAugmentedLog G))).symm ≪≫ openDeRhamIso G.toBase V

/-- On the complement, regular forms in degree above the relative dimension vanish. -/
theorem complement_forms_above_dimension :
    Subsingleton (SecR ((pairComplement G).ι ≫ G.toBase)
      (omega ((pairComplement G).ι ≫ G.toBase) (n + 1)) ⊤) := by
  let V := pairComplement G
  let : Subsingleton (ES G V (n + 1)) :=
    ⟨fun x y => by
      apply adaptedSections_ext G (E G (n + 1)) V
      intro c hc
      let := meromorphic_sections_above_dimension G c.U
      exact Subsingleton.elim _ _⟩
  let i := CechOpenResolution.restrictedSectionsIso V ((meromorphicDeRham G).X (n + 1))
  let e := (HomologicalComplex.eval _ _ (n + 1)).mapIso (meromorphicComplementIso G)
  let j := (rSections R (TopCat.of V)).mapIso e
  refine ⟨fun a b => (i ≪≫ j).toLinearEquiv.symm.injective ?_⟩
  exact Subsingleton.elim (α := ES G V (n + 1)) _ _

private def meromorphicComplementRestriction :
    meromorphicDeRham G ⟶
      (rSheafComplexPushforward R (pairComplement G).ι.base).obj
        (deRham ((pairComplement G).ι ≫ G.toBase)) :=
  restrictionUnitComplex (pairComplement G) (meromorphicDeRham G) ≫
    (rSheafComplexPushforward R (pairComplement G).ι.base).map
      (meromorphicComplementIso G).hom

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Pull back a bounded section to its ordinary differential form on the generic complement. -/
def boundedToGenericComplement :
    boundedDeRham G ⟶ (rSheafComplexPushforward R (genericComplementProjection G K).base).obj
      ((CechCoefficients.forgetComplex (algebraMap R K)
        (TopCat.of (genericComplement G K).toScheme)).obj
        (deRham (genericComplementToBase G K))) :=
  genericBoundedPullback G K ≫ (rSheafComplexPushforward R (genericProjection G K).base).map
    ((CechCoefficients.forgetComplex (algebraMap R K) (TopCat.of (genericPair G K).X)).map
      (boundedToMeromorphic (genericPair G K) ≫ meromorphicComplementRestriction (genericPair G K)))

end Projective.CommonResidue.GeometricSNC
