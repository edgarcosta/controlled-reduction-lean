import PoleReduction.DifferentialForms.CommonResidue.GeometricAdaptedAtlas
import PoleReduction.DifferentialForms.CommonResidue.GeometricGenericFiber
import PoleReduction.Projective.ProjectiveSheafComparison

/-! # The restricted affine cover of the generic complement -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology
open scoped BigOperators

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- The complement removes the supports of the transverse divisor and all boundary labels. -/
def pairComplement : G.X.Opens :=
  ⟨(G.transverse.support : Set G.X)ᶜ ∩ ⋂ j : G.J, ((G.boundary j).support : Set G.X)ᶜ,
    G.transverse.support.isClosed.isOpen_compl.inter
      (isOpen_iInter_of_finite (fun j => (G.boundary j).support.isClosed.isOpen_compl))⟩

private theorem notMem_support_iff_basicOpen (U : G.X.affineOpens)
    (I : G.X.IdealSheafData) (f : AffineSections G.X U)
    (hf : I.ideal U = Ideal.span {f}) {x : G.X} (hx : x ∈ U.val) :
    x ∉ I.support ↔ x ∈ G.X.basicOpen f := by
  classical
  rw [I.mem_support_iff_of_mem hx, hf, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  exact not_not

private theorem mem_basicOpen_mul_prod (U : G.X.affineOpens) (x : G.X)
    (t : AffineSections G.X U) {J : Type} (s : Finset J) (y : J → AffineSections G.X U) :
    x ∈ G.X.basicOpen (t * ∏ j ∈ s, y j) ↔
      x ∈ G.X.basicOpen t ∧ ∀ j ∈ s, x ∈ G.X.basicOpen (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_left_comm, Scheme.basicOpen_mul, Opens.mem_inf, ih]
    simp only [Finset.forall_mem_insert, and_left_comm]

/-- On an adapted affine open the complement is cut out by inverting the product of equations. -/
theorem pairComplement_inf_eq_basicOpen (U : G.X.affineOpens) (c : AdaptedChartOn G U) :
    pairComplement G ⊓ U.val = G.X.basicOpen (c.t * ∏ j, c.y j) := by
  ext x
  by_cases hx : x ∈ U.val
  · change ((x ∉ G.transverse.support ∧ x ∈ ⋂ j : G.J,
      ((G.boundary j).support : Set G.X)ᶜ) ∧ x ∈ U.val) ↔
      x ∈ G.X.basicOpen (c.t * ∏ j, c.y j)
    simp only [hx, and_true, Set.mem_iInter, Set.mem_compl_iff]
    rw [notMem_support_iff_basicOpen G U _ c.t c.transverseIdeal hx,
      mem_basicOpen_mul_prod G U x c.t Finset.univ c.y]
    simp only [Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨ht, ?_⟩
      intro j
      exact (notMem_support_iff_basicOpen G U _ (c.y j) (c.boundaryIdeal j) hx).mp
        (h (c.labels j))
    · rintro ⟨ht, h⟩
      refine ⟨ht, ?_⟩
      intro j
      by_cases hj : j ∈ Set.range c.labels
      · obtain ⟨k, rfl⟩ := hj
        exact (notMem_support_iff_basicOpen G U _ (c.y k) (c.boundaryIdeal k) hx).mpr (h k)
      · apply (notMem_support_iff_basicOpen G U _ 1 ?_ hx).mpr
        · simpa only [Scheme.basicOpen_one] using hx
        · rw [c.omittedIdeal j hj, Ideal.span_singleton_one]
  · exact iff_of_false (fun h => hx h.2) (fun h => hx (G.X.basicOpen_le _ h))

/-- The finite ordered cover on the integral scheme. -/
def orderedAffineCover (A : FiniteAffineCover G) : FinOpenCover (TopCat.of G.X) (Fin A.card) where
  opens i := (A.member i).val
  covers := by
    ext x
    change (x ∈ ⨆ i, (A.member i).val) ↔ x ∈ (⊤ : G.X.Opens)
    simp only [Opens.mem_iSup, Opens.mem_top, iff_true]
    exact A.covers x

theorem orderedAffineCover_inter (A : FiniteAffineCover G)
    (a : Nat) (J : FiniteOrderedCech.Index (Fin A.card) a) :
    GeometricCohomology.inter (orderedAffineCover G A) J = (inter G A J.val).val := by
  rw [inter_val, GeometricCohomology.inter, Finset.inf_eq_iInf, iInf_subtype']
  rfl

section Generic

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The complement in the generic fibre, with its scheme structure as an open. -/
abbrev genericComplement := pairComplement (genericPair G K)

def genericComplementProjection : (genericComplement G K).toScheme ⟶ G.X :=
  (genericComplement G K).ι ≫ genericProjection G K

def genericComplementToBase : (genericComplement G K).toScheme ⟶ Spec (CommRingCat.of K) :=
  (genericComplement G K).ι ≫ (genericPair G K).toBase

theorem genericComplement_base_square :
    genericComplementProjection G K ≫ G.toBase =
      genericComplementToBase G K ≫ scalarExtension R K := by
  simp only [genericComplementProjection, genericComplementToBase, Category.assoc]
  exact congrArg ((genericComplement G K).ι ≫ ·) (generic_base_square G K)

theorem genericComplement_eq_preimage :
    genericComplement G K = (genericProjection G K) ⁻¹ᵁ pairComplement G := by
  ext x
  change ((x ∉ (genericPair G K).transverse.support) ∧ x ∈ ⋂ j : G.J,
      (((genericPair G K).boundary j).support : Set (genericPair G K).X)ᶜ) ↔
    (((genericProjection G K).base x ∉ G.transverse.support) ∧
      (genericProjection G K).base x ∈ ⋂ j : G.J, ((G.boundary j).support : Set G.X)ᶜ)
  have h (I : G.X.IdealSheafData) :
      x ∈ (I.comap (genericProjection G K)).support ↔
        (genericProjection G K).base x ∈ I.support := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  simp only [genericPair_transverse, genericPair_boundary, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun hx => ⟨fun hd => hx.1 ((h G.transverse).mpr hd),
      fun j hj => hx.2 j ((h (G.boundary j)).mpr hj)⟩,
    fun hx => ⟨fun hd => hx.1 ((h G.transverse).mp hd),
      fun j hj => hx.2 j ((h (G.boundary j)).mp hj)⟩⟩

/-- Pulling an adapted affine open back to the generic complement preserves affineness. -/
theorem genericComplement_preimage_isAffineOpen (U : G.X.affineOpens) (c : AdaptedChartOn G U) :
    IsAffineOpen ((genericComplementProjection G K) ⁻¹ᵁ U.val) := by
  let g : (genericPair G K).X ⟶ G.X := genericProjection G K
  let V := genericComplement G K
  let H : G.X.Opens := pairComplement G ⊓ U.val
  have hH : IsAffineOpen H := by
    rw [show H = _ from pairComplement_inf_eq_basicOpen G U c]
    exact U.property.basicOpen _
  have hpre : IsAffineOpen (g ⁻¹ᵁ H) := (genericOpen G K ⟨H, hH⟩).property
  have hle : g ⁻¹ᵁ H ≤ V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    change g ⁻¹ᵁ H ≤ genericComplement G K
    rw [genericComplement_eq_preimage]
    exact g.preimage_mono inf_le_left
  have h := hpre.preimage_of_isOpenImmersion V.ι hle
  convert h using 1
  ext x
  change (g.base (V.ι.base x) ∈ U.val) ↔
    (g.base (V.ι.base x) ∈ pairComplement G ∧ g.base (V.ι.base x) ∈ U.val)
  have hx : g.base (V.ι.base x) ∈ pairComplement G := by
    change V.ι.base x ∈ g ⁻¹ᵁ pairComplement G
    rw [← genericComplement_eq_preimage]
    exact x.property
  exact ⟨fun hu => ⟨hx, hu⟩, And.right⟩

/-- The original ordered indices give a cover on the generic complement. -/
def genericComplementCover (A : FiniteAdaptedAtlas G) :
    FinOpenCover (TopCat.of (genericComplement G K).toScheme) (Fin A.card) :=
  ProjectiveCoefficientCech.pullbackCover (orderedAffineCover G A.toFiniteAffineCover)
    (genericComplementProjection G K).base

theorem genericComplementCover_affine (A : FiniteAdaptedAtlas G) (a : Nat)
    (J : FiniteOrderedCech.Index (Fin A.card) a) :
    IsAffineOpen (GeometricCohomology.inter (genericComplementCover G K A) J) := by
  let U := orderedAffineCover G A.toFiniteAffineCover
  change IsAffineOpen (J.val.val.inf (ProjectiveCoefficientCech.pullbackCover U
    (genericComplementProjection G K).base).opens)
  rw [ProjectiveCoefficientCech.pullback_inf]
  change IsAffineOpen ((genericComplementProjection G K) ⁻¹ᵁ GeometricCohomology.inter U J)
  rw [orderedAffineCover_inter]
  exact genericComplement_preimage_isAffineOpen G K _ (Classical.choice (inter_good G A J.val))

end Generic

end Projective.CommonResidue.GeometricSNC
