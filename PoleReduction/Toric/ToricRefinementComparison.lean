import PoleReduction.Toric.ToricChartSections
import PoleReduction.Toric.ToricAdaptedCover
import PoleReduction.DifferentialForms.FiniteOrderedCech.CoverComparison
import PoleReduction.Projective.FiniteLocalizationCechExactness

/-!
# Coefficient sections on effective toric refinements

For a face-nondegenerate Laurent polynomial on a complete smooth fan over a domain,
the nonzero adapted pieces cover each chart. Finite denominator clearing gives the
mixed-cover comparison for their coefficient sections.
-/

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

include hR

private theorem comparison_overlapElement_ne_zero (c d : F.Cone) :
    F.overlapElement c d ≠ 0 := by
  unfold overlapElement
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)

private theorem comparison_overlap_algebraMap_injective (c d : F.Cone) :
    Function.Injective (algebraMap (MvPolynomial σ R)
      (Localization.Away (F.overlapElement c d))) :=
  IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (F.comparison_overlapElement_ne_zero c d))

private theorem comparison_transition_injective (c d : F.Cone) :
    Function.Injective (F.transition c d) := by
  have hi : Function.Injective (F.overlapHom c d) := by
    intro x y hxy
    have h := congrArg (F.overlapHom d c) hxy
    change ((F.overlapHom d c).comp (F.overlapHom c d)) x =
      ((F.overlapHom d c).comp (F.overlapHom c d)) y at h
    simpa only [F.overlapHom_comp_overlapHom c d, AlgHom.id_apply] using h
  intro p q hpq
  apply F.comparison_overlap_algebraMap_injective d c
  apply hi
  simpa [overlapHom, IsLocalization.Away.liftAlgHom_apply] using hpq

abbrev RationalFunctions := FractionRing (AddMonoidAlgebra R (σ → ℤ))

/-- Zero defining polynomials give empty opens and are omitted from this subcover. -/
abbrev EffectivePiece := {a : F.Piece // a.element ≠ 0}

instance effectivePieceFintype : Fintype F.EffectivePiece := Fintype.ofFinite _

theorem effectivePiece_nonempty : Nonempty F.EffectivePiece := by
  obtain ⟨c, _⟩ := F.complete 0
  refine ⟨⟨F.fixedPiece c, ?_⟩⟩
  rw [F.fixedPiece_element]
  have hf : f ≠ 0 := by
    intro h
    have hv := F.vertex_mem c
    simp [h] at hv
  intro he
  have h := F.chartToLaurent_equation c
  rw [he, map_zero] at h
  exact (mul_ne_zero (by simp) hf) h.symm

theorem effective_pieces_cover (hf : FaceNondegenerate f) (c : F.Cone) :
    Ideal.span (Set.range fun a : {i : CoverIndex σ //
      coverElement (F.equation c) i.1.1 i.1.2 ≠ 0} =>
        coverElement (F.equation c) a.val.1.1 a.val.1.2) = ⊤ := by
  classical
  apply top_unique
  rw [← F.span_pieces_eq_top hf c]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  dsimp only
  by_cases hi : coverElement (F.equation c) i.1.1 i.1.2 = 0
  · rw [hi]
    exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩

def effectiveInter (V : NonemptySet F.EffectivePiece) : NonemptySet F.Piece :=
  ⟨V.val.image Subtype.val, V.property.image _⟩

theorem pieceElement_ne_zero (c : F.Cone) (a : F.EffectivePiece) :
    F.pieceElement c a.val ≠ 0 := by
  have ho := F.comparison_overlapElement_ne_zero c a.val.cone
  let : IsDomain (Localization.Away (F.overlapElement c a.val.cone)) :=
    Localization.Away.isDomain ho
  unfold pieceElement
  apply mul_ne_zero ho
  intro hn
  have hs := IsLocalization.Away.sec_spec (F.overlapElement c a.val.cone)
    (F.transition c a.val.cone a.val.element)
  rw [hn, map_zero] at hs
  have hd : algebraMap (MvPolynomial σ R)
      (Localization.Away (F.overlapElement c a.val.cone))
      (F.overlapElement c a.val.cone ^
        (IsLocalization.Away.sec (F.overlapElement c a.val.cone)
          (F.transition c a.val.cone a.val.element)).2) ≠ 0 := by
    simpa only [map_pow] using
      (IsLocalization.Away.algebraMap_pow_isUnit
        (S := Localization.Away (F.overlapElement c a.val.cone))
        (F.overlapElement c a.val.cone)
        (IsLocalization.Away.sec (F.overlapElement c a.val.cone)
          (F.transition c a.val.cone a.val.element)).2).ne_zero
  have hz := (mul_eq_zero.mp hs).resolve_right hd
  apply a.property
  apply F.comparison_transition_injective c a.val.cone
  simpa using hz

theorem effectiveInterElement_ne_zero (V : NonemptySet F.EffectivePiece) :
    F.interElement (F.effectiveInter V) ≠ 0 := by
  unfold interElement
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  change a ∈ V.val.image Subtype.val at ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
  exact F.pieceElement_ne_zero _ b

theorem isUnit_chartToFraction (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0) :
    IsUnit (algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (F.chartToLaurent c g)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply hg
  apply F.chartToLaurent_injective c
  apply IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ))
  simpa using h

def chartToFraction (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0) :
    Localization.Away g →ₐ[R] RationalFunctions (R := R) (σ := σ) :=
  IsLocalization.Away.liftAlgHom g
    (f := (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))).comp (F.chartToLaurent c))
    (F.isUnit_chartToFraction c g hg)

theorem chartToFraction_injective (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0) :
    Function.Injective (F.chartToFraction c g hg) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers g) (Localization.Away g)
    (F.chartToFraction c g hg).toRingHom
  intro p hp
  change IsLocalization.Away.lift g (F.isUnit_chartToFraction c g hg)
    (algebraMap (MvPolynomial σ R) (Localization.Away g) p) = 0 at hp
  erw [IsLocalization.Away.lift_eq] at hp
  have hz : p = 0 := by
    apply F.chartToLaurent_injective c
    apply IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))
    simpa using hp
  simp [hz]

def fractionSections (m : ℕ) (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0) :
    Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  LinearMap.range ((LinearMap.mulLeft R
    (algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1))).comp
        (F.chartToFraction c g hg).toLinearMap)

def effectiveNumeratorSections (m : ℕ) (V : NonemptySet F.EffectivePiece) :
    Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  F.fractionSections m (F.rep (F.effectiveInter V)).cone
    (F.interElement (F.effectiveInter V)) (F.effectiveInterElement_ne_zero V)

def mixedElement (I : NonemptySet F.Cone) (J : NonemptySet F.EffectivePiece) :
    MvPolynomial σ R :=
  F.maximalInterElement I (F.rep (F.effectiveInter J)).cone *
    F.interElement (F.effectiveInter J)

theorem mixedElement_ne_zero (I : NonemptySet F.Cone) (J : NonemptySet F.EffectivePiece) :
    F.mixedElement I J ≠ 0 := by
  unfold mixedElement
  apply mul_ne_zero _ (F.effectiveInterElement_ne_zero J)
  unfold maximalInterElement
  exact Finset.prod_ne_zero_iff.mpr (fun c _ => F.comparison_overlapElement_ne_zero _ c)

def mixedNumeratorSections (m : ℕ) (I : NonemptySet F.Cone) (J : NonemptySet F.EffectivePiece) :
    Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  F.fractionSections m (F.rep (F.effectiveInter J)).cone
    (F.mixedElement I J) (F.mixedElement_ne_zero I J)

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial
namespace Projective.ToricChart.SmoothFan
open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)
include hR

omit hR in
private theorem comparison_overlapElement_self (c : F.Cone) :
    F.overlapElement c c = 1 := by
  have hr : F.commonRays c c = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    exact (F.mem_commonRays).mpr ⟨i, rfl⟩
  simp only [overlapElement, hr, Finset.compl_univ, Finset.prod_empty]

omit hR in
private theorem comparison_transition_self (c : F.Cone) :
    F.transition c c = IsScalarTower.toAlgHom R (MvPolynomial σ R)
      (Localization.Away (F.overlapElement c c)) := by
  ext i
  simp [transition, F.transitionPoint_self, overlapPoint]

private theorem comparison_pieceElement_self (c : F.Cone) (a : F.Piece) (ha : a.cone = c) :
    F.pieceElement c a = a.element := by
  rcases a with ⟨d, i⟩
  change d = c at ha
  subst d
  let a : F.Piece := ⟨c, i⟩
  change F.pieceElement c a = a.element
  have hs := IsLocalization.Away.sec_spec (F.overlapElement c c)
    (F.transition c c a.element)
  have hd : algebraMap (MvPolynomial σ R)
      (Localization.Away (F.overlapElement c c))
      (F.overlapElement c c ^
        (IsLocalization.Away.sec (F.overlapElement c c)
          (F.transition c c a.element)).2) = 1 := by
    simp only [F.comparison_overlapElement_self, one_pow, map_one]
  have hn : (IsLocalization.Away.sec (F.overlapElement c c)
      (F.transition c c a.element)).1 = a.element := by
    apply IsLocalization.injective (Localization.Away (F.overlapElement c c))
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (F.comparison_overlapElement_ne_zero c c))
    rw [← hs, hd, mul_one]
    exact DFunLike.congr_fun (F.comparison_transition_self c) a.element
  change F.overlapElement c c *
    (IsLocalization.Away.sec (F.overlapElement c c)
      (F.transition c c a.element)).1 = a.element
  rw [hn, F.comparison_overlapElement_self, one_mul]

private theorem comparison_span_pieceElements (hf : FaceNondegenerate f) (c : F.Cone) :
    Ideal.span (Set.range fun a : F.EffectivePiece => F.pieceElement c a.val) = ⊤ := by
  classical
  apply top_unique
  rw [← F.effective_pieces_cover hf c]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  dsimp only
  let a : F.EffectivePiece := ⟨⟨c, i.val⟩, i.property⟩
  have he : F.pieceElement c a.val =
      coverElement (F.equation c) i.val.1.1 i.val.1.2 :=
    F.comparison_pieceElement_self c a.val rfl
  rw [← he]
  exact Ideal.subset_span ⟨a, rfl⟩

end Projective.ToricChart.SmoothFan


open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

omit hR in
private lemma comparison_transition_units {A : Type*} [CommRing A]
    (c d b : F.Cone) (x : σ → A)
    (hcd : ∀ i ∉ F.commonRays c d, IsUnit (x i))
    (hcb : ∀ i ∉ F.commonRays c b, IsUnit (x i)) :
    ∀ i ∉ F.commonRays d b, IsUnit (F.transitionPoint c d x i) := by
  intro i hi
  by_cases hic : i ∈ F.commonRays d c
  · obtain ⟨j, hj⟩ := F.mem_commonRays.mp hic
    obtain ⟨v, hv⟩ := F.transitionPoint_common c d x hcd j i hj.symm
    rw [hv]
    apply v.isUnit.mul
    apply hcb j
    intro hjb
    obtain ⟨k, hk⟩ := F.mem_commonRays.mp hjb
    exact hi (F.mem_commonRays.mpr ⟨k, hk.trans hj⟩)
  · exact F.isUnit_transitionPoint c d x hcd i hic

omit hR in
private lemma comparison_isUnit_overlap_iff {A : Type*} [CommRing A] [Algebra R A]
    (c d : F.Cone) (x : σ → A) :
    IsUnit (aeval x (F.overlapElement c d)) ↔
      ∀ i ∉ F.commonRays c d, IsUnit (x i) := by
  simp [overlapElement]

omit hR in
private lemma comparison_isUnit_transition_piece {A : Type*} [CommRing A] [Algebra R A]
    (c d : F.Cone) (a : F.Piece) (x : σ → A)
    (hcd : ∀ i ∉ F.commonRays c d, IsUnit (x i))
    (ha : IsUnit (aeval x (F.pieceElement c a))) :
    IsUnit (aeval (F.transitionPoint c d x) (F.pieceElement d a)) := by
  obtain ⟨hca, hae⟩ := (F.isUnit_aeval_pieceElement_iff c a x).mp ha
  apply (F.isUnit_aeval_pieceElement_iff d a _).mpr
  refine ⟨F.comparison_transition_units c d a.cone x hcd hca, ?_⟩
  have htrans := F.transitionPoint_trans c d a.cone x
    (fun i hi => hi.elim (hcd i) (hca i))
  rw [htrans]
  exact hae

omit hR in
private lemma comparison_isUnit_transition_overlap {A : Type*} [CommRing A] [Algebra R A]
    (c d b : F.Cone) (x : σ → A)
    (hcd : ∀ i ∉ F.commonRays c d, IsUnit (x i))
    (hb : IsUnit (aeval x (F.overlapElement c b))) :
    IsUnit (aeval (F.transitionPoint c d x) (F.overlapElement d b)) := by
  apply (F.comparison_isUnit_overlap_iff d b _).mpr
  exact F.comparison_transition_units c d b x hcd
    ((F.comparison_isUnit_overlap_iff c b x).mp hb)

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

include hR

abbrev comparisonFractionCharacter : Multiplicative (σ → ℤ) →*
    RationalFunctions (R := R) (σ := σ) :=
  (algebraMap (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ))).toMonoidHom.comp
      (AddMonoidAlgebra.of R (σ → ℤ))

@[simp] lemma comparison_chartToFraction_algebraMap (c : F.Cone)
    (g : MvPolynomial σ R) (hg : g ≠ 0) (p : MvPolynomial σ R) :
    F.chartToFraction c g hg (algebraMap (MvPolynomial σ R) (Localization.Away g) p) =
      algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ)) (F.chartToLaurent c p) := by
  change IsLocalization.Away.lift g (F.isUnit_chartToFraction c g hg)
    (algebraMap (MvPolynomial σ R) (Localization.Away g) p) = _
  erw [IsLocalization.Away.lift_eq]
  rfl

@[simp] private lemma comparison_chartToFraction_X (c : F.Cone)
    (g : MvPolynomial σ R) (hg : g ≠ 0) (i : σ) :
    F.chartToFraction c g hg (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) =
      algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))
        (AddMonoidAlgebra.single (F.dualCharacter c i) 1) := by
  simp [chartToLaurent]

@[simp] private lemma comparison_chartToFraction_ringHom_X (c : F.Cone)
    (g : MvPolynomial σ R) (hg : g ≠ 0) (i : σ) :
    (F.chartToFraction c g hg).toRingHom
      (algebraMap (MvPolynomial σ R) (Localization.Away g) (X i)) =
      algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))
        (AddMonoidAlgebra.single (F.dualCharacter c i) 1) :=
  F.comparison_chartToFraction_X c g hg i

private lemma comparison_transition_fraction (c d : F.Cone) (i : σ) :
    F.transitionPoint c d
      (fun j => algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))
        (AddMonoidAlgebra.single (F.dualCharacter c j) 1)) i =
      algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))
        (AddMonoidAlgebra.single (F.dualCharacter d i) 1) := by
  simpa only [F.transitionPoint_chartToLaurent] using
    (F.map_transitionPoint
      (algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ)))
      c d (fun j => AddMonoidAlgebra.single (F.dualCharacter c j) 1)
      (fun j _ => (CHK.latticeUnit R (F.dualCharacter c j)).isUnit) i).symm

lemma comparison_chartToFraction_transition (c d : F.Cone)
    (h : MvPolynomial σ R) (hh : h ≠ 0)
    (hx : ∀ i ∉ F.commonRays d c, IsUnit
      (algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)))
    (p : MvPolynomial σ R) :
    F.chartToFraction d h hh
      (aeval (F.transitionPoint d c
        (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))) p) =
      algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ)) (F.chartToLaurent c p) := by
  rw [MvPolynomial.comp_aeval_apply]
  have hpt : (fun i => F.chartToFraction d h hh (F.transitionPoint d c
      (fun j => algebraMap (MvPolynomial σ R) (Localization.Away h) (X j)) i)) =
      (fun i => algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))
        (AddMonoidAlgebra.single (F.dualCharacter c i) 1)) := by
    funext i
    erw [F.map_transitionPoint (F.chartToFraction d h hh).toRingHom d c _ hx]
    simp only [comparison_chartToFraction_ringHom_X]
    exact F.comparison_transition_fraction d c i
  rw [hpt]
  symm
  exact MvPolynomial.comp_aeval_apply (fun i => AddMonoidAlgebra.single (F.dualCharacter c i) 1)
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))) p

lemma comparison_chartToFraction_character (c d : F.Cone)
    (h : MvPolynomial σ R) (hh : h ≠ 0)
    (hx : ∀ i ∉ F.commonRays d c, IsUnit
      (algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))) :
    F.chartToFraction d h hh
      (F.equationCharacter d c
        (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))) =
      comparisonFractionCharacter (R := R) (σ := σ)
        (Multiplicative.ofAdd (F.vertex d - F.vertex c)) := by
  unfold equationCharacter
  erw [map_laurentMonomial (F.chartToFraction d h hh).toRingHom]
  · simp only [comparison_chartToFraction_ringHom_X]
    rw [← map_laurentMonomial
      (algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ)))
      (fun i => AddMonoidAlgebra.single (F.dualCharacter d i) 1) _
      (fun i _ => (CHK.latticeUnit R (F.dualCharacter d i)).isUnit),
      LocalAlgebraHelpers.laurentMonomial_single, F.sum_dotProduct_dualCharacter]
    rfl
  · intro i hi
    apply hx i
    intro hic
    obtain ⟨j, hj⟩ := F.mem_commonRays.mp hic
    have hz := F.dotProduct_vertex_sub_common d c i j hj
    omega

lemma comparison_chartToFraction_inverse_character (c d : F.Cone)
    (h : MvPolynomial σ R) (hh : h ≠ 0)
    (hx : ∀ i ∉ F.commonRays d c, IsUnit
      (algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))) :
    F.chartToFraction d h hh
      (Ring.inverse (F.equationCharacter d c
        (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)))) =
      comparisonFractionCharacter (R := R) (σ := σ)
        (Multiplicative.ofAdd (F.vertex c - F.vertex d)) := by
  let q := F.equationCharacter d c
    (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))
  have hq : IsUnit q := F.isUnit_equationCharacter d c _ hx
  have hmul := congrArg (F.chartToFraction d h hh) (Ring.inverse_mul_cancel q hq)
  simp only [map_mul, map_one] at hmul
  have heq := eq_inv_of_mul_eq_one_left hmul
  rw [show F.chartToFraction d h hh q =
    comparisonFractionCharacter (R := R) (σ := σ)
      (Multiplicative.ofAdd (F.vertex d - F.vertex c)) from
    F.comparison_chartToFraction_character c d h hh hx] at heq
  rw [heq, ← map_inv]
  congr 1
  change Multiplicative.ofAdd (-(F.vertex d - F.vertex c)) =
    Multiplicative.ofAdd (F.vertex c - F.vertex d)
  congr 1
  abel

omit [LinearOrder σ] in
lemma comparison_twist_character (m : ℕ) (c d : F.Cone) :
    algebraMap (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex d i) 1) *
        (comparisonFractionCharacter (R := R) (σ := σ)
          (Multiplicative.ofAdd (F.vertex c - F.vertex d))) ^ m =
    algebraMap (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1) := by
  let χ := comparisonFractionCharacter (R := R) (σ := σ)
  change χ (Multiplicative.ofAdd ((m : ℤ) • F.vertex d)) *
      χ (Multiplicative.ofAdd (F.vertex c - F.vertex d)) ^ m =
    χ (Multiplicative.ofAdd ((m : ℤ) • F.vertex c))
  rw [ofAdd_zsmul, map_zpow, zpow_natCast,
    ofAdd_zsmul, map_zpow, zpow_natCast, ← mul_pow, ← map_mul]
  congr 2
  change Multiplicative.ofAdd (F.vertex d + (F.vertex c - F.vertex d)) =
    Multiplicative.ofAdd (F.vertex c)
  congr 1
  abel

lemma comparison_fraction_numerator (m : ℕ) (c d : F.Cone)
    (g h : MvPolynomial σ R) (hg : g ≠ 0) (hh : h ≠ 0)
    (hx : ∀ i ∉ F.commonRays d c, IsUnit
      (algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)))
    (φ : Localization.Away g →ₐ[R] Localization.Away h)
    (hφ : (F.chartToFraction d h hh).comp φ = F.chartToFraction c g hg)
    (a : Localization.Away g) :
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex d i) 1) *
        F.chartToFraction d h hh
          ((Ring.inverse (F.equationCharacter d c
            (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)))) ^ m * φ a) =
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1) *
        F.chartToFraction c g hg a := by
  rw [map_mul, map_pow, F.comparison_chartToFraction_inverse_character c d h hh hx,
    ← mul_assoc, F.comparison_twist_character m c d]
  congr 1
  exact AlgHom.congr_fun hφ a

private lemma comparison_fractionSections_le (m : ℕ) (c d : F.Cone)
    (g h : MvPolynomial σ R) (hg : g ≠ 0) (hh : h ≠ 0)
    (hx : ∀ i ∉ F.commonRays d c, IsUnit
      (algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)))
    (hgh : IsUnit (aeval (F.transitionPoint d c
      (fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i))) g)) :
    F.fractionSections m c g hg ≤ F.fractionSections m d h hh := by
  let x : σ → Localization.Away h :=
    fun i => algebraMap (MvPolynomial σ R) (Localization.Away h) (X i)
  let φ : Localization.Away g →ₐ[R] Localization.Away h :=
    IsLocalization.Away.liftAlgHom g (f := aeval (F.transitionPoint d c x)) hgh
  have hφ : (F.chartToFraction d h hh).comp φ = F.chartToFraction c g hg := by
    apply IsLocalization.algHom_ext (Submonoid.powers g)
    apply AlgHom.ext
    intro p
    change F.chartToFraction d h hh (φ (algebraMap _ _ p)) =
      F.chartToFraction c g hg (algebraMap _ _ p)
    change F.chartToFraction d h hh
      (IsLocalization.Away.lift g hgh (algebraMap _ _ p)) = _
    erw [IsLocalization.Away.lift_eq]
    rw [comparison_chartToFraction_algebraMap]
    exact F.comparison_chartToFraction_transition c d h hh hx p
  let q : Localization.Away h := F.equationCharacter d c x
  intro z hz
  obtain ⟨b, rfl⟩ := hz
  refine ⟨(Ring.inverse q) ^ m * φ b, ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  exact F.comparison_fraction_numerator m c d g h hg hh hx φ hφ b

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan

private theorem mem_of_principal_clear
    {C V ι : Type*} [CommRing C] [AddCommGroup V] [Module C V] [Finite ι]
    (P : Submodule C V) (s : ι → C)
    (hs : Ideal.span (Set.range s) = ⊤) (x : V)
    (hclear : ∀ i, ∃ n : ℕ, s i ^ n • x ∈ P) : x ∈ P := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose n hn using hclear
  let N : ℕ := Finset.univ.sup n
  have hN (i : ι) : s i ^ N • x ∈ P := by
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact P.smul_mem _ (hn i)
  let J : Ideal C :=
    { carrier := {r | r • x ∈ P}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change (a + b) • x ∈ P
        simpa only [add_smul] using P.add_mem ha hb
      smul_mem' := by
        intro a b hb
        change (a * b) • x ∈ P
        rw [mul_smul]
        exact P.smul_mem a hb }
  have hspan : Ideal.span (Set.range s) ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨N, hN i⟩
  have hJ : J = ⊤ :=
    Ideal.radical_eq_top.mp (top_unique (hs ▸ hspan))
  have hone : (1 : C) ∈ J := by rw [hJ]; trivial
  change (1 : C) • x ∈ P at hone
  simpa using hone

private theorem mem_twisted_away_range_iff
    {R C S K : Type*} [CommRing R] [CommRing C] [CommRing S] [CommRing K]
    [Algebra R C] [Algebra R S] [Algebra C S] [IsScalarTower R C S]
    [Algebra R K] (x : C) [IsLocalization.Away x S]
    (f : C →ₐ[R] K) (hx : IsUnit (f x)) (t q : K) :
    (∃ z : S, t * IsLocalization.Away.liftAlgHom x (f := f) hx z = q) ↔
      ∃ n : ℕ, ∃ a : C, q * f x ^ n = t * f a := by
  let L : S →ₐ[R] K := IsLocalization.Away.liftAlgHom x (f := f) hx
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x z
    have he := congrArg L ha
    simp only [map_mul, map_pow] at he
    simp only [L, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq] at he
    change L z * f x ^ n = f a at he
    refine ⟨n, a, ?_⟩
    change (t * L z) * f x ^ n = t * f a
    rw [mul_assoc, he]
  · rintro ⟨n, a, ha⟩
    let d : Submonoid.powers x := ⟨x ^ n, n, rfl⟩
    let z : S := IsLocalization.mk' S a d
    have he := congrArg L (IsLocalization.mk'_spec S a d)
    simp only [map_mul] at he
    simp only [L, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq, d, map_pow] at he
    refine ⟨z, ?_⟩
    change t * L z = q
    apply (hx.pow n).mul_left_inj.mp
    calc
      (t * L z) * f x ^ n = t * (L z * f x ^ n) := mul_assoc _ _ _
      _ = t * f a := congrArg (t * ·) he
      _ = q * f x ^ n := ha.symm

end Projective.ToricChart.SmoothFan

open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

open Projective.FiniteOrderedCech Projective.FiniteOrderedCech.CoverComparison

private theorem neg_one_pow_smul_change_ring
    {R C V : Type*} [CommRing R] [CommRing C] [AddCommGroup V]
    [Module R V] [Module C V] (n : ℕ) (x : V) :
    (-1 : R) ^ n • x = (-1 : C) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', mul_smul, neg_one_smul, ih]

private theorem commonDelta_change_ring
    {R C V ι : Type*} [CommRing R] [CommRing C] [AddCommGroup V]
    [Module R V] [Module C V] [LinearOrder ι]
    (a : ℕ) (x : CommonCochains (ι := ι) V a) :
    commonDelta R V a x = commonDelta C V a x := by
  funext I
  simp only [commonDelta, delta_apply, LinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact neg_one_pow_smul_change_ring _ _

private theorem positiveExact_of_principal_clear
    {C V ι : Type*} [CommRing C] [AddCommGroup V] [Module C V]
    [LinearOrder ι] [Finite ι]
    (A : NonemptySet ι → Submodule C V) (hres : Restricts C V A)
    (s : ι → C) (hs : Ideal.span (Set.range s) = ⊤)
    (hclear : ∀ (a : ℕ) (j : ι) (I : Index ι a) (hj : j ∉ I.val.val)
      (z : V), z ∈ A (I.insert j hj).val →
        ∃ k : ℕ, s j ^ k • z ∈ A I.val) : PositiveExact C V A := by
  let M : NonemptySet ι → Type _ := fun I => A I
  let res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[C] M J :=
    fun h => Submodule.inclusion (hres h)
  let E : ∀ I, M I →ₗ[C] V := fun I => (A I).subtype
  have hE : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      E J (res hIJ x) = E I x := by intros; rfl
  have hEinj : ∀ I, Function.Injective (E I) := fun _ => Subtype.val_injective
  intro a x hx hb
  let xx : Cochains M (a + 1) := fun I => ⟨x I, hb I⟩
  have hxx : delta C M res (a + 1) xx = 0 := by
    funext I
    apply Subtype.ext
    have h := congrFun hx I
    simpa [commonDelta, delta_apply, xx, res, M] using h
  have hc : ∀ (j : ι) (I : Index ι a) (hj : j ∉ I.val.val)
      (z : M (I.insert j hj).val), ∃ k : ℕ,
        s j ^ k • E (I.insert j hj).val z ∈ LinearMap.range (E I.val) := by
    intro j I hj z
    obtain ⟨k, hk⟩ := hclear a j I hj z z.property
    exact ⟨k, ⟨⟨_, hk⟩, rfl⟩⟩
  obtain ⟨y, hy⟩ := exists_primitive_of_finite_cover_clear C V M res E
    hE hEinj s hs a hc xx hxx
  refine ⟨fun I => y I, ?_, fun I => (y I).property⟩
  funext I
  have h := congrArg Subtype.val (congrFun hy I)
  simpa [commonDelta, delta_apply, xx, res, M] using h

private theorem positiveExact_change_ring
    {R C V ι : Type*} [CommRing R] [CommRing C] [AddCommGroup V]
    [Module R V] [Module C V] [LinearOrder ι]
    (A : NonemptySet ι → Submodule R V) (B : NonemptySet ι → Submodule C V)
    (hAB : ∀ I x, x ∈ A I ↔ x ∈ B I)
    (hB : PositiveExact C V B) : PositiveExact R V A := by
  intro a x hx hb
  have hxC : commonDelta C V (a + 1) x = 0 := by
    rw [← commonDelta_change_ring (R := R)]
    exact hx
  obtain ⟨y, hy, hyB⟩ := hB a x hxC (fun I => (hAB I.val (x I)).mp (hb I))
  refine ⟨y, ?_, fun I => (hAB I.val (y I)).mpr (hyB I)⟩
  rw [commonDelta_change_ring (C := C)]
  exact hy

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan

open Projective.FiniteOrderedCech Projective.FiniteOrderedCech.CoverComparison

private def comparison_awayImage
    {R C K : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K]
    (f : C →ₐ[R] K) (t : K) (x : C) (hx : IsUnit (f x)) : Submodule R K :=
  LinearMap.range ((LinearMap.mulLeft R t).comp
    (IsLocalization.Away.liftAlgHom x (S := Localization.Away x) (f := f) hx).toLinearMap)

private theorem comparison_mem_awayImage_iff
    {R C K : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K]
    (f : C →ₐ[R] K) (t : K) (x : C) (hx : IsUnit (f x)) (q : K) :
    q ∈ comparison_awayImage f t x hx ↔ ∃ n : ℕ, ∃ a : C, q * f x ^ n = t * f a := by
  change (∃ z : Localization.Away x,
    t * IsLocalization.Away.liftAlgHom x (f := f) hx z = q) ↔ _
  exact mem_twisted_away_range_iff x f hx t q

private theorem comparison_awayImage_mono
    {R C K : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K]
    (f : C →ₐ[R] K) (t : K) (x y : C)
    (hx : IsUnit (f x)) (hy : IsUnit (f y)) (hxy : x ∣ y) :
    comparison_awayImage f t x hx ≤ comparison_awayImage f t y hy := by
  intro q hq
  obtain ⟨n, a, ha⟩ := (comparison_mem_awayImage_iff f t x hx q).mp hq
  obtain ⟨b, hb⟩ := hxy
  apply (comparison_mem_awayImage_iff f t y hy q).mpr
  refine ⟨n, a * b ^ n, ?_⟩
  rw [hb, map_mul, mul_pow, map_mul, map_pow]
  calc
    q * (f x ^ n * f b ^ n) = (q * f x ^ n) * f b ^ n := (mul_assoc _ _ _).symm
    _ = t * f a * f b ^ n := by rw [ha]
    _ = t * (f a * f b ^ n) := mul_assoc _ _ _

private theorem comparison_awayImage_mul_clear
    {R C K : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K]
    (f : C →ₐ[R] K) (t : K) (x y : C)
    (hx : IsUnit (f x)) (hxy : IsUnit (f (x * y)))
    (q : K) (hq : q ∈ comparison_awayImage f t (x * y) hxy) :
    ∃ n : ℕ, f y ^ n * q ∈ comparison_awayImage f t x hx := by
  obtain ⟨n, a, ha⟩ := (comparison_mem_awayImage_iff f t (x * y) hxy q).mp hq
  refine ⟨n, (comparison_mem_awayImage_iff f t x hx _).mpr ⟨n, a, ?_⟩⟩
  rw [map_mul, mul_pow] at ha
  calc
    (f y ^ n * q) * f x ^ n = q * (f x ^ n * f y ^ n) := by ring
    _ = t * f a := ha

private theorem comparison_awayImage_smul
    {R C K : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K]
    (f : C →ₐ[R] K) (t : K) (x : C) (hx : IsUnit (f x))
    (r : C) (q : K) (hq : q ∈ comparison_awayImage f t x hx) :
    f r * q ∈ comparison_awayImage f t x hx := by
  obtain ⟨n, a, ha⟩ := (comparison_mem_awayImage_iff f t x hx q).mp hq
  refine (comparison_mem_awayImage_iff f t x hx _).mpr ⟨n, r * a, ?_⟩
  rw [map_mul]
  calc
    (f r * q) * f x ^ n = f r * (q * f x ^ n) := mul_assoc _ _ _
    _ = f r * (t * f a) := by rw [ha]
    _ = t * (f r * f a) := by ring

private theorem comparison_principalImage_unit
    {R C K ι : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K] [LinearOrder ι]
    (f : C →ₐ[R] K) (g : C) (hg : IsUnit (f g))
    (s : ι → C) (hsu : ∀ i, IsUnit (f (s i))) (I : NonemptySet ι) :
    IsUnit (f (g * ∏ i ∈ I.val, s i)) := by
  rw [map_mul, map_prod]
  exact hg.mul (IsUnit.prod_iff.mpr (fun i _ => hsu i))

private def comparison_principalImageFamily
    {R C K ι : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K] [LinearOrder ι]
    (f : C →ₐ[R] K) (t : K) (g : C) (hg : IsUnit (f g))
    (s : ι → C) (hsu : ∀ i, IsUnit (f (s i))) (I : NonemptySet ι) : Submodule R K :=
  comparison_awayImage f t (g * ∏ i ∈ I.val, s i) (comparison_principalImage_unit f g hg s hsu I)

private theorem comparison_principalImageFamily_properties
    {R C K ι : Type*} [CommRing R] [CommRing C] [CommRing K]
    [Algebra R C] [Algebra R K] [LinearOrder ι] [Finite ι]
    (f : C →ₐ[R] K) (t : K) (g : C) (hg : IsUnit (f g))
    (s : ι → C) (hsu : ∀ i, IsUnit (f (s i)))
    (hs : Ideal.span (Set.range s) = ⊤) :
    Restricts R K (comparison_principalImageFamily f t g hg s hsu) ∧
      (∀ q : K, (∀ i, q ∈ comparison_principalImageFamily f t g hg s hsu (Index.singleton i).val) ↔
        q ∈ comparison_awayImage f t g hg) ∧
      PositiveExact R K (comparison_principalImageFamily f t g hg s hsu) := by
  have hres : Restricts R K (comparison_principalImageFamily f t g hg s hsu) := by
    intro I J hIJ
    apply comparison_awayImage_mono
    exact mul_dvd_mul_left g (Finset.prod_dvd_prod_of_subset I.val J.val s hIJ)
  let : Algebra C K := f.toRingHom.toAlgebra
  let make : ∀ (x : C), IsUnit (f x) → Submodule C K := fun x hx =>
    { carrier := comparison_awayImage f t x hx
      zero_mem' := (comparison_awayImage f t x hx).zero_mem
      add_mem' := (comparison_awayImage f t x hx).add_mem
      smul_mem' := by
        intro r q hq
        change f r * q ∈ comparison_awayImage f t x hx
        exact comparison_awayImage_smul f t x hx r q hq }
  let B : NonemptySet ι → Submodule C K := fun I =>
    make (g * ∏ i ∈ I.val, s i) (comparison_principalImage_unit f g hg s hsu I)
  have hAB : ∀ I q, q ∈ comparison_principalImageFamily f t g hg s hsu I ↔ q ∈ B I :=
    fun _ _ => Iff.rfl
  have hresB : Restricts C K B := fun h _ hq => hres h hq
  refine ⟨hres, ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      change q ∈ make g hg
      apply mem_of_principal_clear (make g hg) s hs q
      intro i
      have hi : q ∈ comparison_awayImage f t (g * s i) (by simpa using hg.mul (hsu i)) := by
        simpa [comparison_principalImageFamily, Index.singleton] using hq i
      obtain ⟨n, hn⟩ := comparison_awayImage_mul_clear f t g (s i) hg _ q hi
      refine ⟨n, ?_⟩
      change f (s i ^ n) * q ∈ comparison_awayImage f t g hg
      simpa only [map_pow] using hn
    · intro hq i
      apply comparison_awayImage_mono f t g _ hg _ (dvd_mul_right g _)
      exact hq
  · apply positiveExact_change_ring _ B hAB
    apply positiveExact_of_principal_clear B hresB s hs
    intro a j I hj q hq
    have hi : q ∈ comparison_awayImage f t ((g * ∏ i ∈ I.val.val, s i) * s j)
        (by
          rw [map_mul]
          exact (comparison_principalImage_unit f g hg s hsu I.val).mul (hsu j)) := by
      simpa [B, make, comparison_principalImageFamily, Index.insert, Finset.prod_insert hj,
        mul_assoc, mul_comm, mul_left_comm] using hq
    obtain ⟨n, hn⟩ := comparison_awayImage_mul_clear f t (g * ∏ i ∈ I.val.val, s i)
      (s j) (comparison_principalImage_unit f g hg s hsu I.val) _ q hi
    refine ⟨n, ?_⟩
    change f (s j ^ n) * q ∈ comparison_awayImage f t _ _
    simpa only [map_pow] using hn

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

include hR

variable {ι : Type*} [LinearOrder ι]

private def comparison_principalFractionSections
    (m : ℕ) (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0)
    (s : ι → MvPolynomial σ R) (hsnz : ∀ i, s i ≠ 0)
    (I : NonemptySet ι) : Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  F.fractionSections m c (g * ∏ i ∈ I.val, s i)
    (mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr (fun i _ => hsnz i)))

private theorem comparison_principalFractionSections_properties [Finite ι]
    (m : ℕ) (c : F.Cone) (g : MvPolynomial σ R) (hg : g ≠ 0)
    (s : ι → MvPolynomial σ R) (hsnz : ∀ i, s i ≠ 0)
    (hs : Ideal.span (Set.range s) = ⊤) :
    Restricts R (RationalFunctions (R := R) (σ := σ))
      (F.comparison_principalFractionSections m c g hg s hsnz) ∧
      (∀ q : RationalFunctions (R := R) (σ := σ),
        (∀ i, q ∈ F.comparison_principalFractionSections m c g hg s hsnz
          (Index.singleton i).val) ↔ q ∈ F.fractionSections m c g hg) ∧
      PositiveExact R (RationalFunctions (R := R) (σ := σ))
        (F.comparison_principalFractionSections m c g hg s hsnz) := by
  let φ : MvPolynomial σ R →ₐ[R] RationalFunctions (R := R) (σ := σ) :=
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))).comp (F.chartToLaurent c)
  let t : RationalFunctions (R := R) (σ := σ) :=
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex c i) 1)
  have h := comparison_principalImageFamily_properties φ t g
    (F.isUnit_chartToFraction c g hg) s
    (fun i => F.isUnit_chartToFraction c (s i) (hsnz i)) hs
  exact h

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial
namespace Projective.ToricChart.SmoothFan
open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)
include hR

private theorem comparison_maximalInter_ne_zero (I : NonemptySet F.Cone) (c : F.Cone) :
    F.maximalInterElement I c ≠ 0 := by
  unfold maximalInterElement
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  unfold overlapElement
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)

private theorem comparison_chartToFraction_maximal (I : NonemptySet F.Cone) (c : F.Cone)
    (hg : F.maximalInterElement I c ≠ 0) :
    F.chartToFraction c (F.maximalInterElement I c) hg =
      (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))).comp (F.maximalInterToLaurent I c) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (F.maximalInterElement I c))
  apply AlgHom.ext
  intro p
  change IsLocalization.Away.lift (F.maximalInterElement I c)
    (F.isUnit_chartToFraction c (F.maximalInterElement I c) hg)
      (algebraMap (MvPolynomial σ R) _ p) =
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (IsLocalization.Away.lift (F.maximalInterElement I c)
        (F.isUnit_chartToLaurent_inter I c) (algebraMap (MvPolynomial σ R) _ p))
  erw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  rfl

variable [LinearOrder F.Cone]

def maximalFractionSections (m : ℕ) (I : NonemptySet F.Cone) :
    Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  (F.maximalNumeratorSections m I).map
    (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
      (RationalFunctions (R := R) (σ := σ))).toLinearMap

private theorem comparison_maximalFraction_eq (m : ℕ) (I : NonemptySet F.Cone)
    (hg : F.maximalInterElement I (I.val.min' I.property) ≠ 0) :
    F.maximalFractionSections m I =
      F.fractionSections m (I.val.min' I.property)
        (F.maximalInterElement I (I.val.min' I.property)) hg := by
  unfold maximalFractionSections maximalNumeratorSections fractionSections
  rw [← LinearMap.range_comp]
  congr 1
  ext x
  change algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
    (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex (I.val.min' I.property) i) 1 *
      F.maximalInterToLaurent I (I.val.min' I.property) x) =
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single (fun i => (m : ℤ) * F.vertex (I.val.min' I.property) i) 1) *
      F.chartToFraction (I.val.min' I.property)
        (F.maximalInterElement I (I.val.min' I.property)) hg x
  rw [map_mul, F.comparison_chartToFraction_maximal I (I.val.min' I.property) hg]
  rfl

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan

open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

include hR
variable [LinearOrder F.Cone]

omit [LinearOrder F.Cone] in
private theorem comparison_mixed_left_family (m : ℕ) (J : NonemptySet F.EffectivePiece) :
    (fun I => F.mixedNumeratorSections m I J) =
      F.comparison_principalFractionSections m (F.rep (F.effectiveInter J)).cone
        (F.interElement (F.effectiveInter J)) (F.effectiveInterElement_ne_zero J)
        (F.overlapElement (F.rep (F.effectiveInter J)).cone)
        (F.comparison_overlapElement_ne_zero (F.rep (F.effectiveInter J)).cone) := by
  funext I
  unfold mixedNumeratorSections comparison_principalFractionSections mixedElement
    maximalInterElement
  congr 1
  exact mul_comm _ _

private theorem comparison_mixed_left_properties (m : ℕ) (J : NonemptySet F.EffectivePiece) :
    Restricts R (RationalFunctions (R := R) (σ := σ))
      (fun I => F.mixedNumeratorSections m I J) ∧
      (∀ q : RationalFunctions (R := R) (σ := σ),
        (∀ c, q ∈ F.mixedNumeratorSections m (Index.singleton c).val J) ↔
          q ∈ F.effectiveNumeratorSections m J) ∧
      PositiveExact R (RationalFunctions (R := R) (σ := σ))
        (fun I => F.mixedNumeratorSections m I J) := by
  let c := (F.rep (F.effectiveInter J)).cone
  have hs : Ideal.span (Set.range (F.overlapElement c)) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← F.comparison_overlapElement_self c]
    exact Ideal.subset_span ⟨c, rfl⟩
  have h := F.comparison_principalFractionSections_properties m c
    (F.interElement (F.effectiveInter J)) (F.effectiveInterElement_ne_zero J)
    (F.overlapElement c) (F.comparison_overlapElement_ne_zero c) hs
  have he := F.comparison_mixed_left_family m J
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact h.1
  · intro q
    have he' (I : NonemptySet F.Cone) := congrFun he I
    simp_rw [he']
    exact h.2.1 q
  · rw [he]
    exact h.2.2

end Projective.ToricChart.SmoothFan

open scoped BigOperators
open MvPolynomial
namespace Projective.ToricChart.SmoothFan
open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)
include hR

omit hR [Fintype σ] [LinearOrder σ] in
private lemma comparison_aeval_algebraMap {A : Type*} [CommRing A]
    [Algebra R A] [Algebra (MvPolynomial σ R) A]
    [IsScalarTower R (MvPolynomial σ R) A] (p : MvPolynomial σ R) :
    aeval (fun i => algebraMap (MvPolynomial σ R) A (X i)) p =
      algebraMap (MvPolynomial σ R) A p := by
  have h : aeval (fun i => algebraMap (MvPolynomial σ R) A (X i)) =
      IsScalarTower.toAlgHom R (MvPolynomial σ R) A := by
    ext i
    simp
  exact AlgHom.congr_fun h p

private def comparisonDenominator (c : F.Cone) (I : Finset F.Cone)
    (J : Finset F.EffectivePiece) : MvPolynomial σ R :=
  (∏ d ∈ I, F.overlapElement c d) * ∏ a ∈ J, F.pieceElement c a.val

private lemma comparisonDenominator_ne_zero (c : F.Cone) (I : Finset F.Cone)
    (J : Finset F.EffectivePiece) : F.comparisonDenominator c I J ≠ 0 := by
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    unfold overlapElement
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)
  · exact Finset.prod_ne_zero_iff.mpr (fun a _ => F.pieceElement_ne_zero c a)

private def comparisonSections (m : ℕ) (c : F.Cone) (I : Finset F.Cone)
    (J : Finset F.EffectivePiece) : Submodule R (RationalFunctions (R := R) (σ := σ)) :=
  F.fractionSections m c (F.comparisonDenominator c I J)
    (F.comparisonDenominator_ne_zero c I J)

omit hR in
private lemma comparison_interElement_eq (J : NonemptySet F.EffectivePiece) :
    F.interElement (F.effectiveInter J) =
      ∏ a ∈ J.val, F.pieceElement (F.rep (F.effectiveInter J)).cone a.val := by
  unfold interElement
  change (∏ a ∈ J.val.image Subtype.val,
    F.pieceElement (F.rep (F.effectiveInter J)).cone a) = _
  exact Finset.prod_image Subtype.val_injective.injOn

private lemma comparison_mixed_eq (m : ℕ) (I : NonemptySet F.Cone)
    (J : NonemptySet F.EffectivePiece) :
    F.mixedNumeratorSections m I J =
      F.comparisonSections m (F.rep (F.effectiveInter J)).cone I.val J.val := by
  simp only [mixedNumeratorSections, mixedElement, maximalInterElement,
    comparison_interElement_eq, comparisonSections, comparisonDenominator]

omit hR in
private lemma comparison_rep_mem (J : NonemptySet F.EffectivePiece) :
    ∃ a ∈ J.val, a.val.cone = (F.rep (F.effectiveInter J)).cone := by
  have h := F.rep_mem (F.effectiveInter J)
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, congrArg Piece.cone he⟩

omit hR in
private lemma comparison_denominator_units {A : Type*} [CommRing A] [Algebra R A]
    (c : F.Cone) (I : Finset F.Cone) (J : Finset F.EffectivePiece) (x : σ → A) :
    IsUnit (aeval x (F.comparisonDenominator c I J)) ↔
      (∀ d ∈ I, IsUnit (aeval x (F.overlapElement c d))) ∧
      ∀ a ∈ J, IsUnit (aeval x (F.pieceElement c a.val)) := by
  simp [comparisonDenominator]

omit hR in
private lemma comparison_denominator_base_units {A : Type*} [CommRing A] [Algebra R A]
    (c d : F.Cone) (I : Finset F.Cone) (J : Finset F.EffectivePiece) (x : σ → A)
    (hc : c ∈ I ∨ ∃ a ∈ J, a.val.cone = c)
    (h : IsUnit (aeval x (F.comparisonDenominator d I J))) :
    ∀ i ∉ F.commonRays d c, IsUnit (x i) := by
  obtain ⟨hI, hJ⟩ := (F.comparison_denominator_units d I J x).mp h
  rcases hc with hc | ⟨a, ha, rfl⟩
  · exact (F.comparison_isUnit_overlap_iff d c x).mp (hI c hc)
  · exact ((F.isUnit_aeval_pieceElement_iff d a.val x).mp (hJ a ha)).1

private lemma comparison_denominator_transition_unit {A : Type*} [CommRing A] [Algebra R A]
    (c d : F.Cone) (I I' : Finset F.Cone) (J J' : Finset F.EffectivePiece)
    (hI : I ⊆ I') (hJ : J ⊆ J') (x : σ → A)
    (hc : c ∈ I' ∨ ∃ a ∈ J', a.val.cone = c)
    (h : IsUnit (aeval x (F.comparisonDenominator d I' J'))) :
    IsUnit (aeval (F.transitionPoint d c x) (F.comparisonDenominator c I J)) := by
  have hdc := F.comparison_denominator_base_units c d I' J' x hc h
  obtain ⟨huI, huJ⟩ := (F.comparison_denominator_units d I' J' x).mp h
  apply (F.comparison_denominator_units c I J _).mpr
  constructor
  · intro b hb
    exact F.comparison_isUnit_transition_overlap d c b x hdc (huI b (hI hb))
  · intro a ha
    exact F.comparison_isUnit_transition_piece d c a.val x hdc (huJ a (hJ ha))

private lemma comparisonSections_restrict (m : ℕ) (c d : F.Cone)
    (I I' : Finset F.Cone) (J J' : Finset F.EffectivePiece)
    (hI : I ⊆ I') (hJ : J ⊆ J')
    (hc : c ∈ I' ∨ ∃ a ∈ J', a.val.cone = c) :
    F.comparisonSections m c I J ≤ F.comparisonSections m d I' J' := by
  let x : σ → Localization.Away (F.comparisonDenominator d I' J') :=
    fun i => algebraMap (MvPolynomial σ R) _ (X i)
  have hu : IsUnit (aeval x (F.comparisonDenominator d I' J')) := by
    rw [show aeval x (F.comparisonDenominator d I' J') =
      algebraMap (MvPolynomial σ R) _ (F.comparisonDenominator d I' J') from
      comparison_aeval_algebraMap _]
    exact IsLocalization.Away.algebraMap_isUnit _
  apply F.comparison_fractionSections_le m c d
  · exact F.comparison_denominator_base_units c d I' J' x hc hu
  · exact F.comparison_denominator_transition_unit c d I I' J J' hI hJ x hc hu

private lemma comparison_mixed_reanchor (m : ℕ) (I : NonemptySet F.Cone)
    (J : NonemptySet F.EffectivePiece) (c : F.Cone) (hc : c ∈ I.val) :
    F.mixedNumeratorSections m I J = F.comparisonSections m c I.val J.val := by
  rw [F.comparison_mixed_eq]
  apply le_antisymm
  · exact F.comparisonSections_restrict m _ c _ _ _ _
      (Finset.Subset.refl _) (Finset.Subset.refl _) (Or.inr (F.comparison_rep_mem J))
  · exact F.comparisonSections_restrict m c _ _ _ _ _
      (Finset.Subset.refl _) (Finset.Subset.refl _) (Or.inl hc)

private lemma comparison_mixed_restricts_right (m : ℕ) (I : NonemptySet F.Cone) :
    Restricts R (RationalFunctions (R := R) (σ := σ))
      (F.mixedNumeratorSections m I) := by
  intro J K h
  rw [F.comparison_mixed_eq, F.comparison_mixed_eq]
  obtain ⟨a, ha, he⟩ := F.comparison_rep_mem J
  exact F.comparisonSections_restrict m _ _ _ _ _ _
    (Finset.Subset.refl _) h (Or.inr ⟨a, h ha, he⟩)

variable [LinearOrder F.Cone]

private lemma comparison_mixed_right_properties (hf : FaceNondegenerate f) (m : ℕ)
    (I : NonemptySet F.Cone) :
    (∀ z : RationalFunctions (R := R) (σ := σ),
      (∀ a, z ∈ F.mixedNumeratorSections m I (Index.singleton a).val) ↔
        z ∈ F.maximalFractionSections m I) ∧
      PositiveExact R (RationalFunctions (R := R) (σ := σ))
        (F.mixedNumeratorSections m I) := by
  let c : F.Cone := I.val.min' I.property
  have hc : c ∈ I.val := Finset.min'_mem _ _
  let g : MvPolynomial σ R := F.maximalInterElement I c
  have hg : g ≠ 0 := F.comparison_maximalInter_ne_zero I c
  let s : F.EffectivePiece → MvPolynomial σ R := fun a => F.pieceElement c a.val
  have hsnz : ∀ a, s a ≠ 0 := fun a => F.pieceElement_ne_zero c a
  have hp := F.comparison_principalFractionSections_properties m c g hg s hsnz
    (F.comparison_span_pieceElements hf c)
  have he : F.mixedNumeratorSections m I =
      F.comparison_principalFractionSections m c g hg s hsnz := by
    funext J
    rw [F.comparison_mixed_reanchor m I J c hc]
    rfl
  have hm : F.maximalFractionSections m I = F.fractionSections m c g hg :=
    F.comparison_maximalFraction_eq m I hg
  constructor
  · intro z
    rw [he, hm]
    exact hp.2.1 z
  · rw [he]
    exact hp.2.2

end Projective.ToricChart.SmoothFan

open scoped BigOperators
namespace Projective.FiniteOrderedCech.CoverComparison

universe u v w z
variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]
variable {W : Type w} [AddCommGroup W] [Module R W]
variable {ι : Type z} [LinearOrder ι]

private theorem comparison_commonDelta_map (E : V →ₗ[R] W) (a : ℕ)
    (x : CommonCochains (ι := ι) V a) (I : Index ι (a + 1)) :
    commonDelta R W a (fun J => E (x J)) I =
      E (commonDelta R V a x I) := by
  simp only [commonDelta, delta_apply, LinearMap.id_apply, map_sum, map_smul]

private theorem comparison_positiveExact_map
    (A : NonemptySet ι → Submodule R V) (E : V →ₗ[R] W)
    (hE : Function.Injective E) (hA : PositiveExact R V A) :
    PositiveExact R W (fun I => (A I).map E) := by
  intro a x hx hb
  choose y hy hxy using fun I => Submodule.mem_map.mp (hb I)
  have hyc : commonDelta R V (a + 1) y = 0 := by
    funext I
    apply hE
    have h := congrFun hx I
    have he : (fun J => E (y J)) = x := funext hxy
    rw [← he, comparison_commonDelta_map] at h
    simpa only [Pi.zero_apply, map_zero] using h
  obtain ⟨z, hz, hzA⟩ := hA a y hyc hy
  refine ⟨fun I => E (z I), ?_, ?_⟩
  · funext I
    rw [comparison_commonDelta_map, hz]
    exact hxy I
  · intro I
    exact Submodule.mem_map.mpr ⟨z I, hzA I, rfl⟩

omit [LinearOrder ι] in
private theorem comparison_global_map
    [Nonempty ι] (A : NonemptySet ι → Submodule R V)
    (E : V →ₗ[R] W) (hE : Function.Injective E)
    (P : V → Prop) (hP : ∀ x, (∀ i, x ∈ A (Index.singleton i).val) ↔ P x)
    (x : W) :
    (∀ i, x ∈ (A (Index.singleton i).val).map E) ↔
      ∃ y : V, P y ∧ E y = x := by
  classical
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (h (Classical.choice inferInstance))
    refine ⟨y, (hP y).mp ?_, he⟩
    intro i
    obtain ⟨z, hz, hez⟩ := Submodule.mem_map.mp (h i)
    have hzy : z = y := hE (hez.trans he.symm)
    simpa only [hzy] using hz
  · rintro ⟨y, hy, he⟩ i
    exact Submodule.mem_map.mpr ⟨y, (hP y).mpr hy i, he⟩

variable {κ : Type*} [LinearOrder κ]
variable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] in
private theorem comparison_restricts_second
    {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V}
    (M : MixedCover R V A B) : Restricts R V B := by
  intro J K h x hx
  apply (M.glue_left K x).mp
  intro i
  apply M.restrict_right (Index.singleton i).val h
  exact (M.glue_left J x).mpr hx i

omit [Fintype ι] [Fintype κ] in
private theorem comparison_global_membership [Finite ι] [Finite κ]
    {A : NonemptySet ι → Submodule R V}
    {B : NonemptySet κ → Submodule R V}
    (M : MixedCover R V A B) (x : V) :
    (∀ j, x ∈ B (Index.singleton j).val) ↔
      (∀ i, x ∈ A (Index.singleton i).val) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  have h := congrArg (fun P : Submodule R V => x ∈ P) (global_sections_eq R V M)
  simpa only [Submodule.mem_iInf] using (iff_of_eq h).symm

end Projective.FiniteOrderedCech.CoverComparison

open scoped BigOperators
open MvPolynomial
namespace Projective.ToricChart.SmoothFan
open FiniteOrderedCech FiniteOrderedCech.CoverComparison
universe u
variable {R : Type u} [CommRing R] [hR : IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)
include hR

instance comparisonConeNonempty : Nonempty F.Cone := ⟨(F.complete 0).choose⟩
instance comparisonEffectivePieceNonempty : Nonempty F.EffectivePiece :=
  F.effectivePiece_nonempty

variable [LinearOrder F.Cone]

/-- The mixed modules are the images of the displayed actual principal localizations. -/
theorem exists_effectiveMixedCover [Nonempty F.Cone] [Nonempty F.EffectivePiece]
    (hf : FaceNondegenerate f) (m : ℕ) :
    ∃ M : MixedCover R (RationalFunctions (R := R) (σ := σ))
      (F.maximalFractionSections m) (F.effectiveNumeratorSections m),
      ∀ I J, M.sectionModule I J = F.mixedNumeratorSections m I J := by
  refine ⟨{
    sectionModule := F.mixedNumeratorSections m
    restrict_left := fun J => (F.comparison_mixed_left_properties m J).1
    restrict_right := F.comparison_mixed_restricts_right m
    glue_left := fun J => (F.comparison_mixed_left_properties m J).2.1
    glue_right := fun I => (F.comparison_mixed_right_properties hf m I).1
    exact_left := fun J => (F.comparison_mixed_left_properties m J).2.2
    exact_right := fun I => (F.comparison_mixed_right_properties hf m I).2
  }, fun _ _ => rfl⟩

theorem effectiveNumeratorSections_exact [Nonempty F.Cone] [Nonempty F.EffectivePiece]
    (hf : FaceNondegenerate f) (m : ℕ) :
    PositiveExact R (RationalFunctions (R := R) (σ := σ)) (F.effectiveNumeratorSections m) := by
  obtain ⟨M, _⟩ := F.exists_effectiveMixedCover hf m
  let j := (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ))).toLinearMap
  have hj : Function.Injective j :=
    IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ)) _
  have he : PositiveExact R (RationalFunctions (R := R) (σ := σ))
      (F.maximalFractionSections m) :=
    comparison_positiveExact_map (F.maximalNumeratorSections m) j hj
      (F.maximalNumeratorSections_exact m)
  have ha : Restricts R (RationalFunctions (R := R) (σ := σ))
      (F.maximalFractionSections m) := by
    intro I J h
    exact Submodule.map_mono (F.maximalNumeratorSections_restricts m h)
  exact (positiveExact_iff R _ ha (comparison_restricts_second M) M).mp he

theorem effective_global_sections [Nonempty F.Cone] [Nonempty F.EffectivePiece]
    (hf : FaceNondegenerate f) (m : ℕ) (z : RationalFunctions (R := R) (σ := σ)) :
    (∀ a : F.EffectivePiece, z ∈ F.effectiveNumeratorSections m (Index.singleton a).val) ↔
      ∃ g : AddMonoidAlgebra R (σ → ℤ),
        Toric.SupportedIn (Toric.newtonPolytope f) m g ∧ algebraMap _ _ g = z := by
  obtain ⟨M, _⟩ := F.exists_effectiveMixedCover hf m
  let j := (IsScalarTower.toAlgHom R (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ))).toLinearMap
  have hj : Function.Injective j :=
    IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ)) _
  exact (comparison_global_membership M z).trans
    (comparison_global_map (F.maximalNumeratorSections m) j hj
      (fun g => Toric.SupportedIn (Toric.newtonPolytope f) m g)
      (F.global_numerator_sections_iff m) z)

end Projective.ToricChart.SmoothFan
