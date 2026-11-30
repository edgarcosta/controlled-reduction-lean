import PoleReduction.Projective.StandardIntersectionGlobalRestriction
import PoleReduction.DifferentialForms.FiniteOrderedCech

/-!
# Single charts and their uniform intersections are the same actual open

The maps here are the original homogeneous restriction maps. A singleton
intersection adds no localization denominator, and a pair intersection is
the original pair overlap. The corresponding maps on actual forms are
therefore equivalences, with no compatibility assumptions on a cochain.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe u v
variable (R : Type u) [CommRing R] (A B : Type v) [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- An actual algebra equivalence induces an equivalence of all exterior form modules. -/
def formsEquivOfAlgEquiv (e : A ≃ₐ[R] B) (q : Nat) : Forms R A q ≃ₗ[R] Forms R B q :=
  LinearEquiv.ofLinearMap (formMapOfHom R A B e.toAlgHom q)
    (formMapOfHom R B A e.symm.toAlgHom q)
    (by
      rw [formMapOfHom_comp_general]
      have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R B := by ext; simp
      rw [he, formMapOfHom_id_general])
    (by
      rw [formMapOfHom_comp_general]
      have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A := by ext; simp
      rw [he, formMapOfHom_id_general])

end Projective.DifferentialForms

namespace Projective

universe u v w v' w'
variable {R : Type u} [CommRing R] {P : Type v} [CommRing P]
  {Q : Type w} [CommRing Q] {A : Type v'} [CommRing A] {B : Type w'} [CommRing B]
  [Algebra R P] [Algebra R Q] [Algebra R A] [Algebra R B]
  [Algebra P A] [Algebra Q B] [IsScalarTower R P A] [IsScalarTower R Q B]

/-- Localization preserves a commuting algebra equivalence when the chosen denominators
are associated. In particular this applies to two equations differing by a transition unit. -/
theorem principalLocalizationMap_bijective_of_associated
    (t : P) (u : Q) [IsLocalization.Away t A] [IsLocalization.Away u B]
    (e : P ≃ₐ[R] Q) (hu : Associated (e t) u) (g : A →ₐ[R] B)
    (hg : ∀ x, g (algebraMap P A x) = algebraMap Q B (e x)) :
    Function.Bijective g := by
  let : IsLocalization.Away (e t) B := IsLocalization.Away.of_associated hu.symm
  let eAB : A ≃ₐ[R] B := IsLocalization.algEquivOfAlgEquiv A B e
    (M := Submonoid.powers t) (T := Submonoid.powers (e t))
    (Submonoid.map_powers e t)
  have hge : g = eAB.toAlgHom := by
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    apply AlgHom.ext
    intro x
    exact (hg x).trans (IsLocalization.algEquivOfAlgEquiv_eq (Submonoid.map_powers e t) x).symm
  rw [hge]
  exact eAB.bijective

end Projective

namespace Projective.Hypersurface

open MvPolynomial HomogeneousLocalization

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restriction from an original chart to its singleton intersection is bijective. -/
theorem chartToStandardIntersection_singleton_bijective (i : Fin (n + 1)) :
    Function.Bijective (chartToStandardIntersection R n {i} i (by simp)) := by
  let : Algebra (ChartRing R n i) (StandardIntersectionRing R n {i}) :=
    (chartToStandardIntersection R n {i} i (by simp)).toAlgebra
  let := standardIntersection_isLocalization R n {i} i (by simp)
  exact (IsLocalization.atUnits (S := StandardIntersectionRing R n {i})
    (ChartRing R n i) (.powers (intersectionChartDenominator R n {i} i))
    (by simp [intersectionChartDenominator])).bijective

/-- The original chart-to-singleton restriction, bundled as an algebra equivalence. -/
def standardSingletonChartEquiv (i : Fin (n + 1)) :
    ChartRing R n i ≃ₐ[R] StandardIntersectionRing R n {i} :=
  AlgEquiv.ofBijective (chartToStandardIntersection R n {i} i (by simp))
    (chartToStandardIntersection_singleton_bijective R n i)

private theorem homogeneousAwayMap_one_bijective
    {a b c : Coordinates R n} {r s : Nat}
    (ha : a ∈ grading R n r) (hb : b ∈ grading R n s) (hc : c = a * b) (hb1 : b = 1) :
    Function.Bijective (awayMap (grading R n) hb hc) := by
  subst b
  revert hc
  simp only [mul_one]
  intro hc
  subst c
  have hmap : awayMap (grading R n) hb (mul_one a).symm = RingHom.id _ := by
    apply RingHom.ext
    intro x
    apply HomogeneousLocalization.val_injective
    obtain ⟨k, v, hv, rfl⟩ := Away.mk_surjective (grading R n) ha x
    simp only [awayMap_mk, Away.val_mk, RingHom.id_apply, one_pow, mul_one]
  rw [hmap]
  exact Function.bijective_id

/-- The original pair overlap and its uniform two-chart intersection are equivalent. -/
theorem overlapToStandardIntersection_pair_bijective
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Function.Bijective
      (overlapToStandardIntersection R n {i, j} i j (by simp) (by simp) hij) := by
  unfold overlapToStandardIntersection
  change Function.Bijective (awayMap (grading R n)
    (intersectionMonomial_homogeneous R n
      ((({i, j} : Finset (Fin (n + 1))).erase i).erase j))
    (by simp [intersectionMonomial, hij]))
  apply homogeneousAwayMap_one_bijective R n
    ((isHomogeneous_X R i).mul (isHomogeneous_X R j))
  simp [intersectionMonomial, hij]

/-- The original pair-to-uniform restriction, with its actual algebra map. -/
def standardPairOverlapEquiv (i j : Fin (n + 1)) (hij : i ≠ j) :
    OverlapRing R n i j ≃ₐ[R] StandardIntersectionRing R n {i, j} :=
  AlgEquiv.ofBijective
    (overlapToStandardIntersection R n {i, j} i j (by simp) (by simp) hij)
    (overlapToStandardIntersection_pair_bijective R n i j hij)


/-- The nonempty singleton index, compatible with the Cech singleton index. -/
abbrev standardSingletonIndex (i : Fin (n + 1)) : StandardIntersectionIndex n :=
  ⟨{i}, by simp⟩

/-- The nonempty pair index, retaining either order of the original overlap. -/
abbrev standardPairIndex (i j : Fin (n + 1)) : StandardIntersectionIndex n :=
  ⟨{i, j}, by simp⟩

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The actual complement chart restriction to its singleton intersection is bijective. -/
theorem complementChartToStandardIntersection_singleton_bijective (i : Fin (n + 1)) :
    Function.Bijective (complementChartToStandardIntersection R n f hf
      (standardSingletonIndex n i) i (by simp)) := by
  apply principalLocalizationMap_bijective_of_associated
    (chartEquation R n f hf i)
    (standardIntersectionEquation R n f hf (standardSingletonIndex n i))
    (standardSingletonChartEquiv R n i)
  · change Associated (chartToStandardIntersection R n {i} i (by simp)
      (chartEquation R n f hf i)) _
    rw [chartToStandardIntersection_equation R n f hf (standardSingletonIndex n i)]
    apply associated_unit_mul_left
    exact (intersectionRatio_isUnit R n _ i _ _
      (standardSingletonIndex n i).anchor_mem).pow d
  · intro a
    exact complementChartToStandardIntersection_map R n f hf _ i _ a

/-- The actual singleton complement restriction, bundled as an equivalence. -/
def standardSingletonComplementEquiv (i : Fin (n + 1)) :
    ComplementChartRing R n f hf i ≃ₐ[R]
      StandardComplementIntersectionRing R n f hf (standardSingletonIndex n i) :=
  AlgEquiv.ofBijective (complementChartToStandardIntersection R n f hf
    (standardSingletonIndex n i) i (by simp))
    (complementChartToStandardIntersection_singleton_bijective R n f hf i)

@[simp]
theorem standardSingletonComplementEquiv_toAlgHom (i : Fin (n + 1)) :
    (standardSingletonComplementEquiv R n f hf i).toAlgHom =
      complementChartToStandardIntersection R n f hf (standardSingletonIndex n i) i
        (by simp) := rfl

/-- The original pair complement restriction to the same uniform pair is bijective. -/
theorem complementOverlapToStandardIntersection_pair_bijective
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Function.Bijective (complementOverlapToStandardIntersection R n f hf
      (standardPairIndex n i j) i j (by simp)
      (by simp) hij) := by
  apply principalLocalizationMap_bijective_of_associated
    (overlapEquation R n f hf i j)
    (standardIntersectionEquation R n f hf (standardPairIndex n i j))
    (standardPairOverlapEquiv R n i j hij)
  · change Associated (overlapToStandardIntersection R n {i, j} i j (by simp) (by simp) hij
      (overlapEquation R n f hf i j)) _
    rw [overlapToStandardIntersection_equation R n f hf (standardPairIndex n i j)]
    apply associated_unit_mul_left
    exact (intersectionRatio_isUnit R n _ i _ _
      (standardPairIndex n i j).anchor_mem).pow d
  · intro a
    exact complementOverlapToStandardIntersection_map R n f hf _ i j _ _ hij a

/-- The actual pair complement restriction, bundled as an equivalence. -/
def standardPairComplementEquiv (i j : Fin (n + 1)) (hij : i ≠ j) :
    ComplementOverlapRing R n f hf i j ≃ₐ[R]
      StandardComplementIntersectionRing R n f hf (standardPairIndex n i j) :=
  AlgEquiv.ofBijective (complementOverlapToStandardIntersection R n f hf
    (standardPairIndex n i j) i j (by simp)
    (by simp) hij)
    (complementOverlapToStandardIntersection_pair_bijective R n f hf i j hij)

end Projective.Hypersurface
