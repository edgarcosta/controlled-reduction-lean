import PoleReduction.DifferentialForms.ComplementOverlapAlgebra

/-!
# Actual finite intersections of standard projective charts

A nonempty finite set of chart indices has its canonical increasing order.
Its ambient coordinate ring is the degree-zero homogeneous localization at
the product of its coordinates. Restriction is the actual homogeneous
localization map. The maps below are defined for all finite sets; geometric
uses select a member, and hence use only nonempty intersections.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate product defining a finite standard intersection. -/
def intersectionMonomial (I : Finset (Fin (n + 1))) : Coordinates R n :=
  ∏ i ∈ I, X i

theorem intersectionMonomial_homogeneous (I : Finset (Fin (n + 1))) :
    (intersectionMonomial R n I).IsHomogeneous I.card := by
  simpa [intersectionMonomial] using
    IsHomogeneous.prod I (fun i : Fin (n + 1) => (X i : Coordinates R n))
      (fun _ => 1) (fun i _ => isHomogeneous_X R i)

/-- The actual homogeneous localization for a finite standard intersection. -/
abbrev StandardIntersectionRing (I : Finset (Fin (n + 1))) :=
  Away (grading R n) (intersectionMonomial R n I)

instance standardIntersectionAlgebra (I : Finset (Fin (n + 1))) :
    Algebra R (StandardIntersectionRing R n I) :=
  ((fromZeroRingHom (grading R n) _).comp (constants R n)).toAlgebra

theorem intersectionMonomial_sdiff {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    intersectionMonomial R n J =
      intersectionMonomial R n I * intersectionMonomial R n (J \ I) := by
  simpa [intersectionMonomial, mul_comm] using
    (Finset.prod_sdiff (f := fun i : Fin (n + 1) => (X i : Coordinates R n)) hIJ).symm

theorem intersectionMonomial_erase (I : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ I) :
    intersectionMonomial R n I = X i * intersectionMonomial R n (I.erase i) :=
  (Finset.mul_prod_erase I (fun j => (X j : Coordinates R n)) hi).symm

/-- Restriction along an inclusion of nonempty ordered standard intersections. -/
def standardIntersectionMap {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    StandardIntersectionRing R n I →ₐ[R] StandardIntersectionRing R n J where
  __ := awayMap (grading R n) (intersectionMonomial_homogeneous R n (J \ I))
    (intersectionMonomial_sdiff R n hIJ)
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

private theorem intersectionMonomial_sdiff_comp {I J K : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    intersectionMonomial R n (J \ I) * intersectionMonomial R n (K \ J) =
      intersectionMonomial R n (K \ I) := by
  have hd : Disjoint (J \ I) (K \ J) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
  have he : (J \ I) ∪ (K \ J) = K \ I := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hj, hi⟩ | ⟨hk, hj⟩)
      · exact ⟨hJK hj, hi⟩
      · exact ⟨hk, fun hi => hj (hIJ hi)⟩
    · rintro ⟨hk, hi⟩
      by_cases hj : i ∈ J
      · exact Or.inl ⟨hj, hi⟩
      · exact Or.inr ⟨hk, hj⟩
  simp only [intersectionMonomial, ← Finset.prod_union hd, he]

/-- The actual ambient restrictions compose, before passing to any forms or quotients. -/
theorem standardIntersectionMap_comp {I J K : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (standardIntersectionMap R n hJK).comp (standardIntersectionMap R n hIJ) =
      standardIntersectionMap R n (hIJ.trans hJK) := by
  apply AlgHom.ext
  intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (grading R n)
    (intersectionMonomial_homogeneous R n I) z
  apply HomogeneousLocalization.val_injective
  simp only [AlgHom.comp_apply, standardIntersectionMap, AlgHom.coe_mk,
    awayMap_mk, Away.val_mk]
  congr 1
  rw [mul_assoc, ← mul_pow, intersectionMonomial_sdiff_comp R n hIJ hJK]

/-- Identity restriction is the identity on the actual intersection ring. -/
theorem standardIntersectionMap_refl (I : Finset (Fin (n + 1))) :
    standardIntersectionMap R n (show I ⊆ I from fun _ h => h) = AlgHom.id R _ := by
  apply AlgHom.ext
  intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (grading R n)
    (intersectionMonomial_homogeneous R n I) z
  apply HomogeneousLocalization.val_injective
  simp only [standardIntersectionMap, AlgHom.coe_mk, awayMap_mk, Away.val_mk,
    AlgHom.id_apply]
  simp [intersectionMonomial]

/-- A chart maps to the actual intersection whenever its index belongs to it. -/
def chartToStandardIntersection (I : Finset (Fin (n + 1))) (i : Fin (n + 1))
    (hi : i ∈ I) : ChartRing R n i →ₐ[R] StandardIntersectionRing R n I where
  __ := awayMap (grading R n) (intersectionMonomial_homogeneous R n (I.erase i))
    (intersectionMonomial_erase R n I i hi)
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

private theorem intersectionMonomial_erase_sdiff {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) :
    intersectionMonomial R n (I.erase i) * intersectionMonomial R n (J \ I) =
      intersectionMonomial R n (J.erase i) := by
  have hd : Disjoint (I.erase i) (J \ I) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mp hj).2
  have he : I.erase i ∪ (J \ I) = J.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro (⟨hne, hj⟩ | ⟨hj, hn⟩)
      · exact ⟨hne, hIJ hj⟩
      · exact ⟨fun h => hn (h.symm ▸ hi), hj⟩
    · rintro ⟨hne, hj⟩
      by_cases h : j ∈ I
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hj, h⟩
  simp only [intersectionMonomial, ← Finset.prod_union hd, he]

/-- Chart restriction agrees with either route through an intermediate intersection. -/
theorem standardIntersectionMap_chartTo {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (i : Fin (n + 1)) (hi : i ∈ I) :
    (standardIntersectionMap R n hIJ).comp (chartToStandardIntersection R n I i hi) =
      chartToStandardIntersection R n J i (hIJ hi) := by
  apply AlgHom.ext
  intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (grading R n) (isHomogeneous_X R i) z
  apply HomogeneousLocalization.val_injective
  simp only [AlgHom.comp_apply, standardIntersectionMap, chartToStandardIntersection,
    AlgHom.coe_mk, awayMap_mk, Away.val_mk]
  congr 1
  rw [mul_assoc, ← mul_pow, intersectionMonomial_erase_sdiff R n hIJ i hi]

/-- The product of ordinary coordinate ratios inverted inside a selected chart. -/
def intersectionChartDenominator (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    ChartRing R n i := ∏ j ∈ I.erase i, chartCoordinate R n i j

theorem intersectionChartDenominator_eq (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    intersectionChartDenominator R n I i =
      Away.isLocalizationElem (isHomogeneous_X R i)
        (intersectionMonomial_homogeneous R n (I.erase i)) := by
  apply (chartEquivSlice R n i).injective
  change dehomChart R n i (intersectionChartDenominator R n I i) =
    dehomChart R n i _
  have h : Away.isLocalizationElem (isHomogeneous_X R i)
      (intersectionMonomial_homogeneous R n (I.erase i)) =
      chartEquation R n (intersectionMonomial R n (I.erase i))
        (intersectionMonomial_homogeneous R n (I.erase i)) i := by
    simp only [Away.isLocalizationElem, pow_one, chartEquation]
  rw [h, dehomChart_equation, intersectionChartDenominator, map_prod,
    intersectionMonomial, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact dehomChart_mk R n i 1 (X j) (isHomogeneous_X R j)

/-- The ambient intersection is the actual localization of any one of its charts. -/
theorem standardIntersection_isLocalization (I : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ I) :
    letI := (chartToStandardIntersection R n I i hi).toAlgebra
    IsLocalization.Away (intersectionChartDenominator R n I i)
      (StandardIntersectionRing R n I) := by
  let := (chartToStandardIntersection R n I i hi).toAlgebra
  rw [intersectionChartDenominator_eq]
  exact Away.isLocalization_mul (𝒜 := grading R n) (isHomogeneous_X R i)
    (intersectionMonomial_homogeneous R n (I.erase i))
    (intersectionMonomial_erase R n I i hi) (by decide : (1 : ℕ) ≠ 0)

/-- Every two routes in an inclusion diamond have the same actual algebra map. -/
theorem standardIntersectionMap_coface {I J J' K : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (hIJ' : I ⊆ J') (hJ'K : J' ⊆ K) :
    (standardIntersectionMap R n hJK).comp (standardIntersectionMap R n hIJ) =
      (standardIntersectionMap R n hJ'K).comp (standardIntersectionMap R n hIJ') := by
  rw [standardIntersectionMap_comp, standardIntersectionMap_comp]

/-- Deleting two ordered vertices in either order gives equal actual coface maps. -/
theorem standardIntersectionMap_erase_coface (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    (standardIntersectionMap R n (Finset.erase_subset i I)).comp
        (standardIntersectionMap R n (Finset.erase_subset j (I.erase i))) =
      (standardIntersectionMap R n (Finset.erase_subset j I)).comp
        (standardIntersectionMap R n
          (show (I.erase i).erase j ⊆ I.erase j from fun _k hk =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2⟩)) := by
  exact standardIntersectionMap_coface R n _ _ _ _

private theorem intersectionMonomial_pair (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    intersectionMonomial R n I =
      (X i * X j) * intersectionMonomial R n ((I.erase i).erase j) := by
  rw [intersectionMonomial_erase R n I i hi,
    intersectionMonomial_erase R n (I.erase i) j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
    mul_assoc]

/-- The original pair overlap maps to the actual finite intersection containing that pair. -/
def overlapToStandardIntersection (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    OverlapRing R n i j →ₐ[R] StandardIntersectionRing R n I where
  __ := awayMap (grading R n)
    (intersectionMonomial_homogeneous R n ((I.erase i).erase j))
    (intersectionMonomial_pair R n I i j hi hj hij)
  commutes' _ := awayMap_fromZeroRingHom _ _ _ _

/-- The original left pair restriction has the required chart-to-intersection composite. -/
theorem overlapToStandardIntersection_left (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (overlapToStandardIntersection R n I i j hi hj hij).comp (overlapLeftAlgHom R n i j) =
      chartToStandardIntersection R n I i hi := by
  apply AlgHom.ext
  intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (grading R n) (isHomogeneous_X R i) z
  apply HomogeneousLocalization.val_injective
  simp only [AlgHom.comp_apply, overlapToStandardIntersection, overlapLeftAlgHom,
    overlapLeft, chartToStandardIntersection, AlgHom.coe_mk, awayMap_mk, Away.val_mk]
  congr 1
  rw [mul_assoc, ← mul_pow,
    ← intersectionMonomial_erase R n (I.erase i) j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)]

/-- The original right pair restriction has the required chart-to-intersection composite. -/
theorem overlapToStandardIntersection_right (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (overlapToStandardIntersection R n I i j hi hj hij).comp (overlapRightAlgHom R n i j) =
      chartToStandardIntersection R n I j hj := by
  apply AlgHom.ext
  intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (grading R n) (isHomogeneous_X R j) z
  apply HomogeneousLocalization.val_injective
  simp only [AlgHom.comp_apply, overlapToStandardIntersection, overlapRightAlgHom,
    overlapRight, chartToStandardIntersection, AlgHom.coe_mk, awayMap_mk, Away.val_mk]
  congr 1
  rw [mul_assoc, ← mul_pow, Finset.erase_right_comm,
    ← intersectionMonomial_erase R n (I.erase j) i (Finset.mem_erase.mpr ⟨hij, hi⟩)]

@[simp]
theorem overlapToStandardIntersection_left_apply (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (a : ChartRing R n i) :
    overlapToStandardIntersection R n I i j hi hj hij (overlapLeft R n i j a) =
      chartToStandardIntersection R n I i hi a :=
  DFunLike.congr_fun (overlapToStandardIntersection_left R n I i j hi hj hij) a

@[simp]
theorem overlapToStandardIntersection_right_apply (I : Finset (Fin (n + 1)))
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (a : ChartRing R n j) :
    overlapToStandardIntersection R n I i j hi hj hij (overlapRight R n i j a) =
      chartToStandardIntersection R n I j hj a :=
  DFunLike.congr_fun (overlapToStandardIntersection_right R n I i j hi hj hij) a

/-- An original pair restriction is compatible with every further intersection restriction. -/
theorem standardIntersectionMap_overlapTo {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (standardIntersectionMap R n hIJ).comp
        (overlapToStandardIntersection R n I i j hi hj hij) =
      overlapToStandardIntersection R n J i j (hIJ hi) (hIJ hj) hij := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartCoordinate R n i j))
  change ((standardIntersectionMap R n hIJ).comp
      (overlapToStandardIntersection R n I i j hi hj hij)).comp
        (overlapLeftAlgHom R n i j) =
    (overlapToStandardIntersection R n J i j (hIJ hi) (hIJ hj) hij).comp
      (overlapLeftAlgHom R n i j)
  rw [AlgHom.comp_assoc, overlapToStandardIntersection_left,
    overlapToStandardIntersection_left, standardIntersectionMap_chartTo]

/-- The actual coordinate ratio on an intersection, using any chart belonging to it. -/
def intersectionRatio (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∈ I)
    (j : Fin (n + 1)) : StandardIntersectionRing R n I :=
  chartToStandardIntersection R n I i hi (chartCoordinate R n i j)

@[simp]
theorem intersectionRatio_self (I : Finset (Fin (n + 1))) (i : Fin (n + 1))
    (hi : i ∈ I) : intersectionRatio R n I i hi i = 1 := by
  simp [intersectionRatio]

/-- The transition ratios obey the actual coordinate cocycle identity. -/
theorem intersection_coordinate (I : Finset (Fin (n + 1))) (i j : Fin (n + 1))
    (hi : i ∈ I) (hj : j ∈ I) (l : Fin (n + 1)) :
    intersectionRatio R n I i hi l =
      intersectionRatio R n I i hi j * intersectionRatio R n I j hj l := by
  by_cases hij : i = j
  · subst j
    rw [intersectionRatio_self, one_mul]
  · have h := congrArg (overlapToStandardIntersection R n I i j hi hj hij)
      (overlap_coordinate R n i j l)
    simpa only [map_mul, overlapToStandardIntersection_left_apply,
      overlapToStandardIntersection_right_apply, intersectionRatio] using h

theorem intersectionRatio_inverse (I : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) (hj : j ∈ I) :
    intersectionRatio R n I i hi j * intersectionRatio R n I j hj i = 1 := by
  rw [← intersection_coordinate, intersectionRatio_self]

/-- Ratios of two coordinates belonging to the intersection are actual ambient units. -/
theorem intersectionRatio_isUnit (I : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) (hj : j ∈ I) :
    IsUnit (intersectionRatio R n I i hi j) :=
  isUnit_iff_exists_inv.mpr ⟨intersectionRatio R n I j hj i,
    intersectionRatio_inverse R n I i hi j hj⟩

/-- The actual hypersurface equations differ by the displayed transition unit power. -/
theorem intersection_equation {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (I : Finset (Fin (n + 1))) (i j : Fin (n + 1)) (hi : i ∈ I) (hj : j ∈ I) :
    chartToStandardIntersection R n I i hi (chartEquation R n f hf i) =
      intersectionRatio R n I i hi j ^ d *
        chartToStandardIntersection R n I j hj (chartEquation R n f hf j) := by
  by_cases hij : i = j
  · subst j
    rw [intersectionRatio_self, one_pow, one_mul]
  · have h := congrArg (overlapToStandardIntersection R n I i j hi hj hij)
      (overlap_equation R n f hf i j)
    simpa only [map_mul, map_pow, overlapToStandardIntersection_left_apply,
      overlapToStandardIntersection_right_apply, intersectionRatio] using h

/-- Actual restriction carries coordinate ratios to the same ratios on a smaller open. -/
theorem standardIntersectionMap_ratio {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) :
    standardIntersectionMap R n hIJ (intersectionRatio R n I i hi j) =
      intersectionRatio R n J i (hIJ hi) j :=
  DFunLike.congr_fun (standardIntersectionMap_chartTo R n hIJ i hi)
    (chartCoordinate R n i j)

/-- The actual triple intersection, in the same uniform construction as every higher one. -/
abbrev StandardTripleRing (i j k : Fin (n + 1)) :=
  StandardIntersectionRing R n ({i, j, k} : Finset (Fin (n + 1)))

/-- The two incident original pair maps have the same chart-to-triple composite. -/
theorem triple_chart_composition (i j k : Fin (n + 1)) (hij : i ≠ j) (hik : i ≠ k) :
    (overlapToStandardIntersection R n {i, j, k} i j (by simp) (by simp) hij).comp
        (overlapLeftAlgHom R n i j) =
      (overlapToStandardIntersection R n {i, j, k} i k (by simp) (by simp) hik).comp
        (overlapLeftAlgHom R n i k) := by
  rw [overlapToStandardIntersection_left, overlapToStandardIntersection_left]

/-- The middle chart has equal composites through the two original adjacent pairs. -/
theorem triple_chart_middle_composition (i j k : Fin (n + 1))
    (hij : i ≠ j) (hjk : j ≠ k) :
    (overlapToStandardIntersection R n {i, j, k} i j (by simp) (by simp) hij).comp
        (overlapRightAlgHom R n i j) =
      (overlapToStandardIntersection R n {i, j, k} j k (by simp) (by simp) hjk).comp
        (overlapLeftAlgHom R n j k) := by
  rw [overlapToStandardIntersection_right, overlapToStandardIntersection_left]

/-- The last chart has equal composites through the two original pairs containing it. -/
theorem triple_chart_right_composition (i j k : Fin (n + 1))
    (hik : i ≠ k) (hjk : j ≠ k) :
    (overlapToStandardIntersection R n {i, j, k} i k (by simp) (by simp) hik).comp
        (overlapRightAlgHom R n i k) =
      (overlapToStandardIntersection R n {i, j, k} j k (by simp) (by simp) hjk).comp
        (overlapRightAlgHom R n j k) := by
  rw [overlapToStandardIntersection_right, overlapToStandardIntersection_right]

end Projective.Hypersurface
