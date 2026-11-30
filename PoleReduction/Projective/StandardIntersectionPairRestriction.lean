import PoleReduction.Projective.StandardIntersectionAlgebra
import PoleReduction.Projective.ChartIntrinsicResidue

/-!
# Original chart and pair maps into uniform intersections

These maps connect the original complement and divisor rings used by
`twoStepChartOverlapReduction` to the same finite-intersection construction.
The triple identities check all three original pairs on actual ring maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  (I : StandardIntersectionIndex n) (i j : Fin (n + 1))
  (hi : i ∈ I.val) (hj : j ∈ I.val)

/-- The chart equation uses the same actual transition unit on the uniform intersection. -/
theorem chartToStandardIntersection_equation :
    chartToStandardIntersection R n I.val i hi (chartEquation R n f hf i) =
      intersectionRatio R n I.val i hi I.anchor ^ d *
        standardIntersectionEquation R n f hf I :=
  intersection_equation R n f hf I.val i I.anchor hi I.anchor_mem

/-- The original chart equation is inverted on the target complement. -/
theorem chartToStandardComplement_equation_isUnit :
    IsUnit (algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (chartToStandardIntersection R n I.val i hi (chartEquation R n f hf i))) := by
  rw [chartToStandardIntersection_equation, map_mul]
  exact (((intersectionRatio_isUnit R n I.val i hi I.anchor I.anchor_mem).pow d).map _).mul
    (IsLocalization.Away.algebraMap_isUnit _)

/-- Actual restriction from an original complement chart. -/
def complementChartToStandardIntersection :
    ComplementChartRing R n f hf i →ₐ[R] StandardComplementIntersectionRing R n f hf I :=
  IsLocalization.Away.liftAlgHom (chartEquation R n f hf i)
    (f := (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)).comp
        (chartToStandardIntersection R n I.val i hi))
    (chartToStandardComplement_equation_isUnit R n f hf I i hi)

@[simp]
theorem complementChartToStandardIntersection_map (a : ChartRing R n i) :
    complementChartToStandardIntersection R n f hf I i hi
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a) =
      algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (chartToStandardIntersection R n I.val i hi a) := by
  simp [complementChartToStandardIntersection, IsLocalization.Away.liftAlgHom]

/-- Actual restriction from an original divisor chart. -/
def divisorChartToStandardIntersection :
    DivisorChartRing R n f hf i →ₐ[R] StandardDivisorIntersectionRing R n f hf I :=
  Ideal.quotientMapₐ _ (chartToStandardIntersection R n I.val i hi) (by
    apply Ideal.span_le.mpr
    intro a ha
    change chartToStandardIntersection R n I.val i hi a ∈
      Ideal.span {standardIntersectionEquation R n f hf I}
    rw [Set.mem_singleton_iff.mp ha, chartToStandardIntersection_equation]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

@[simp]
theorem divisorChartToStandardIntersection_mk (a : ChartRing R n i) :
    divisorChartToStandardIntersection R n f hf I i hi (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (chartToStandardIntersection R n I.val i hi a) := rfl

/-- The original common-left pair equation has the actual target equation transition. -/
theorem overlapToStandardIntersection_equation (hij : i ≠ j) :
    overlapToStandardIntersection R n I.val i j hi hj hij (overlapEquation R n f hf i j) =
      intersectionRatio R n I.val i hi I.anchor ^ d *
        standardIntersectionEquation R n f hf I := by
  rw [overlapEquation, overlapToStandardIntersection_left_apply,
    chartToStandardIntersection_equation]

/-- Actual restriction from an original pair complement. -/
def complementOverlapToStandardIntersection (hij : i ≠ j) :
    ComplementOverlapRing R n f hf i j →ₐ[R]
      StandardComplementIntersectionRing R n f hf I :=
  IsLocalization.Away.liftAlgHom (overlapEquation R n f hf i j)
    (f := (IsScalarTower.toAlgHom R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)).comp
        (overlapToStandardIntersection R n I.val i j hi hj hij)) (by
      change IsUnit (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
        (overlapToStandardIntersection R n I.val i j hi hj hij
          (overlapLeft R n i j (chartEquation R n f hf i))))
      rw [overlapToStandardIntersection_left_apply]
      exact chartToStandardComplement_equation_isUnit R n f hf I i hi)

@[simp]
theorem complementOverlapToStandardIntersection_map (hij : i ≠ j)
    (a : OverlapRing R n i j) :
    complementOverlapToStandardIntersection R n f hf I i j hi hj hij
        (algebraMap (OverlapRing R n i j) (ComplementOverlapRing R n f hf i j) a) =
      algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
          (overlapToStandardIntersection R n I.val i j hi hj hij a) := by
  simp [complementOverlapToStandardIntersection, IsLocalization.Away.liftAlgHom]

/-- Actual restriction from an original common-left pair divisor. -/
def divisorOverlapToStandardIntersection (hij : i ≠ j) :
    OverlapDivisorRing R n f hf i j →ₐ[R]
      StandardDivisorIntersectionRing R n f hf I :=
  Ideal.quotientMapₐ _ (overlapToStandardIntersection R n I.val i j hi hj hij) (by
    apply Ideal.span_le.mpr
    intro a ha
    change overlapToStandardIntersection R n I.val i j hi hj hij a ∈
      Ideal.span {standardIntersectionEquation R n f hf I}
    rw [Set.mem_singleton_iff.mp ha, overlapToStandardIntersection_equation]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

@[simp]
theorem divisorOverlapToStandardIntersection_mk (hij : i ≠ j)
    (a : OverlapRing R n i j) :
    divisorOverlapToStandardIntersection R n f hf I i j hi hj hij (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (overlapToStandardIntersection R n I.val i j hi hj hij a) := rfl

/-- The old left complement map composes to the actual chart restriction. -/
theorem complementOverlapToStandardIntersection_left (hij : i ≠ j) :
    (complementOverlapToStandardIntersection R n f hf I i j hi hj hij).comp
        (complementOverlapLeft R n f hf i j) =
      complementChartToStandardIntersection R n f hf I i hi := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartEquation R n f hf i))
  apply AlgHom.ext
  intro a
  change complementOverlapToStandardIntersection R n f hf I i j hi hj hij
      (complementOverlapLeft R n f hf i j
        (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a)) =
    complementChartToStandardIntersection R n f hf I i hi
      (algebraMap (ChartRing R n i) (ComplementChartRing R n f hf i) a)
  simp only [complementOverlapLeft_map,
    complementOverlapToStandardIntersection_map, complementChartToStandardIntersection_map,
    overlapToStandardIntersection_left_apply]

/-- The old right complement map composes to the same actual target restriction. -/
theorem complementOverlapToStandardIntersection_right (hij : i ≠ j) :
    (complementOverlapToStandardIntersection R n f hf I i j hi hj hij).comp
        (complementOverlapRight R n f hf i j) =
      complementChartToStandardIntersection R n f hf I j hj := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartEquation R n f hf j))
  apply AlgHom.ext
  intro a
  change complementOverlapToStandardIntersection R n f hf I i j hi hj hij
      (complementOverlapRight R n f hf i j
        (algebraMap (ChartRing R n j) (ComplementChartRing R n f hf j) a)) =
    complementChartToStandardIntersection R n f hf I j hj
      (algebraMap (ChartRing R n j) (ComplementChartRing R n f hf j) a)
  simp only [complementOverlapRight_map,
    complementOverlapToStandardIntersection_map, complementChartToStandardIntersection_map,
    overlapToStandardIntersection_right_apply]

omit I hi hj in
/-- The actual right divisor restriction, using the existing common left equation. -/
def overlapDivisorRight : DivisorChartRing R n f hf j →ₐ[R] OverlapDivisorRing R n f hf i j :=
  Ideal.quotientMapₐ _ (overlapRightAlgHom R n i j) (by
    apply Ideal.span_le.mpr
    intro a ha
    change overlapRight R n i j a ∈ Ideal.span {overlapEquation R n f hf i j}
    rw [Set.mem_singleton_iff.mp ha]
    have h := overlap_equation_ideals R n f hf i j
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at h
    rw [overlapEquation, h]
    exact Ideal.subset_span (Set.mem_singleton _))

omit I hi hj in
@[simp]
theorem overlapDivisorRight_mk (a : ChartRing R n j) :
    overlapDivisorRight R n f hf i j (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (overlapRight R n i j a) := rfl

/-- The old left divisor map composes to the actual chart divisor restriction. -/
theorem divisorOverlapToStandardIntersection_left (hij : i ≠ j) :
    (divisorOverlapToStandardIntersection R n f hf I i j hi hj hij).comp
        (overlapDivisorLeft R n f hf i j) =
      divisorChartToStandardIntersection R n f hf I i hi := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk _
      (overlapToStandardIntersection R n I.val i j hi hj hij (overlapLeft R n i j a)) =
    Ideal.Quotient.mk _ (chartToStandardIntersection R n I.val i hi a)
  exact congrArg (Ideal.Quotient.mk _)
    (overlapToStandardIntersection_left_apply R n I.val i j hi hj hij a)

/-- The actual right divisor map composes to the actual chart divisor restriction. -/
theorem divisorOverlapToStandardIntersection_right (hij : i ≠ j) :
    (divisorOverlapToStandardIntersection R n f hf I i j hi hj hij).comp
        (overlapDivisorRight R n f hf i j) =
      divisorChartToStandardIntersection R n f hf I j hj := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk _
      (overlapToStandardIntersection R n I.val i j hi hj hij (overlapRight R n i j a)) =
    Ideal.Quotient.mk _ (chartToStandardIntersection R n I.val j hj a)
  exact congrArg (Ideal.Quotient.mk _)
    (overlapToStandardIntersection_right_apply R n I.val i j hi hj hij a)

omit I hi hj in
/-- The canonically ordered nonempty index for the first triple composition test. -/
def standardTripleIndex (i j k : Fin (n + 1)) : StandardIntersectionIndex n :=
  ⟨{i, j, k}, ⟨i, by simp⟩⟩

omit I hi hj in
/-- The old pair complement maps give equal first-chart-to-triple composites. -/
theorem triple_complement_left_composition (i j k : Fin (n + 1))
    (hij : i ≠ j) (hik : i ≠ k) :
    (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i j (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hij).comp
        (complementOverlapLeft R n f hf i j) =
      (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        i k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hik).comp
          (complementOverlapLeft R n f hf i k) := by
  rw [complementOverlapToStandardIntersection_left, complementOverlapToStandardIntersection_left]

omit I hi hj in
/-- The old pair complement maps give equal middle-chart-to-triple composites. -/
theorem triple_complement_middle_composition (i j k : Fin (n + 1))
    (hij : i ≠ j) (hjk : j ≠ k) :
    (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i j (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hij).comp
        (complementOverlapRight R n f hf i j) =
      (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        j k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hjk).comp
          (complementOverlapLeft R n f hf j k) := by
  rw [complementOverlapToStandardIntersection_right, complementOverlapToStandardIntersection_left]

omit I hi hj in
/-- The old pair complement maps give equal last-chart-to-triple composites. -/
theorem triple_complement_right_composition (i j k : Fin (n + 1))
    (hik : i ≠ k) (hjk : j ≠ k) :
    (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hik).comp
        (complementOverlapRight R n f hf i k) =
      (complementOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        j k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hjk).comp
          (complementOverlapRight R n f hf j k) := by
  rw [complementOverlapToStandardIntersection_right, complementOverlapToStandardIntersection_right]

omit I hi hj in
/-- The original divisor pairs give equal first-chart-to-triple composites. -/
theorem triple_divisor_left_composition (i j k : Fin (n + 1))
    (hij : i ≠ j) (hik : i ≠ k) :
    (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i j (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hij).comp
        (overlapDivisorLeft R n f hf i j) =
      (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        i k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hik).comp
          (overlapDivisorLeft R n f hf i k) := by
  rw [divisorOverlapToStandardIntersection_left, divisorOverlapToStandardIntersection_left]

omit I hi hj in
/-- The original divisor pairs give equal middle-chart-to-triple composites. -/
theorem triple_divisor_middle_composition (i j k : Fin (n + 1))
    (hij : i ≠ j) (hjk : j ≠ k) :
    (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i j (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hij).comp
        (overlapDivisorRight R n f hf i j) =
      (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        j k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hjk).comp
          (overlapDivisorLeft R n f hf j k) := by
  rw [divisorOverlapToStandardIntersection_right, divisorOverlapToStandardIntersection_left]

omit I hi hj in
/-- The original divisor pairs give equal last-chart-to-triple composites. -/
theorem triple_divisor_right_composition (i j k : Fin (n + 1))
    (hik : i ≠ k) (hjk : j ≠ k) :
    (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
      i k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hik).comp
        (overlapDivisorRight R n f hf i k) =
      (divisorOverlapToStandardIntersection R n f hf (standardTripleIndex n i j k)
        j k (by simp [standardTripleIndex]) (by simp [standardTripleIndex]) hjk).comp
          (overlapDivisorRight R n f hf j k) := by
  rw [divisorOverlapToStandardIntersection_right, divisorOverlapToStandardIntersection_right]

end Projective.Hypersurface
