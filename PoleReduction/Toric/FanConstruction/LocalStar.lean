import PoleReduction.Toric.FanConstruction.Basic

/-! # Coordinates and coverage for a two-ray star subdivision -/

set_option autoImplicit false
noncomputable section
universe u

namespace Projective.ToricChart.FanConstruction

theorem addRay_coordinates (I : Type u) [Fintype I] [DecidableEq I] :
    forall (b : LatticeBasis I) (i j : I), Not (i = j) ->
      (forall k, addRay b i j k = if k = i then b i + b j else b k) /\
      (forall w k, (addRay b i j).repr w k =
        if k = j then b.repr w j - b.repr w i else b.repr w k) := by
  intro b i j hij
  constructor
  next =>
    intro k
    simp only [addRay, dite_eq_right hij, Module.Basis.map_apply,
      LinearEquiv.transvection.apply, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    by_cases hki : k = i <;> simp [hki]
  next =>
    intro w k
    rw [addRay, dite_eq_right hij]
    change b.repr (w + HSMul.hSMul (b.coord i w) (-b j)) k = _
    simp only [map_add, map_smul, map_neg, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      smul_eq_mul]
    by_cases hkj : k = j
    next =>
      subst k
      simp [sub_eq_add_neg]
    next =>
      simp [hkj, Ne.symm hkj]

theorem local_star_cover (I : Type u) [Fintype I] [DecidableEq I] :
    forall (b : LatticeBasis I) (i j : I), Not (i = j) ->
      forall w, InCone b w <-> InCone (addRay b i j) w \/ InCone (addRay b j i) w := by
  intro b i j hij w
  have hcoord := (addRay_coordinates I b i j hij).2
  have hcoord' := (addRay_coordinates I b j i (Ne.symm hij)).2
  have hsub (i j : I) (hij : Not (i = j)) (hw : InCone (addRay b i j) w) : InCone b w := by
    have hc := (addRay_coordinates I b i j hij).2
    intro k
    by_cases hkj : k = j
    next =>
      subst k
      have hi := hw i
      have hj := hw j
      rw [hc] at hi hj
      simp only [ite_eq_right hij] at hi
      simp only [ite_true] at hj
      omega
    next =>
      have hk := hw k
      simpa only [hc, ite_eq_right hkj] using hk
  constructor
  next =>
    intro hw
    by_cases hle : b.repr w i <= b.repr w j
    next =>
      left
      intro k
      rw [hcoord]
      split
      next =>
        exact sub_nonneg.mpr hle
      next =>
        exact hw k
    next =>
      right
      intro k
      rw [hcoord']
      split
      next =>
        exact sub_nonneg.mpr (le_of_lt (lt_of_not_ge hle))
      next =>
        exact hw k
  next =>
    rintro (hw | hw)
    next =>
      exact hsub i j hij hw
    next =>
      exact hsub j i (Ne.symm hij) hw

end Projective.ToricChart.FanConstruction
