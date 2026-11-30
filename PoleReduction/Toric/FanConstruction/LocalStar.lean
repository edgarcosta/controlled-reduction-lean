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

open scoped Classical in
theorem children_pair {I : Type u} [Fintype I] [DecidableEq I]
    (b : LatticeBasis I) (i j : I) (hij : Not (i = j)) :
    children b (b i) (b j) = {addRay b i j, addRay b j i} := by
  classical
  have h : HasRays b (b i) (b j) := ⟨⟨i, rfl⟩, ⟨j, rfl⟩, b.injective.ne hij⟩
  rw [children, ite_eq_left h]
  ext c
  constructor
  · intro hc
    obtain ⟨⟨l, m⟩, hlm, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hl, hm, _⟩ := (Finset.mem_filter.mp hlm).2
    have hli : l = i := b.injective hl
    have hmj : m = j := b.injective hm
    simpa only [hli, hmj] using hc
  · intro hc
    exact Finset.mem_biUnion.mpr ⟨(i, j), by simp [hij], hc⟩

theorem local_star_cover (I : Type u) [Fintype I] [DecidableEq I] :
    forall (b : LatticeBasis I) (i j : I), Not (i = j) ->
      forall w, InCone b w <-> InCone (addRay b i j) w \/ InCone (addRay b j i) w := by
  intro b i j hij w
  have hsub (i j : I) (hij : Not (i = j)) (hw : InCone (addRay b i j) w) : InCone b w := by
    have hc := (addRay_coordinates I b i j hij).2
    intro k
    have hi := hw i
    have hj := hw j
    have hk := hw k
    simp only [hc, ite_eq_right hij] at hi hj
    by_cases hkj : k = j
    · subst k
      omega
    · simpa only [hc, ite_eq_right hkj] using hk
  constructor
  · intro hw
    by_cases hle : b.repr w i ≤ b.repr w j
    · left
      intro k
      rw [(addRay_coordinates I b i j hij).2]
      split_ifs
      · exact sub_nonneg.mpr hle
      · exact hw k
    · right
      intro k
      rw [(addRay_coordinates I b j i (Ne.symm hij)).2]
      split_ifs
      · exact sub_nonneg.mpr (le_of_not_ge hle)
      · exact hw k
  · exact fun h => h.elim (hsub i j hij) (hsub j i (Ne.symm hij))

end Projective.ToricChart.FanConstruction
