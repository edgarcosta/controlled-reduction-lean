import PoleReduction.DifferentialForms.CommonResidue.LogChartModel

/-! # From logarithmic charts to mixed reduction on a cover

Chart identifications transport the local reduction theorem on every
intersection meeting the divisor. Intersections missing it use zero witnesses.
-/

noncomputable section
open scoped BigOperators
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue.AdaptedCover

open FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  [Module.Flat R K] [CharZero K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

set_option maxHeartbeats 1350000 in
-- Transporting the mixed primitive across the chart equivalences exceeds the default limit.
/-- Local logarithmic chart models give mixed-denominator reduction on the cover. -/
theorem mixedDenominatorReduction_of_logChartModels (hC : C.IsAdapted)
    (models : ∀ V, ¬ C.missesDivisor V → Nonempty (LogChartModel C V)) :
    C.MixedDenominatorReduction := by
  classical
  intro V q J _ c hc s eta heta hd
  by_cases hV : C.missesDivisor V
  · obtain ⟨beta, z, _, _, hp, hl, hr⟩ :=
      mixedDenominatorReduction_of_missesDivisor C hC V hV q c s eta
    exact ⟨beta, z, hp, hl, hr⟩
  · obtain ⟨M⟩ := models V hV
    have heta' (j : J) : M.intEquiv (q + 1) (eta j) ∈
        Projective.CommonResidue.pole R M.P M.A M.y M.t (q + 1) (s j) :=
          (M.pole_iff _ _ _).mp (heta j)
    have hd' := (M.log_iff (q + 2) _).mp hd
    rw [M.d_compat, M.map_mixedInput] at hd'
    obtain ⟨beta', z', hp', hl', hr'⟩ := log_mixed_reduction R K M.P M.A M.y
      M.f M.g M.e M.eA M.hy M.hyA M.t M.hyS M.ht q s c hc
        (fun j => M.intEquiv (q + 1) (eta j)) heta' hd'
    let beta (j : J) (k : Fin (s j - 1)) := (M.intEquiv q).symm (beta' j k)
    let z (j : J) := (M.divEquiv q).symm (z' j)
    have hbeta : (fun j k => M.intEquiv q (beta j k)) = beta' := by
      funext j k
      exact (M.intEquiv q).apply_symm_apply _
    have hmap : M.genEquiv (q + 1)
        ((∑ j, (algebraMap R K (c j))⁻¹ • C.toGen V (q + 1) (eta j)) -
          C.d V q (∑ j, ∑ k : Fin (s j - 1),
            (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • C.toGen V q (beta j k))) =
        mixedInput R K M.P M.A M.y (q + 1) c (fun j => M.intEquiv (q + 1) (eta j)) -
          dK R K M.P M.A M.y M.g M.eA M.hyA q
            (mixedPrimitive R K M.P M.A M.y q s c beta') := by
      rw [map_sub, M.map_mixedInput, M.d_compat, M.map_mixedPrimitive, hbeta]
    have hl : (∑ j, (algebraMap R K (c j))⁻¹ • C.toGen V (q + 1) (eta j)) -
        C.d V q (∑ j, ∑ k : Fin (s j - 1),
          (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • C.toGen V q (beta j k)) ∈
        C.log V (q + 1) := (M.log_iff _ _).mpr (hmap.symm ▸ hl')
    refine ⟨beta, z, ?_, hl, ?_⟩
    · intro j k
      apply (M.pole_iff q (k.val + 1) (beta j k)).mpr
      exact ((M.intEquiv q).apply_symm_apply (beta' j k)).symm ▸ hp' j k
    · apply (M.divKEquiv q).injective
      rw [M.res_compat]
      have he : (⟨_, (M.log_iff _ _).mp hl⟩ : LK R K M.P M.A M.y M.t (q + 1)) =
          ⟨_, hl'⟩ := Subtype.ext hmap
      rw [he, hr', map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, M.divToK_compat]
      exact congrArg (fun x =>
        (algebraMap R K (c j))⁻¹ • Projective.CommonResidue.divToK R K M.P M.y M.t q x)
        ((M.divEquiv q).apply_symm_apply (z' j)).symm

end Projective.CommonResidue.AdaptedCover
