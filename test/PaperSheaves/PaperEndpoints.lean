import PoleReduction.DifferentialForms.PaperSheafEndpoints
import Lean.Util.CollectAxioms

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Projective Projective.GeometricCohomology Projective.Hypersurface Projective.ToricChart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "K" => FractionRing (WittVector p k)

example : ∃ e : W ≃ₗ[W] HdR (toBase W 2) 4,
    ∀ r, e r = r • cupPowerTwo (deRhamSectionDGA (toBase W 2)) (projectiveHyperplane W 2) 2 :=
  (paper_projective_ambient p k 2 (by decide)).1 2 (by decide)

example (f : Coordinates W 2) (hf : f.IsHomogeneous 2) (hs : Smooth (divisorToBase W 2 f hf)) :
    let fK := MvPolynomial.map (algebraMap W K) f
    deRhamPullback (pY := toBase K 2) (pX := complementToBase K 2 fK)
      (complementOpen K 2 fK).ι rfl 2 = 0 :=
  (paper_projective_ambient p k 2 (by decide)).2.2.2.2.2.2 2 (by decide) f hf hs

variable {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra (WittVector p k) (s → ℤ)} (F : SmoothFan f)

example (hn : 1 ≤ Fintype.card s) (hΔ : affineSpan ℝ (Toric.newtonPolytope f) = ⊤)
    (hv : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints ℝ → IsUnit (f.coeff v))
    (hK : FaceNondegenerateOver f (AlgebraicClosure K))
    (hk : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField W))) :
    ∃ c : F.Cone, Set.range (F.originSection c) ∩ (F.toricClosureIdeal.support : Set _) = ∅ := by
  have model := paper_toric_model p k F hn hΔ hv hK hk
  obtain ⟨c⟩ := model.2.2.2.2.1
  exact ⟨c, (model.2.2.2.2.2 c).2.2.2.2.1⟩

example {Qv : Finset (s → ℤ)} (a : F.CartierSupportData Qv) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 1) :=
  (paper_toric_vanishing p k F a).2 1 (by decide)

open Lean Elab Command in
run_cmd do
  let names := #[
    ``paper_projective_ambient, ``projectiveEven, ``projectiveEven_apply,
    ``projectiveHyperplane_eq_c1DR, ``projectiveDeRhamEquiv, ``projective_hyperplane_cupPower,
    ``hyperplaneGeometricCycle_val, ``rawHyperplaneClass_eq_comparison, ``rawHyperplaneClass_zero,
    ``projective_hyperplane_cupPower_zero, ``projective_middle_restriction,
    ``paper_toric_model, ``SmoothFan.torusImmersion, ``SmoothFan.torusHypersurfaceι,
    ``SmoothFan.toricClosureIdeal, ``SmoothFan.toricClosureIdeal_on_chart,
    ``SmoothFan.toricBoundary_on_chart, ``SmoothFan.toricDivisor_smooth,
    ``SmoothFan.toricDivisor_flat, ``SmoothFan.toricDivisor_cartier, ``SmoothFan.toricTwistData,
    ``SmoothFan.toricDivisor_transverse, ``SmoothFan.boundaryAt,
    ``SmoothFan.divisorCoordinates, ``SmoothFan.divisorCoordinateMap,
    ``SmoothFan.originSection_comp_base, ``SmoothFan.originSection_avoids_closure,
    ``SmoothFan.originInNeighborhood_comp_ι, ``SmoothFan.originNeighborhood_avoids_closure,
    ``SmoothFan.torusAction, ``SmoothFan.torusAction_one, ``SmoothFan.torusAction_mul,
    ``SmoothFan.originSection_fixed, ``paper_toric_vanishing, ``SmoothFan.polytopeNumerators,
    ``SmoothFan.lineChartTrivialization, ``SmoothFan.toricSectionMap_restriction,
    ``SmoothFan.toric_line_sections, ``SmoothFan.toric_line_sections_restriction,
    ``SmoothFan.toric_line_sections_coefficient, ``SmoothFan.toric_line_vanishing,
    ``SmoothFan.paper_toric_sections, ``cartierTwist, ``omegaLog,
    ``SmoothFan.newtonSupportData, ``SmoothFan.newtonSupportData_q, ``SmoothFan.poleTwistChartFrame,
    ``SmoothFan.mem_poleNumerators_iff, ``SmoothFan.poleTwistToNewtonLine,
    ``SmoothFan.poleTwistToNewtonLine_reciprocalFrame, ``SmoothFan.poleTwistToNewtonLine_torusComplement,
    ``SmoothFan.poleNumerators, ``SmoothFan.toric_pole_sections, ``SmoothFan.toric_pole_sections_eq,
    ``SmoothFan.toric_pole_sections_one, ``SmoothFan.toric_pole_sections_torusComplement,
    ``SmoothFan.toricLogBoundary, ``SmoothFan.characterLogMap, ``SmoothFan.characterLogMap_isIso,
    ``SmoothFan.characterLogMap_decomposable, ``SmoothFan.toricLogTwistBiproductIso,
    ``SmoothFan.toric_bounded_row_vanishing,
    ``SmoothFan.characterChartSection_overlap_intrinsic,
    ``SmoothFan.characterLogMap_overlap_square
  ]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"{names.size} paper sheaf declarations use only standard axioms"
