import PoleReduction.Toric.ToricDivisorScheme
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MvPolynomial
open Projective.ToricChart Projective.ToricChart.SmoothFan
open scoped BigOperators

namespace PaperSheaves.ToricDivisor

variable {R s : Type} [CommRing R] [IsDomain R] [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

omit [IsDomain R] in
theorem closure_is_kernel : F.toricClosureIdeal =
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫
      F.torusImmersion).ker := rfl

omit [IsDomain R] in
theorem divisor_is_kernel_subscheme : F.toricDivisor = F.toricClosureIdeal.subscheme := rfl

omit [IsDomain R] in
theorem divisor_inclusion_is_kernel_inclusion :
    F.toricDivisorι = F.toricClosureIdeal.subschemeι := rfl

theorem chart_ideal (c : F.Cone) :
    F.toricClosureIdeal.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c}) := F.toricClosureIdeal_on_chart c

omit [DecidableEq s] in
theorem coordinate_saturation (c : F.Cone) :
    Ideal.comap (algebraMap (MvPolynomial s R)
      (Localization.Away (∏ i : s, (X i : MvPolynomial s R))))
      (Ideal.map (algebraMap (MvPolynomial s R)
        (Localization.Away (∏ i : s, (X i : MvPolynomial s R)))) (Ideal.span {F.equation c})) =
      Ideal.span {F.equation c} := F.equation_saturated c

omit [IsDomain R] [DecidableEq s] in
theorem actual_boundary_coordinates (x : PrimeSpectrum (MvPolynomial s R)) (i : s) :
    i ∈ boundaryAt x ↔ X i ∈ x.asIdeal := by
  simp [boundaryAt]

omit [IsDomain R] [DecidableEq s] in
theorem coordinate_equation (c : F.Cone) (J : Finset s) (g : MvPolynomial s R) :
    F.divisorCoordinates c J g 0 =
      algebraMap (MvPolynomial s R) (Localization.Away g) (F.equation c) := rfl

omit [IsDomain R] [DecidableEq s] in
theorem coordinate_boundary (c : F.Cone) (J : Finset s) (g : MvPolynomial s R) (i : Fin J.card) :
    F.divisorCoordinates c J g i.succ =
      algebraMap (MvPolynomial s R) (Localization.Away g) (X ((J.equivFin).symm i).val) := rfl

omit [IsDomain R] in
theorem coordinate_map_is_spec (c : F.Cone) (J : Finset s) (k : s) :
    F.divisorCoordinateMap c J k = Spec.map (CommRingCat.ofHom
      (aeval (F.divisorCoordinates c J (coverElement (F.equation c) J (some k)))).toRingHom) := rfl

theorem cartier_retains_kernel : F.toricCartier.val = F.toricClosureIdeal := rfl

omit [DecidableEq s] in
theorem regular_local_equation (c : F.Cone) (g : MvPolynomial s R) :
    Function.Injective (fun q : Localization.Away g =>
      algebraMap (MvPolynomial s R) (Localization.Away g) (F.equation c) * q) :=
  F.equation_regular_on_principal c g

omit [IsDomain R] in
theorem zero_fiber_is_smooth (c : F.Cone) (J : Finset s) (k : s) (hk : k ∉ J) :
    Smooth (F.divisorFiberBoundaryMap c J k) := F.divisorFiberBoundaryMap_smooth c J k hk

end PaperSheaves.ToricDivisor

namespace PaperSheaves.ToricDivisor.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra (WittVector p k) (s → ℤ)} (F : SmoothFan f)

theorem paper_model (_hdim : 1 ≤ Fintype.card s)
    (_hfull : affineSpan ℝ (Projective.Toric.newtonPolytope f) = ⊤)
    (hvertices : ∀ v ∈ f.coeff.support,
      Projective.Toric.exponentPoint v ∈ (Projective.Toric.newtonPolytope f).extremePoints ℝ →
        IsUnit (f.coeff v))
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing (WittVector p k))))
    (hp : FaceNondegenerateOver f
      (AlgebraicClosure (IsLocalRing.ResidueField (WittVector p k)))) :
    Smooth (F.toricDivisorι ≫ F.schemeBase) ∧
      Flat (F.toricDivisorι ≫ F.schemeBase) ∧
      (∀ c, Module.IsTorsionFree (WittVector p k) (F.chartDivisorRing c)) ∧
      (∀ c, Set.range (F.originSection c) ∩ (F.toricClosureIdeal.support : Set _) = ∅) ∧
      (∀ c, Set.range (F.originNeighborhoodι c) ∩ (F.toricClosureIdeal.support : Set _) = ∅) ∧
      (∀ c, IsRegular (F.equation c)) ∧
      (∀ c, Projective.Toric.exponentPoint (F.vertex c) ∈
        (Projective.Toric.newtonPolytope f).extremePoints ℝ) ∧
      (∀ c (x : PrimeSpectrum (MvPolynomial s (WittVector p k))),
        F.schemeGlueData.ι c x ∈ F.toricClosureIdeal.support →
        ∃ i, i ∉ boundaryAt x ∧
          x ∈ PrimeSpectrum.basicOpen (coverElement (F.equation c) (boundaryAt x) (some i)) ∧
          Smooth (F.divisorCoordinateMap c (boundaryAt x) i) ∧
          Smooth (F.divisorFiberBoundaryMap c (boundaryAt x) i)) := by
  refine ⟨F.toricDivisor_smooth h0 hp, F.toricDivisor_flat h0 hp,
    F.chartDivisorRing_no_vertical_torsion h0 hp, ?_, F.originNeighborhood_avoids_closure,
    F.equation_regular, F.vertex_mem_extremePoints, ?_⟩
  · intro c
    exact F.originSection_avoids_closure c hvertices
  · intro c x hx
    obtain ⟨i, hi, hxi, hs⟩ := F.toricDivisor_transverse h0 hp c x hx
    exact ⟨i, hi, hxi, hs, F.divisorFiberBoundaryMap_smooth c (boundaryAt x) i hi⟩

end PaperSheaves.ToricDivisor.Witt

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `PoleReduction.Toric.ToricDivisorScheme then
        names := names.push name
  for name in names.qsort Name.lt do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} divisor declarations; all use only standard axioms."
