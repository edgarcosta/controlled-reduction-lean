import PoleReduction.Projective.ProjectiveGeometricRestriction
import PoleReduction.Projective.ProjectiveHyperplaneClass
import PoleReduction.Toric.ToricCartierTwist
import PoleReduction.Toric.ToricNefVanishing

/-! # Geometric sheaf results over the Witt ring -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Projective.Hypersurface
open Projective.ToricChart Projective.ToricChart.SmoothFan
open scoped ZeroObject

namespace Projective.GeometricCohomology

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [finiteK : Finite k] [charK : CharP k p]

local notation "W" => WittVector p k
local notation "K" => FractionRing (WittVector p k)

/-- The hyperplane powers generate the even ambient groups, and the middle-degree pullback
to the generic complement of a smooth divisor of degree at least two vanishes. -/
theorem paper_projective_ambient (n : ℕ) (hn : 1 ≤ n) :
    (∀ j ≤ n, ∃ e : W ≃ₗ[W] HdR (toBase W n) (2 * j),
      ∀ r, e r = r • cupPowerTwo (deRhamSectionDGA (toBase W n)) (projectiveHyperplane W n) j) ∧
    (∀ j, Subsingleton (HdR (toBase W n) (2 * j + 1))) ∧
    (∀ m, 2 * n < m → Subsingleton (HdR (toBase W n) m)) ∧
    (∀ j ≤ n, cupPowerTwo (deRhamSectionDGA (toBase W n)) (projectiveHyperplane W n) j =
      ((-1 : W) ^ (j * (j - 1) / 2)) • rawHyperplaneClass W n j) ∧
    (∀ q, q + 1 ≤ n → rawHyperplaneClass W n (q + 1) =
      (projectiveCechDeRhamComparison W n (2 * (q + 1))).hom (hyperplaneGeometricClass W n q)) ∧
    (cupPowerTwo (deRhamSectionDGA (toBase W n)) (projectiveHyperplane W n) 0 =
      hyperHUnit (deRhamSectionDGA (toBase W n))) ∧
    (∀ d, 2 ≤ d → ∀ (f : Coordinates W n) (hf : f.IsHomogeneous d),
      Smooth (divisorToBase W n f hf) →
      let fK := MvPolynomial.map (algebraMap W K) f
      deRhamPullback (pY := toBase K n) (pX := complementToBase K n fK)
        (complementOpen K n fK).ι rfl n = 0) := by
  have vanish (m : ℕ) (hm : ¬ (Even m ∧ m ≤ 2 * n)) :
      Subsingleton (HdR (toBase W n) m) := by
    let e : HdR (toBase W n) m ≅
        (if Even m ∧ m ≤ 2 * n then ModuleCat.of W W else 0 : ModuleCat W) :=
      (projectiveDeRhamEquiv W n m).toModuleIso
    have hzero : (if Even m ∧ m ≤ 2 * n then ModuleCat.of W W else 0 : ModuleCat W) = 0 :=
      ite_eq_right hm
    exact ModuleCat.subsingleton_of_isZero ((isZero_zero (ModuleCat W)).of_iso
      (e ≪≫ eqToIso hzero))
  have odd (j : ℕ) : Subsingleton (HdR (toBase W n) (2 * j + 1)) := by
    apply vanish
    rintro ⟨⟨a, ha⟩, _⟩
    omega
  refine ⟨fun j hj => ⟨projectiveEven W n j hj, projectiveEven_apply W n j hj⟩,
    odd, fun m hm => vanish m (by omega),
    projective_hyperplane_cupPower W n, fun q _ => rawHyperplaneClass_eq_comparison W n q,
    projective_hyperplane_cupPower_zero W n, ?_⟩
  intro d hd f hf hsmooth
  let := hsmooth
  exact projective_middle_restriction p k n hn d hd f hf

variable {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra (WittVector p k) (s → ℤ)} (F : SmoothFan f)

/-- Over the Witt ring the toric closure is a smooth effective Cartier divisor, with smooth
boundary coordinates on its charts and a fixed section through each chart origin. -/
theorem paper_toric_model (_hn : 1 ≤ Fintype.card s)
    (_hΔ : affineSpan ℝ (Toric.newtonPolytope f) = ⊤)
    (hvertices : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints ℝ → IsUnit (f.coeff v))
    (hK : FaceNondegenerateOver f (AlgebraicClosure K))
    (hk : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField W))) :
    IsOpenImmersion F.torusImmersion ∧
    Smooth (F.toricDivisorι ≫ F.schemeBase) ∧ Flat (F.toricDivisorι ≫ F.schemeBase) ∧
    IsEffectiveCartierIdeal F.schemeGlueData.glued F.toricClosureIdeal ∧
    Nonempty F.Cone ∧
    (∀ c : F.Cone,
      F.toricClosureIdeal.comap (F.schemeGlueData.ι c) =
        Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s W))
          (Ideal.span {F.equation c}) ∧
      F.toricBoundary.comap (F.schemeGlueData.ι c) =
        Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s W))
          (Ideal.span {boundaryEquation (R := W) (s := s)}) ∧
      (∀ (x : PrimeSpectrum (MvPolynomial s W)),
        F.schemeGlueData.ι c x ∈ F.toricClosureIdeal.support →
        ∃ i, i ∉ boundaryAt x ∧
          x ∈ PrimeSpectrum.basicOpen (coverElement (F.equation c) (boundaryAt x) (some i)) ∧
          Smooth (F.divisorCoordinateMap c (boundaryAt x) i)) ∧
      F.originSection c ≫ F.schemeBase = 𝟙 _ ∧
      Set.range (F.originSection c) ∩ (F.toricClosureIdeal.support : Set _) = ∅ ∧
      (∃ g : Spec (CommRingCat.of W) ⟶ F.originNeighborhood c,
        g ≫ F.originNeighborhoodι c = F.originSection c) ∧
      Set.range (F.originNeighborhoodι c) ∩ (F.toricClosureIdeal.support : Set _) = ∅ ∧
      pullback.lift (𝟙 F.toricTorus) (F.torusBase ≫ F.originSection c) (by simp) ≫
        F.torusAction = F.torusBase ≫ F.originSection c) := by
  obtain ⟨c, _⟩ := F.complete 0
  refine ⟨inferInstance, F.toricDivisor_smooth hK hk, F.toricDivisor_flat hK hk,
    F.toricTwistData.property, ⟨c⟩, fun b => ?_⟩
  have hu := hvertices (F.vertex b) (F.vertex_mem b) (F.vertex_mem_extremePoints b)
  exact ⟨F.toricClosureIdeal_on_chart b, F.toricBoundary_on_chart b,
    F.toricDivisor_transverse hK hk b, F.originSection_comp_base b,
    F.originSection_avoids_closure b hvertices,
    ⟨F.originInNeighborhood b hu, F.originInNeighborhood_comp_ι b hu⟩,
    F.originNeighborhood_avoids_closure b, F.originSection_fixed b⟩

omit finiteK charK in
/-- A compatible toric line sheaf over the Witt ring has the supported Laurent polynomials
as global sections and zero higher cohomology. -/
theorem paper_toric_vanishing [_finiteK : Finite k] [_charK : CharP k p]
    {Qv : Finset (s → ℤ)} (a : F.CartierSupportData Qv) :
    (∃ e : SecR F.schemeBase (F.lineSheaf a) ⊤ ≃ₗ[W] F.polytopeNumerators a,
      (∀ I z, (F.toricSectionMap a I (F.toricGlobalRestriction a I z)).val = (e z).val) ∧
      (∀ I c (hc : c ∈ I.val) z,
        (e z).val = AddMonoidAlgebra.single (a.q c) 1 *
          F.lineIntersectionToLaurent I c
            (F.lineSectionCoefficient a I c hc (F.toricGlobalRestriction a I z)))) ∧
    (∀ r, 0 < r → Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r)) :=
  ⟨⟨F.toric_line_sections a, F.toric_line_sections_restriction a,
    F.toric_line_sections_coefficient a⟩, F.toric_line_vanishing a⟩

end Projective.GeometricCohomology
