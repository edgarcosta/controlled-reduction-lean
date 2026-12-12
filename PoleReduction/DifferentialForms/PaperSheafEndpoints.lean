import PoleReduction.Projective.ProjectiveGeometricRestriction
import PoleReduction.Projective.ProjectiveHyperplaneClass
import PoleReduction.Toric.ToricCartierTwist
import PoleReduction.Toric.ToricGeometricRows
import PoleReduction.Toric.ToricNefVanishing
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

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

namespace Projective.ToricChart.SmoothFan

open Opposite Projective.GeometricCohomology

attribute [local instance] Abelian.hasFiniteBiproducts

private local instance sectionModule {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

/-- The Witt-vector toric sections corollary, with the Cartier and logarithmic
comparisons and the vanishing of higher cohomology in each bounded row. -/
theorem paper_toric_sections {p : Nat} [Fact p.Prime]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    {s : Type} [Fintype s] [DecidableEq s]
    {f : AddMonoidAlgebra (WittVector p k) (s → Int)} (F : SmoothFan f)
    (_hdim : 1 ≤ Fintype.card s)
    (_hfull : affineSpan Real (Toric.newtonPolytope f) = ⊤)
    (_hvertices : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints Real → IsUnit (f.coeff v))
    (_hgeneric : FaceNondegenerateOver f
      (AlgebraicClosure (FractionRing (WittVector p k))))
    (_hspecial : FaceNondegenerateOver f
      (AlgebraicClosure (IsLocalRing.ResidueField (WittVector p k)))) :
    (∀ m : Nat, Nonempty (Iso (cartierTwist F.toricTwistData m)
      (F.lineSheaf (F.newtonSupportData m)))) ∧
    (∀ (m : Nat) (c : F.Cone) (V : (F.schemeGlueData.U c).Opens)
      (b : (F.schemeGlueData.U c).presheaf.obj (op V)),
      (F.lineChartTrivialization (F.newtonSupportData m) c).hom.val.app (op V)
        (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.poleTwistToNewtonLine m).hom).val.app (op V)
          ((F.poleTwistChartFrame m c).inv.val.app
            (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V))))
            (((F.schemeGlueData.ι c).appIso V).inv b))) = b) ∧
    (∀ (m : Nat) (c : F.Cone)
      (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)),
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplementChart c).appLE
            (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) ⊤
            (F.torusComplementChart_preimage c)
            ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
              F.torusComplementOpen.val
              ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val x))) *
        algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f)
          (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
      algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f) (f ^ m) *
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplement.appIso ⊤).hom
            ((F.poleTwistTorusFrame m).hom.val.app
              (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x))) ∧
    (∀ m : Nat,
      ∃ E : LinearEquiv (RingHom.id (WittVector p k))
        (SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤)
        (F.poleNumerators m), E = F.toric_pole_sections m) ∧
    (∀ (m : Nat) (z : SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤),
      (F.toric_pole_sections m z).val =
        (F.toric_line_sections (F.newtonSupportData m)
          ((F.poleTwistToNewtonLine m).hom.app ⊤ z)).val) ∧
    (∀ m : Nat,
      ((F.toric_pole_sections m)
          ((cartierTwistSection F.toricTwistData m).val.app (op ⊤)
            (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤))) :
        AddMonoidAlgebra (WittVector p k) (s → Int)) = f ^ m) ∧
    (∀ (m : Nat) (sigma : SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤),
      algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f)
          (F.toric_pole_sections m sigma : AddMonoidAlgebra (WittVector p k) (s → Int)) =
        algebraMap (AddMonoidAlgebra (WittVector p k) (s → Int)) (Localization.Away f) (f ^ m) *
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
            ((F.torusComplement.appIso ⊤).hom
              ((F.poleTwistTorusFrame m).hom.val.app
                (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
                ((cartierTwist F.toricTwistData m).val.map (homOfLE le_top).op sigma)))) ∧
    (∀ j : Nat, IsIso (F.characterLogMap j)) ∧
    (∀ (j : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
      (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin j → s → Int),
      (F.characterLogMap j).val.app U
        (b • F.characterExteriorSection j U (exteriorPower.ιMulti Int j u)) =
          b • F.characterWedge j U u) ∧
    (∀ j m : Nat, Nonempty (Iso
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m))
      (biproduct (fun _ : Set.powersetCard s j => F.lineSheaf (F.newtonSupportData m))))) ∧
    (∀ (j r : Nat), 0 < r →
      Subsingleton (SheafH ((baseLinear F.schemeBase).obj
        (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
          (cartierTwist F.toricTwistData j))) r)) :=
  ⟨fun m => ⟨F.poleTwistToNewtonLine m⟩,
    F.poleTwistToNewtonLine_reciprocalFrame,
    F.poleTwistToNewtonLine_torusComplement,
    fun m => ⟨F.toric_pole_sections m, rfl⟩,
    F.toric_pole_sections_eq,
    F.toric_pole_sections_one,
    F.toric_pole_sections_torusComplement,
    F.characterLogMap_isIso,
    F.characterLogMap_decomposable,
    fun j m => ⟨F.toricLogTwistBiproductIso j m⟩,
    F.toric_bounded_row_vanishing⟩

end Projective.ToricChart.SmoothFan
