import PoleReduction.DifferentialForms.CommonResidue.GeometricLogMorphisms
import PoleReduction.DifferentialForms.CommonResidue.BoundedCechComparison

/-! # Logarithmic and bounded pole complexes of a relative strict SNC pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- The differential of a pole section with the bound raised by one. -/
def dPole (U : G.X.Opens) (q s : Nat) : PS G U q s →ₗ[R] PS G U (q + 1) (s + 1) :=
  ((dE G U q).comp (poleToE G U q s)).codRestrictOfInjective
    (poleToE G U (q + 1) (s + 1)) (poleToE_injective_open G U (q + 1) (s + 1))
    (fun x => let h := dE_poleSucc_open G U q s x; ⟨h.choose, h.choose_spec.symm⟩)

theorem poleToE_dPole (U : G.X.Opens) (q s : Nat) (x : PS G U q s) :
    poleToE G U (q + 1) (s + 1) (dPole G U q s x) = dE G U q (poleToE G U q s x) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

set_option maxHeartbeats 1000000 in
/-- In the reciprocal chart frame, differentiation acts on the numerator. -/
theorem chart_dPole (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q s : Nat)
    (w : LocalM (localChart G U C) q) :
    dPole G U.val q s (chartPoleMap G U C q s w) =
      chartPoleMap G U C (q + 1) (s + 1)
        (Intrinsic.differentialNumerator R (localChart G U C).P
          (localChart G U C).y (localChart G U C).t q s w) := by
  apply poleToE_injective G U
  let c := localChart G U C
  let frac := divide R c.P (Localization.Away c.t) c.y c.t q s w
  let num := Intrinsic.differentialNumerator R c.P c.y c.t q s w
  have ha := poleToE_dPole G U.val q s (chartPoleMap G U C q s w)
  have hb := congrArg (dE G U.val q) (chart_poleToE G U C q s w)
  have hc := chartE_d G U C q frac
  have hd := congrArg (chartEMap G U C (q + 1))
    (Intrinsic.dE_divide R c.P (Localization.Away c.t) c.y c.t q s w)
  exact ha.trans (hb.trans (hc.trans (hd.trans (chart_poleToE G U C (q + 1) (s + 1) num).symm)))

theorem dPole_restrict {U V : G.X.Opens} (h : V ≤ U) (q s : Nat) (x : PS G U q s) :
    sectionRestrict G (PoleSheaf G (q + 1) (s + 1)) h (dPole G U q s x) =
      dPole G V q s (sectionRestrict G (PoleSheaf G q s) h x) := by
  apply poleToE_injective_open G V (q + 1) (s + 1)
  rw [← poleToE_restrict_open, poleToE_dPole, poleToE_dPole, dE_restrict_open,
    poleToE_restrict_open]

def dPoleSheaf (q s : Nat) :
    (baseLinear G.toBase).obj (PoleSheaf G q s) ⟶
      (baseLinear G.toBase).obj (PoleSheaf G (q + 1) (s + 1)) where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (X := Sec G (PoleSheaf G q s) U.unop)
        (Y := Sec G (PoleSheaf G (q + 1) (s + 1)) U.unop) (dPole G U.unop q s)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (dPole_restrict G (leOfHom i.unop) q s x).symm }

theorem dPoleSheaf_sq (q s : Nat) :
    dPoleSheaf G q s ≫ dPoleSheaf G (q + 1) (s + 1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change dPole G U.unop (q + 1) (s + 1) (dPole G U.unop q s x) = 0
  apply poleToE_injective_open G U.unop (q + 1 + 1) (s + 1 + 1)
  rw [poleToE_dPole, poleToE_dPole, dE_sq, map_zero]

/-- The logarithmic de Rham complex for the enlarged boundary. -/
def logarithmicDeRham : RSheafComplex R (TopCat.of G.X) :=
  CochainComplex.of (fun q => (baseLinear G.toBase).obj (L G q)) (dLSheaf G) (dLSheaf_sq G)

/-- The complex with degree-q term Omega^q(log B)(qD). -/
def boundedDeRham : RSheafComplex R (TopCat.of G.X) :=
  CochainComplex.of (fun q => (baseLinear G.toBase).obj (PoleSheaf G q q))
    (fun q => dPoleSheaf G q q) (fun q => dPoleSheaf_sq G q q)

def logToBounded (U : G.X.Opens) (q : Nat) : LS G U q →ₗ[R] PS G U q q :=
  (logToE G U q).codRestrictOfInjective
    (poleToE G U q q) (poleToE_injective_open G U q q) (logToE_mem_bounded G U q)

theorem poleToE_logToBounded (U : G.X.Opens) (q : Nat) (x : LS G U q) :
    poleToE G U q q (logToBounded G U q x) = logToE G U q x :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

theorem logToBounded_injective (U : G.X.Opens) (q : Nat) :
    Function.Injective (logToBounded G U q) := by
  intro x y hxy
  have h := congrArg (poleToE G U q q) hxy
  rw [poleToE_logToBounded, poleToE_logToBounded] at h
  apply adaptedSections_ext G (L G q) U
  intro c hc
  apply logToE_injective G c.U q
  rw [← logToE_restrict_open G hc, h, logToE_restrict_open]

private def logToBoundedSheaf (q : Nat) :
    (baseLinear G.toBase).obj (L G q) ⟶ (baseLinear G.toBase).obj (PoleSheaf G q q) where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (X := Sec G (L G q) U.unop) (Y := Sec G (PoleSheaf G q q) U.unop)
        (logToBounded G U.unop q)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        let h := leOfHom i.unop
        change logToBounded G V.unop q (sectionRestrict G (L G q) h x) =
          sectionRestrict G (PoleSheaf G q q) h (logToBounded G U.unop q x)
        apply poleToE_injective_open G V.unop q q
        rw [poleToE_logToBounded, ← poleToE_restrict_open, poleToE_logToBounded,
          logToE_restrict_open] }

/-- The inclusion of logarithmic forms into the degree-wise Cartier twists. -/
def logarithmicToBounded : logarithmicDeRham G ⟶ boundedDeRham G :=
  CochainComplex.ofHom (fun q => logToBoundedSheaf G q) (fun q => by
    simp only [boundedDeRham, logarithmicDeRham, CochainComplex.of_d]
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change dPole G U.unop q q (logToBounded G U.unop q x) =
      logToBounded G U.unop (q + 1) (dL G U.unop q x)
    apply poleToE_injective_open G U.unop (q + 1) (q + 1)
    rw [poleToE_dPole, poleToE_logToBounded, poleToE_logToBounded, dE_logToE])

/-- Logarithmic forms along B with arbitrary ordinary poles along D. -/
def meromorphicDeRham : RSheafComplex R (TopCat.of G.X) :=
  CochainComplex.of (fun q => (baseLinear G.toBase).obj (E G q)) (dESheaf G) (dESheaf_sq G)

/-- The bounded complex maps to the meromorphic complex by the Cartier colimit maps. -/
def boundedToMeromorphic : boundedDeRham G ⟶ meromorphicDeRham G :=
  CochainComplex.ofHom (fun q => (baseLinear G.toBase).map (poleToESheaf G q q)) (fun q => by
    simp only [boundedDeRham, meromorphicDeRham, CochainComplex.of_d]
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (poleToE_dPole G U.unop q q x).symm)

/-- The augmented logarithmic complex maps to the meromorphic complex. -/
def logarithmicToMeromorphic : logarithmicDeRham G ⟶ meromorphicDeRham G :=
  CochainComplex.ofHom (fun q => (baseLinear G.toBase).map (logToESheaf G q)) (fun q => by
    simp only [logarithmicDeRham, meromorphicDeRham, CochainComplex.of_d]
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact dE_logToE G U.unop q x)

theorem logarithmicToBounded_toMeromorphic :
    logarithmicToBounded G ≫ boundedToMeromorphic G = logarithmicToMeromorphic G := by
  apply HomologicalComplex.hom_ext
  intro q
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact poleToE_logToBounded G U.unop q x

/-- The actual Cartier-twisted terms have no higher cohomology on affine intersections. -/
theorem boundedDeRham_acyclicOn {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover (TopCat.of G.X) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (GeometricCohomology.inter U J)) :
    AcyclicOn U (boundedDeRham G) :=
  acyclicOn_of_affine_quasicoherent G.toBase U (boundedDeRham G)
    (fun q => PoleSheaf G q q) (fun _ => rfl) (fun _ => inferInstance) hU

/-- The logarithmic terms are acyclic on the same affine intersections. -/
theorem logarithmicDeRham_acyclicOn {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover (TopCat.of G.X) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (GeometricCohomology.inter U J)) :
    AcyclicOn U (logarithmicDeRham G) :=
  acyclicOn_of_affine_quasicoherent G.toBase U (logarithmicDeRham G)
    (L G) (fun _ => rfl) (fun _ => inferInstance) hU

/-- Global bounded-row vanishing gives a bounded representative of the logarithmic cocycle. -/
theorem exists_bounded_representative {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover (TopCat.of G.X) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (GeometricCohomology.inter U J))
    (q : Nat)
    (hC : ∀ i < q + 1, ∀ a > 0,
      Subsingleton (SheafH ((boundedDeRham G).X i) a))
    (l : (cech U (logarithmicDeRham G)).X (q + 1))
    (hl : (cech U (logarithmicDeRham G)).d (q + 1) (q + 2) l = 0) :
    ∃ eta : PS G ⊤ (q + 1) (q + 1), ∃ nu : (cech U (boundedDeRham G)).X q,
      (cechMap U (logarithmicToBounded G)).f (q + 1) l =
        cechInject U (boundedDeRham G) 0 (q + 1) (q + 1) (by simp)
          (OrderedSections.augment U ((boundedDeRham G).X (q + 1)) eta) +
        (cech U (boundedDeRham G)).d q (q + 1) nu := by
  let f := cechMap U (logarithmicToBounded G)
  apply OrderedSections.exists_global_representative_in_cech U (boundedDeRham G)
    (boundedDeRham_acyclicOn G U hU) q hC
  have h := ConcreteCategory.congr_hom (f.comm (q + 1) (q + 2)) l
  change (cech U (boundedDeRham G)).d (q + 1) (q + 2) (f.f (q + 1) l) =
    f.f (q + 2) ((cech U (logarithmicDeRham G)).d (q + 1) (q + 2) l) at h
  rw [hl, map_zero] at h
  exact h

end Projective.CommonResidue.GeometricSNC
