import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueSheafLocality
import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueLocalAlgebra
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.SheafLogForms
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Geometry and flatness of the actual logarithmic sheaves

Affine presentations give quasicoherence, the relative smooth charts give the
ranks and vanishing above dimension, and localization over the adapted basis
gives flatness of the actual divisor sections over the base ring.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite ExteriorAlgebra TopologicalSpace
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

private local instance geometrySectionModule {X : Scheme} (F : X.Modules) (W : X.Opens) :
    Module (X.presheaf.obj (op W)) (F.val.obj (op W)) :=
  (F.val.obj (op W)).isModule

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Transport a presentation across the two actual affine restrictions. -/
private def presentationOverOfFromSpec {X : Scheme.{0}} (U : X.affineOpens)
    (F : X.Modules) (P : (F.restrict U.property.fromSpec).Presentation) :
    (F.over U.val).Presentation := by
  let j := U.property.isoSpec.hom
  let H := Scheme.Modules.restrictFunctor j
  letI : Limits.PreservesColimitsOfSize.{0, 0} H :=
    (Scheme.Modules.restrictAdjunction j).leftAdjoint_preservesColimits
  let P1 := P.map H (Scheme.Modules.restrictUnitIso j).symm
  let e1 : Iso (H.obj (F.restrict U.property.fromSpec)) (F.restrict (openInclusion U.val)) :=
    Iso.trans ((Scheme.Modules.restrictFunctorComp j U.property.fromSpec).app F).symm
      ((Scheme.Modules.restrictFunctorCongr U.property.isoSpec_hom_fromSpec).app F)
  let P2 := SheafOfModules.Presentation.ofIsIso e1.hom P1
  let e := Scheme.Modules.overEquiv U.val
  letI : Limits.PreservesColimitsOfSize.{0, 0} e.inverse :=
    e.symm.toAdjunction.leftAdjoint_preservesColimits
  let e2 : Iso (e.inverse.obj (F.restrict (openInclusion U.val))) (F.over U.val) :=
    Iso.trans (e.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U.val).app F).symm)
      (e.unitIso.app (F.over U.val)).symm
  let unitIso := U.val.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf
  exact SheafOfModules.Presentation.ofIsIso e2.hom (P2.map e.inverse unitIso.symm)

private theorem adaptedAffine_coversTop
    {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n) :
    (Opens.grothendieckTopology G.X).CoversTop (adaptedAffineBasis G) := by
  rw [Opens.coversTop_iff]
  apply top_unique
  intro x hx
  obtain ⟨U, ⟨hxU, ⟨hU, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G Top.top x hx
  let c : AdaptedAffineChart G := { U := U, chart := Classical.choice hC }
  exact Opens.mem_iSup.mpr (Exists.intro c hxU)

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

instance quasicoherentM (q : Nat) : (M G q).IsQuasicoherent := by
  letI (c : AdaptedAffineChart G) :
      ((M G q).over (adaptedAffineBasis G c)).IsQuasicoherent := by
    let T := ModuleCat.of (AffineSections G.X c.U) (LocalM (localChart G c.U c.chart) q)
    let P := presentationTilde T Set.univ (by simp) _ (Submodule.span_eq _)
    exact (presentationOverOfFromSpec c.U (M G q)
      (SheafOfModules.Presentation.ofIsIso (chartMFromSpecIso G c.U c.chart q).inv
        P)).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (M G q)
    (adaptedAffineBasis G) (adaptedAffine_coversTop G)

instance quasicoherentL (q : Nat) : (L G q).IsQuasicoherent := by
  letI (c : AdaptedAffineChart G) :
      ((L G q).over (adaptedAffineBasis G c)).IsQuasicoherent := by
    let T := ModuleCat.of (AffineSections G.X c.U) (LocalL (localChart G c.U c.chart) q)
    let P := presentationTilde T Set.univ (by simp) _ (Submodule.span_eq _)
    exact (presentationOverOfFromSpec c.U (L G q)
      (SheafOfModules.Presentation.ofIsIso (chartLFromSpecIso G c.U c.chart q).inv
        P)).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (L G q)
    (adaptedAffineBasis G) (adaptedAffine_coversTop G)

instance quasicoherentPole (q s : Nat) : (PoleSheaf G q s).IsQuasicoherent := by
  letI (c : AdaptedAffineChart G) :
      ((PoleSheaf G q s).over (adaptedAffineBasis G c)).IsQuasicoherent := by
    let T := ModuleCat.of (AffineSections G.X c.U) (LocalM (localChart G c.U c.chart) q)
    let P := presentationTilde T Set.univ (by simp) _ (Submodule.span_eq _)
    exact (presentationOverOfFromSpec c.U (PoleSheaf G q s)
      (SheafOfModules.Presentation.ofIsIso
        (chartPoleFromSpecIso G c.U c.chart q s).inv P)).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (PoleSheaf G q s)
    (adaptedAffineBasis G) (adaptedAffine_coversTop G)

instance quasicoherentE (q : Nat) : (E G q).IsQuasicoherent := by
  letI (c : AdaptedAffineChart G) :
      ((E G q).over (adaptedAffineBasis G c)).IsQuasicoherent := by
    let T := ModuleCat.of (AffineSections G.X c.U) (LocalE (localChart G c.U c.chart) q)
    let P := presentationTilde T Set.univ (by simp) _ (Submodule.span_eq _)
    exact (presentationOverOfFromSpec c.U (E G q)
      (SheafOfModules.Presentation.ofIsIso (chartEFromSpecIso G c.U c.chart q).inv
        P)).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (E G q)
    (adaptedAffineBasis G) (adaptedAffine_coversTop G)

instance quasicoherentDivisorLog (q : Nat) : (divisorLogSheaf G q).IsQuasicoherent := by
  let U : AdaptedAffineChart G -> G.transverse.subscheme.Opens :=
    fun c => (adaptedDivisorAffineOpen G c.U).val
  letI (c : AdaptedAffineChart G) : ((divisorLogSheaf G q).over (U c)).IsQuasicoherent := by
    let T := divisorFromSpecModel G c.U c.chart q
    let P := presentationTilde T Set.univ (by simp) _ (Submodule.span_eq _)
    exact (presentationOverOfFromSpec (adaptedDivisorAffineOpen G c.U) (divisorLogSheaf G q)
      (SheafOfModules.Presentation.ofIsIso
        (divisorFromSpecIso G c.U c.chart q).inv P)).isQuasicoherent
  apply SheafOfModules.IsQuasicoherent.of_coversTop (divisorLogSheaf G q) U
  rw [Opens.coversTop_iff]
  apply top_unique
  intro x hx
  obtain ⟨V, ⟨hxV, ⟨hV, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G Top.top ((closedInclusion G.transverse).base x) (by trivial)
  let c : AdaptedAffineChart G := { U := V, chart := Classical.choice hC }
  exact Opens.mem_iSup.mpr (Exists.intro c hxV)

end
end Projective.CommonResidue.GeometricSNC


/- Local ranks and vanishing above the relative dimension. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

private theorem snc_locally_standardSmooth_baseOn
    {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : Quiver.Hom X (Spec (CommRingCat.of R))) (n : Nat)
    [SmoothOfRelativeDimension n p] (U : X.affineOpens) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (baseOn (baseScalarMap p) U) := by
  have hs := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) p
    (inferInstance : SmoothOfRelativeDimension n p)
    (Subtype.mk Top.top (isAffineOpen_top (Spec (CommRingCat.of R)))) U
    (show U.val <= ((TopologicalSpace.Opens.map p.base).obj Top.top) from le_top)
  let rho := baseScalarMap (CategoryStruct.id (Spec (CommRingCat.of R)))
  have hrho : Function.Bijective rho := by
    dsimp [rho, baseScalarMap]
    exact ConcreteCategory.bijective_of_isIso _
  letI : Algebra R ((Spec (CommRingCat.of R)).presheaf.obj (op Top.top)) :=
    rho.toAlgebra
  let e : AlgEquiv R R ((Spec (CommRingCat.of R)).presheaf.obj (op Top.top)) :=
    { __ := RingEquiv.ofBijective rho hrho
      commutes' := fun r => rfl }
  have h := (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))).right _ e.toRingEquiv hs
  exact h

private theorem snc_standardSmooth_basicOpen
    {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : Quiver.Hom X (Spec (CommRingCat.of R))) (n : Nat)
    [SmoothOfRelativeDimension n p] (U : X.affineOpens) (x : X)
    (hx : Membership.mem U.val x) :
    exists f : AffineSections X U,
      And (Membership.mem (X.basicOpen f) x)
        (RingHom.IsStandardSmoothOfRelativeDimension n
          (baseOn (baseScalarMap p)
            (Subtype.mk (X.basicOpen f) (U.property.basicOpen f)))) := by
  classical
  let h := snc_locally_standardSmooth_baseOn p n U
  let s := h.choose
  have hs : Ideal.span s = Top.top := h.choose_spec.1
  let px := U.property.primeIdealOf (Subtype.mk x hx)
  have hex : exists f, And (Membership.mem s f) (Not (Membership.mem px.asIdeal f)) := by
    by_contra! hn
    have hsle : Ideal.span s <= px.asIdeal := Ideal.span_le.mpr hn
    rw [hs] at hsle
    exact px.isPrime.ne_top (top_unique hsle)
  obtain ⟨f, ⟨hfs, hfp⟩⟩ := hex
  refine Exists.intro f (And.intro ?_ ?_)
  next =>
    have hp : Membership.mem (PrimeSpectrum.basicOpen f) px := hfp
    rw [<- U.property.fromSpec_preimage_basicOpen] at hp
    change Membership.mem (X.basicOpen f) (U.property.fromSpec px) at hp
    simpa only [px, U.property.fromSpec_primeIdealOf] using hp
  next =>
    let V : X.affineOpens := Subtype.mk (X.basicOpen f) (U.property.basicOpen f)
    let phi := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    letI : Algebra R (AffineSections X U) := (baseOn (baseScalarMap p) U).toAlgebra
    letI : Algebra R (AffineSections X V) := (baseOn (baseScalarMap p) V).toAlgebra
    letI : Algebra (AffineSections X U) (AffineSections X V) := phi.toAlgebra
    have hphi : phi.comp (baseOn (baseScalarMap p) U) =
        baseOn (baseScalarMap p) V := by
      dsimp [phi, baseOn]
      rw [<- RingHom.comp_assoc, <- CommRingCat.hom_comp, <- Functor.map_comp]
      rfl
    letI : IsScalarTower R (AffineSections X U) (AffineSections X V) :=
      IsScalarTower.of_algebraMap_eq' hphi.symm
    letI : IsLocalization.Away f (AffineSections X V) := U.property.isLocalization_basicOpen f
    let e : AlgEquiv R (Localization.Away f) (AffineSections X V) :=
      (IsLocalization.algEquiv (Submonoid.powers f)
        (Localization.Away f) (AffineSections X V)).restrictScalars R
    have hl := h.choose_spec.2 f hfs
    have ht := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).left
      ((algebraMap (AffineSections X U) (Localization.Away f)).comp
        (baseOn (baseScalarMap p) U)) e.toRingEquiv hl
    have he : e.toRingHom.comp
        ((algebraMap (AffineSections X U) (Localization.Away f)).comp
          (baseOn (baseScalarMap p) U)) = baseOn (baseScalarMap p) V := by
      change e.toRingHom.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (AffineSections X V)
      exact e.toAlgHom.comp_algebraMap
    rw [he] at ht
    exact ht

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance rankAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

/-- Retaining the chart while shrinking to a free ordinary cotangent module. -/
theorem exists_adapted_standardSmooth_le (W : G.X.Opens) (x : G.X)
    (hx : Membership.mem W x) :
    exists U : G.X.affineOpens, exists C : AdaptedChartOn G U,
      And (Membership.mem U.val x)
        (And (U.val <= W)
          (Algebra.IsStandardSmoothOfRelativeDimension n R (AffineSections G.X U))) := by
  classical
  obtain ⟨V, ⟨hxV, ⟨hVW, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G W x hx
  letI : SmoothOfRelativeDimension n G.toBase := G.dimension
  obtain ⟨f, ⟨hxf, hstd⟩⟩ :=
    snc_standardSmooth_basicOpen G.toBase n V x hxV
  let U : G.X.affineOpens := Subtype.mk (G.X.basicOpen f) (V.property.basicOpen f)
  have hUV : U.val <= V.val := G.X.basicOpen_le f
  obtain ⟨C⟩ := good_restrict (beta G) G.boundary G.transverse hUV hC
  refine Exists.intro U (Exists.intro C (And.intro hxf (And.intro (hUV.trans hVW) ?_)))
  letI : Algebra R (AffineSections G.X U) := (baseOn (beta G) U).toAlgebra
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp hstd

private def chartMStructureEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((M G q).val.obj (op U.val)) := by
  let f : LinearMap (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((M G q).val.obj (op U.val)) :=
    { toFun := chartMMap G U C q
      map_add' := (chartMMap G U C q).map_add
      map_smul' := by
        intro a z
        exact chartMMap_smul G U C q a z }
  exact LinearEquiv.ofBijective f (chartMMap_bijective G U C q)

private def chartCotangentOrdinaryEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) 1)
      (KaehlerDifferential R (AffineSections G.X U)) :=
  (exteriorPower.oneEquiv (AffineSections G.X U)
    (LogCotangent R (AffineSections G.X U) C.y)).trans
      (localChart G U C).logCotangentKaehlerEquiv

/-- The actual logarithmic cotangent sheaf is locally free of rank n. -/
theorem logCotangent_locallyFree : forall x : G.X,
    exists U : G.X.affineOpens, And (Membership.mem U.val x)
      (And (Module.Free (AffineSections G.X U) ((M G 1).val.obj (op U.val)))
        (Module.finrank (AffineSections G.X U) ((M G 1).val.obj (op U.val)) = n)) := by
  intro x
  obtain ⟨U, ⟨C, ⟨hxU, ⟨_, hstd⟩⟩⟩⟩ :=
    exists_adapted_standardSmooth_le G Top.top x (show Membership.mem Top.top x from trivial)
  letI : Nontrivial (AffineSections G.X U) :=
    (U.property.primeIdealOf (Subtype.mk x hxU)).nontrivial
  letI : Algebra.IsStandardSmoothOfRelativeDimension n R (AffineSections G.X U) := hstd
  letI : Algebra.IsStandardSmooth R (AffineSections G.X U) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let e := (chartCotangentOrdinaryEquiv G U C).symm.trans (chartMStructureEquiv G U C 1)
  refine Exists.intro U (And.intro hxU (And.intro (Module.Free.of_equiv e) ?_))
  exact e.finrank_eq.symm.trans
    (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n))

private theorem localE_above_dimension_of_standardSmooth
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    [Nontrivial (AffineSections G.X U)]
    [Algebra.IsStandardSmoothOfRelativeDimension n R (AffineSections G.X U)] :
    Subsingleton (LocalE (localChart G U C) (n + 1)) := by
  let P := AffineSections G.X U
  let Q := LogCotangent R P C.y
  let e : LinearEquiv (RingHom.id P) Q (KaehlerDifferential R P) :=
    (localChart G U C).logCotangentKaehlerEquiv
  letI : Algebra.IsStandardSmooth R P :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  letI : Module.Free P Q := Module.Free.of_equiv e.symm
  letI : Module.Finite P Q := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hrank : Module.finrank P Q = n := e.finrank_eq.trans
    (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n))
  let b := Module.finBasisOfFinrankEq P Q hrank
  letI : Subsingleton (LocalM (localChart G U C) (n + 1)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := P) b b.span_eq (n + 1)
      (by simp only [Nat.card_fin]; exact Nat.lt_succ_self n)
  let eA := logLocalizationEquiv R P (Localization.Away C.t) C.y C.t (n + 1)
  exact eA.symm.toEquiv.subsingleton

/-- Vanishing above the relative dimension on every open, by actual sheaf locality. -/
theorem meromorphic_sections_above_dimension (U : G.X.affineOpens) :
    Subsingleton (ES G U.val (n + 1)) := by
  classical
  have hlocal (x : U.val) :
      exists V : G.X.affineOpens, exists C : AdaptedChartOn G V,
        And (Membership.mem V.val (x : G.X))
          (And (V.val <= U.val)
            (Algebra.IsStandardSmoothOfRelativeDimension n R (AffineSections G.X V))) :=
    exists_adapted_standardSmooth_le G U.val x.val x.property
  choose V C hx hVU hstd using hlocal
  refine Subsingleton.intro (fun a b => ?_)
  refine ((baseLinear G.toBase).obj (E G (n + 1))).eq_of_locally_eq'
    (U := fun x : U.val => (V x).val) U.val
    (fun x => homOfLE (hVU x)) ?_ a b ?_
  next =>
    intro x hxU
    exact Opens.mem_iSup.mpr (Exists.intro (Subtype.mk x hxU) (hx (Subtype.mk x hxU)))
  next =>
    intro x
    letI : Nontrivial (AffineSections G.X (V x)) :=
      ((V x).property.primeIdealOf (Subtype.mk x.val (hx x))).nontrivial
    letI : Algebra.IsStandardSmoothOfRelativeDimension n R (AffineSections G.X (V x)) :=
      hstd x
    letI : Subsingleton (LocalE (localChart G (V x) (C x)) (n + 1)) :=
      localE_above_dimension_of_standardSmooth G (V x) (C x)
    obtain ⟨z, hz⟩ := (chartEMap_bijective G (V x) (C x) (n + 1)).2
      (sectionRestrict G (E G (n + 1)) (hVU x) a)
    obtain ⟨w, hw⟩ := (chartEMap_bijective G (V x) (C x) (n + 1)).2
      (sectionRestrict G (E G (n + 1)) (hVU x) b)
    exact hz.symm.trans ((congrArg (chartEMap G (V x) (C x) (n + 1))
      (Subsingleton.elim z w)).trans hw)

private def divisorCotangentOrdinaryEquiv (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) :
    LinearEquiv (RingHom.id (AffineDivisorSections G U))
      (LogCotangent R (AffineDivisorSections G U) (adaptedDivisorEquation G U C))
      (KaehlerDifferential R (AffineDivisorSections G U)) := by
  let P := (localChart G U C).P
  let A := LocalDivRing (localChart G U C)
  let B := AffineDivisorSections G U
  let S := MvPolynomial (Fin C.r) R
  letI : Algebra S P := (localChart G U C).boundaryAlg
  letI : IsScalarTower R S P := (localChart G U C).boundaryTower
  letI : Algebra S A := Ideal.Quotient.algebra S
  letI : IsScalarTower R S A :=
    Ideal.Quotient.isScalarTower R S (Ideal.span {(localChart G U C).t})
  letI : IsScalarTower S P A :=
    Ideal.Quotient.isScalarTower S P (Ideal.span {(localChart G U C).t})
  let e : AlgEquiv R A B :=
    AlgEquiv.ofBijective (divisorRingMap G U C) (divisorRingMap_bijective G U C)
  letI : Algebra S B := (e.toRingHom.comp (algebraMap S A)).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' (by
    ext r
    change algebraMap R B r = e (algebraMap S A (algebraMap R S r))
    rw [<- IsScalarTower.algebraMap_apply R S A, e.commutes])
  letI : Algebra.Smooth S A := (localChart G U C).transverseSmooth
  letI : Algebra.Smooth S B :=
    (RingHom.Smooth.comp
      ((RingHom.smooth_algebraMap).mpr (inferInstance : Algebra.Smooth S A))
      (RingHom.Smooth.of_bijective e.bijective)).toAlgebra
  have hy : (fun i : Fin C.r => algebraMap S B (MvPolynomial.X i)) =
      adaptedDivisorEquation G U C := by
    funext i
    change e (algebraMap S A (MvPolynomial.X i)) =
      e (algebraMap P A (C.y i))
    exact congrArg e
      ((IsScalarTower.algebraMap_apply S P A (MvPolynomial.X i)).trans
        (congrArg (algebraMap P A) ((localChart G U C).hy i)))
  exact (LogCotangent.boundaryEquiv R B (adaptedDivisorEquation G U C) hy.symm).trans
    logCotangentKaehlerEquiv_of_formallySmooth

set_option backward.isDefEq.respectTransparency false in
/-- Standard-smooth divisor neighbourhoods obtained by lifting a divisor function. -/
theorem exists_adapted_divisor_standardSmooth (x : G.transverse.subscheme) :
    exists U : G.X.affineOpens, exists C : AdaptedChartOn G U,
      And (Membership.mem (adaptedDivisorAffineOpen G U).val x)
        (Algebra.IsStandardSmoothOfRelativeDimension (n - 1) R (AffineDivisorSections G U)) := by
  classical
  let i := closedInclusion G.transverse
  let pD := CategoryStruct.comp i G.toBase
  have hdim : SmoothOfRelativeDimension (n - 1) pD := by
    have h := G.transverseStrata (∅ : Finset G.J)
    simp only [Finset.card_empty, Nat.zero_add] at h
    rw [Finset.sup_empty (f := G.boundary), bot_sup_eq] at h
    rcases h with h | he
    next => exact h.2
    next => exact (he.false x).elim
  letI : SmoothOfRelativeDimension (n - 1) pD := hdim
  obtain ⟨U, ⟨hxU, ⟨_, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G Top.top (i.base x) (by trivial)
  let C := Classical.choice hC
  let W := adaptedDivisorAffineOpen G U
  obtain ⟨f, ⟨hxf, hstd⟩⟩ :=
    snc_standardSmooth_basicOpen pD (n - 1) W x hxU
  obtain ⟨c, hc⟩ := (divisorRingMap_bijective G U C).2 f
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c
  have haf : restrictFunctionToD G U a = f := by
    rw [<- divisorRingMap_mk G U C a, ha]
    exact hc
  let V : G.X.affineOpens := Subtype.mk (G.X.basicOpen a) (U.property.basicOpen a)
  have hVU : V.val <= U.val := G.X.basicOpen_le a
  let C' := Classical.choice (good_restrict (beta G) G.boundary G.transverse hVU hC)
  have hopen : (adaptedDivisorAffineOpen G V).val = G.transverse.subscheme.basicOpen f := by
    change (TopologicalSpace.Opens.map i.base).obj (G.X.basicOpen a) = _
    rw [Scheme.Hom.preimage_basicOpen]
    exact congrArg G.transverse.subscheme.basicOpen haf
  have hW : adaptedDivisorAffineOpen G V =
      Subtype.mk (G.transverse.subscheme.basicOpen f) (W.property.basicOpen f) :=
    Subtype.ext hopen
  refine Exists.intro V (Exists.intro C' (And.intro ?_ ?_))
  next => rw [hopen]; exact hxf
  next =>
    -- Transport the affine ring and its base algebra along the equality of opens.
    rw [<- hW] at hstd
    letI : Algebra R (AffineDivisorSections G V) := affineDivisorSectionsAlgebra G V
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n - 1)).mp hstd

/-- The actual divisor logarithmic cotangent has rank n-1, including the empty case. -/
theorem divisorLogCotangent_locallyFree : forall x : G.transverse.subscheme,
    exists U : G.transverse.subscheme.affineOpens, And (Membership.mem U.val x)
      (And (Module.Free (AffineSections G.transverse.subscheme U)
        ((divisorLogSheaf G 1).val.obj (op U.val)))
        (Module.finrank (AffineSections G.transverse.subscheme U)
          ((divisorLogSheaf G 1).val.obj (op U.val)) = n - 1)) := by
  intro x
  obtain ⟨U, ⟨C, ⟨hx, hstd⟩⟩⟩ :=
    exists_adapted_divisor_standardSmooth G x
  let W := adaptedDivisorAffineOpen G U
  letI : Nontrivial (AffineDivisorSections G U) :=
    (W.property.primeIdealOf (Subtype.mk x hx)).nontrivial
  letI : Algebra.IsStandardSmoothOfRelativeDimension (n - 1) R (AffineDivisorSections G U) := hstd
  letI : Algebra.IsStandardSmooth R (AffineDivisorSections G U) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n - 1)
  let e0 := (exteriorPower.oneEquiv (AffineDivisorSections G U)
    (LogCotangent R (AffineDivisorSections G U) (adaptedDivisorEquation G U C))).trans
      (divisorCotangentOrdinaryEquiv G U C)
  let e : LinearEquiv (RingHom.id (AffineDivisorSections G U))
      (KaehlerDifferential R (AffineDivisorSections G U))
      ((divisorLogSheaf G 1).val.obj (op W.val)) :=
    e0.symm.trans (divisorLogSectionEquiv G U C 1)
  have hfree : Module.Free (AffineDivisorSections G U)
      ((divisorLogSheaf G 1).val.obj (op W.val)) :=
    Module.Free.of_equiv' (R := AffineDivisorSections G U)
      (inferInstance : Module.Free (AffineDivisorSections G U)
        (KaehlerDifferential R (AffineDivisorSections G U))) e
  refine Exists.intro W (And.intro hx (And.intro hfree ?_))
  exact e.finrank_eq.symm.trans
    (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (n - 1)))

end Projective.CommonResidue.GeometricSNC


/- Flatness over arbitrary affine opens. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology

private local instance divisorFlatSectionModule {X : Scheme} (F : X.Modules) (W : X.Opens) :
    Module (X.presheaf.obj (op W)) (F.val.obj (op W)) :=
  (F.val.obj (op W)).isModule

private theorem snc_smooth_baseOn
    {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : Quiver.Hom X (Spec (CommRingCat.of R))) [Smooth p]
    (U : X.affineOpens) : RingHom.Smooth (baseOn (baseScalarMap p) U) := by
  have hs := p.smooth_appLE (isAffineOpen_top (Spec (CommRingCat.of R))) U.property
    (show U.val <= ((TopologicalSpace.Opens.map p.base).obj Top.top) from le_top)
  let rho := baseScalarMap (CategoryStruct.id (Spec (CommRingCat.of R)))
  have he : RingHom.Smooth rho := by
    apply RingHom.Smooth.of_bijective
    dsimp [rho, baseScalarMap]
    exact ConcreteCategory.bijective_of_isIso _
  have h := RingHom.Smooth.comp he hs
  exact h

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance flatAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

set_option backward.isDefEq.respectTransparency false in
private theorem snc_divisor_dimension :
    SmoothOfRelativeDimension (n - 1)
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase) := by
  have h := G.transverseStrata (∅ : Finset G.J)
  simp only [Finset.card_empty, Nat.zero_add] at h
  rw [Finset.sup_empty (f := G.boundary), bot_sup_eq] at h
  rcases h with h | he
  next => exact h.2
  next =>
    exact { exists_isStandardSmoothOfRelativeDimension := fun x => (he.false x).elim }

private theorem divisorLogSections_flat_of_chart
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    Module.Flat (AffineDivisorSections G U)
      ((divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val)) := by
  let A := AffineDivisorSections G U
  let Q := LogCotangent R A (adaptedDivisorEquation G U C)
  let pD := CategoryStruct.comp (closedInclusion G.transverse) G.toBase
  letI : SmoothOfRelativeDimension (n - 1) pD := snc_divisor_dimension G
  letI : Smooth pD := SmoothOfRelativeDimension.smooth (n - 1) pD
  letI : Algebra.Smooth R A :=
    (RingHom.smooth_algebraMap).mp (snc_smooth_baseOn pD (adaptedDivisorAffineOpen G U))
  let e := divisorCotangentOrdinaryEquiv G U C
  letI : Module.Projective A Q := Module.Projective.of_equiv e.symm
  letI : Module.Projective A (LogForms R A (adaptedDivisorEquation G U C) q) :=
    projective_exteriorPower A Q q
  letI : Module.Flat A (LogForms R A (adaptedDivisorEquation G U C) q) :=
    Module.Flat.of_projective
  exact Module.Flat.of_linearEquiv (divisorLogSectionEquiv G U C q).symm

private theorem adapted_basicOpen_span (U : G.X.affineOpens) :
    Ideal.span {f : AffineSections G.X U |
      Good (beta G) G.boundary G.transverse
        (Subtype.mk (G.X.basicOpen f) (U.property.basicOpen f))} = Top.top := by
  classical
  let s : Set (AffineSections G.X U) := {f |
    Good (beta G) G.boundary G.transverse
      (Subtype.mk (G.X.basicOpen f) (U.property.basicOpen f))}
  by_contra hne
  obtain ⟨m, ⟨hm, hle⟩⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
  let p : PrimeSpectrum (AffineSections G.X U) := { asIdeal := m, isPrime := hm.isPrime }
  let x := U.property.fromSpec p
  have hxU : Membership.mem U.val x := by
    change Membership.mem ((TopologicalSpace.Opens.map U.property.fromSpec.base).obj U.val) p
    rw [U.property.fromSpec_preimage_self]
    trivial
  obtain ⟨V, ⟨hxV, ⟨_, hC⟩⟩⟩ :=
    exists_adaptedAffine_le G U.val x hxU
  obtain ⟨f, ⟨hfV, hxf⟩⟩ :=
    U.property.exists_basicOpen_le (Subtype.mk x hxV) hxU
  have hfs : Membership.mem s f :=
    good_restrict (beta G) G.boundary G.transverse hfV hC
  have hfp : Not (Membership.mem m f) := by
    change Membership.mem (PrimeSpectrum.basicOpen f) p
    rw [<- U.property.fromSpec_preimage_basicOpen]
    exact hxf
  exact hfp (hle (Ideal.subset_span hfs))

private theorem divisor_baseScalar (U : G.X.affineOpens) (r : R) :
    algebraMap R (AffineDivisorSections G U) r =
      restrictFunctionToD G U (baseOn (beta G) U r) := by
  exact (baseScalars_pushforward G.toBase
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (closedInclusion G.transverse) rfl U.val r).symm

private local instance divisorSectionsStructureModule (U : G.X.affineOpens) (q : Nat) :
    Module (AffineDivisorSections G U) (NS G U.val q) :=
  ((divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val)).isModule

private theorem divisorSectionsStructureTower (U : G.X.affineOpens) (q : Nat) :
    IsScalarTower R (AffineDivisorSections G U) (NS G U.val q) := by
  refine IsScalarTower.of_algebraMap_smul ?_
  intro r z
  have hs := baseLinear_smul G.toBase (N G q) U.val r z
  change SMul.smul r z =
    SMul.smul (restrictFunctionToD G U (baseOn (beta G) U r))
      (show (divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val) from z) at hs
  exact (congrArg (fun a : AffineDivisorSections G U =>
    SMul.smul a
      (show (divisorLogSheaf G q).val.obj (op (adaptedDivisorAffineOpen G U).val) from z))
        (divisor_baseScalar G U r)).trans hs.symm

/-- Actual divisor sections on every affine open are flat over the base ring. -/
theorem divisorSections_flat (U : G.X.affineOpens) (q : Nat) :
    Module.Flat R (NS G U.val q) := by
  classical
  let D := G.transverse.subscheme
  let W := adaptedDivisorAffineOpen G U
  let F := divisorLogSheaf G q
  let S := AffineDivisorSections G U
  let phi := restrictFunctionToD G U
  let goodFunctions : Set (AffineSections G.X U) := {f |
    Good (beta G) G.boundary G.transverse
      (Subtype.mk (G.X.basicOpen f) (U.property.basicOpen f))}
  let s : Set S := Set.image phi goodFunctions
  letI (f : S) : Module S (affineBasicSections W F f) :=
    (affineBasicSections W F f).isModule
  have hspan : Ideal.span s = Top.top := by
    change Ideal.span (Set.image phi goodFunctions) = Top.top
    rw [<- Ideal.map_span, adapted_basicOpen_span G U, Ideal.map_top]
  have hflat (z : s) : Module.Flat S (affineBasicSections W F z.val) := by
    obtain ⟨a, ⟨ha, haz⟩⟩ := z.property
    let V : G.X.affineOpens := Subtype.mk (G.X.basicOpen a) (U.property.basicOpen a)
    let C := Classical.choice ha
    have hopen : (adaptedDivisorAffineOpen G V).val = D.basicOpen z.val := by
      change (TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj
        (G.X.basicOpen a) = _
      rw [Scheme.Hom.preimage_basicOpen]
      exact congrArg D.basicOpen haz
    let B := D.presheaf.obj (op (D.basicOpen z.val))
    letI : Algebra S B :=
      (D.presheaf.map (homOfLE (D.basicOpen_le z.val)).op).hom.toAlgebra
    letI : IsLocalization.Away z.val B := W.property.isLocalization_basicOpen z.val
    letI : Module B (affineBasicSections W F z.val) :=
      (F.val.obj (op (D.basicOpen z.val))).isModule
    letI : IsScalarTower S B (affineBasicSections W F z.val) :=
      IsScalarTower.of_compHom S B (F.val.obj (op (D.basicOpen z.val)))
    letI : Module.Flat S B := IsLocalization.flat B (Submonoid.powers z.val)
    letI : Module.Flat B (affineBasicSections W F z.val) := by
      -- Transport the function-ring action along the equality of opens.
      change Module.Flat (D.presheaf.obj (op (D.basicOpen z.val)))
        (F.val.obj (op (D.basicOpen z.val)))
      rw [<- hopen]
      exact divisorLogSections_flat_of_chart G V C q
    exact Module.Flat.trans S B (affineBasicSections W F z.val)
  letI (z : s) : IsLocalizedModule (Submonoid.powers z.val)
      (affineBasicRestriction W F z.val) :=
    affineSections_isLocalizedModule W F z.val
  have hflatS : Module.Flat S (F.val.obj (op W.val)) :=
    Module.flat_of_isLocalized_span S (F.val.obj (op W.val)) s hspan
      (fun z => affineBasicSections W F z.val)
      (fun z => affineBasicRestriction W F z.val) hflat
  let pD := CategoryStruct.comp (closedInclusion G.transverse) G.toBase
  letI : SmoothOfRelativeDimension (n - 1) pD := snc_divisor_dimension G
  letI : Smooth pD := SmoothOfRelativeDimension.smooth (n - 1) pD
  letI : Algebra.Smooth R S :=
    (RingHom.smooth_algebraMap).mp (snc_smooth_baseOn pD W)
  letI : Module.Flat R S := Algebra.Smooth.flat R S
  letI : Module S (NS G U.val q) := (F.val.obj (op W.val)).isModule
  letI : IsScalarTower R S (NS G U.val q) := divisorSectionsStructureTower G U q
  letI : Module.Flat S (NS G U.val q) := hflatS
  exact Module.Flat.trans R S (NS G U.val q)

end Projective.CommonResidue.GeometricSNC


