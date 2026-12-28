import PoleReduction.DifferentialForms.CommonResidue.GeometricLogBaseChange
import PoleReduction.DifferentialForms.CommonResidue.AdaptedCover

/-!
# The adapted cover of the actual logarithmic sheaves

The cover can be any finite affine cover. In particular, no chart, adaptedness
proof, comparison map, or injectivity assertion is a parameter of the
construction. The residue is defined on the range of the logarithmic
inclusion. Its inverse on this range is constructed from injectivity.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}

section Intersections

variable (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)

/-- Adding cover indices makes the actual affine intersection smaller. -/
theorem inter_antitone
    {s t : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : s.val <= t.val) : (inter G A t).val <= (inter G A s).val := by
  rw [inter_val, inter_val]
  apply le_iInf
  intro i
  exact iInf_le_of_le (Subtype.mk i.val (h i.property)) le_rfl

/-- The divisor has no point over the indicated actual intersection. -/
def sheafCoverMissesDivisor
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) : Prop :=
  forall x : G.transverse.subscheme,
    Not (Membership.mem (inter G A s).val ((closedInclusion G.transverse).base x))

theorem sheafCoverMissesDivisor_iff_isEmpty
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    sheafCoverMissesDivisor G A s <->
      IsEmpty {x : G.transverse.subscheme //
        Membership.mem (inter G A s).val ((closedInclusion G.transverse).base x)} := by
  constructor
  next =>
    intro h
    exact IsEmpty.mk (fun x => h x.val x.property)
  next =>
    intro h x hx
    exact h.false (Subtype.mk x hx)

theorem sheafCoverMissesDivisor_mono
    {s t : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : s.val <= t.val) :
    sheafCoverMissesDivisor G A s -> sheafCoverMissesDivisor G A t := by
  intro hs x hx
  exact hs x (inter_antitone G A h hx)

end Intersections

section EmptyDivisor

variable (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)

/-- Closed pushforward over an empty inverse-image open has zero sections.
The argument uses the zero structure ring on that open, and therefore also
covers a zero quotient ring without introducing a Nontrivial instance. -/
theorem divisorSections_subsingleton_of_missesDivisor
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x)))
    (q : Nat) :
    Subsingleton (NS G U.val q) := by
  let W : G.transverse.subscheme.Opens :=
    (TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val
  have hW : W = Bot.bot := by
    apply le_antisymm
    next =>
      intro x hx
      exact False.elim (hD x hx)
    next => exact bot_le
  letI : Subsingleton (G.transverse.subscheme.presheaf.obj (op W)) :=
    CommRingCat.subsingleton_of_isTerminal
      (G.transverse.subscheme.sheaf.isTerminalOfEqEmpty hW)
  change Subsingleton ((divisorLogSheaf G q).val.obj (op W))
  letI : Module (G.transverse.subscheme.presheaf.obj (op W))
      ((divisorLogSheaf G q).val.obj (op W)) :=
    ((divisorLogSheaf G q).val.obj (op W)).isModule
  have hone : (1 : G.transverse.subscheme.presheaf.obj (op W)) = 0 :=
    Subsingleton.elim _ _
  have hz (a : (divisorLogSheaf G q).val.obj (op W)) : a = 0 := by
    calc
      a = SMul.smul (1 : G.transverse.subscheme.presheaf.obj (op W)) a :=
        (one_smul _ a).symm
      _ = SMul.smul (0 : G.transverse.subscheme.presheaf.obj (op W)) a := by rw [hone]
      _ = 0 := zero_smul _ a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Disjointness pulls back along the actual projection of the divisor. -/
theorem genericOpen_missesDivisor
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x))) :
    forall x : (genericPair G K).transverse.subscheme,
      Not (Membership.mem (genericOpen G K U).val
        ((closedInclusion (genericPair G K).transverse).base x)) := by
  intro x hx
  apply hD ((genericDivisorProjection G K).base x)
  have hs := congrArg
    (fun f : Quiver.Hom (genericPair G K).transverse.subscheme G.X => f.base x)
    (genericDivisorProjection_inclusion G K)
  change (closedInclusion G.transverse).base ((genericDivisorProjection G K).base x) =
    (genericProjection G K).base
      ((closedInclusion (genericPair G K).transverse).base x) at hs
  rw [hs]
  exact hx

theorem logToEK_surjective_of_missesDivisor
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x)))
    (q : Nat) :
    Function.Surjective (logToEK G U K q) := by
  exact logToE_surjective_of_missesDivisor (genericPair G K) (genericOpen G K U)
    (genericOpen_missesDivisor G U K hD) q

theorem divisorGenericSections_subsingleton_of_missesDivisor
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x)))
    (q : Nat) :
    Subsingleton (NSK G K U q) :=
  divisorSections_subsingleton_of_missesDivisor
    (genericPair G K) (genericOpen G K U) (genericOpen_missesDivisor G U K hD) q

theorem residueK_eq_zero_of_missesDivisor
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x)))
    (q : Nat) (x : LSK G K U (q + 1)) :
    resK G U K q x = 0 := by
  letI := divisorGenericSections_subsingleton_of_missesDivisor G U K hD q
  exact Subsingleton.elim _ _

end EmptyDivisor

section CoverMapPackaging

variable (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The actual meromorphic pullback with its required semilinear type. -/
def geometricPullbackESemilinear (q : Nat) :
    LinearMap (algebraMap R K) (ES G U.val q) (ESK G K U q) where
  toFun := genericE G U K q
  map_add' a b := (genericE G U K q).map_add a b
  map_smul' r a := by
    change genericE G U K q (SMul.smul r a) =
      SMul.smul r (genericE G U K q a)
    exact (genericE G U K q).map_smul r a

theorem geometricPullbackESemilinear_apply (q : Nat) (a : ES G U.val q) :
    geometricPullbackESemilinear G U K q a = genericE G U K q a := rfl

/-- The actual divisor pullback with its required semilinear type. -/
def geometricPullbackNSemilinear (q : Nat) :
    LinearMap (algebraMap R K) (NS G U.val q) (NSK G K U q) where
  toFun := genericN G U K q
  map_add' a b := (genericN G U K q).map_add a b
  map_smul' r a := by
    change genericN G U K q (SMul.smul r a) =
      SMul.smul r (genericN G U K q a)
    exact (genericN G U K q).map_smul r a

theorem geometricPullbackNSemilinear_apply (q : Nat) (a : NS G U.val q) :
    geometricPullbackNSemilinear G U K q a = genericN G U K q a := rfl

/-- The actual logarithmic inclusion identifies its domain with its range. -/
def geometricLogRangeEquiv (q : Nat) :
    LinearEquiv (RingHom.id K) (LSK G K U q)
      (LinearMap.range (logToEK G U K q)) := by
  refine LinearEquiv.ofBijective (logToEK G U K q).rangeRestrict
    (And.intro ?_ ?_)
  next =>
    intro a b hab
    exact logToEK_injective G U K q (congrArg Subtype.val hab)
  next =>
    intro x
    obtain ⟨a, ha⟩ := x.property
    exact Exists.intro a (Subtype.ext ha)

theorem geometricLogRangeEquiv_apply (q : Nat) (a : LSK G K U q) :
    (geometricLogRangeEquiv G U K q a).val = logToEK G U K q a := rfl

/-- Residue is evaluated on the unique logarithmic preimage. -/
def geometricResidueOnRange (q : Nat) :
    LinearMap (RingHom.id K)
      (LinearMap.range (logToEK G U K (q + 1))) (NSK G K U q) :=
  (resK G U K q).comp
    (geometricLogRangeEquiv G U K (q + 1)).symm.toLinearMap

theorem geometricResidueOnRange_eq (q : Nat) :
    geometricResidueOnRange G U K q =
      (resK G U K q).comp
        (geometricLogRangeEquiv G U K (q + 1)).symm.toLinearMap := rfl

theorem geometricResidueOnRange_apply (q : Nat)
    (a : LSK G K U (q + 1)) :
    geometricResidueOnRange G U K q
      ((logToEK G U K (q + 1)).rangeRestrict a) = resK G U K q a := by
  change resK G U K q
    ((geometricLogRangeEquiv G U K (q + 1)).symm
      (geometricLogRangeEquiv G U K (q + 1) a)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem geometricResidueOnRange_apply_eq (q : Nat)
    (x : LinearMap.range (logToEK G U K (q + 1)))
    (a : LSK G K U (q + 1))
    (ha : logToEK G U K (q + 1) a = x.val) :
    geometricResidueOnRange G U K q x = resK G U K q a := by
  have hx : (logToEK G U K (q + 1)).rangeRestrict a = x := Subtype.ext ha
  rw [<- hx, geometricResidueOnRange_apply]

end CoverMapPackaging

/-- The required cover uses the actual integral and generic section modules. -/
def geometricSheafCover (G : RelativeStrictSNCPair R n)
    (A : FiniteAffineCover G) (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] : AdaptedCover R K (Fin A.card) where
  Int sigma q := ES G (inter G A sigma).val q
  intAddCommGroup sigma q := inferInstance
  intModule sigma q := inferInstance
  pole sigma q s := LinearMap.range (poleToE G (inter G A sigma).val q s)
  Gen sigma q := ESK G K (inter G A sigma) q
  genAddCommGroup sigma q := inferInstance
  genModule sigma q := inferInstance
  toGen sigma q := geometricPullbackESemilinear G (inter G A sigma) K q
  d sigma q := dEK G (inter G A sigma) K q
  log sigma q := LinearMap.range (logToEK G (inter G A sigma) K q)
  Div sigma q := NS G (inter G A sigma).val q
  divAddCommGroup sigma q := inferInstance
  divModule sigma q := inferInstance
  DivK sigma q := NSK G K (inter G A sigma) q
  divKAddCommGroup sigma q := inferInstance
  divKModule sigma q := inferInstance
  divToK sigma q := geometricPullbackNSemilinear G (inter G A sigma) K q
  dDiv sigma q := dN G (inter G A sigma).val q
  dDivK sigma q := dNK G (inter G A sigma) K q
  res sigma q := geometricResidueOnRange G (inter G A sigma) K q
  restrictInt h q := restrictES G (inter_antitone G A h) q
  restrictGen h q := restrictESK G K (inter_antitone G A h) q
  restrictDiv h q := restrictNS G (inter_antitone G A h) q
  restrictDivK h q := restrictNSK G K (inter_antitone G A h) q
  missesDivisor sigma := sheafCoverMissesDivisor G A sigma

section CoverLaws

variable (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

local notation "GC" => geometricSheafCover G A K

-- Dotted aliases expand to the actual cover fields in the preserved statements.
local notation "GC.missesDivisor" => AdaptedCover.missesDivisor (geometricSheafCover G A K)
local notation "GC.res" => AdaptedCover.res (geometricSheafCover G A K)
local notation "GC.restrictGen" => AdaptedCover.restrictGen (geometricSheafCover G A K)
local notation "GC.restrictDiv" => AdaptedCover.restrictDiv (geometricSheafCover G A K)
local notation "GC.restrictDivK" => AdaptedCover.restrictDivK (geometricSheafCover G A K)
local notation "GC.Int" => AdaptedCover.Int (geometricSheafCover G A K)
local notation "GC.toGen" => AdaptedCover.toGen (geometricSheafCover G A K)
local notation "GC.restrictInt" => AdaptedCover.restrictInt (geometricSheafCover G A K)
local notation "GC.pole" => AdaptedCover.pole (geometricSheafCover G A K)
local notation "GC.Gen" => AdaptedCover.Gen (geometricSheafCover G A K)
local notation "GC.d" => AdaptedCover.d (geometricSheafCover G A K)
local notation "GC.log" => AdaptedCover.log (geometricSheafCover G A K)
local notation "GC.dDivK" => AdaptedCover.dDivK (geometricSheafCover G A K)
local notation "GC.divToK" => AdaptedCover.divToK (geometricSheafCover G A K)
local notation "GC.Div" => AdaptedCover.Div (geometricSheafCover G A K)
local notation "GC.dDiv" => AdaptedCover.dDiv (geometricSheafCover G A K)
local notation "GC.DivK" => AdaptedCover.DivK (geometricSheafCover G A K)

theorem geometricSheafCover_missesDivisor_iff
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    GC.missesDivisor sigma <->
      IsEmpty {x : G.transverse.subscheme //
        Membership.mem (inter G A sigma).val
          ((closedInclusion G.transverse).base x)} :=
  sheafCoverMissesDivisor_iff_isEmpty G A sigma

theorem geometricSheafCover_res_logToEK
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : LSK G K (inter G A sigma) (q + 1)) :
    GC.res sigma q
      (Subtype.mk (logToEK G (inter G A sigma) K (q + 1) x)
        (Exists.intro x rfl)) =
      resK G (inter G A sigma) K q x :=
  geometricResidueOnRange_apply G (inter G A sigma) K q x

theorem geometricSheafCover_restrictGen_comp
    {sigma tau upsilon : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (hst : sigma.val <= tau.val) (htu : tau.val <= upsilon.val) (q : Nat) :
    (GC.restrictGen htu q).comp (GC.restrictGen hst q) =
      GC.restrictGen (le_trans hst htu) q := by
  exact restrictES_comp (genericPair G K)
    (genericOpen_mono G K (inter_antitone G A hst))
    (genericOpen_mono G K (inter_antitone G A htu)) q

theorem geometricSheafCover_restrictDiv_comp
    {sigma tau upsilon : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (hst : sigma.val <= tau.val) (htu : tau.val <= upsilon.val) (q : Nat) :
    (GC.restrictDiv htu q).comp (GC.restrictDiv hst q) =
      GC.restrictDiv (le_trans hst htu) q :=
  restrictNS_comp G (inter_antitone G A hst) (inter_antitone G A htu) q

theorem geometricSheafCover_restrictDivK_comp
    {sigma tau upsilon : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (hst : sigma.val <= tau.val) (htu : tau.val <= upsilon.val) (q : Nat) :
    (GC.restrictDivK htu q).comp (GC.restrictDivK hst q) =
      GC.restrictDivK (le_trans hst htu) q := by
  exact restrictNS_comp (genericPair G K)
    (genericOpen_mono G K (inter_antitone G A hst))
    (genericOpen_mono G K (inter_antitone G A htu)) q

theorem geometricSheafCover_toGen_restrict
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.Int sigma q) :
    GC.toGen tau q (GC.restrictInt h q x) =
      GC.restrictGen h q (GC.toGen sigma q x) :=
  genericE_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x

theorem geometricSheafCover_restrict_pole
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q s : Nat) (x : GC.Int sigma q) :
    Membership.mem (GC.pole sigma q s) x ->
      Membership.mem (GC.pole tau q s) (GC.restrictInt h q x) := by
  intro hx
  exact restrictES_mem_pole G (inter_antitone G A h) q s x hx

theorem geometricSheafCover_d_restrict
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.Gen sigma q) :
    GC.d tau q (GC.restrictGen h q x) =
      GC.restrictGen h (q + 1) (GC.d sigma q x) :=
  (dEK_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x).symm

theorem geometricSheafCover_d_d
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : GC.Gen sigma q) :
    GC.d sigma (q + 1) (GC.d sigma q x) = 0 :=
  dEK_d G (inter G A sigma) K q x

theorem geometricSheafCover_restrict_log
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.Gen sigma q) :
    Membership.mem (GC.log sigma q) x ->
      Membership.mem (GC.log tau q) (GC.restrictGen h q x) := by
  intro hx
  obtain ⟨ell, hell⟩ := hx
  refine Exists.intro (restrictLSK G K (inter_antitone G A h) q ell) ?_
  rw [<- hell]
  exact (logToEK_restrict G K (inter G A sigma) (inter G A tau)
    (inter_antitone G A h) q ell).symm

theorem geometricSheafCover_d_log
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : GC.Gen sigma q) :
    Membership.mem (GC.log sigma q) x ->
      Membership.mem (GC.log sigma (q + 1)) (GC.d sigma q x) := by
  intro hx
  obtain ⟨ell, hell⟩ := hx
  refine Exists.intro (dLK G (inter G A sigma) K q ell) ?_
  rw [<- hell]
  exact (logToEK_d G K (inter G A sigma) q ell).symm

theorem geometricSheafCover_res_restrict
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.log sigma (q + 1)) :
    GC.res tau q
      (Subtype.mk (GC.restrictGen h (q + 1) x.val)
        (geometricSheafCover_restrict_log G A K h (q + 1) x.val x.property)) =
      GC.restrictDivK h q (GC.res sigma q x) := by
  obtain ⟨ell, hell⟩ := x.property
  have hleft : GC.res tau q
      (Subtype.mk (GC.restrictGen h (q + 1) x.val)
        (geometricSheafCover_restrict_log G A K h (q + 1) x.val x.property)) =
      resK G (inter G A tau) K q
        (restrictLSK G K (inter_antitone G A h) (q + 1) ell) := by
    apply geometricResidueOnRange_apply_eq
    exact (logToEK_restrict G K (inter G A sigma) (inter G A tau)
      (inter_antitone G A h) (q + 1) ell).symm.trans
        (congrArg (restrictESK G K (inter_antitone G A h) (q + 1)) hell)
  have hright : GC.res sigma q x = resK G (inter G A sigma) K q ell :=
    geometricResidueOnRange_apply_eq G (inter G A sigma) K q x ell hell
  rw [hleft, hright]
  exact residueK_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q ell

theorem geometricSheafCover_res_d
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : GC.log sigma (q + 1)) :
    GC.res sigma (q + 1)
      (Subtype.mk (GC.d sigma (q + 1) x.val)
        (geometricSheafCover_d_log G A K sigma (q + 1) x.val x.property)) =
      -GC.dDivK sigma q (GC.res sigma q x) := by
  obtain ⟨ell, hell⟩ := x.property
  have hleft : GC.res sigma (q + 1)
      (Subtype.mk (GC.d sigma (q + 1) x.val)
        (geometricSheafCover_d_log G A K sigma (q + 1) x.val x.property)) =
      resK G (inter G A sigma) K (q + 1)
        (dLK G (inter G A sigma) K (q + 1) ell) := by
    apply geometricResidueOnRange_apply_eq
    exact (logToEK_d G K (inter G A sigma) (q + 1) ell).symm.trans
      (congrArg (dEK G (inter G A sigma) K (q + 1)) hell)
  have hright : GC.res sigma q x = resK G (inter G A sigma) K q ell :=
    geometricResidueOnRange_apply_eq G (inter G A sigma) K q x ell hell
  rw [hleft, hright]
  exact residueK_d G (inter G A sigma) K q ell

theorem geometricSheafCover_res_d_zero
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (x : GC.log sigma 0) :
    GC.res sigma 0
      (Subtype.mk (GC.d sigma 0 x.val)
        (geometricSheafCover_d_log G A K sigma 0 x.val x.property)) = 0 := by
  obtain ⟨ell, hell⟩ := x.property
  have hleft : GC.res sigma 0
      (Subtype.mk (GC.d sigma 0 x.val)
        (geometricSheafCover_d_log G A K sigma 0 x.val x.property)) =
      resK G (inter G A sigma) K 0 (dLK G (inter G A sigma) K 0 ell) := by
    apply geometricResidueOnRange_apply_eq
    exact (logToEK_d G K (inter G A sigma) 0 ell).symm.trans
      (congrArg (dEK G (inter G A sigma) K 0) hell)
  rw [hleft]
  exact residueK_d_zero G (inter G A sigma) K ell

theorem geometricSheafCover_divToK_injective
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) (q : Nat) :
    Function.Injective (GC.divToK sigma q) :=
  divisorGeneric_injective G (inter G A sigma) K q

theorem geometricSheafCover_divToK_restrict
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.Div sigma q) :
    GC.divToK tau q (GC.restrictDiv h q x) =
      GC.restrictDivK h q (GC.divToK sigma q x) :=
  genericN_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x

theorem geometricSheafCover_divToK_d
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : GC.Div sigma q) :
    GC.divToK sigma (q + 1) (GC.dDiv sigma q x) =
      GC.dDivK sigma q (GC.divToK sigma q x) :=
  genericN_d G (inter G A sigma) K q x

theorem geometricSheafCover_dDivK_restrict
    {sigma tau : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)}
    (h : sigma.val <= tau.val) (q : Nat) (x : GC.DivK sigma q) :
    GC.dDivK tau q (GC.restrictDivK h q x) =
      GC.restrictDivK h (q + 1) (GC.dDivK sigma q x) :=
  (dNK_restrict G (inter G A sigma) K (inter G A tau)
    (inter_antitone G A h) q x).symm

theorem geometricSheafCover_log_of_missesDivisor
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (h : GC.missesDivisor sigma) (q : Nat) (x : GC.Gen sigma q) :
    Membership.mem (GC.log sigma q) x :=
  logToEK_surjective_of_missesDivisor G (inter G A sigma) K h q x

theorem geometricSheafCover_res_of_missesDivisor
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (h : GC.missesDivisor sigma) (q : Nat) (x : GC.log sigma (q + 1)) :
    GC.res sigma q x = 0 := by
  exact @Subsingleton.elim (NSK G K (inter G A sigma) q)
    (divisorGenericSections_subsingleton_of_missesDivisor G (inter G A sigma) K h q) _ _

end CoverLaws

/-- All eighteen laws hold for every finite affine cover. The explicit
arguments are G, K, A, as in the contract's section-variable context. -/
theorem geometricSheafCover_isAdapted
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (A : FiniteAffineCover G) : (geometricSheafCover G A K).IsAdapted where
  restrictGen_comp hst htu q := geometricSheafCover_restrictGen_comp G A K hst htu q
  restrictDiv_comp hst htu q := geometricSheafCover_restrictDiv_comp G A K hst htu q
  restrictDivK_comp hst htu q := geometricSheafCover_restrictDivK_comp G A K hst htu q
  toGen_restrict h q x := geometricSheafCover_toGen_restrict G A K h q x
  restrict_pole h q s x hx := geometricSheafCover_restrict_pole G A K h q s x hx
  d_restrict h q x := geometricSheafCover_d_restrict G A K h q x
  d_d sigma q x := geometricSheafCover_d_d G A K sigma q x
  restrict_log h q x hx := geometricSheafCover_restrict_log G A K h q x hx
  d_log sigma q x hx := geometricSheafCover_d_log G A K sigma q x hx
  res_restrict h q x := geometricSheafCover_res_restrict G A K h q x
  res_d sigma q x := geometricSheafCover_res_d G A K sigma q x
  res_d_zero sigma x := geometricSheafCover_res_d_zero G A K sigma x
  divToK_injective sigma q := geometricSheafCover_divToK_injective G A K sigma q
  divToK_restrict h q x := geometricSheafCover_divToK_restrict G A K h q x
  divToK_d sigma q x := geometricSheafCover_divToK_d G A K sigma q x
  dDivK_restrict h q x := geometricSheafCover_dDivK_restrict G A K h q x
  log_of_missesDivisor sigma h q x :=
    geometricSheafCover_log_of_missesDivisor G A K sigma h q x
  res_of_missesDivisor sigma h q x :=
    geometricSheafCover_res_of_missesDivisor G A K sigma h q x

/-- This alias retains the explicit G K A argument order used by .5.7. -/
theorem geometricSheafCover_res_image
    {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] [CharZero K]
    (A : FiniteAffineCover G)
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat)
    (ell : LSK G K (inter G A sigma) (q + 1)) :
    (geometricSheafCover G A K).res sigma q
      (Subtype.mk (logToEK G (inter G A sigma) K (q + 1) ell)
        (Exists.intro ell rfl)) =
      resK G (inter G A sigma) K q ell :=
  geometricSheafCover_res_logToEK G A K sigma q ell

end Projective.CommonResidue.GeometricSNC
