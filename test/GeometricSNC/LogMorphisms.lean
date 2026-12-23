import PoleReduction.DifferentialForms.CommonResidue.GeometricSheafCover

/-!
# Geometric logarithmic sheaf maps

The typed examples state all 64 targets and all six downstream interfaces
at arbitrary parameters. The following full-statement examples also use
every other new public theorem, including the append-only normalizations.
No comparison, adaptedness, flatness, or injectivity premise is supplied
to any of the chart-free targets.

The #check commands record the complete endpoint types, including implicit
hypotheses. The #print axioms commands record their kernel dependencies.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

section TargetExamples

private local instance targetAffineSectionModule {X : Scheme} (F : X.Modules)
    (W : X.affineOpens) :
    Module (AffineSections X W) (F.val.obj (op W.val)) :=
  (F.val.obj (op W.val)).isModule

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
variable (A : FiniteAffineCover G)
local notation "GC" => geometricSheafCover G A K
local notation "GC.res" => AdaptedCover.res (geometricSheafCover G A K)
local notation "GC.missesDivisor" => AdaptedCover.missesDivisor (geometricSheafCover G A K)

-- chartE_restrict
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    restrictES G h q (chartEMap G U C q a) =
      chartEMap G V C' q (actualFrameRestriction G h C C' q a) :=
  chartE_restrict G U C V h C' q a

-- chartPole_restrict
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q s : Nat) (a : LocalM (localChart G U C) q) :
    restrictPS G h q s (chartPoleMap G U C q s a) =
      chartPoleMap G V C' q s (poleNumeratorRestriction G h C C' q s a) :=
  chartPole_restrict G U C V h C' q s a

-- chartM_restrict
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    restrictMS G h q (chartMMap G U C q a) =
      chartMMap G V C' q (actualMRestriction G h C C' q a) :=
  chartM_restrict G U C V h C' q a

-- chartL_restrict
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    restrictLS G h q (chartLMap G U C q a) =
      chartLMap G V C' q (actualLRestriction G h C C' q a) :=
  chartL_restrict G U C V h C' q a

-- chartN_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (C' : AdaptedChartOn G V) (q : Nat) (a : LocalN (localChart G U C) q) :
    restrictNS G h q (chartNMap G U C q a) =
      chartNMap G V C' q (actualNRestriction G h C C' q a) :=
  chartN_restrict G U C V h C' q a

-- chartE_d
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    dE G U.val q (chartEMap G U C q a) =
      chartEMap G U C (q + 1) (localED (localChart G U C) q a) :=
  chartE_d G U C q a

-- chart_residue
example (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) (q + 1)) :
    res G U.val q (chartLMap G U C (q + 1) a) =
      chartNMap G U C q (localRes (localChart G U C) q a) :=
  chart_residue G U C q a

-- logCotangent_locallyFree
example : forall x : G.X,
    exists U : G.X.affineOpens, And (Membership.mem U.val x)
      (And (Module.Free (AffineSections G.X U) ((M G 1).val.obj (op U.val)))
        (Module.finrank (AffineSections G.X U) ((M G 1).val.obj (op U.val)) = n)) :=
  logCotangent_locallyFree G

-- divisorLogCotangent_locallyFree
example : forall x : G.transverse.subscheme,
    exists U : G.transverse.subscheme.affineOpens, And (Membership.mem U.val x)
      (And (Module.Free (AffineSections G.transverse.subscheme U)
        ((divisorLogSheaf G 1).val.obj (op U.val)))
        (Module.finrank (AffineSections G.transverse.subscheme U)
          ((divisorLogSheaf G 1).val.obj (op U.val)) = n - 1)) :=
  divisorLogCotangent_locallyFree G

-- divisorSections_flat
example (U : G.X.affineOpens) (q : Nat) :
    Module.Flat R (NS G U.val q) :=
  divisorSections_flat G U q

-- dMK
example (q : Nat) : LinearMap (RingHom.id K)
    (MSK G K U q) (MSK G K U (q + 1)) :=
  dMK G U K q

-- dLK
example (q : Nat) : LinearMap (RingHom.id K)
    (LSK G K U q) (LSK G K U (q + 1)) :=
  dLK G U K q

-- dEK
example (q : Nat) : LinearMap (RingHom.id K)
    (ESK G K U q) (ESK G K U (q + 1)) :=
  dEK G U K q

-- dNK
example (q : Nat) : LinearMap (RingHom.id K)
    (NSK G K U q) (NSK G K U (q + 1)) :=
  dNK G U K q

-- resK
example (q : Nat) : LinearMap (RingHom.id K)
    (LSK G K U (q + 1)) (NSK G K U q) :=
  resK G U K q

-- genericE
example (q : Nat) :
    LinearMap (RingHom.id R) (ES G U.val q) (ESK G K U q) :=
  genericE G U K q

-- baseChangeE
example (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (ES G U.val q)) (ESK G K U q) :=
  baseChangeE G U K q

-- baseChangeE_tmul
example (q : Nat) (lam : K) (a : ES G U.val q) :
    baseChangeE G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericE G U K q a) :=
  baseChangeE_tmul G U K q lam a

-- baseChangeM_bijective
example (q : Nat) : Function.Bijective (baseChangeM G U K q) :=
  baseChangeM_bijective G U K q

-- baseChangeL_bijective
example (q : Nat) : Function.Bijective (baseChangeL G U K q) :=
  baseChangeL_bijective G U K q

-- baseChangeE_bijective
example (q : Nat) : Function.Bijective (baseChangeE G U K q) :=
  baseChangeE_bijective G U K q

-- baseChangeN_bijective
example (q : Nat) : Function.Bijective (baseChangeN G U K q) :=
  baseChangeN_bijective G U K q

-- baseChangePole_bijective
example (q s : Nat) : Function.Bijective (baseChangePole G U K q s) :=
  baseChangePole_bijective G U K q s

-- genericM_d
example (q : Nat) (a : MS G U.val q) :
    genericM G U K (q + 1) (dM G U.val q a) =
      dMK G U K q (genericM G U K q a) :=
  genericM_d G U K q a

-- genericL_d
example (q : Nat) (a : LS G U.val q) :
    genericL G U K (q + 1) (dL G U.val q a) =
      dLK G U K q (genericL G U K q a) :=
  genericL_d G U K q a

-- genericE_d
example (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (q : Nat) (a : ES G U.val q) :
    genericE G U K (q + 1) (dE G U.val q a) =
      dEK G U K q (genericE G U K q a) :=
  genericE_d G U K q a

-- generic_logToE
example (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (q : Nat) (a : LS G U.val q) :
    genericE G U K q (logToE G U.val q a) =
      logToEK G U K q (genericL G U K q a) :=
  generic_logToE G U K q a

-- generic_poleToE
example (q s : Nat) (a : PS G U.val q s) :
    genericE G U K q (poleToE G U.val q s a) =
      poleToEK G U K q s (genericPole G U K q s a) :=
  generic_poleToE G U K q s a

-- generic_residue
example (q : Nat) (a : LS G U.val (q + 1)) :
    genericN G U K q (res G U.val q a) = resK G U K q (genericL G U K (q + 1) a) :=
  generic_residue G U K q a

-- genericE_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : ES G U.val q) :
    genericE G V K q (restrictES G h q a) =
      restrictESK G K h q (genericE G U K q a) :=
  genericE_restrict G U K V h q a

-- residueK_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : LSK G K U (q + 1)) :
    resK G V K q (restrictLSK G K h (q + 1) a) =
      restrictNSK G K h q (resK G U K q a) :=
  residueK_restrict G U K V h q a

-- residueK_d
example (q : Nat) (a : LSK G K U (q + 1)) :
    resK G U K (q + 1) (dLK G U K (q + 1) a) =
      -dNK G U K q (resK G U K q a) :=
  residueK_d G U K q a

-- residueK_d_zero
example (a : LSK G K U 0) :
    resK G U K 0 (dLK G U K 0 a) = 0 :=
  residueK_d_zero G U K a

-- divisorGeneric_injective
example (q : Nat) : Function.Injective (genericN G U K q) :=
  divisorGeneric_injective G U K q

-- genericN_d
example (q : Nat) (a : NS G U.val q) :
    genericN G U K (q + 1) (dN G U.val q a) = dNK G U K q (genericN G U K q a) :=
  genericN_d G U K q a

-- meromorphic_above_dimension
example : Subsingleton (ESK G K U (n + 1)) :=
  meromorphic_above_dimension G U K

-- residue_restrict
example (U : G.X.affineOpens) (V : G.X.affineOpens)
    (h : V.val <= U.val) (q : Nat) (a : LS G U.val (q + 1)) :
    res G V.val q (restrictLS G h (q + 1) a) =
      restrictNS G h q (res G U.val q a) :=
  residue_restrict G U V h q a

-- residue_d
example (U : G.X.affineOpens) (q : Nat) (a : LS G U.val (q + 1)) :
    res G U.val (q + 1) (dL G U.val (q + 1) a) =
      -dN G U.val q (res G U.val q a) :=
  residue_d G U q a

-- residue_d_zero
example (U : G.X.affineOpens) (a : LS G U.val 0) :
    res G U.val 0 (dL G U.val 0 a) = 0 :=
  residue_d_zero G U a

-- geometricSheafCover
example (G : RelativeStrictSNCPair R n)
    (A : FiniteAffineCover G) (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] : AdaptedCover R K (Fin A.card) :=
  geometricSheafCover G A K

-- geometricSheafCover_isAdapted
example
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (A : FiniteAffineCover G) : (geometricSheafCover G A K).IsAdapted :=
  geometricSheafCover_isAdapted G K A

-- logToEK
example (q : Nat) : LinearMap (RingHom.id K) (LSK G K U q) (ESK G K U q) :=
  logToEK G U K q

-- poleToEK
example (q s : Nat) : LinearMap (RingHom.id K) (PSK G K U q s) (ESK G K U q) :=
  poleToEK G U K q s

-- restrictMSK
example {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (MSK G K U q) (MSK G K V q) :=
  restrictMSK G K h q

-- restrictLSK
example {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (LSK G K U q) (LSK G K V q) :=
  restrictLSK G K h q

-- restrictESK
example {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (ESK G K U q) (ESK G K V q) :=
  restrictESK G K h q

-- restrictNSK
example {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (NSK G K U q) (NSK G K V q) :=
  restrictNSK G K h q

-- restrictPSK
example {U V : G.X.affineOpens} (h : V.val <= U.val) (q s : Nat) :
    LinearMap (RingHom.id K) (PSK G K U q s) (PSK G K V q s) :=
  restrictPSK G K h q s

-- genericM
example (q : Nat) : LinearMap (RingHom.id R) (MS G U.val q) (MSK G K U q) :=
  genericM G U K q

-- genericL
example (q : Nat) : LinearMap (RingHom.id R) (LS G U.val q) (LSK G K U q) :=
  genericL G U K q

-- genericN
example (q : Nat) : LinearMap (RingHom.id R) (NS G U.val q) (NSK G K U q) :=
  genericN G U K q

-- genericPole
example (q s : Nat) :
    LinearMap (RingHom.id R) (PS G U.val q s) (PSK G K U q s) :=
  genericPole G U K q s

-- baseChangeM
example (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (MS G U.val q)) (MSK G K U q) :=
  baseChangeM G U K q

-- baseChangeL
example (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (LS G U.val q)) (LSK G K U q) :=
  baseChangeL G U K q

-- baseChangeN
example (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (NS G U.val q)) (NSK G K U q) :=
  baseChangeN G U K q

-- baseChangePole
example (q s : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (PS G U.val q s)) (PSK G K U q s) :=
  baseChangePole G U K q s

-- baseChangeM_tmul
example (q : Nat) (lam : K) (a : MS G U.val q) :
    baseChangeM G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericM G U K q a) :=
  baseChangeM_tmul G U K q lam a

-- baseChangeL_tmul
example (q : Nat) (lam : K) (a : LS G U.val q) :
    baseChangeL G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericL G U K q a) :=
  baseChangeL_tmul G U K q lam a

-- baseChangeN_tmul
example (q : Nat) (lam : K) (a : NS G U.val q) :
    baseChangeN G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericN G U K q a) :=
  baseChangeN_tmul G U K q lam a

-- baseChangePole_tmul
example (q s : Nat) (lam : K) (a : PS G U.val q s) :
    baseChangePole G U K q s (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericPole G U K q s a) :=
  baseChangePole_tmul G U K q s lam a

-- genericM_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : MS G U.val q) :
    genericM G V K q (restrictMS G h q a) =
      restrictMSK G K h q (genericM G U K q a) :=
  genericM_restrict G U K V h q a

-- genericL_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : LS G U.val q) :
    genericL G V K q (restrictLS G h q a) =
      restrictLSK G K h q (genericL G U K q a) :=
  genericL_restrict G U K V h q a

-- genericPole_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q s : Nat) (a : PS G U.val q s) :
    genericPole G V K q s (restrictPS G h q s a) =
      restrictPSK G K h q s (genericPole G U K q s a) :=
  genericPole_restrict G U K V h q s a

-- genericN_restrict
example (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : NS G U.val q) :
    genericN G V K q (restrictNS G h q a) =
      restrictNSK G K h q (genericN G U K q a) :=
  genericN_restrict G U K V h q a

-- logToEK_d
example
    {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K]
    (U : G.X.affineOpens) (q : Nat) (x : LSK G K U q) :
    dEK G U K q (logToEK G U K q x) =
      logToEK G U K (q + 1) (dLK G U K q x) :=
  logToEK_d G K U q x

-- logToEK_restrict
example
    {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K]
    (U V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : LSK G K U q) :
    restrictESK G K h q (logToEK G U K q x) =
      logToEK G V K q (restrictLSK G K h q x) :=
  logToEK_restrict G K U V h q x

-- geometricSheafCover_res_logToEK
example
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (q : Nat) (x : LSK G K (inter G A sigma) (q + 1)) :
    GC.res sigma q
      (Subtype.mk (logToEK G (inter G A sigma) K (q + 1) x)
        (Exists.intro x rfl)) =
      resK G (inter G A sigma) K q x :=
  geometricSheafCover_res_logToEK G A K sigma q x

-- geometricSheafCover_res_image
example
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
  geometricSheafCover_res_image G K A sigma q ell

-- poleToE_restrict
example (U V : G.X.affineOpens) (h : V.val <= U.val)
    (q s : Nat) (a : PS G U.val q s) :
    restrictES G h q (poleToE G U.val q s a) =
      poleToE G V.val q s (restrictPS G h q s a) :=
  poleToE_restrict G U V h q s a

-- geometricSheafCover_missesDivisor_iff
example
    (sigma : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)) :
    GC.missesDivisor sigma <->
      IsEmpty {x : G.transverse.subscheme //
        Membership.mem (inter G A sigma).val
          ((closedInclusion G.transverse).base x)} :=
  geometricSheafCover_missesDivisor_iff G A K sigma

end TargetExamples

/- Full-statement examples for every new public theorem. -/

example := @_root_.Projective.CommonResidue.GeometricSNC.poleNumeratorRestriction_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.actualMRestriction_d
example := @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_d
example := @_root_.Projective.CommonResidue.GeometricSNC.actualNRestriction_d
example := @_root_.Projective.CommonResidue.GeometricSNC.actualLRestriction_d
example := @_root_.Projective.CommonResidue.GeometricSNC.actualRestriction_residue
example := @_root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_divide
example := @_root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_mem_pole
example := @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_divide
example := @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_mem_pole
example := @_root_.Projective.CommonResidue.GeometricSNC.localRes_function_smul
example := @_root_.Projective.CommonResidue.GeometricSNC.localRes_eq_zero_iff_regular
example := @_root_.Projective.CommonResidue.GeometricSNC.localRes_surjective
example := @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_val
example := @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_exact
example := @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_surjective
example := @_root_.Projective.CommonResidue.GeometricSNC.projective_exteriorPower
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.ambientRing_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_projective
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorRing_flat
example :=
    @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_projective
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_projective
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localN_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transverse_regular
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transversePow_regular
example := @_root_.Projective.CommonResidue.GeometricSNC.localReg_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_shortExact
example := @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_finrank
example := @_root_.Projective.CommonResidue.GeometricSNC.intrinsicDifferential_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.localMD_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.localED_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.localND_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.localLogD_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.localMD_smul
example := @_root_.Projective.CommonResidue.GeometricSNC.localED_smul
example := @_root_.Projective.CommonResidue.GeometricSNC.localND_smul
example := @_root_.Projective.CommonResidue.GeometricSNC.localED_poleSucc
example := @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.sectionMap_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.exists_adaptedAffine_le
example := @_root_.Projective.CommonResidue.GeometricSNC.adaptedAffineBasis_isBasis
example := @_root_.Projective.CommonResidue.GeometricSNC.glueAdaptedSectionMaps_app
example := @_root_.Projective.CommonResidue.GeometricSNC.adaptedSheafHom_ext
example := @_root_.Projective.CommonResidue.GeometricSNC.adaptedSections_ext
example := @_root_.Projective.CommonResidue.GeometricSNC.exists_finiteAdaptedRefinement
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictMS_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictMS_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictLS_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictLS_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictNS_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictNS_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictES_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictES_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictPS_refl
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictPS_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat_of_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartM_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartPole_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartE_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartL_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartN_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_symm_map
example := @_root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_symm_map
example := @_root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_symm_map
example := @_root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_symm_map
example := @_root_.Projective.CommonResidue.GeometricSNC.chartM_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dMSheaf_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dM_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dM_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.chartL_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dLSheaf_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dL_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dL_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.chartE_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dESheaf_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.chartN_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dNSheaf_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dN_sq
example := @_root_.Projective.CommonResidue.GeometricSNC.dN_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.chart_residue
example := @_root_.Projective.CommonResidue.GeometricSNC.res_function_smul
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_d_open
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_d
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_d_zero_open
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_d_zero
example := @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_injective_of_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_exact_of_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_surjective_of_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_shortExact_of_chart
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_regular
example := @_root_.Projective.CommonResidue.GeometricSNC.residue_normal_first
example := @_root_.Projective.CommonResidue.GeometricSNC.logToE_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict_open
example := @_root_.Projective.CommonResidue.GeometricSNC.logToE_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_logToE
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_mem_log
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictES_mem_pole
example := @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_poleSucc
example := @_root_.Projective.CommonResidue.GeometricSNC.logToE_surjective_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.exists_adapted_standardSmooth_le
example := @_root_.Projective.CommonResidue.GeometricSNC.logCotangent_locallyFree
example := @_root_.Projective.CommonResidue.GeometricSNC.meromorphic_sections_above_dimension
example := @_root_.Projective.CommonResidue.GeometricSNC.exists_adapted_divisor_standardSmooth
example := @_root_.Projective.CommonResidue.GeometricSNC.divisorLogCotangent_locallyFree
example := @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat
example := @_root_.Projective.CommonResidue.GeometricSNC.dM_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.dN_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.dL_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.poleActionSheaf_chart_frame
example := @_root_.Projective.CommonResidue.GeometricSNC.actionMES_poleToE
example := @_root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_poleToE
example := @_root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_unique
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_action
example := @_root_.Projective.CommonResidue.GeometricSNC.dE_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.chartMMap_dLeftWedge
example := @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_function
example := @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_scalar
example := @_root_.Projective.CommonResidue.GeometricSNC.genericOpenFunctionMap_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.pairLogBoundary_generic_component
example := @_root_.Projective.CommonResidue.GeometricSNC.pairAugmentedBoundary_generic_component
example := @_root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.logToEK_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.poleToEK_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_tmul
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_tmul
example := @_root_.Projective.CommonResidue.GeometricSNC.genericM_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.genericL_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_inclusion
example := @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorBaseChangeIso_snd
example := @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_base
example := @_root_.Projective.CommonResidue.GeometricSNC.pairDivisorBoundary_generic_component
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_tmul
example := @_root_.Projective.CommonResidue.GeometricSNC.genericN_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.genericCartierTwistSheafHom_succ
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_tmul
example := @_root_.Projective.CommonResidue.GeometricSNC.genericPole_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_tmul
example := @_root_.Projective.CommonResidue.GeometricSNC.generic_poleToE
example := @_root_.Projective.CommonResidue.GeometricSNC.genericE_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dMK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dLK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dEK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dNK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.dMK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dLK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dEK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dNK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.residueK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.residueK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.residueK_d_zero
example := @_root_.Projective.CommonResidue.GeometricSNC.poleToEK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.dEK_mem_log
example := @_root_.Projective.CommonResidue.GeometricSNC.restrictESK_mem_log
example := @_root_.Projective.CommonResidue.GeometricSNC.logToEK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.logToEK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.affineE_sections_colimit
example := @_root_.Projective.CommonResidue.GeometricSNC.meromorphic_above_dimension
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_bijective
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_bijective
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_bijective
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_bijective
example := @_root_.Projective.CommonResidue.GeometricSNC.genericM_d
example := @_root_.Projective.CommonResidue.GeometricSNC.genericL_d
example := @_root_.Projective.CommonResidue.GeometricSNC.generic_residue
example := @_root_.Projective.CommonResidue.GeometricSNC.genericN_d
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_bijective
example := @_root_.Projective.CommonResidue.GeometricSNC.genericE_d
example := @_root_.Projective.CommonResidue.GeometricSNC.generic_logToE
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_d
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_d
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_d
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_d
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChange_logToE
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChange_poleToE
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChange_residue
example := @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.divisorGeneric_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.inter_antitone
example := @_root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_iff_isEmpty
example := @_root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_mono
example :=
    @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_subsingleton_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.genericOpen_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.logToEK_surjective_of_missesDivisor
example :=
  @_root_.Projective.CommonResidue.GeometricSNC.divisorGenericSections_subsingleton_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.residueK_eq_zero_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackESemilinear_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackNSemilinear_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricLogRangeEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_eq
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_missesDivisor_iff
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_logToEK
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictGen_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDiv_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDivK_comp
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_toGen_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_pole
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_d
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_log
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_log
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d_zero
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_injective
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_d
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_dDivK_restrict
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_log_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_of_missesDivisor
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_isAdapted
example := @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_image
example := @_root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_label
example := @_root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_value
example := @_root_.Projective.CommonResidue.GeometricSNC.chartNMap_generator
example := @_root_.Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf_generator
example := @_root_.Projective.CommonResidue.GeometricSNC.chartNMap_quotient
example := @_root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_d
example := @_root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_dlog
example := @_root_.Projective.CommonResidue.GeometricSNC.chartMMap_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_d
example := @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_some
example := @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_none
example := @_root_.Projective.CommonResidue.GeometricSNC.chartLMap_augmented_wedge
example := @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv_d
example := @_root_.Projective.CommonResidue.GeometricSNC.affineFromSpec_image_eq
example := @_root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv_apply
example := @_root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTop_basic
example := @_root_.Projective.CommonResidue.GeometricSNC.affineSections_isLocalizedModule

/- Kernel axiom-closure requests, one per new public theorem. -/

#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleNumeratorRestriction_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualMRestriction_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualNRestriction_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualLRestriction_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualRestriction_residue
#print axioms _root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_divide
#print axioms _root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_mem_pole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_divide
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_mem_pole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRes_function_smul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRes_eq_zero_iff_regular
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRes_surjective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_val
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_exact
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_surjective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.projective_exteriorPower
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.ambientRing_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_projective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorRing_flat
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_projective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_projective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localN_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transverse_regular
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transversePow_regular
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localReg_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_shortExact
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_finrank
#print axioms _root_.Projective.CommonResidue.GeometricSNC.intrinsicDifferential_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localMD_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localED_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localND_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localLogD_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localMD_smul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localED_smul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localND_smul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localED_poleSucc
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionMap_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.exists_adaptedAffine_le
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedAffineBasis_isBasis
#print axioms _root_.Projective.CommonResidue.GeometricSNC.glueAdaptedSectionMaps_app
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedSheafHom_ext
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedSections_ext
#print axioms _root_.Projective.CommonResidue.GeometricSNC.exists_finiteAdaptedRefinement
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictMS_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictMS_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictLS_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictLS_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictNS_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictNS_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictES_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictES_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictPS_refl
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictPS_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat_of_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.regularToLog_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartM_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartPole_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartE_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartL_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartN_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_symm_map
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_symm_map
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_symm_map
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_symm_map
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartM_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dMSheaf_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dM_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dM_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartL_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dLSheaf_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dL_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dL_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartE_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dESheaf_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartN_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dNSheaf_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dN_sq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dN_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chart_residue
#print axioms _root_.Projective.CommonResidue.GeometricSNC.res_function_smul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_d_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_d_zero_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_d_zero
#print axioms _root_.Projective.CommonResidue.GeometricSNC.regularToLog_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.regularToLog_injective_of_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_exact_of_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_surjective_of_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_shortExact_of_chart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_regular
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residue_normal_first
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToE_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict_open
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToE_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_logToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_mem_log
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictES_mem_pole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_poleSucc
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToE_surjective_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.exists_adapted_standardSmooth_le
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logCotangent_locallyFree
#print axioms _root_.Projective.CommonResidue.GeometricSNC.meromorphic_sections_above_dimension
#print axioms _root_.Projective.CommonResidue.GeometricSNC.exists_adapted_divisor_standardSmooth
#print axioms _root_.Projective.CommonResidue.GeometricSNC.divisorLogCotangent_locallyFree
#print axioms _root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dM_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dN_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dL_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleActionSheaf_chart_frame
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actionMES_poleToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_poleToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_unique
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_action
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartMMap_dLeftWedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_function
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_scalar
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpenFunctionMap_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pairLogBoundary_generic_component
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pairAugmentedBoundary_generic_component
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToEK_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleToEK_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeM_tmul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeL_tmul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericM_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericL_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeM_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeL_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_inclusion
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericDivisorBaseChangeIso_snd
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_base
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pairDivisorBoundary_generic_component
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeN_tmul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericN_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeN_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericCartierTwistSheafHom_succ
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangePole_tmul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericPole_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangePole_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeE_tmul
#print axioms _root_.Projective.CommonResidue.GeometricSNC.generic_poleToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericE_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dMK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dLK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dEK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dNK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dMK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dLK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dEK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dNK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residueK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residueK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residueK_d_zero
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleToEK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dEK_mem_log
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictESK_mem_log
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToEK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToEK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineE_sections_colimit
#print axioms _root_.Projective.CommonResidue.GeometricSNC.meromorphic_above_dimension
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeM_bijective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeL_bijective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangePole_bijective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeE_bijective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericM_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericL_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.generic_residue
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericN_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeN_bijective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericE_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.generic_logToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeM_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeL_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeE_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeN_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChange_logToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChange_poleToE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChange_residue
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeE_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.divisorGeneric_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.inter_antitone
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_iff_isEmpty
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_mono
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.divisorSections_subsingleton_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpen_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToEK_surjective_of_missesDivisor
#print axioms
  _root_.Projective.CommonResidue.GeometricSNC.divisorGenericSections_subsingleton_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residueK_eq_zero_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricPullbackESemilinear_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricPullbackNSemilinear_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricLogRangeEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_eq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_missesDivisor_iff
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_logToEK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictGen_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDiv_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDivK_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_toGen_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_pole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_log
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_log
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d_zero
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_injective
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_dDivK_restrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_log_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_of_missesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_isAdapted
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_image
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_label
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_value
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartNMap_generator
#print axioms _root_.Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf_generator
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartNMap_quotient
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_dlog
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartMMap_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_some
#print axioms _root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_none
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartLMap_augmented_wedge
#print axioms _root_.Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv_d
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineFromSpec_image_eq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTop_basic
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineSections_isLocalizedModule

/- Public constructions and the extracted geometric descent helpers. -/
#print axioms _root_.Projective.CommonResidue.GeometricSNC.resK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictMSK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictLSK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictNSK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictPSK
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.logCotangentKaehlerEquiv_of_formallySmooth
#print axioms _root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangentKaehlerEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.AdaptedAffineChart
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedSectionTransformation

#print axioms _root_.Projective.CommonResidue.GeometricSNC.dMK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dLK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dEK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dNK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.logToEK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleToEK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictESK
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericM
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericL
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericN
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericPole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeM
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeL
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangeN
#print axioms _root_.Projective.CommonResidue.GeometricSNC.baseChangePole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover
#print axioms _root_.Projective.CommonResidue.GeometricSNC.glueAdaptedSectionMaps
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localResidueLinear
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localRegularToLog
#print axioms _root_.Projective.CommonResidue.GeometricSNC.localMD
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionRestrict
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionMap
#print axioms _root_.Projective.CommonResidue.GeometricSNC.adaptedAffineBasis

/- Remaining public maps and named instances in this unit. -/
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualMRestriction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualLRestriction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actualNRestriction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleNumeratorRestriction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictMS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictLS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictNS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictES
#print axioms _root_.Projective.CommonResidue.GeometricSNC.restrictPS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.regularToLog
#print axioms _root_.Projective.CommonResidue.GeometricSNC.wedgeMS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.wedgeLS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.wedgeNS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartMEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartLEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartEEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.chartNEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dMSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dM
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dLSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dL
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dESheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dNSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.dN
#print axioms _root_.Projective.CommonResidue.GeometricSNC.residueSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.res
#print axioms _root_.Projective.CommonResidue.GeometricSNC.quasicoherentM
#print axioms _root_.Projective.CommonResidue.GeometricSNC.quasicoherentL
#print axioms _root_.Projective.CommonResidue.GeometricSNC.quasicoherentPole
#print axioms _root_.Projective.CommonResidue.GeometricSNC.quasicoherentE
#print axioms _root_.Projective.CommonResidue.GeometricSNC.quasicoherentDivisorLog
#print axioms _root_.Projective.CommonResidue.GeometricSNC.poleActionSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actionMPS
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actionMES
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorKAlgEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericSectionModule
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericSectionScalarTower
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericSectionHom
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericDivisorBaseChangeIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericCartierTwistSheafHom
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricPullbackESemilinear
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricPullbackNSemilinear
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricLogRangeEquiv
#print axioms _root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange

#print axioms _root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso

#print axioms _root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso_unit

#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso_unit_sections

/- Named local instances remain public constants. -/
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionModule
#print axioms _root_.Projective.CommonResidue.GeometricSNC.bilinearSectionModule
#print axioms _root_.Projective.CommonResidue.GeometricSNC.actionSectionModule
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericTensorSourceAlgebra
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericTensorTargetRAlgebra
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericTensorTargetKAlgebra

/- Full types of audited public constants, including implicit hypotheses. -/
#check @_root_.Projective.CommonResidue.GeometricSNC.poleNumeratorRestriction_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.actualMRestriction_d
#check @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_d
#check @_root_.Projective.CommonResidue.GeometricSNC.actualNRestriction_d
#check @_root_.Projective.CommonResidue.GeometricSNC.actualLRestriction_d
#check @_root_.Projective.CommonResidue.GeometricSNC.actualRestriction_residue
#check @_root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_divide
#check @_root_.Projective.CommonResidue.GeometricSNC.LocalChartMap.pullE_mem_pole
#check @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_divide
#check @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction_mem_pole
#check @_root_.Projective.CommonResidue.GeometricSNC.localRes_function_smul
#check @_root_.Projective.CommonResidue.GeometricSNC.localRes_eq_zero_iff_regular
#check @_root_.Projective.CommonResidue.GeometricSNC.localRes_surjective
#check @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_val
#check @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_exact
#check @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_surjective
#check @_root_.Projective.CommonResidue.GeometricSNC.projective_exteriorPower
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.ambientRing_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_projective
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorRing_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_projective
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.divisorLogCotangent_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_projective
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localN_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transverse_regular
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.localM_transversePow_regular
#check @_root_.Projective.CommonResidue.GeometricSNC.localReg_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.localRegularToLog_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear_shortExact
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangent_finrank
#check @_root_.Projective.CommonResidue.GeometricSNC.intrinsicDifferential_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.localMD_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.localED_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.localND_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.localLogD_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.localMD_smul
#check @_root_.Projective.CommonResidue.GeometricSNC.localED_smul
#check @_root_.Projective.CommonResidue.GeometricSNC.localND_smul
#check @_root_.Projective.CommonResidue.GeometricSNC.localED_poleSucc
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionMap_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.exists_adaptedAffine_le
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedAffineBasis_isBasis
#check @_root_.Projective.CommonResidue.GeometricSNC.glueAdaptedSectionMaps_app
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedSheafHom_ext
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedSections_ext
#check @_root_.Projective.CommonResidue.GeometricSNC.exists_finiteAdaptedRefinement
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictMS_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictMS_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictLS_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictLS_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictNS_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictNS_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictES_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictES_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictPS_refl
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictPS_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat_of_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartM_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartPole_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartE_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartL_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartN_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.chartMEquiv_symm_map
#check @_root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.chartLEquiv_symm_map
#check @_root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.chartEEquiv_symm_map
#check @_root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.chartNEquiv_symm_map
#check @_root_.Projective.CommonResidue.GeometricSNC.chartM_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dMSheaf_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dM_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dM_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.chartL_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dLSheaf_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dL_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dL_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.chartE_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dESheaf_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.chartN_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dNSheaf_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dN_sq
#check @_root_.Projective.CommonResidue.GeometricSNC.dN_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.chart_residue
#check @_root_.Projective.CommonResidue.GeometricSNC.res_function_smul
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_d_open
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_d
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_d_zero_open
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_d_zero
#check @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.regularToLog_injective_of_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_exact_of_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_surjective_of_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_shortExact_of_chart
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_regular
#check @_root_.Projective.CommonResidue.GeometricSNC.residue_normal_first
#check @_root_.Projective.CommonResidue.GeometricSNC.logToE_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict_open
#check @_root_.Projective.CommonResidue.GeometricSNC.logToE_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.poleToE_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_logToE
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_mem_log
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictES_mem_pole
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict_apply_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_poleSucc
#check @_root_.Projective.CommonResidue.GeometricSNC.logToE_surjective_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.exists_adapted_standardSmooth_le
#check @_root_.Projective.CommonResidue.GeometricSNC.logCotangent_locallyFree
#check @_root_.Projective.CommonResidue.GeometricSNC.meromorphic_sections_above_dimension
#check @_root_.Projective.CommonResidue.GeometricSNC.exists_adapted_divisor_standardSmooth
#check @_root_.Projective.CommonResidue.GeometricSNC.divisorLogCotangent_locallyFree
#check @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_flat
#check @_root_.Projective.CommonResidue.GeometricSNC.dM_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.dN_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.dL_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.poleActionSheaf_chart_frame
#check @_root_.Projective.CommonResidue.GeometricSNC.actionMES_poleToE
#check @_root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_poleToE
#check @_root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf_unique
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_action
#check @_root_.Projective.CommonResidue.GeometricSNC.dE_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.chartMMap_dLeftWedge
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_function
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv_scalar
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpenFunctionMap_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.pairLogBoundary_generic_component
#check @_root_.Projective.CommonResidue.GeometricSNC.pairAugmentedBoundary_generic_component
#check @_root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.genericSectionHom_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.logToEK_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.poleToEK_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_tmul
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_tmul
#check @_root_.Projective.CommonResidue.GeometricSNC.genericM_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.genericL_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_inclusion
#check @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorBaseChangeIso_snd
#check @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection_base
#check @_root_.Projective.CommonResidue.GeometricSNC.pairDivisorBoundary_generic_component
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_tmul
#check @_root_.Projective.CommonResidue.GeometricSNC.genericN_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.genericCartierTwistSheafHom_succ
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_tmul
#check @_root_.Projective.CommonResidue.GeometricSNC.genericPole_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_tmul
#check @_root_.Projective.CommonResidue.GeometricSNC.generic_poleToE
#check @_root_.Projective.CommonResidue.GeometricSNC.genericE_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dMK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dLK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dEK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dNK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.dMK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dLK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dEK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dNK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.residueK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.residueK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.residueK_d_zero
#check @_root_.Projective.CommonResidue.GeometricSNC.poleToEK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.dEK_mem_log
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictESK_mem_log
#check @_root_.Projective.CommonResidue.GeometricSNC.logToEK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.logToEK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.affineE_sections_colimit
#check @_root_.Projective.CommonResidue.GeometricSNC.meromorphic_above_dimension
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_bijective
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_bijective
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole_bijective
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_bijective
#check @_root_.Projective.CommonResidue.GeometricSNC.genericM_d
#check @_root_.Projective.CommonResidue.GeometricSNC.genericL_d
#check @_root_.Projective.CommonResidue.GeometricSNC.generic_residue
#check @_root_.Projective.CommonResidue.GeometricSNC.genericN_d
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_bijective
#check @_root_.Projective.CommonResidue.GeometricSNC.genericE_d
#check @_root_.Projective.CommonResidue.GeometricSNC.generic_logToE
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM_d
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL_d
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_d
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN_d
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChange_logToE
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChange_poleToE
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChange_residue
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.divisorGeneric_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.inter_antitone
#check @_root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_iff_isEmpty
#check @_root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor_mono
#check @_root_.Projective.CommonResidue.GeometricSNC.divisorSections_subsingleton_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpen_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.logToEK_surjective_of_missesDivisor
#check
  @_root_.Projective.CommonResidue.GeometricSNC.divisorGenericSections_subsingleton_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.residueK_eq_zero_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackESemilinear_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackNSemilinear_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricLogRangeEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_eq
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_missesDivisor_iff
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_logToEK
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictGen_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDiv_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrictDivK_comp
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_toGen_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_pole
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_d
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_restrict_log
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_d_log
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_d_zero
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_injective
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_divToK_d
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_dDivK_restrict
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_log_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_of_missesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_isAdapted
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover_res_image
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_label
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedDivisorLogFrame_value
#check @_root_.Projective.CommonResidue.GeometricSNC.chartNMap_generator
#check @_root_.Projective.CommonResidue.GeometricSNC.regularToDivisorSheaf_generator
#check @_root_.Projective.CommonResidue.GeometricSNC.chartNMap_quotient
#check @_root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_d
#check @_root_.Projective.CommonResidue.GeometricSNC.logCotangentSection_dlog
#check @_root_.Projective.CommonResidue.GeometricSNC.chartMMap_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_d
#check @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_some
#check @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogCotangentSection_dlog_none
#check @_root_.Projective.CommonResidue.GeometricSNC.chartLMap_augmented_wedge
#check @_root_.Projective.CommonResidue.GeometricSNC.augmentedLogFormsEquiv_d
#check @_root_.Projective.CommonResidue.GeometricSNC.affineFromSpec_image_eq
#check @_root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTopEquiv_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.affineRestrictionTop_basic
#check @_root_.Projective.CommonResidue.GeometricSNC.affineSections_isLocalizedModule
#check @_root_.Projective.CommonResidue.GeometricSNC.resK
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictMSK
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictLSK
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictNSK
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictPSK
#check @_root_.Projective.CommonResidue.GeometricSNC.logCotangentKaehlerEquiv_of_formallySmooth
#check @_root_.Projective.CommonResidue.GeometricSNC.SmoothLogChart.logCotangentKaehlerEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.AdaptedAffineChart
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedSectionTransformation
#check @_root_.Projective.CommonResidue.GeometricSNC.dMK
#check @_root_.Projective.CommonResidue.GeometricSNC.dLK
#check @_root_.Projective.CommonResidue.GeometricSNC.dEK
#check @_root_.Projective.CommonResidue.GeometricSNC.dNK
#check @_root_.Projective.CommonResidue.GeometricSNC.logToEK
#check @_root_.Projective.CommonResidue.GeometricSNC.poleToEK
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictESK
#check @_root_.Projective.CommonResidue.GeometricSNC.genericM
#check @_root_.Projective.CommonResidue.GeometricSNC.genericL
#check @_root_.Projective.CommonResidue.GeometricSNC.genericE
#check @_root_.Projective.CommonResidue.GeometricSNC.genericN
#check @_root_.Projective.CommonResidue.GeometricSNC.genericPole
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeM
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeL
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeE
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangeN
#check @_root_.Projective.CommonResidue.GeometricSNC.baseChangePole
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricSheafCover
#check @_root_.Projective.CommonResidue.GeometricSNC.glueAdaptedSectionMaps
#check @_root_.Projective.CommonResidue.GeometricSNC.localResidueLinear
#check @_root_.Projective.CommonResidue.GeometricSNC.localRegularToLog
#check @_root_.Projective.CommonResidue.GeometricSNC.localMD
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionRestrict
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionMap
#check @_root_.Projective.CommonResidue.GeometricSNC.adaptedAffineBasis
#check @_root_.Projective.CommonResidue.GeometricSNC.actualFrameRestriction
#check @_root_.Projective.CommonResidue.GeometricSNC.actualMRestriction
#check @_root_.Projective.CommonResidue.GeometricSNC.actualLRestriction
#check @_root_.Projective.CommonResidue.GeometricSNC.actualNRestriction
#check @_root_.Projective.CommonResidue.GeometricSNC.poleNumeratorRestriction
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictMS
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictLS
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictNS
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictES
#check @_root_.Projective.CommonResidue.GeometricSNC.restrictPS
#check @_root_.Projective.CommonResidue.GeometricSNC.regularToLog
#check @_root_.Projective.CommonResidue.GeometricSNC.wedgeMS
#check @_root_.Projective.CommonResidue.GeometricSNC.wedgeLS
#check @_root_.Projective.CommonResidue.GeometricSNC.wedgeNS
#check @_root_.Projective.CommonResidue.GeometricSNC.chartMEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.chartLEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.chartEEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.chartNEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.dMSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.dM
#check @_root_.Projective.CommonResidue.GeometricSNC.dLSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.dL
#check @_root_.Projective.CommonResidue.GeometricSNC.dESheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.dE
#check @_root_.Projective.CommonResidue.GeometricSNC.dNSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.dN
#check @_root_.Projective.CommonResidue.GeometricSNC.residueSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.res
#check @_root_.Projective.CommonResidue.GeometricSNC.quasicoherentM
#check @_root_.Projective.CommonResidue.GeometricSNC.quasicoherentL
#check @_root_.Projective.CommonResidue.GeometricSNC.quasicoherentPole
#check @_root_.Projective.CommonResidue.GeometricSNC.quasicoherentE
#check @_root_.Projective.CommonResidue.GeometricSNC.quasicoherentDivisorLog
#check @_root_.Projective.CommonResidue.GeometricSNC.poleActionSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.meromorphicActionSheaf
#check @_root_.Projective.CommonResidue.GeometricSNC.actionMPS
#check @_root_.Projective.CommonResidue.GeometricSNC.actionMES
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorAlgEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.genericOpenTensorKAlgEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.genericSectionModule
#check @_root_.Projective.CommonResidue.GeometricSNC.genericSectionScalarTower
#check @_root_.Projective.CommonResidue.GeometricSNC.genericSectionHom
#check @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorBaseChangeIso
#check @_root_.Projective.CommonResidue.GeometricSNC.genericDivisorProjection
#check @_root_.Projective.CommonResidue.GeometricSNC.genericCartierTwistSheafHom
#check @_root_.Projective.CommonResidue.GeometricSNC.sheafCoverMissesDivisor
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackESemilinear
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricPullbackNSemilinear
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricLogRangeEquiv
#check @_root_.Projective.CommonResidue.GeometricSNC.geometricResidueOnRange
#check @_root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso_unit
#check @_root_.Projective.CommonResidue.GeometricSNC.affinePullbackRestrictionIso_unit_sections
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionModule
#check @_root_.Projective.CommonResidue.GeometricSNC.bilinearSectionModule
#check @_root_.Projective.CommonResidue.GeometricSNC.actionSectionModule
#check @_root_.Projective.CommonResidue.GeometricSNC.genericTensorSourceAlgebra
#check @_root_.Projective.CommonResidue.GeometricSNC.genericTensorTargetRAlgebra
#check @_root_.Projective.CommonResidue.GeometricSNC.genericTensorTargetKAlgebra

/- Native pushforward-unit section normalization. -/
#check @_root_.Projective.CommonResidue.GeometricSNC.pushforwardObjectEqToHom
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pushforwardObjectEqToHom
#check @_root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap
#check @_root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap_app
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap_app

/- Affine quasicoherent pullback and its canonical unit. -/
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTildePushforwardTopIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTildePushforwardTopIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTildePullbackIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTildePullbackIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTildePullbackIso_unit
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTildePullbackIso_unit
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTildeAlgebraPullbackIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTildeAlgebraPullbackIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTildeAlgebraPullbackIso_unit
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTildeAlgebraPullbackIso_unit
#check @_root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentPullbackIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentPullbackIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentPullbackIso_unit
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentPullbackIso_unit

/- Affine quasicoherent sections preserve the filtered colimit. -/
#check @_root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentSections_isColimit
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineQuasicoherentSections_isColimit

/- Affine tensor section models and their canonical unit. -/
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackModelIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackModelIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackTopIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackTopIso
#check @_root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackTopIso_unit

#check @_root_.Projective.CommonResidue.GeometricSNC.affineIdealComap
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineIdealComap

#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPushforward_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPushforward_comp

#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPullback_comp
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPullback_comp

#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPullback_open_transport
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogMixedPullback_open_transport

#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogScalarPushforwardTo_boundaryTransport
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.omegaLogScalarPushforwardTo_boundaryTransport

#check @_root_.Projective.CommonResidue.GeometricSNC.nativeFlatBoundary_adjoin
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeFlatBoundary_adjoin

#check @_root_.Projective.CommonResidue.GeometricSNC.genericAugmentedBoundary_eq
#print axioms _root_.Projective.CommonResidue.GeometricSNC.genericAugmentedBoundary_eq

#check @_root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_wedge_section
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_wedge_section
#check @_root_.Projective.CommonResidue.GeometricSNC.nativeSheafDegreeCast_apply
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeSheafDegreeCast_apply
#check @_root_.Projective.CommonResidue.GeometricSNC.nativeSectionHAdd
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeSectionHAdd
#check @_root_.Projective.CommonResidue.GeometricSNC.sectionNativeHAdd
#print axioms _root_.Projective.CommonResidue.GeometricSNC.sectionNativeHAdd
#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogScalarBaseChange_targetBoundary_isIso
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.omegaLogScalarBaseChange_targetBoundary_isIso
#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullbackIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullbackIso
#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullbackIso_adjoint
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullbackIso_adjoint
#check @_root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullback_isIso
#print axioms _root_.Projective.CommonResidue.GeometricSNC.omegaLogOpenPullback_isIso
#check @_root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap_adjunction
#print axioms _root_.Projective.CommonResidue.GeometricSNC.pushforwardUnitSectionsMap_adjunction
#check @_root_.Projective.CommonResidue.GeometricSNC.nativeLogCotangentScalarPushforward_eqToHom
#print axioms
    _root_.Projective.CommonResidue.GeometricSNC.nativeLogCotangentScalarPushforward_eqToHom
#check @_root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_eqToHom
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_eqToHom
#check @_root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_square
#print axioms _root_.Projective.CommonResidue.GeometricSNC.nativeExteriorPushforward_square
#print axioms _root_.Projective.CommonResidue.GeometricSNC.affineTensorPullbackTopIso_unit

/-
section NegativeControls

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

Negative control 1 (must fail to typecheck):

example (U : G.X.affineOpens) (q : Nat) (a : LS G U.val (q + 1)) :
    res G U.val (q + 1) (dL G U.val (q + 1) a) =
      dN G U.val q (res G U.val q a) := residue_d G U q a

Reason: residue_d returns the additive inverse of dN res. There is no
characteristic-two or vanishing assumption allowing this positive sign.

Negative control 2 (must fail to typecheck):

example (U V : G.X.affineOpens) (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q s : Nat) (a : LocalM (localChart G U C) q) :
    restrictPS G h q s (chartPoleMap G U C q s a) =
      chartPoleMap G V C' q s
        (SMul.smul ((chartRestriction G h C C').transverseUnit.val ^ s)
          ((chartRestriction G h C C').pullM q a)) :=
  chartPole_restrict G U C V h C' q s a

Reason: the theorem's numerator uses the inverse unit to the power s.
The positive exponent above does not match that actual frame transition.

Negative control 3 (must fail to typecheck):

example (A : FiniteAffineCover G)
    (h : (geometricSheafCover G A K).IsAdapted) :
    (geometricSheafCover G A K).IsAdapted :=
  geometricSheafCover_isAdapted G K A h

Reason: the IsAdapted proof is the result, not an input argument.
After G, K, and A, the theorem has no argument accepting h.

end NegativeControls
-/

end Projective.CommonResidue.GeometricSNC
