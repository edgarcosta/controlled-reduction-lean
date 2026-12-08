import PoleReduction.DifferentialForms.CommonResidue.GeometricSheafCover
import PoleReduction.DifferentialForms.CommonResidue.GeometricAtlasIntersections
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartResidue
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicMixedReduction
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicTerminalRegularity
import PoleReduction.DifferentialForms.CommonResidue.AdaptedCoverEmpty
import Mathlib.RingTheory.Flat.Localization

/-!
# Mixed residue on actual sections and the finite adapted atlas

The construction uses the actual sheaf comparisons and generic-fibre maps
of crl-mjj.5.5 and crl-mjj.5.6.

The comparison maps below are obtained from the specified R-linear chart
maps and their K-linear base changes. No chart-map definition is unfolded.
The two local targets bind their adapted chart explicitly; the cover proofs
choose an independent chart on each intersection from inter_good.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators TensorProduct

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
  (K : Type) [Field K] [Algebra R K] [IsDomain R]
  [IsFractionRing R K]

/-- Include an integral pole section in E, then pull it to the actual
generic fibre. -/
def poleGeneric (q s : Nat) :
    LinearMap (RingHom.id R) (PS G U.val q s) (ESK G K U q) :=
  (genericE G U K q).comp (poleToE G U.val q s)

theorem poleGeneric_apply (q s : Nat) (a : PS G U.val q s) :
    poleGeneric G U K q s a =
      genericE G U K q (poleToE G U.val q s a) := rfl

theorem poleGeneric_eq_genericPole (q s : Nat) (a : PS G U.val q s) :
    poleGeneric G U K q s a =
      poleToEK G U K q s (genericPole G U K q s a) :=
  generic_poleToE G U K q s a

/-- The sum with the original scalar denominators. -/
def mixedSum {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (c : J -> R)
    (eta : (j : J) -> PS G U.val (q + 1) (s j)) :
    ESK G K U (q + 1) := by
  classical
  exact Finset.univ.sum (fun j =>
    SMul.smul (Inv.inv (algebraMap R K (c j)))
      (poleGeneric G U K (q + 1) (s j) (eta j)))

/-- The primitive has denominator c j * (k.val + 1). -/
def mixedPrimitive {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (c : J -> R)
    (b : (j : J) -> (k : Fin (s j - 1)) ->
      PS G U.val q (k.val + 1)) : ESK G K U q := by
  classical
  exact Finset.univ.sum (fun j =>
    Finset.univ.sum (fun k : Fin (s j - 1) =>
      SMul.smul
        (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
        (poleGeneric G U K q (k.val + 1) (b j k))))

theorem mixedSum_zero {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (c : J -> R) :
    mixedSum G U K q s c (fun _ => 0) = 0 := by
  classical
  simp only [SMul.smul_eq_hSMul, mixedSum, map_zero, smul_zero, Finset.sum_const_zero]

theorem mixedPrimitive_zero {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (c : J -> R) :
    mixedPrimitive G U K q s c (fun _ _ => 0) = 0 := by
  classical
  simp only [SMul.smul_eq_hSMul, mixedPrimitive, map_zero, smul_zero, Finset.sum_const_zero]

theorem mixedSum_of_isEmpty {J : Type} [Fintype J] [IsEmpty J]
    (q : Nat) (s : J -> Nat) (c : J -> R)
    (eta : (j : J) -> PS G U.val (q + 1) (s j)) :
    mixedSum G U K q s c eta = 0 := by
  classical
  simp [mixedSum]

theorem mixedPrimitive_of_isEmpty {J : Type} [Fintype J] [IsEmpty J]
    (q : Nat) (s : J -> Nat) (c : J -> R)
    (b : (j : J) -> (k : Fin (s j - 1)) ->
      PS G U.val q (k.val + 1)) :
    mixedPrimitive G U K q s c b = 0 := by
  classical
  simp [mixedPrimitive]

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

local instance adaptedChart_fractionFlat : Module.Flat R K :=
  IsLocalization.flat K (nonZeroDivisors R)

/-- The specified integral meromorphic chart map, as an equivalence. -/
def adaptedChartEEquiv (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalE (localChart G U C) q) (ES G U.val q) :=
  LinearEquiv.ofBijective (chartEMap G U C q) (chartEMap_bijective G U C q)

/-- The specified integral logarithmic chart map, as an equivalence. -/
def adaptedChartLEquiv (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalL (localChart G U C) q) (LS G U.val q) :=
  LinearEquiv.ofBijective (chartLMap G U C q) (chartLMap_bijective G U C q)

/-- Tensor extension followed by the actual generic-section comparison. -/
def adaptedChartEKEquiv (q : Nat) :
    LinearEquiv (RingHom.id K)
      (EK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y q) (ESK G K U q) :=
  ((adaptedChartEEquiv G U C q).baseChange R K _ _).trans
    (LinearEquiv.ofBijective (baseChangeE G U K q)
      (baseChangeE_bijective G U K q))

/-- Tensor extension of the integral logarithmic chart comparison. -/
def adaptedChartLTensorEquiv (q : Nat) :
    LinearEquiv (RingHom.id K) (TensorProduct R K (LocalL (localChart G U C) q))
      (LSK G K U q) :=
  ((adaptedChartLEquiv G U C q).baseChange R K _ _).trans
    (LinearEquiv.ofBijective (baseChangeL G U K q)
      (baseChangeL_bijective G U K q))

/-- Flatness identifies the intrinsic scalar-extended submodule with its tensor. -/
def adaptedChartLKEquiv (q : Nat) :
    LinearEquiv (RingHom.id K)
      (LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t q) (LSK G K U q) :=
  (Submodule.toBaseChange.toLinearEquiv K
    ((Projective.CommonResidue.L R (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t q).restrictScalars R)).symm.trans
      (adaptedChartLTensorEquiv G U C K q)

/-- The divisor comparison, retaining its specified R-module structure. -/
def adaptedChartNKMap (q : Nat) :
    LinearMap (RingHom.id K)
      (H R K (localChart G U C).P (localChart G U C).y
        (localChart G U C).t q) (NSK G K U q) :=
  (baseChangeN G U K q).comp ((chartNMap G U C q).baseChange K)

theorem adaptedChartEKEquiv_tmul (q : Nat) (a : K) (w : LocalE (localChart G U C) q) :
    adaptedChartEKEquiv G U C K q (TensorProduct.tmul R a w) =
      SMul.smul a (genericE G U K q (chartEMap G U C q w)) := by
  change baseChangeE G U K q
    (TensorProduct.tmul R a (chartEMap G U C q w)) = _
  exact baseChangeE_tmul G U K q a (chartEMap G U C q w)

theorem adaptedChartEKEquiv_toK (q : Nat) (w : LocalE (localChart G U C) q) :
    adaptedChartEKEquiv G U C K q
        (toK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y q w) =
      genericE G U K q (chartEMap G U C q w) := by
  change adaptedChartEKEquiv G U C K q (TensorProduct.tmul R (1 : K) w) = _
  simpa only [SMul.smul_eq_hSMul, one_smul] using
    adaptedChartEKEquiv_tmul G U C K q 1 w

theorem adaptedChartLTensorEquiv_tmul (q : Nat) (a : K) (w : LocalL (localChart G U C) q) :
    adaptedChartLTensorEquiv G U C K q (TensorProduct.tmul R a w) =
      SMul.smul a (genericL G U K q (chartLMap G U C q w)) := by
  change baseChangeL G U K q
    (TensorProduct.tmul R a (chartLMap G U C q w)) = _
  exact baseChangeL_tmul G U K q a (chartLMap G U C q w)

theorem adaptedChartNKMap_tmul (q : Nat) (a : K) (w : LocalN (localChart G U C) q) :
    adaptedChartNKMap G U C K q (TensorProduct.tmul R a w) =
      SMul.smul a (genericN G U K q (chartNMap G U C q w)) := by
  change baseChangeN G U K q
    (TensorProduct.tmul R a (chartNMap G U C q w)) = _
  exact baseChangeN_tmul G U K q a (chartNMap G U C q w)

theorem adaptedChartNKMap_divToK (q : Nat) (w : LocalN (localChart G U C) q) :
    adaptedChartNKMap G U C K q
        (divToK R K (localChart G U C).P (localChart G U C).y
          (localChart G U C).t q w) =
      genericN G U K q (chartNMap G U C q w) := by
  change adaptedChartNKMap G U C K q (TensorProduct.tmul R (1 : K) w) = _
  simpa only [SMul.smul_eq_hSMul, one_smul] using
    adaptedChartNKMap_tmul G U C K q 1 w

/-- Both differentials are compared to the specified integral differential. -/
theorem adaptedChartEKEquiv_d (q : Nat)
    (w : EK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y q) :
    adaptedChartEKEquiv G U C K (q + 1)
        (Intrinsic.dK R K (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q w) =
      dEK G U K q (adaptedChartEKEquiv G U C K q w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a w =>
      change adaptedChartEKEquiv G U C K (q + 1)
        (TensorProduct.tmul R a (localED (localChart G U C) q w)) = _
      simp only [SMul.smul_eq_hSMul, adaptedChartEKEquiv_tmul, adaptedChartEKEquiv_tmul, map_smul]
      exact congrArg (SMul.smul a)
        ((congrArg (genericE G U K (q + 1)) (chartE_d G U C q w).symm).trans
          (genericE_d G U K q (chartEMap G U C q w)))
  | add w v hw hv => simpa only [map_add, hw, hv]

/-- The generic residue square follows from the two specified residue squares. -/
theorem adaptedChartLKEquiv_residue (q : Nat)
    (w : LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t (q + 1)) :
    resK G U K q (adaptedChartLKEquiv G U C K (q + 1) w) =
      adaptedChartNKMap G U C K q
        (Intrinsic.resK R K (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y
          (localChart G U C).t (localChart G U C).hy
          (localChart G U C).transverseRegular q w) := by
  have h (v : TensorProduct R K (LocalL (localChart G U C) (q + 1))) :
      resK G U K q (adaptedChartLTensorEquiv G U C K (q + 1) v) =
        adaptedChartNKMap G U C K q ((localRes (localChart G U C) q).baseChange K v) := by
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
        change resK G U K q
          (adaptedChartLTensorEquiv G U C K (q + 1)
            (TensorProduct.tmul R a x)) =
          adaptedChartNKMap G U C K q
            (TensorProduct.tmul R a (localRes (localChart G U C) q x))
        simp only [SMul.smul_eq_hSMul, adaptedChartLTensorEquiv_tmul, adaptedChartNKMap_tmul, map_smul]
        exact congrArg (SMul.smul a)
          ((generic_residue G U K q (chartLMap G U C (q + 1) x)).symm.trans
            (congrArg (genericN G U K q) (chart_residue G U C q x)))
    | add x v hx hv => simpa only [map_add, hx, hv]
  exact h ((Submodule.toBaseChange.toLinearEquiv K
    ((Projective.CommonResidue.L R (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t (q + 1)).restrictScalars R)).symm w)

/-- The actual residue has the intrinsic constant-normal-coefficient convention. -/
theorem adaptedChartLKEquiv_residue_coefficient (q m : Nat)
    (w : LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t (q + 1))
    (x : PPK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t (q + 1) (m + 1))
    (hx : classK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (q + 1) w.val =
      ppKMap R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t (q + 1) (m + 1) x) :
    resK G U K q (adaptedChartLKEquiv G U C K (q + 1) w) =
      adaptedChartNKMap G U C K q
        (PolarCoefficientComplex.residue K
          (H R K (localChart G U C).P (localChart G U C).y (localChart G U C).t) m q
          (Intrinsic.coordK R K (localChart G U C).P
            (Localization.Away (localChart G U C).t) (localChart G U C).y
            (localChart G U C).t (localChart G U C).hy
            (localChart G U C).transverseRegular q (m + 1) x)) := by
  exact (adaptedChartLKEquiv_residue G U C K q w).trans
    (congrArg (adaptedChartNKMap G U C K q)
      (Intrinsic.resK_eq_coefficient R K (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (localChart G U C).t (localChart G U C).hy
        (localChart G U C).transverseRegular q m w x hx))


/-- Tensor extension of the specified logarithmic inclusion square. -/
theorem adaptedChartEKEquiv_log (q : Nat)
    (w : LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t q) :
    logToEK G U K q (adaptedChartLKEquiv G U C K q w) =
      adaptedChartEKEquiv G U C K q w.val := by
  let e := Submodule.toBaseChange.toLinearEquiv K
    ((Projective.CommonResidue.L R (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t q).restrictScalars R)
  have h (v : TensorProduct R K (LocalL (localChart G U C) q)) :
      logToEK G U K q (adaptedChartLTensorEquiv G U C K q v) =
        adaptedChartEKEquiv G U C K q (e v).val := by
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
        -- On a pure tensor, toBaseChange tensors the underlying inclusion.
        change logToEK G U K q
          (adaptedChartLTensorEquiv G U C K q (TensorProduct.tmul R a x)) =
          adaptedChartEKEquiv G U C K q (TensorProduct.tmul R a x.val)
        simp only [SMul.smul_eq_hSMul, adaptedChartLTensorEquiv_tmul, adaptedChartEKEquiv_tmul, map_smul]
        exact congrArg (SMul.smul a)
          ((generic_logToE G U K q (chartLMap G U C q x)).symm.trans
            (congrArg (genericE G U K q) (chart_logToE G U C q x)))
    | add x v hx hv =>
        have he : (e (x + v)).val = (e x).val + (e v).val :=
          congrArg Subtype.val (e.map_add x v)
        simpa only [map_add, Submodule.coe_add, he, hx, hv]
  -- Use the same flat base-change equivalence as adaptedChartLKEquiv.
  change logToEK G U K q
    (adaptedChartLTensorEquiv G U C K q (e.symm w)) = _
  exact (h (e.symm w)).trans
    (congrArg (fun z : LK R K (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t q => adaptedChartEKEquiv G U C K q z.val)
      (e.apply_symm_apply w))

theorem adaptedChartEKEquiv_mem_log_iff (q : Nat)
    (w : EK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y q) :
    Membership.mem
      (LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t q) w <->
      Membership.mem (LinearMap.range (logToEK G U K q))
        (adaptedChartEKEquiv G U C K q w) := by
  constructor
  next =>
    intro hw
    exact Exists.intro (adaptedChartLKEquiv G U C K q (Subtype.mk w hw))
      (adaptedChartEKEquiv_log G U C K q (Subtype.mk w hw))
  next =>
    intro hw
    cases hw with
    | intro ell hell =>
      let x := (adaptedChartLKEquiv G U C K q).symm ell
      have hx : adaptedChartEKEquiv G U C K q x.val =
          adaptedChartEKEquiv G U C K q w := by
        exact (adaptedChartEKEquiv_log G U C K q x).symm.trans
          ((congrArg (logToEK G U K q)
            ((adaptedChartLKEquiv G U C K q).apply_symm_apply ell)).trans hell)
      have hval := (adaptedChartEKEquiv G U C K q).injective hx
      exact hval ▸ x.property

/-- The pole numerator is sent to its actual meromorphic section. -/
theorem adaptedChart_poleGeneric (q s : Nat) (a : LocalM (localChart G U C) q) :
    poleGeneric G U K q s (chartPoleMap G U C q s a) =
      adaptedChartEKEquiv G U C K q
        (toK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y q
          (divide R (localChart G U C).P (Localization.Away (localChart G U C).t)
            (localChart G U C).y (localChart G U C).t q s a)) := by
  change genericE G U K q
    (poleToE G U.val q s (chartPoleMap G U C q s a)) = _
  exact (congrArg (genericE G U K q) (chart_poleToE G U C q s a)).trans
    (adaptedChartEKEquiv_toK G U C K q
      (divide R (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t q s a)).symm

variable [CharZero K]

/-- The full mixed sum is the only input required to have logarithmic differential. -/
theorem geometric_mixed_residue (C : AdaptedChartOn G U)
    {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (hs : forall j, 1 <= s j)
    (c : J -> R) (hc : forall j, Ne (algebraMap R K (c j)) 0)
    (eta : (j : J) -> PS G U.val (q + 1) (s j))
    (hd : Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
      (dEK G U K (q + 1) (mixedSum G U K q s c eta))) :
    exists b : (j : J) -> (k : Fin (s j - 1)) -> PS G U.val q (k.val + 1),
    exists z : J -> NS G U.val q,
    exists ell : LSK G K U (q + 1),
      And
        (logToEK G U K (q + 1) ell =
          mixedSum G U K q s c eta - dEK G U K q (mixedPrimitive G U K q s c b))
        (resK G U K q ell = Finset.univ.sum (fun j =>
          SMul.smul (Inv.inv (algebraMap R K (c j))) (genericN G U K q (z j)))) := by
  classical
  let a (j : J) : LocalM (localChart G U C) (q + 1) :=
    (LinearEquiv.ofBijective (chartPoleMap G U C (q + 1) (s j))
      (chartPoleMap_bijective G U C (q + 1) (s j))).symm (eta j)
  let eta0 (j : J) : LocalE (localChart G U C) (q + 1) :=
    divide R (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t (q + 1) (s j) (a j)
  have hEta (j : J) : poleGeneric G U K (q + 1) (s j) (eta j) =
      adaptedChartEKEquiv G U C K (q + 1)
        (toK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y (q + 1) (eta0 j)) := by
    have ha : chartPoleMap G U C (q + 1) (s j) (a j) = eta j :=
      (LinearEquiv.ofBijective (chartPoleMap G U C (q + 1) (s j))
        (chartPoleMap_bijective G U C (q + 1) (s j))).apply_symm_apply (eta j)
    calc
      poleGeneric G U K (q + 1) (s j) (eta j) =
          poleGeneric G U K (q + 1) (s j)
            (chartPoleMap G U C (q + 1) (s j) (a j)) :=
        congrArg (poleGeneric G U K (q + 1) (s j)) ha.symm
      _ = _ := adaptedChart_poleGeneric G U C K (q + 1) (s j) (a j)
  have hsum : adaptedChartEKEquiv G U C K (q + 1)
      (Projective.CommonResidue.mixedInput R K (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y
        (q + 1) c eta0) = mixedSum G U K q s c eta := by
    simp only [SMul.smul_eq_hSMul, Projective.CommonResidue.mixedInput, mixedSum, map_sum, map_smul]
    exact Finset.sum_congr rfl (fun j _ =>
      congrArg (SMul.smul (Inv.inv (algebraMap R K (c j)))) (hEta j).symm)
  have hp (j : J) : Membership.mem
      (pole R (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t (q + 1) (s j)) (eta0 j) := by
    exact Exists.intro (a j) rfl
  have hlocal : Membership.mem
      (LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t (q + 2))
      (Intrinsic.dK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (q + 1)
        (Projective.CommonResidue.mixedInput R K (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y
          (q + 1) c eta0)) := by
    apply (adaptedChartEKEquiv_mem_log_iff G U C K (q + 2) _).mpr
    rw [adaptedChartEKEquiv_d, hsum]
    exact hd
  obtain ⟨beta, z, hbeta, hl, hz⟩ :=
    Intrinsic.log_mixed_reduction R K (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t (localChart G U C).hy (localChart G U C).transverseRegular
      q s c hc eta0 hp hlocal
  have hbetaNumerator (j : J) (k : Fin (s j - 1)) :
      exists a : LocalM (localChart G U C) q,
        divide R (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y (localChart G U C).t q (k.val + 1) a = beta j k :=
    hbeta j k
  choose b0 hb0 using hbetaNumerator
  let b (j : J) (k : Fin (s j - 1)) : PS G U.val q (k.val + 1) :=
    chartPoleMap G U C q (k.val + 1) (b0 j k)
  have hb (j : J) (k : Fin (s j - 1)) :
      poleGeneric G U K q (k.val + 1) (b j k) =
        adaptedChartEKEquiv G U C K q
          (toK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
            (localChart G U C).y q (beta j k)) := by
    change poleGeneric G U K q (k.val + 1)
      (chartPoleMap G U C q (k.val + 1) (b0 j k)) = _
    exact (adaptedChart_poleGeneric G U C K q (k.val + 1) (b0 j k)).trans
      (congrArg (fun v : LocalE (localChart G U C) q =>
        adaptedChartEKEquiv G U C K q
          (toK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
            (localChart G U C).y q v)) (hb0 j k))
  have hprimitive : adaptedChartEKEquiv G U C K q
      (Projective.CommonResidue.mixedPrimitive R K (localChart G U C).P
        (Localization.Away (localChart G U C).t) (localChart G U C).y q s c beta) =
      mixedPrimitive G U K q s c b := by
    simp only [SMul.smul_eq_hSMul, Projective.CommonResidue.mixedPrimitive, mixedPrimitive,
      map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg
      (SMul.smul (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K))))
      (hb j k).symm
  let ell := adaptedChartLKEquiv G U C K (q + 1) (Subtype.mk _ hl)
  refine Exists.intro b (Exists.intro (fun j => chartNMap G U C q (z j))
    (Exists.intro ell (And.intro ?_ ?_)))
  next =>
    change logToEK G U K (q + 1)
      (adaptedChartLKEquiv G U C K (q + 1) (Subtype.mk _ hl)) = _
    refine (adaptedChartEKEquiv_log G U C K (q + 1) (Subtype.mk _ hl)).trans ?_
    refine ((adaptedChartEKEquiv G U C K (q + 1)).map_sub _ _).trans ?_
    exact congrArg₂ (fun x y : ESK G K U (q + 1) => x - y) hsum
      ((adaptedChartEKEquiv_d G U C K q
        (Projective.CommonResidue.mixedPrimitive R K (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q s c beta)).trans
        (congrArg (dEK G U K q) hprimitive))
  next =>
    change resK G U K q
      (adaptedChartLKEquiv G U C K (q + 1) (Subtype.mk _ hl)) = _
    refine (adaptedChartLKEquiv_residue G U C K q (Subtype.mk _ hl)).trans ?_
    refine (congrArg (adaptedChartNKMap G U C K q) hz).trans ?_
    simp only [map_sum, map_smul, adaptedChartNKMap_divToK, SMul.smul_eq_hSMul]

/-- Terminal regularity is an assertion in the actual generic section module. -/
theorem geometric_terminal (C : AdaptedChartOn G U) (f : ESK G K U 0)
    (hd : Membership.mem (LinearMap.range (logToEK G U K 1)) (dEK G U K 0 f)) :
    Membership.mem (LinearMap.range (logToEK G U K 0)) f := by
  let w := (adaptedChartEKEquiv G U C K 0).symm f
  have hlocal : Membership.mem
      (LK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t 1)
      (Intrinsic.dK R K (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y 0 w) := by
    apply (adaptedChartEKEquiv_mem_log_iff G U C K 1 _).mpr
    rw [adaptedChartEKEquiv_d]
    change Membership.mem (LinearMap.range (logToEK G U K 1))
      (dEK G U K 0
        (adaptedChartEKEquiv G U C K 0 ((adaptedChartEKEquiv G U C K 0).symm f)))
    rw [LinearEquiv.apply_symm_apply]
    exact hd
  have hw := Intrinsic.log_terminal_regularity R K (localChart G U C).P
    (Localization.Away (localChart G U C).t) (localChart G U C).y
    (localChart G U C).t (localChart G U C).hy (localChart G U C).transverseRegular w hlocal
  have h := (adaptedChartEKEquiv_mem_log_iff G U C K 0 w).mp hw
  simpa only [w, LinearEquiv.apply_symm_apply] using h

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}

/-- The positive bound used when the input allows ordinary pole zero. -/
def positivePoleBound (s : Nat) : Nat := s - 1 + 1

/-- Promotion gives a positive bound. -/
theorem positivePoleBound_pos (s : Nat) : 1 <= positivePoleBound s :=
  Nat.succ_le_succ (Nat.zero_le (s - 1))

/-- Promotion preserves the primitive index bound, including s = 0. -/
theorem positivePoleBound_pred (s : Nat) :
    positivePoleBound s - 1 = s - 1 := by
  exact Nat.add_sub_cancel (s - 1) 1

/-- A bound already positive is unchanged. -/
theorem positivePoleBound_eq (s : Nat) (hs : 1 <= s) :
    positivePoleBound s = s :=
  Nat.sub_add_cancel hs

/-- Zero ordinary pole is promoted to pole one. -/
theorem positivePoleBound_zero : positivePoleBound 0 = 1 := rfl

/-- Mixed reduction for integral images in the actual meromorphic sheaf on
an arbitrary affine chart, with the original possibly zero pole bounds. -/
private theorem nativeMixedImageReduction
    (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
    (K : Type) [Field K] [Algebra R K] [IsDomain R]
    [IsFractionRing R K] [CharZero K] (C : AdaptedChartOn G U)
    {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (c : J -> R)
    (hc : forall j, Ne (algebraMap R K (c j)) 0)
    (eta : J -> ES G U.val (q + 1))
    (heta : forall j,
      Membership.mem (LinearMap.range (poleToE G U.val (q + 1) (s j))) (eta j))
    (hd : Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
      (dEK G U K (q + 1) (Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericE G U K (q + 1) (eta j)))))) :
    exists beta : (j : J) -> Fin (s j - 1) -> ES G U.val q,
    exists z : J -> NS G U.val q,
      And
        (forall j k,
          Membership.mem (LinearMap.range (poleToE G U.val q (k.val + 1)))
            (beta j k))
        (exists ell : LSK G K U (q + 1),
          And
            (logToEK G U K (q + 1) ell =
              Finset.univ.sum (fun j =>
                SMul.smul (Inv.inv (algebraMap R K (c j)))
                  (genericE G U K (q + 1) (eta j))) -
              dEK G U K q (Finset.univ.sum (fun j =>
                Finset.univ.sum (fun k : Fin (s j - 1) =>
                  SMul.smul
                    (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
                    (genericE G U K q (beta j k))))))
            (resK G U K q ell = Finset.univ.sum (fun j =>
              SMul.smul (Inv.inv (algebraMap R K (c j)))
                (genericN G U K q (z j))))) := by
  classical
  let sp : J -> Nat := fun j => positivePoleBound (s j)
  have hsp : forall j, 1 <= sp j := fun j => positivePoleBound_pos (s j)
  have hpromote : forall j, exists a : PS G U.val (q + 1) (sp j),
      poleToE G U.val (q + 1) (sp j) a = eta j := by
    intro j
    let Q : Nat -> Prop := fun m =>
      Membership.mem (LinearMap.range (poleToE G U.val (q + 1) m)) (eta j)
    change Q (sp j)
    have hpj : Q (s j) := heta j
    by_cases hs : s j = 0
    next =>
      have hz : Q 0 := Eq.mp (congrArg Q hs) hpj
      have h1 : Q 1 := poleToE_range_succ G U (q + 1) 0 hz
      have heq : sp j = 1 :=
        (congrArg positivePoleBound hs).trans positivePoleBound_zero
      exact Eq.mpr (congrArg Q heq) h1
    next =>
      have heq : sp j = s j :=
        positivePoleBound_eq (s j) (Nat.one_le_iff_ne_zero.mpr hs)
      exact Eq.mpr (congrArg Q heq) hpj
  choose p hp using hpromote
  have hsum : mixedSum G U K q sp c p =
      Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericE G U K (q + 1) (eta j))) := by
    change Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericE G U K (q + 1)
            (poleToE G U.val (q + 1) (sp j) (p j)))) = _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg
      (fun v : ES G U.val (q + 1) =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericE G U K (q + 1) v)) (hp j)
  have hd' : Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
      (dEK G U K (q + 1) (mixedSum G U K q sp c p)) := by
    exact Eq.mpr
      (congrArg (fun v : ESK G K U (q + 1) =>
        Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
          (dEK G U K (q + 1) v)) hsum) hd
  obtain ⟨b, z, ell, hell⟩ :=
    geometric_mixed_residue G U K C q sp hsp c hc p hd'
  let e (j : J) : Equiv (Fin (s j - 1)) (Fin (sp j - 1)) :=
    { toFun := fun k => Fin.mk k.val (by
        simpa only [sp, positivePoleBound_pred] using k.isLt)
      invFun := fun k => Fin.mk k.val (by
        simpa only [sp, positivePoleBound_pred] using k.isLt)
      left_inv := fun k => Fin.ext rfl
      right_inv := fun k => Fin.ext rfl }
  let b0 : (j : J) -> Fin (s j - 1) -> ES G U.val q :=
    fun j k => poleToE G U.val q (k.val + 1) (b j (e j k))
  have hb0 : forall j k,
      Membership.mem (LinearMap.range (poleToE G U.val q (k.val + 1)))
        (b0 j k) := by
    intro j k
    exact Exists.intro (b j (e j k)) rfl
  have hprimitive : mixedPrimitive G U K q sp c b =
      Finset.univ.sum (fun j => Finset.univ.sum (fun k : Fin (s j - 1) =>
        SMul.smul (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
          (genericE G U K q (b0 j k)))) := by
    change Finset.univ.sum (fun j => Finset.univ.sum (fun k : Fin (sp j - 1) =>
        SMul.smul (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
          (genericE G U K q (poleToE G U.val q (k.val + 1) (b j k))))) = _
    apply Finset.sum_congr rfl
    intro j _
    exact ((e j).sum_comp (fun k : Fin (sp j - 1) =>
      SMul.smul (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
        (genericE G U K q
          (poleToE G U.val q (k.val + 1) (b j k))))).symm
  refine Exists.intro b0
    (Exists.intro z (And.intro hb0 (Exists.intro ell (And.intro ?_ hell.2))))
  exact hell.1.trans
    (congrArg₂ (fun (x : ESK G K U (q + 1)) (y : ESK G K U q) =>
      x - dEK G U K q y) hsum hprimitive)

/-- The actual sheaf cover of the underlying finite adapted atlas. -/
def geometricAdaptedCover (G : RelativeStrictSNCPair R n)
    (A : FiniteAdaptedAtlas G) (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K] : AdaptedCover R K (Fin A.card) :=
  geometricSheafCover G A.toFiniteAffineCover K

variable (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
variable (A : FiniteAdaptedAtlas G)

/-- Specialization of all eighteen actual sheaf-cover laws, including
injectivity of the generic divisor pullback. -/
theorem geometricAdaptedCover_isAdapted [CharZero K] :
    (geometricAdaptedCover G A K).IsAdapted := by
  exact geometricSheafCover_isAdapted G K A.toFiniteAffineCover

variable [CharZero K]

local notation "GC" => geometricAdaptedCover G A K
local notation "GC.MixedDenominatorReduction" => AdaptedCover.MixedDenominatorReduction (geometricAdaptedCover G A K)
local notation "GC.TerminalRegularity" => AdaptedCover.TerminalRegularity (geometricAdaptedCover G A K)
local notation "GC.missesDivisor" => AdaptedCover.missesDivisor (geometricAdaptedCover G A K)
local notation "GC.Int" => AdaptedCover.Int (geometricAdaptedCover G A K)
local notation "GC.Gen" => AdaptedCover.Gen (geometricAdaptedCover G A K)
local notation "GC.pole" => AdaptedCover.pole (geometricAdaptedCover G A K)
local notation "GC.toGen" => AdaptedCover.toGen (geometricAdaptedCover G A K)
local notation "GC.d" => AdaptedCover.d (geometricAdaptedCover G A K)
local notation "GC.log" => AdaptedCover.log (geometricAdaptedCover G A K)
local notation "GC.res" => AdaptedCover.res (geometricAdaptedCover G A K)

/-- Mixed reduction on the actual atlas intersections. Pole order zero is
promoted to one; both orders have an empty primitive index type. On an
intersection missing the divisor the chosen primitive and residue are zero. -/
theorem geometricAdaptedCover_mixed : GC.MixedDenominatorReduction := by
  classical
  intro sigma q J _ c hc s eta heta hd
  by_cases hmiss : GC.missesDivisor sigma
  next =>
    obtain ⟨b, z, hz⟩ :=
      AdaptedCover.mixedDenominatorReduction_of_missesDivisor GC
        (geometricAdaptedCover_isAdapted G K A) sigma hmiss q c s eta
    exact Exists.intro b (Exists.intro z hz.2.2)
  next =>
    let U : G.X.affineOpens := inter G A.toFiniteAffineCover sigma
    let C : AdaptedChartOn G U := Classical.choice (inter_good G A sigma)
    have heta' : forall j,
        Membership.mem (LinearMap.range (poleToE G U.val (q + 1) (s j)))
          (eta j) := heta
    have hd' : Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
        (dEK G U K (q + 1) (Finset.univ.sum (fun j =>
          SMul.smul (Inv.inv (algebraMap R K (c j)))
            (genericE G U K (q + 1) (eta j))))) := hd
    obtain ⟨b, z, hb, ell, hell, hres⟩ :=
      nativeMixedImageReduction G U K C q s c hc eta heta' hd'
    let rem : ESK G K U (q + 1) :=
      Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericE G U K (q + 1) (eta j))) -
      dEK G U K q (Finset.univ.sum (fun j =>
        Finset.univ.sum (fun k : Fin (s j - 1) =>
          SMul.smul
            (Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K)))
            (genericE G U K q (b j k)))))
    have hell' : logToEK G U K (q + 1) ell = rem := hell
    have hlog : Membership.mem (GC.log sigma (q + 1)) rem := by
      change Membership.mem (LinearMap.range (logToEK G U K (q + 1))) rem
      exact Exists.intro ell hell'
    refine Exists.intro b
      (Exists.intro z (And.intro hb (Exists.intro hlog ?_)))
    have hx :
        (Subtype.mk rem hlog : LinearMap.range (logToEK G U K (q + 1))) =
          (logToEK G U K (q + 1)).rangeRestrict ell :=
      Subtype.ext hell'.symm
    have hzsum : Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (genericN G U K q (z j))) =
        Finset.univ.sum (fun j =>
          SMul.smul (Inv.inv (algebraMap R K (c j)))
            (geometricPullbackNSemilinear G U K q (z j))) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v : NSK G K U q =>
        SMul.smul (Inv.inv (algebraMap R K (c j))) v)
          (geometricPullbackNSemilinear_apply G U K q (z j)).symm
    change geometricResidueOnRange G U K q (Subtype.mk rem hlog) =
      Finset.univ.sum (fun j =>
        SMul.smul (Inv.inv (algebraMap R K (c j)))
          (geometricPullbackNSemilinear G U K q (z j)))
    exact (congrArg (geometricResidueOnRange G U K q) hx).trans
      ((geometricResidueOnRange_apply G U K q ell).trans (hres.trans hzsum))

/-- Choose a chart independently on the required actual intersection. -/
theorem geometricAdaptedCover_terminal : GC.TerminalRegularity := by
  classical
  intro sigma f hd
  let U : G.X.affineOpens := inter G A.toFiniteAffineCover sigma
  let C : AdaptedChartOn G U := Classical.choice (inter_good G A sigma)
  exact geometric_terminal G U K C f hd

end Projective.CommonResidue.GeometricSNC
