import PoleReduction.DifferentialForms.CommonResidue.ClosedIntegralLift
import PoleReduction.DifferentialForms.CommonResidue.GeometricCommonResidue
import PoleReduction.Projective.CechHomologyComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Closed integral lifts on a strict SNC pair

The signed residue lifts componentwise on an adapted affine atlas.
The initial lift has an ambient differential, whose integral cohomology class vanishes
by injectivity of generic pullback.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Projective.FiniteOrderedCech

section Local

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private def localRegular (q : Nat) (w : LocalM (localChart G U C) q) :
    LocalL (localChart G U C) q := by
  let B := localChart G U C
  refine ⟨reg R B.P (Localization.Away B.t) B.y q w, ?_⟩
  cases q with
  | zero =>
      refine ⟨w, ?_⟩
      simp only [B, divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]
  | succ q => exact Submodule.mem_sup_left ⟨w, rfl⟩

private theorem chartLocalRegular (q : Nat) (w : LocalM (localChart G U C) q) :
    chartLMap G U C q (localRegular G U C q w) =
      regularToLog G U.val q (chartMMap G U C q w) :=
  chartLMap_reg G U C q w _

include C in
private theorem regularToLog_injective_on_chart (q : Nat) :
    Function.Injective (regularToLog G U.val q) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (chartMMap_bijective G U C q).2 x
  obtain ⟨b, rfl⟩ := (chartMMap_bijective G U C q).2 y
  have hl := (chartLocalRegular G U C q a).trans
    (h.trans (chartLocalRegular G U C q b).symm)
  have hr := congrArg Subtype.val ((chartLMap_bijective G U C q).1 hl)
  exact congrArg (chartMMap G U C q) (localReg_injective (localChart G U C) q hr)

include C in
private theorem regularToLog_surjective_zero_on_chart :
    Function.Surjective (regularToLog G U.val 0) := by
  intro x
  obtain ⟨a, rfl⟩ := (chartLMap_bijective G U C 0).2 x
  let B := localChart G U C
  have ha : a.val ∈ pole R B.P (Localization.Away B.t) B.y B.t 0 0 := a.property
  obtain ⟨w, hw⟩ := ha
  have hreg : reg R B.P (Localization.Away B.t) B.y 0 w = a.val := by
    simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
  have hlocal : localRegular G U C 0 w = a := Subtype.ext hreg
  exact ⟨chartMMap G U C 0 w, (chartLocalRegular G U C 0 w).symm.trans
    (congrArg (chartLMap G U C 0) hlocal)⟩

include C in
private theorem regularToLog_d_on_chart (q : Nat) (x : MS G U.val q) :
    regularToLog G U.val (q + 1) (dM G U.val q x) =
      dL G U.val q (regularToLog G U.val q x) := by
  obtain ⟨w, rfl⟩ := (chartMMap_bijective G U C q).2 x
  let B := localChart G U C
  have hlocal : localRegular G U C (q + 1) (localMD B q w) =
      localLogD B q (localRegular G U C q w) := by
    apply Subtype.ext
    exact Intrinsic.logFormMap_dP R B.P B.y (Localization.Away B.t) q w
  exact (congrArg (regularToLog G U.val (q + 1)) (chartM_d G U C q w)).trans
    ((chartLocalRegular G U C (q + 1) (localMD B q w)).symm.trans
      ((congrArg (chartLMap G U C (q + 1)) hlocal).trans
        ((chartL_d G U C q (localRegular G U C q w)).symm.trans
          (congrArg (dL G U.val q) (chartLocalRegular G U C q w)))))

end Local

variable {R : Type} [CommRing R] [IsDomain R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev ambientSections (q : Nat) (σ : NonemptySet (Fin A.card)) : Type :=
  MS G (inter G A σ).val q

private abbrev integralLogSections (q : Nat) (σ : NonemptySet (Fin A.card)) : Type :=
  LS G (inter G A σ).val q

private abbrev genericAmbientSections (q : Nat) (σ : NonemptySet (Fin A.card)) : Type :=
  MSK G K (inter G A σ) q

/-- The integral total of forms logarithmic along the boundary alone. -/
abbrev AmbientTotal (r : Nat) := CechTotal.Total (ambientSections G A) 0 r

/-- The same total on the generic fibre of the affine intersections. -/
abbrev GenericAmbientTotal (r : Nat) := CechTotal.Total (genericAmbientSections G A K) 0 r

/-- The integral total of forms logarithmic along the boundary and the transverse divisor. -/
abbrev IntegralLogTotal (r : Nat) := CechTotal.Total (integralLogSections G A) 0 r

abbrev ambientTotalD (r : Nat) : AmbientTotal G A r →ₗ[R] AmbientTotal G A (r + 1) :=
  CechTotal.differential R (ambientSections G A)
    (fun h q => restrictMS G (inter_antitone G A h) q)
    (fun σ q => dM G (inter G A σ).val q) 0 r

abbrev genericAmbientTotalD (r : Nat) :
    GenericAmbientTotal G A K r →ₗ[K] GenericAmbientTotal G A K (r + 1) :=
  CechTotal.differential K (genericAmbientSections G A K)
    (fun h q => restrictMSK G K (inter_antitone G A h) q)
    (fun σ q => dMK G (inter G A σ) K q) 0 r

abbrev integralLogTotalD (r : Nat) : IntegralLogTotal G A r →ₗ[R] IntegralLogTotal G A (r + 1) :=
  CechTotal.differential R (integralLogSections G A)
    (fun h q => restrictLS G (inter_antitone G A h) q)
    (fun σ q => dL G (inter G A σ).val q) 0 r

private abbrev includeAmbientDiagonal :=
  CechTotal.mapTotal (fun q σ => regularToLog G (inter G A σ).val q)

abbrev includeAmbientTotal (r : Nat) : AmbientTotal G A r →ₗ[R] IntegralLogTotal G A r :=
  includeAmbientDiagonal G A 0 r

private abbrev includeGenericAmbientDiagonal :=
  CechTotal.mapTotal (fun q σ =>
    regularToLog (genericPair G K) (genericOpen G K (inter G A σ)).val q)

abbrev includeGenericAmbientTotal (r : Nat) : GenericAmbientTotal G A K r →ₗ[K] LTot G A K r :=
  includeGenericAmbientDiagonal G A K 0 r

private def ambientSectionToK (q : Nat) (σ : NonemptySet (Fin A.card)) :
    ambientSections G A q σ →ₛₗ[algebraMap R K] genericAmbientSections G A K q σ where
  toFun := genericM G (inter G A σ) K q
  map_add' := (genericM G (inter G A σ) K q).map_add
  map_smul' := (genericM G (inter G A σ) K q).map_smul

private def logSectionToK (q : Nat) (σ : NonemptySet (Fin A.card)) :
    integralLogSections G A q σ →ₛₗ[algebraMap R K] LSK G K (inter G A σ) q where
  toFun := genericL G (inter G A σ) K q
  map_add' := (genericL G (inter G A σ) K q).map_add
  map_smul' := (genericL G (inter G A σ) K q).map_smul

abbrev genericAmbientTotal (r : Nat) :
    AmbientTotal G A r →ₛₗ[algebraMap R K] GenericAmbientTotal G A K r :=
  CechTotal.mapTotal (ambientSectionToK G A K) 0 r

abbrev genericLogTotal (r : Nat) :
    IntegralLogTotal G A r →ₛₗ[algebraMap R K] LTot G A K r :=
  CechTotal.mapTotal (logSectionToK G A K) 0 r

theorem genericAmbientTotal_d (r : Nat) (x : AmbientTotal G A r) :
    genericAmbientTotal G A K (r + 1) (ambientTotalD G A r x) =
      genericAmbientTotalD G A K r (genericAmbientTotal G A K r x) :=
  CechTotal.mapTotal_differential (ambientSectionToK G A K)
    (fun h q x => genericM_restrict G _ K _ (inter_antitone G A h) q x)
    (fun σ q x => genericM_d G (inter G A σ) K q x) 0 r x

theorem genericLogTotal_d (r : Nat) (x : IntegralLogTotal G A r) :
    genericLogTotal G A K (r + 1) (integralLogTotalD G A r x) =
      T_L G A K r (genericLogTotal G A K r x) :=
  CechTotal.mapTotal_differential (logSectionToK G A K)
    (fun h q x => genericL_restrict G _ K _ (inter_antitone G A h) q x)
    (fun σ q x => genericL_d G (inter G A σ) K q x) 0 r x

omit [IsDomain R] in
private theorem regularToLog_d (U : G.X.affineOpens) (q : Nat) (x : MS G U.val q) :
    regularToLog G U.val (q + 1) (dM G U.val q x) =
      dL G U.val q (regularToLog G U.val q x) := by
  apply adaptedSections_ext G (L G (q + 1))
  intro c hc
  have hM := dM_restrict_open G hc q x
  have hL := dL_restrict_open G hc q (regularToLog G U.val q x)
  change restrictMS G hc (q + 1) (dM G U.val q x) =
    dM G c.U.val q (restrictMS G hc q x) at hM
  change restrictLS G hc (q + 1) (dL G U.val q (regularToLog G U.val q x)) =
    dL G c.U.val q (restrictLS G hc q (regularToLog G U.val q x)) at hL
  change restrictLS G hc (q + 1) _ = restrictLS G hc (q + 1) _
  rw [regularToLog_restrict, hM, hL, regularToLog_restrict]
  exact regularToLog_d_on_chart G c.U c.chart q (restrictMS G hc q x)

omit [IsDomain R] in
theorem includeAmbientTotal_d (r : Nat) (x : AmbientTotal G A r) :
    includeAmbientTotal G A (r + 1) (ambientTotalD G A r x) =
      integralLogTotalD G A r (includeAmbientTotal G A r x) :=
  CechTotal.mapTotal_differential (fun q σ => regularToLog G (inter G A σ).val q)
    (fun h q x => (regularToLog_restrict G (inter_antitone G A h) q x).symm)
    (fun σ q x => regularToLog_d G (inter G A σ) q x) 0 r x

theorem includeGenericAmbientTotal_d (r : Nat) (x : GenericAmbientTotal G A K r) :
    includeGenericAmbientTotal G A K (r + 1) (genericAmbientTotalD G A K r x) =
      T_L G A K r (includeGenericAmbientTotal G A K r x) :=
  CechTotal.mapTotal_differential
    (fun q σ => regularToLog (genericPair G K) (genericOpen G K (inter G A σ)).val q)
    (fun h q x => (regularToLog_restrict (genericPair G K)
      (genericOpen_mono G K (inter_antitone G A h)) q x).symm)
    (fun σ q x => regularToLog_d (genericPair G K) (genericOpen G K (inter G A σ)) q x) 0 r x

private theorem genericLogDiagonal_includeAmbient (a r : Nat)
    (x : CechTotal.Total (ambientSections G A) a r) :
    CechTotal.mapTotal (logSectionToK G A K) a r (includeAmbientDiagonal G A a r x) =
      includeGenericAmbientDiagonal G A K a r
        (CechTotal.mapTotal (ambientSectionToK G A K) a r x) := by
  induction r generalizing a with
  | zero =>
      funext I
      exact genericL_regularToLog G K (inter G A I.val) 0 (x I)
  | succ r ih =>
      apply Prod.ext
      · funext I
        exact genericL_regularToLog G K (inter G A I.val) (r + 1) (x.1 I)
      · exact ih (a + 1) x.2

theorem genericLogTotal_includeAmbient (r : Nat) (x : AmbientTotal G A r) :
    genericLogTotal G A K r (includeAmbientTotal G A r x) =
      includeGenericAmbientTotal G A K r (genericAmbientTotal G A K r x) :=
  genericLogDiagonal_includeAmbient G A K 0 r x

section GenericResidue

variable (U : G.X.affineOpens)

private abbrev regularToLogK (q : Nat) :=
  regularToLog (genericPair G K) (genericOpen G K U).val q

private theorem regularToLogK_baseChange (q : Nat) :
    (regularToLogK G K U q).comp (baseChangeM G U K q) =
      (baseChangeL G U K q).comp ((regularToLog G U.val q).baseChange K) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
      simp only [LinearMap.comp_apply, baseChangeM_tmul, baseChangeL_tmul,
        LinearMap.baseChange_tmul, SMul.smul_eq_hSMul, map_smul, genericL_regularToLog]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem residueK_baseChange (q : Nat) :
    (resK G U K q).comp (baseChangeL G U K (q + 1)) =
      (baseChangeN G U K q).comp ((res G U.val q).baseChange K) := by
  exact LinearMap.ext fun x => (baseChange_residue G U K q x).symm

private theorem regularToLogK_injective_on_chart (C : AdaptedChartOn G U) (q : Nat) :
    Function.Injective (regularToLogK G K U q) := by
  let : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  apply Function.Injective.of_comp_right _ (baseChangeM_bijective G U K q).2
  change Function.Injective ((regularToLogK G K U q).comp (baseChangeM G U K q))
  rw [regularToLogK_baseChange]
  exact (baseChangeL_bijective G U K q).1.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (regularToLog G U.val q)
      (regularToLog_injective_on_chart G U C q))

private theorem regularToLogK_surjective_zero_on_chart (C : AdaptedChartOn G U) :
    Function.Surjective (regularToLogK G K U 0) := by
  apply Function.Surjective.of_comp (g := baseChangeM G U K 0)
  change Function.Surjective ((regularToLogK G K U 0).comp (baseChangeM G U K 0))
  rw [regularToLogK_baseChange]
  exact (baseChangeL_bijective G U K 0).2.comp
    (LinearMap.lTensor_surjective K (regularToLog_surjective_zero_on_chart G U C))

private theorem residueK_exact_on_chart (C : AdaptedChartOn G U) (q : Nat) :
    Function.Exact (regularToLogK G K U (q + 1)) (resK G U K q) := by
  let : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  intro x
  obtain ⟨y, rfl⟩ := (baseChangeL_bijective G U K (q + 1)).2 x
  have hres := LinearMap.congr_fun (residueK_baseChange G K U q) y
  change resK G U K q (baseChangeL G U K (q + 1) y) =
    baseChangeN G U K q ((res G U.val q).baseChange K y) at hres
  rw [hres, ← map_zero (baseChangeN G U K q),
    (baseChangeN_bijective G U K q).1.eq_iff]
  have hex := Module.Flat.lTensor_exact K (residue_exact_of_chart G U C q)
  change Function.Exact ((regularToLog G U.val (q + 1)).baseChange K)
    ((res G U.val q).baseChange K) at hex
  have hreg (w : TensorProduct R K (MS G U.val (q + 1))) :
      regularToLogK G K U (q + 1) (baseChangeM G U K (q + 1) w) =
        baseChangeL G U K (q + 1) ((regularToLog G U.val (q + 1)).baseChange K w) :=
    LinearMap.congr_fun (regularToLogK_baseChange G K U (q + 1)) w
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := (hex y).mp hy
    exact ⟨baseChangeM G U K (q + 1) w,
      (hreg w).trans (congrArg (baseChangeL G U K (q + 1)) hw)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := (baseChangeM_bijective G U K (q + 1)).2 w
    exact (hex y).mpr ⟨z, (baseChangeL_bijective G U K (q + 1)).1 ((hreg z).symm.trans hw)⟩

end GenericResidue

section DiagonalResidue

variable {V : Type*} [CommRing V] {ι : Type*}
  {F N M : Nat → NonemptySet ι → Type*}
  [∀ q σ, AddCommGroup (F q σ)] [∀ q σ, Module V (F q σ)]
  [∀ q σ, AddCommGroup (N q σ)] [∀ q σ, Module V (N q σ)]
  [∀ q σ, AddCommGroup (M q σ)] [∀ q σ, Module V (M q σ)]
  (residue : ∀ q σ, F (q + 1) σ →ₗ[V] N q σ)
  (incl : ∀ q σ, M q σ →ₗ[V] F q σ)

private abbrev signedResidueHead (a q : Nat) :
    CechTotal.Cochain F a (q + 1) →ₗ[V] CechTotal.Cochain N a q :=
  (-1 : V) ^ a • CechTotal.mapCochain (F := fun _ σ => F (q + 1) σ) (F' := fun _ σ => N q σ)
    (fun _ σ => residue q σ) a 0

private def totalResidue (a q : Nat) :
    CechTotal.Total F a (q + 1) →ₗ[V] CechTotal.Total N a q :=
  match q with
  | 0 => (signedResidueHead residue a 0).comp (LinearMap.fst V _ _)
  | q + 1 =>
      ((signedResidueHead residue a (q + 1)).comp (LinearMap.fst V _ _)).prod
        ((totalResidue (a + 1) q).comp (LinearMap.snd V _ _))

private theorem signedResidueHead_exact
    (hex : ∀ q σ, Function.Exact (incl (q + 1) σ) (residue q σ)) (a q : Nat) :
    Function.Exact (CechTotal.mapCochain incl a (q + 1)) (signedResidueHead residue a q) := by
  classical
  intro x
  constructor
  · intro hx
    have hs := ((isUnit_one.neg : IsUnit (-1 : V)).pow a).smul_eq_zero.mp hx
    choose y hy using fun I : Index ι a =>
      (hex q I.val (x I)).mp (congrFun hs I)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    have hz : (fun I : Index ι a => residue q I.val (incl (q + 1) I.val (y I))) = 0 :=
      funext fun I => (hex q I.val _).mpr ⟨y I, rfl⟩
    change ((-1 : V)^a) • (fun I => residue q I.val (incl (q + 1) I.val (y I))) = 0
    rw [hz, smul_zero]

private theorem totalResidue_exact
    (hzero : ∀ σ, Function.Surjective (incl 0 σ))
    (hex : ∀ q σ, Function.Exact (incl (q + 1) σ) (residue q σ)) (a q : Nat) :
    Function.Exact (CechTotal.mapTotal incl a (q + 1)) (totalResidue residue a q) := by
  have hhead := signedResidueHead_exact residue incl hex
  induction q generalizing a with
  | zero =>
      intro x
      change signedResidueHead residue a 0 x.1 = 0 ↔
        ∃ y : CechTotal.Total M a 1, CechTotal.mapTotal incl a 1 y = x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (hhead a 0 x.1).mp hx
        obtain ⟨w, hw⟩ := (Function.Surjective.piMap (fun I : Index ι (a + 1) =>
          hzero I.val)) x.2
        exact ⟨(y, w), Prod.ext hy hw⟩
      · rintro ⟨y, hy⟩
        exact (hhead a 0 x.1).mpr ⟨y.1, congrArg Prod.fst hy⟩
  | succ q ih =>
      intro x
      change (signedResidueHead residue a (q + 1) x.1, totalResidue residue (a + 1) q x.2) =
          ((0, 0) : CechTotal.Total N a (q + 1)) ↔
        ∃ y : CechTotal.Total M a (q + 2), CechTotal.mapTotal incl a (q + 2) y = x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (hhead a (q + 1) x.1).mp (congrArg Prod.fst hx)
        obtain ⟨w, hw⟩ := (ih (a + 1) x.2).mp (congrArg Prod.snd hx)
        exact ⟨(y, w), Prod.ext hy hw⟩
      · rintro ⟨y, hy⟩
        exact Prod.ext ((hhead a (q + 1) x.1).mpr ⟨y.1, congrArg Prod.fst hy⟩)
          ((ih (a + 1) x.2).mpr ⟨y.2, congrArg Prod.snd hy⟩)

private theorem signedResidueHead_surjective
    (hs : ∀ q σ, Function.Surjective (residue q σ)) (a q : Nat) :
    Function.Surjective (signedResidueHead residue a q) := by
  intro z
  have h := Function.Surjective.piMap (fun I : Index ι a => hs q I.val)
  obtain ⟨x, hx⟩ := h (((-1 : V)^a) • z)
  refine ⟨x, ?_⟩
  change ((-1 : V)^a) • Pi.map (fun I : Index ι a => residue q I.val) x = z
  rw [hx, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem totalResidue_surjective
    (hs : ∀ q σ, Function.Surjective (residue q σ)) (a q : Nat) :
    Function.Surjective (totalResidue residue a q) := by
  induction q generalizing a with
  | zero =>
      intro z
      obtain ⟨x, hx⟩ := signedResidueHead_surjective residue hs a 0 z
      exact ⟨(x, 0), hx⟩
  | succ q ih =>
      intro z
      obtain ⟨x, hx⟩ := signedResidueHead_surjective residue hs a (q + 1) z.1
      obtain ⟨y, hy⟩ := ih (a + 1) z.2
      exact ⟨(x, y), Prod.ext hx hy⟩

end DiagonalResidue

private abbrev integralResidue :=
  totalResidue (F := integralLogSections G A) (N := fun q σ => NS G (inter G A σ).val q)
    (fun q σ => res G (inter G A σ).val q)

private theorem totalResidueK_eq_signed (a q : Nat) (x : logTotalFrom G A K a (q + 1)) :
    totalResidue (F := fun j σ => LSK G K (inter G A σ) j)
      (N := fun j σ => NSK G K (inter G A σ) j)
      (fun j σ => resK G (inter G A σ) K j) a q x =
      signedResidueDiagonal G A K a q x := by
  induction q generalizing a with
  | zero => rfl
  | succ q ih =>
      exact Prod.ext rfl (ih (a + 1) x.2)

private theorem genericDivisorDiagonal_integralResidue
    (a q : Nat) (x : CechTotal.Total (integralLogSections G A) a (q + 1)) :
    genericDivisorDiagonal G A K a q (integralResidue G A a q x) =
      signedResidueDiagonal G A K a q
        (CechTotal.mapTotal (logSectionToK G A K) a (q + 1) x) := by
  induction q generalizing a with
  | zero =>
      rw [genericDivisorDiagonal_zero G A K a (integralResidue G A a 0 x),
        signedResidueDiagonal_zero G A K a (CechTotal.mapTotal (logSectionToK G A K) a 1 x)]
      funext I
      change genericN G (inter G A I.val) K 0 ((-1 : R)^a •
          res G (inter G A I.val).val 0 (x.1 I)) =
        ((-1 : K)^a) • resK G (inter G A I.val) K 0 (genericL G (inter G A I.val) K 1 (x.1 I))
      rw [← geometricPullbackNSemilinear_apply, map_smulₛₗ, map_pow, map_neg, map_one,
        geometricPullbackNSemilinear_apply, generic_residue]
  | succ q ih =>
      rw [genericDivisorDiagonal_succ G A K a q (integralResidue G A a (q + 1) x),
        signedResidueDiagonal_succ G A K a q
          (CechTotal.mapTotal (logSectionToK G A K) a (q + 2) x)]
      apply Prod.ext
      · funext I
        change genericN G (inter G A I.val) K (q + 1) ((-1 : R)^a •
            res G (inter G A I.val).val (q + 1) (x.1 I)) =
          ((-1 : K)^a) • resK G (inter G A I.val) K (q + 1)
            (genericL G (inter G A I.val) K (q + 2) (x.1 I))
        rw [← geometricPullbackNSemilinear_apply, map_smulₛₗ, map_pow, map_neg, map_one,
          geometricPullbackNSemilinear_apply, generic_residue]
      · exact ih (a + 1) x.2

omit [IsDomain R] in
private theorem ambientTotalD_comp (r : Nat) :
    (ambientTotalD G A (r + 1)).comp (ambientTotalD G A r) = 0 :=
  CechTotal.differential_comp R (ambientSections G A) _ _
    (fun h k q => restrictMS_comp G (inter_antitone G A h) (inter_antitone G A k) q)
    (fun h q x => (dM_restrict_open G (inter_antitone G A h) q x).symm)
    (fun σ q x => dM_sq G (inter G A σ).val q x) 0 r

private theorem genericAmbientTotalD_comp (r : Nat) :
    (genericAmbientTotalD G A K (r + 1)).comp (genericAmbientTotalD G A K r) = 0 :=
  CechTotal.differential_comp K (genericAmbientSections G A K) _ _
    (fun h k q => restrictMS_comp (genericPair G K)
      (genericOpen_mono G K (inter_antitone G A h))
      (genericOpen_mono G K (inter_antitone G A k)) q)
    (fun h q x => (dMK_restrict G _ K _ (inter_antitone G A h) q x).symm)
    (fun σ q x => dMK_d G (inter G A σ) K q x) 0 r

private def ambientShortComplex (r : Nat) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (ambientTotalD G A r) (ambientTotalD G A (r + 1))
    (ambientTotalD_comp G A r)

private def genericAmbientShortComplex (r : Nat) : ShortComplex (ModuleCat R) :=
  (ShortComplex.moduleCatMk (genericAmbientTotalD G A K r)
    (genericAmbientTotalD G A K (r + 1)) (genericAmbientTotalD_comp G A K r)).map
    (ModuleCat.restrictScalars (algebraMap R K))

private def ambientShortComplexToK (r : Nat) :
    ambientShortComplex G A r ⟶ genericAmbientShortComplex G A K r where
  τ₁ := ModuleCat.semilinearMapAddEquiv (algebraMap R K) _ _ (genericAmbientTotal G A K r)
  τ₂ := ModuleCat.semilinearMapAddEquiv (algebraMap R K) _ _ (genericAmbientTotal G A K (r + 1))
  τ₃ := ModuleCat.semilinearMapAddEquiv (algebraMap R K) _ _ (genericAmbientTotal G A K (r + 2))
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x => (genericAmbientTotal_d G A K r x).symm)
  comm₂₃ := ModuleCat.hom_ext
    (LinearMap.ext fun x => (genericAmbientTotal_d G A K (r + 1) x).symm)

/-- Pullback on ambient cohomology in degree `r + 1`, represented by cycles modulo boundaries. -/
def ambientTotalCohomologyToK (r : Nat) :=
  Hypersurface.AmbientCechHodge.shortComplexHomologyQuotientMap (ambientShortComplexToK G A K r)

private theorem ambient_boundary_descent (r : Nat)
    (hinj : Function.Injective (ambientTotalCohomologyToK G A K r))
    (x : AmbientTotal G A (r + 1)) (hx : ambientTotalD G A (r + 1) x = 0)
    (y : GenericAmbientTotal G A K r)
    (hy : genericAmbientTotal G A K (r + 1) x = genericAmbientTotalD G A K r y) :
    x ∈ LinearMap.range (ambientTotalD G A r) := by
  let X : (ambientShortComplex G A r).g.hom.ker := ⟨x, hx⟩
  have hzero : ambientTotalCohomologyToK G A K r (Submodule.Quotient.mk X) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨y, Subtype.ext hy.symm⟩
  have hX : Submodule.Quotient.mk X = 0 :=
    hinj (hzero.trans (map_zero (ambientTotalCohomologyToK G A K r)).symm)
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hX
  exact ⟨w, congrArg Subtype.val hw⟩

section Adapted

variable (B : FiniteAdaptedAtlas G)

local notation "U" => B.toFiniteAffineCover

private def chartOnIntersection (σ : NonemptySet (Fin B.card)) :
    AdaptedChartOn G (inter G U σ) :=
  Classical.choice (inter_good G B σ)

omit [IsDomain R] in
private theorem integralResidue_exact (r : Nat) :
    Function.Exact (includeAmbientTotal G U (r + 1)) (integralResidue G U 0 r) :=
  totalResidue_exact _ _
    (fun σ => regularToLog_surjective_zero_on_chart G _ (chartOnIntersection G B σ))
    (fun q σ => residue_exact_of_chart G _ (chartOnIntersection G B σ) q) 0 r

private theorem signedResidue_exact (r : Nat) :
    Function.Exact (includeGenericAmbientTotal G U K (r + 1)) (S G U K r) := by
  intro x
  change signedResidueDiagonal G U K 0 r x = 0 ↔ _
  rw [← totalResidueK_eq_signed G U K 0 r x]
  exact totalResidue_exact _ _
    (fun σ => regularToLogK_surjective_zero_on_chart G K _ (chartOnIntersection G B σ))
    (fun q σ => residueK_exact_on_chart G K _ (chartOnIntersection G B σ) q) 0 r x

private theorem includeGenericAmbientTotal_injective (r : Nat) :
    Function.Injective (includeGenericAmbientTotal G U K r) :=
  CechTotal.mapTotal_injective _
    (fun q σ => regularToLogK_injective_on_chart G K _ (chartOnIntersection G B σ) q) 0 r

omit [IsDomain R] in
private theorem integralResidue_surjective (r : Nat) :
    Function.Surjective (integralResidue G U 0 r) :=
  totalResidue_surjective _
    (fun q σ => residue_surjective_of_chart G _ (chartOnIntersection G B σ) q) 0 r

private theorem genericAmbientTotal_injective (r : Nat) :
    Function.Injective (genericAmbientTotal G U K r) := by
  apply CechTotal.mapTotal_injective
  intro q σ a b hab
  let W := inter G U σ
  let C := chartOnIntersection G B σ
  let : Module.Flat R (MS G W.val q) :=
    let := (localChart G W C).localM_flat q
    Module.Flat.of_linearEquiv (chartMEquiv G W C q).symm
  let : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr (IsFractionRing.injective R K)
  apply Module.Flat.tensorProduct_mk_injective R (MS G W.val q) K
  apply (baseChangeM_bijective G W K q).1
  change baseChangeM G W K q (TensorProduct.tmul R (1 : K) a) =
    baseChangeM G W K q (TensorProduct.tmul R (1 : K) b)
  change genericM G W K q a = genericM G W K q b at hab
  simpa only [baseChangeM_tmul, SMul.smul_eq_hSMul, one_smul] using hab

private theorem descent_of_generic_ambient_boundary (r : Nat)
    (hinj : Function.Injective (ambientTotalCohomologyToK G U K r))
    (x : AmbientTotal G U (r + 1)) (y : GenericAmbientTotal G U K r)
    (hy : genericLogTotal G U K (r + 1) (includeAmbientTotal G U (r + 1) x) =
      T_L G U K r (includeGenericAmbientTotal G U K r y)) :
    x ∈ LinearMap.range (ambientTotalD G U r) := by
  have hy' : genericAmbientTotal G U K (r + 1) x = genericAmbientTotalD G U K r y :=
    includeGenericAmbientTotal_injective G K B (r + 1)
      ((genericLogTotal_includeAmbient G U K (r + 1) x).symm.trans
        (hy.trans (includeGenericAmbientTotal_d G U K r y).symm))
  have hx : ambientTotalD G U (r + 1) x = 0 := by
    apply genericAmbientTotal_injective G K B (r + 2)
    rw [genericAmbientTotal_d, hy', map_zero]
    exact LinearMap.congr_fun (genericAmbientTotalD_comp G U K r) y
  exact ambient_boundary_descent G U K r hinj x hx y hy'

private theorem differential_mem_ambient [CharZero K] (r : Nat)
    (l : IntegralLogTotal G U (r + 1)) (rho : LTot G U K (r + 1))
    (hrho : T_L G U K (r + 1) rho = 0)
    (hres : S G U K r (genericLogTotal G U K (r + 1) l) = S G U K r rho) :
    integralLogTotalD G U (r + 1) l ∈ LinearMap.range (includeAmbientTotal G U (r + 2)) := by
  apply (integralResidue_exact G B (r + 1) _).mp
  apply divisorTotalGeneric_injective G U K (r + 1)
  change genericDivisorDiagonal G U K 0 (r + 1)
      (integralResidue G U 0 (r + 1) (integralLogTotalD G U (r + 1) l)) =
    genericDivisorTotal G U K (r + 1) 0
  rw [genericDivisorDiagonal_integralResidue, map_zero]
  change S G U K (r + 1)
      (genericLogTotal G U K (r + 2) (integralLogTotalD G U (r + 1) l)) = 0
  rw [genericLogTotal_d]
  apply neg_injective
  rw [← signedResidue_totalD, hres, signedResidue_totalD, hrho, map_zero]

/-- A closed generic logarithmic cochain with integral scaled residue has a closed integral
logarithmic lift up to a closed generic ambient cochain, provided ambient cohomology injects. -/
theorem geometric_closed_integral_lift [CharZero K] (r : Nat)
    (hinj : Function.Injective (ambientTotalCohomologyToK G U K (r + 1)))
    (rho : LTot G U K (r + 1)) (hrho : T_L G U K (r + 1) rho = 0)
    (c : K) (z : DTot G U r) (hz : genericDivisorTotal G U K r z = c • S G U K r rho) :
    ∃ l : IntegralLogTotal G U (r + 1), integralLogTotalD G U (r + 1) l = 0 ∧
      ∃ gamma : GenericAmbientTotal G U K (r + 1),
        genericAmbientTotalD G U K (r + 1) gamma = 0 ∧
        includeGenericAmbientTotal G U K (r + 1) gamma =
          genericLogTotal G U K (r + 1) l - c • rho := by
  obtain ⟨l₀, hl₀⟩ := integralResidue_surjective G B r z
  let scaled : LTot G U K (r + 1) := c • rho
  have hclosed : T_L G U K (r + 1) scaled = 0 := by
    rw [show scaled = c • rho from rfl, map_smul, hrho, smul_zero]
  have hres : S G U K r (genericLogTotal G U K (r + 1) l₀) = S G U K r scaled := by
    calc
      _ = genericDivisorTotal G U K r z := by
        rw [← hl₀]
        exact (genericDivisorDiagonal_integralResidue G U K 0 r l₀).symm
      _ = S G U K r scaled := hz.trans (map_smul (S G U K r) c rho).symm
  let ambient := LinearMap.range
    ((includeGenericAmbientTotal G U K (r + 1)).toAddMonoidHom.toIntLinearMap)
  have hres' : genericLogTotal G U K (r + 1) l₀ - scaled ∈ ambient := by
    apply (signedResidue_exact G K B r _).mp
    rw [map_sub, hres, sub_self]
  obtain ⟨l, hl, gamma, hgamma⟩ := exists_closed_lift_of_ambient_descent
    ((includeAmbientTotal G U (r + 1)).toAddMonoidHom.toIntLinearMap)
    ((includeAmbientTotal G U (r + 2)).toAddMonoidHom.toIntLinearMap)
    ((ambientTotalD G U (r + 1)).toAddMonoidHom.toIntLinearMap)
    ((integralLogTotalD G U (r + 1)).toAddMonoidHom.toIntLinearMap)
    ((genericLogTotal G U K (r + 1)).toAddMonoidHom.toIntLinearMap)
    ((genericLogTotal G U K (r + 2)).toAddMonoidHom.toIntLinearMap)
    ((T_L G U K (r + 1)).toAddMonoidHom.toIntLinearMap) ambient
    (fun x => (includeAmbientTotal_d G U (r + 1) x).symm)
    (fun x => (genericLogTotal_d G U K (r + 1) x).symm)
    (fun x => ⟨genericAmbientTotal G U K (r + 1) x,
      (genericLogTotal_includeAmbient G U K (r + 1) x).symm⟩)
    (by
      rintro x ⟨⟨y, w, hw⟩, hy⟩
      change includeGenericAmbientTotal G U K (r + 1) w = y at hw
      exact descent_of_generic_ambient_boundary G K B (r + 1) hinj x w (by rw [hw]; exact hy.symm))
    l₀ scaled hclosed hres' (differential_mem_ambient G K B r l₀ scaled hclosed hres)
  change includeGenericAmbientTotal G U K (r + 1) gamma =
    genericLogTotal G U K (r + 1) l - scaled at hgamma
  change integralLogTotalD G U (r + 1) l = 0 at hl
  refine ⟨l, hl, gamma, ?_, hgamma⟩
  apply includeGenericAmbientTotal_injective G K B (r + 2)
  rw [includeGenericAmbientTotal_d, hgamma, map_sub, ← genericLogTotal_d, hl, hclosed,
    map_zero, sub_zero, map_zero]

end Adapted

end Projective.CommonResidue.GeometricSNC
