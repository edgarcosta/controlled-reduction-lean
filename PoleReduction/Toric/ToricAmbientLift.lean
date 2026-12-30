import PoleReduction.DifferentialForms.CommonResidue.ClosedIntegralLift
import PoleReduction.Toric.ToricFormRows
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Ambient cohomology and closed integral lifts on toric covers

For a face-nondegenerate Laurent polynomial, Cech row exactness identifies regular
ambient cohomology with invariant logarithmic forms. In top degree, a closed logarithmic
form over a fraction field with integral residue admits a closed integral lift modulo regular forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped BigOperators TensorProduct

namespace Projective.CommonResidue.CechTotal
open FiniteOrderedCech
universe u v w z
variable {ι : Type v} [LinearOrder ι]
  (R : Type u) [CommRing R]
  (M : ℕ → NonemptySet ι → Type w)
  [∀ q I, AddCommGroup (M q I)] [∀ q I, Module R (M q I)]
  (B : ∀ q I, Submodule R (M q I))
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → ∀ q, M q I →ₗ[R] M q J)
  (d : ∀ I q, M q I →ₗ[R] M (q + 1) I)
  (hcomp : ∀ {I J L : NonemptySet ι} (h : I.val ⊆ J.val)
    (h' : J.val ⊆ L.val) q, (res h' q).comp (res h q) = res (h.trans h') q)
  (hcomm : ∀ {I J : NonemptySet ι} (h : I.val ⊆ J.val) q (x : M q I),
    d J q (res h q x) = res h (q + 1) (d I q x))
  (hdd : ∀ I q (x : M q I), d I (q + 1) (d I q x) = 0)

include hcomp hcomm hdd in
private theorem ambient_of_rows
    (hdB : ∀ I q (x : M q I), x ∈ B q I → d I q x ∈ B (q + 1) I)
    (hrows : ∀ a q (x : Cochain M (a + 1) q),
      (∀ I, x I ∈ B q I.val) → delta R M res (a + 1) q x = 0 →
      ∃ y : Cochain M a q, (∀ I, y I ∈ B q I.val) ∧ delta R M res a q y = x)
    (G : ℕ → Type z) (inv : ∀ q, G q → Cochain M 0 q)
    (hinj : ∀ q, Function.Injective (inv q))
    (hglobal : ∀ q (eta : Cochain M 0 q), (∀ I, eta I ∈ B q I.val) →
      delta R M res 0 q eta = 0 → ∃ v, eta = inv q v)
    (hdinv : ∀ q v, derivative R M d 0 q (inv q v) = 0)
    (q : ℕ) (x : Total M 0 q) (hx : Bounded R M B 0 q x)
    (hclosed : differential R M res d 0 q x = 0) :
    ∃! v : G q, ∃ beta : Primitive M 0 q,
      PrimitiveBounded R M B 0 q beta ∧
      x = head R M 0 q (inv q v) + primitiveDifferential R M res d 0 q beta := by
  have helim := bounded_elimination R M B res d hcomp hcomm hdd hdB hrows
  obtain ⟨eta, beta, hetaB, heta, hbeta, heq⟩ :=
    helim 0 q x hx (congrArg Prod.snd hclosed)
  obtain ⟨v, hv⟩ := hglobal q eta hetaB heta
  rw [hv] at heq
  refine ⟨v, ⟨beta, hbeta, heq⟩, ?_⟩
  intro w hw
  obtain ⟨gamma, hgamma, hgammaeq⟩ := hw
  cases q with
  | zero =>
    apply hinj 0
    have heq' : x = inv 0 v := by
      change x = inv 0 v + (0 : Cochain M 0 0) at heq
      simpa only [add_zero] using heq
    have heqw : x = inv 0 w := by
      change x = inv 0 w + (0 : Cochain M 0 0) at hgammaeq
      simpa only [add_zero] using hgammaeq
    exact heqw.symm.trans heq'
  | succ q =>
    change Total M 0 q at beta gamma
    let tau : Total M 0 q := beta - gamma
    have htauB : Bounded R M B 0 q tau := by
      have hsub : ∀ a q (y z : Total M a q),
          Bounded R M B a q y → Bounded R M B a q z → Bounded R M B a q (y - z) := by
        intro a q
        induction q generalizing a with
        | zero => exact fun y z hy hz I => (B 0 I.val).sub_mem (hy I) (hz I)
        | succ q ih => exact fun y z hy hz =>
          ⟨fun I => (B (q + 1) I.val).sub_mem (hy.1 I) (hz.1 I),
            ih (a + 1) _ _ hy.2 hz.2⟩
      exact hsub 0 q beta gamma hbeta hgamma
    have htau : differential R M res d 0 q tau =
        head R M 0 (q + 1) (inv (q + 1) w - inv (q + 1) v) := by
      change differential R M res d 0 q (beta - gamma) = _
      rw [map_sub, map_sub]
      apply sub_eq_sub_iff_add_eq_add.mpr
      have hh := heq.symm.trans hgammaeq
      simpa only [primitiveDifferential, add_comm] using hh
    obtain ⟨eta', nu, heta'B, heta', hnu, heqtau⟩ := helim 0 q tau htauB
      (by rw [htau, head_succ])
    obtain ⟨u, hu⟩ := hglobal q eta' heta'B heta'
    have hd : differential R M res d 0 q tau =
        differential R M res d 0 q (head R M 0 q eta') := by
      rw [heqtau, map_add, differential_primitive R M res d hcomp hcomm hdd, add_zero]
    have hvw : inv (q + 1) w - inv (q + 1) v = 0 := by
      have hh := congrArg Prod.fst (htau.symm.trans hd)
      simpa only [head_succ, differential_head, pow_zero, one_smul, hu, hdinv q u] using hh
    exact hinj (q + 1) (sub_eq_zero.mp hvw)

end Projective.CommonResidue.CechTotal

namespace Projective

private theorem ambient_basis_constant_sum
    {R A M S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] [Finite S]
    (b : Module.Basis S A M) (v : S →₀ R) :
    b.repr.symm (Finsupp.mapRange (algebraMap R A) (map_zero _) v) =
      v.sum (fun s a => a • b s) := by
  classical
  let := Fintype.ofFinite S
  rw [← b.sum_repr (b.repr.symm _), LinearEquiv.apply_symm_apply]
  simp only [Finsupp.mapRange_apply, algebraMap_smul]
  exact (Finsupp.sum_fintype v (fun s a => a • b s) (fun s => zero_smul R (b s))).symm

end Projective

namespace Projective
private theorem ambient_exact_transport
    {R : Type*} [CommRing R]
    {M N P M' N' P' : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
    [Module R M] [Module R N] [Module R P]
    [Module R M'] [Module R N'] [Module R P']
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (f' : M' →ₗ[R] N') (g' : N' →ₗ[R] P')
    (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N') (eP : P ≃ₗ[R] P')
    (hf : ∀ x, eN (f x) = f' (eM x)) (hg : ∀ y, eP (g y) = g' (eN y))
    (hexact : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  obtain ⟨y, rfl⟩ := eN.surjective y'
  rw [← hg, ← eP.map_zero, eP.injective.eq_iff, hexact y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨eM x, (hf x).symm⟩
  · rintro ⟨x', he⟩
    obtain ⟨x, rfl⟩ := eM.surjective x'
    exact ⟨x, eN.injective ((hf x).trans he)⟩

end Projective

namespace Projective.CommonResidue.CechTotal
open FiniteOrderedCech
universe u v w
variable {ι : Type v} [LinearOrder ι]
  (R : Type u) [CommRing R]
  (M : ℕ → NonemptySet ι → Type w)
  [∀ q I, AddCommGroup (M q I)] [∀ q I, Module R (M q I)]
  (B : ∀ q I, Submodule R (M q I))
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → ∀ q, M q I →ₗ[R] M q J)
  (hres : ∀ {I J : NonemptySet ι} (h : I.val ⊆ J.val) q x,
    x ∈ B q I → res h q x ∈ B q J)

private def boundRes {I J : NonemptySet ι} (h : I.val ⊆ J.val) (q : ℕ) :
    B q I →ₗ[R] B q J := (res h q).restrict (hres h q)

private def boundDelta (a q : ℕ) :
    ((I : Index ι a) → B q I.val) →ₗ[R] ((I : Index ι (a + 1)) → B q I.val) :=
  FiniteOrderedCech.delta R (fun I => B q I) (fun h => boundRes R M B res hres h q) a

private def boundForget (a q : ℕ) (x : (I : Index ι a) → B q I.val) : Cochain M a q :=
  fun I => (x I).val

private theorem boundDelta_coe (a q : ℕ) (x : (I : Index ι a) → B q I.val) :
    boundForget R M B (a + 1) q (boundDelta R M B res hres a q x) =
      delta R M res a q (boundForget R M B a q x) := by
  funext I
  simp only [boundForget, boundDelta, FiniteOrderedCech.delta_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rfl

private theorem boundRows_exact
    (hrows : ∀ a q (x : Cochain M (a + 1) q),
      (∀ I, x I ∈ B q I.val) → delta R M res (a + 1) q x = 0 →
      ∃ y : Cochain M a q, (∀ I, y I ∈ B q I.val) ∧ delta R M res a q y = x)
    (hcomp : ∀ {I J L : NonemptySet ι} (h : I.val ⊆ J.val)
      (h' : J.val ⊆ L.val) q, (res h' q).comp (res h q) = res (h.trans h') q)
    (a q : ℕ) :
    Function.Exact (boundDelta R M B res hres a q) (boundDelta R M B res hres (a + 1) q) := by
  intro x
  constructor
  · intro hx
    have hc : delta R M res (a + 1) q (boundForget R M B (a + 1) q x) = 0 :=
      (boundDelta_coe R M B res hres (a + 1) q x).symm.trans
        (congrArg (boundForget R M B (a + 2) q) hx)
    obtain ⟨y, hy, he⟩ := hrows a q (boundForget R M B (a + 1) q x)
      (fun I => (x I).property) hc
    let yy : (I : Index ι a) → B q I.val := fun I => ⟨y I, hy I⟩
    refine ⟨yy, ?_⟩
    funext I
    exact Subtype.ext (congrFun ((boundDelta_coe R M B res hres a q yy).trans he) I)
  · rintro ⟨y, rfl⟩
    have hc := delta_sq R M res hcomp a q (boundForget R M B a q y)
    have he := boundDelta_coe R M B res hres (a + 1) q (boundDelta R M B res hres a q y)
    have he' := congrArg (delta R M res (a + 1) q) (boundDelta_coe R M B res hres a q y)
    funext I
    exact Subtype.ext (congrFun (he.trans (he'.trans hc)) I)
end Projective.CommonResidue.CechTotal

namespace Projective
private theorem ambient_baseChange_kernel_lift
    {R K M N : Type*} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (z : K ⊗[R] M) (h : f.baseChange K z = 0) :
    ∃ t : K ⊗[R] f.ker, f.ker.subtype.baseChange K t = z := by
  have hz : z ∈ f.ker.baseChange K := (CommonResidue.LogScalarExtension.ker_baseChange R K f) ▸ h
  exact hz

private theorem ambient_baseChange_factor
    {R K L M N : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (h : L →ₗ[R] N) (he : g.comp f = h)
    (t : K ⊗[R] L) : g.baseChange K (f.baseChange K t) = h.baseChange K t :=
  (LinearMap.congr_fun (LinearMap.baseChange_comp (A := K) f g) t).symm.trans
    (congrArg (fun k : L →ₗ[R] N => k.baseChange K t) he)

end Projective

namespace Projective
private theorem ambient_baseChange_kernel_comp
    {R K M N P : Type*} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (g : M →ₗ[R] N) (e : N ≃ₗ[R] P) (t : K ⊗[R] M)
    (h : (e.toLinearMap.comp g).baseChange K t = 0) : g.baseChange K t = 0 := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := K) e.toLinearMap e.injective
  apply hinj
  change e.toLinearMap.baseChange K (g.baseChange K t) = e.toLinearMap.baseChange K 0
  rw [map_zero]
  exact (LinearMap.congr_fun (LinearMap.baseChange_comp (A := K) g e.toLinearMap) t).symm.trans h


end Projective

namespace Projective.CommonResidue.LogChartData
universe u
variable {R : Type u} [CommRing R] (D : LogChartData R)

set_option maxHeartbeats 450000 in
-- The residue kernel calculation unfolds the logarithmic quotient and its regular range.
private theorem ambient_resL_zero (q : ℕ) (x : L R D.P D.A D.y D.t (q + 1)) :
    resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q x = 0 ↔
      x.val ∈ LinearMap.range (reg R D.P D.A D.y (q + 1)) := by
  let e := residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q
  constructor
  · intro h
    have hc : logClass R D.P D.A D.y D.t q x = 0 :=
      e.injective (h.trans (e.map_zero).symm)
    have hv := congrArg Subtype.val hc
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  · intro hx
    have hc : logClass R D.P D.A D.y D.t q x = 0 := by
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    change e (logClass R D.P D.A D.y D.t q x) = 0
    rw [hc, map_zero]

set_option maxHeartbeats 450000 in
-- Lifting a residue through the quotient unfolds the logarithmic class map.
private theorem ambient_resL_surjective (q : ℕ) :
    Function.Surjective (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q) := by
  intro z
  let e := residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q
  let c := e.symm z
  have hc : c.val ∈ (L R D.P D.A D.y D.t (q + 1)).map (classOf R D.P D.A D.y (q + 1)) := by
    rw [classOf_L]
    exact c.property
  obtain ⟨w, hw, he⟩ := hc
  refine ⟨⟨w, hw⟩, ?_⟩
  change e (logClass R D.P D.A D.y D.t q ⟨w, hw⟩) = z
  rw [show logClass R D.P D.A D.y D.t q ⟨w, hw⟩ = c from Subtype.ext he]
  exact e.apply_symm_apply z

variable (K : Type u) [Field K] [Algebra R K] [Module.Flat R K]

private theorem ambient_classK_ker (q : ℕ) :
    (classK R K D.P D.A D.y q).ker =
      ((LinearMap.range (reg R D.P D.A D.y q)).restrictScalars R).baseChange K := by
  rw [classK, LogScalarExtension.ker_baseChange]
  congr 1
  ext x
  exact Submodule.Quotient.mk_eq_zero _

private theorem ambient_resK_zero (q : ℕ) (x : D.LK K (q + 1))
    (hx : D.resK K q x = 0) :
    x.val ∈ ((LinearMap.range (reg R D.P D.A D.y (q + 1))).restrictScalars R).baseChange K := by
  let Lr := (L R D.P D.A D.y D.t (q + 1)).restrictScalars R
  let e := residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q
  let t := (Submodule.toBaseChange.toLinearEquiv K Lr).symm x
  have hres : (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).baseChange K t = 0 := hx
  have hlog : (logClass R D.P D.A D.y D.t q).baseChange K t = 0 := by
    exact Projective.ambient_baseChange_kernel_comp
      (logClass R D.P D.A D.y D.t q) e t hres
  let incl := ((LinearMap.range (logGenerator R D.P D.A D.y D.t q)).subtype).restrictScalars R
  have he : (classK R K D.P D.A D.y (q + 1)).comp (Lr.subtype.baseChange K) =
      (incl.baseChange K).comp ((logClass R D.P D.A D.y D.t q).baseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a w
    rfl
  have ht : (Lr.subtype.baseChange K) t = x.val :=
    congrArg Subtype.val ((Submodule.toBaseChange.toLinearEquiv K Lr).apply_symm_apply x)
  have hval : classK R K D.P D.A D.y (q + 1) x.val = 0 :=
    (congrArg (classK R K D.P D.A D.y (q + 1)) ht).symm.trans
      ((LinearMap.congr_fun he t).trans
        ((congrArg (incl.baseChange K) hlog).trans (map_zero _)))
  exact (D.ambient_classK_ker K (q + 1)) ▸ hval

end Projective.CommonResidue.LogChartData

namespace Projective.CommonResidue.CechTotal
open FiniteOrderedCech
universe u v w
variable {ι : Type v} [LinearOrder ι]
  (R : Type u) [CommRing R]
  (M : ℕ → NonemptySet ι → Type w)
  [∀ q I, AddCommGroup (M q I)] [∀ q I, Module R (M q I)]
  (B : ∀ q I, Submodule R (M q I))

private theorem ambient_bounded_zero (a q : ℕ) : Bounded R M B a q 0 := by
  induction q generalizing a with
  | zero => exact fun I => (B 0 I.val).zero_mem
  | succ q ih => exact ⟨fun I => (B (q + 1) I.val).zero_mem, ih (a + 1)⟩

private theorem ambient_bounded_add (a q : ℕ) (x y : Total M a q)
    (hx : Bounded R M B a q x) (hy : Bounded R M B a q y) :
    Bounded R M B a q (x + y) := by
  induction q generalizing a with
  | zero => exact fun I => (B 0 I.val).add_mem (hx I) (hy I)
  | succ q ih => exact ⟨fun I => (B (q + 1) I.val).add_mem (hx.1 I) (hy.1 I),
      ih (a + 1) x.2 y.2 hx.2 hy.2⟩

private def ambient_boundedSubmodule (a q : ℕ) : Submodule R (Total M a q) where
  carrier := {x | Bounded R M B a q x}
  zero_mem' := ambient_bounded_zero R M B a q
  add_mem' := fun hx hy => ambient_bounded_add R M B a q _ _ hx hy
  smul_mem' := by
    intro c x hx
    induction q generalizing a with
    | zero => exact fun I => (B 0 I.val).smul_mem c (hx I)
    | succ q ih => exact ⟨fun I => (B (q + 1) I.val).smul_mem c (hx.1 I),
        ih (a + 1) hx.2⟩

private theorem ambient_bounded_mono (B' : ∀ q I, Submodule R (M q I))
    (hB : ∀ q I, B q I ≤ B' q I) (a q : ℕ) (x : Total M a q)
    (hx : Bounded R M B a q x) : Bounded R M B' a q x := by
  induction q generalizing a with
  | zero => exact fun I => hB 0 I.val (hx I)
  | succ q ih => exact ⟨fun I => hB (q + 1) I.val (hx.1 I), ih (a + 1) x.2 hx.2⟩

private theorem ambient_bounded_head (a q : ℕ) (x : Cochain M a q)
    (hx : ∀ I, x I ∈ B q I.val) : Bounded R M B a q (head R M a q x) := by
  cases q with
  | zero => exact hx
  | succ q => exact ⟨hx, ambient_bounded_zero R M B (a + 1) q⟩

variable
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → ∀ q, M q I →ₗ[R] M q J)
  (d : ∀ I q, M q I →ₗ[R] M (q + 1) I)
  (hres : ∀ {I J : NonemptySet ι} (h : I.val ⊆ J.val) q x,
    x ∈ B q I → res h q x ∈ B q J)
  (hd : ∀ I q x, x ∈ B q I → d I q x ∈ B (q + 1) I)

include hres in
private theorem ambient_bounded_delta (a q : ℕ) (x : Cochain M a q)
    (hx : ∀ I, x I ∈ B q I.val) :
    ∀ I, delta R M res a q x I ∈ B q I.val := by
  intro I
  apply Submodule.sum_mem
  intro i _
  exact (B q I.val).smul_mem _ (hres (I.face_subset i) q _ (hx (I.face i)))

include hres hd in
private theorem ambient_bounded_differential (a q : ℕ) (x : Total M a q)
    (hx : Bounded R M B a q x) : Bounded R M B a (q + 1) (differential R M res d a q x) := by
  induction q generalizing a with
  | zero => exact ⟨fun I => (B 1 I.val).smul_mem _ (hd I.val 0 _ (hx I)),
      ambient_bounded_delta R M B res hres a 0 x hx⟩
  | succ q ih => exact ⟨fun I => (B (q + 2) I.val).smul_mem _ (hd I.val (q + 1) _ (hx.1 I)),
      ambient_bounded_add R M B (a + 1) (q + 1) _ _
        (ambient_bounded_head R M B (a + 1) (q + 1) _
          (ambient_bounded_delta R M B res hres a (q + 1) x.1 hx.1))
        (ih (a + 1) x.2 hx.2)⟩
end Projective.CommonResidue.CechTotal

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

local instance effectiveIntAddCommGroup (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectiveInt q V) :=
      inferInstanceAs (AddCommGroup ((F.effectiveData V).IntForms q))

local instance effectiveIntModule (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectiveInt q V) := inferInstanceAs (Module R ((F.effectiveData V).IntForms q))

abbrev EffectiveTotal := CechTotal.Total F.effectiveInt
abbrev effectiveDifferential := CechTotal.differential R F.effectiveInt F.effectiveRes F.effectiveD
abbrev effectiveBounded (b : ℕ → ℕ) :=
  CechTotal.Bounded R F.effectiveInt (fun q V => F.effectivePole (b q) q V)
abbrev effectiveLogarithmic := CechTotal.Bounded R F.effectiveInt F.effectiveLog

def effectiveInvariant (q : ℕ) (v : Set.powersetCard σ q →₀ R) :
    CechTotal.Cochain F.effectiveInt 0 q :=
  fun I => (F.effectiveDivide 0 q I.val
    ((F.effectiveFrame I.val q).repr.symm
      (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) v))).val

variable (K : Type u) [Field K] [Algebra R K] [Module.Flat R K]

def effectiveCover : AdaptedCover.{u, u, u} R K F.EffectivePiece where
  Int V q := F.effectiveInt q V
  pole V q m := F.effectivePole m q V
  Gen V q := (F.toricAdaptedCover K).Gen (F.effectiveInter V) q
  toGen V q := (F.toricAdaptedCover K).toGen (F.effectiveInter V) q
  d V q := (F.toricAdaptedCover K).d (F.effectiveInter V) q
  log V q := (F.toricAdaptedCover K).log (F.effectiveInter V) q
  Div V q := (F.toricAdaptedCover K).Div (F.effectiveInter V) q
  DivK V q := (F.toricAdaptedCover K).DivK (F.effectiveInter V) q
  divToK V q := (F.toricAdaptedCover K).divToK (F.effectiveInter V) q
  dDiv V q := (F.toricAdaptedCover K).dDiv (F.effectiveInter V) q
  dDivK V q := (F.toricAdaptedCover K).dDivK (F.effectiveInter V) q
  res V q := (F.toricAdaptedCover K).res (F.effectiveInter V) q
  restrictInt h q := F.effectiveRes h q
  restrictGen h q := (F.toricAdaptedCover K).restrictGen (Finset.image_subset_image h) q
  restrictDiv h q := (F.toricAdaptedCover K).restrictDiv (Finset.image_subset_image h) q
  restrictDivK h q := (F.toricAdaptedCover K).restrictDivK (Finset.image_subset_image h) q
  missesDivisor V := (F.toricAdaptedCover K).missesDivisor (F.effectiveInter V)

def effectiveToGeneric (a q : ℕ) : F.EffectiveTotal a q → (F.effectiveCover K).GenTotal a q :=
  match q with
  | 0 => fun x I => (F.effectiveCover K).toGen I.val 0 (x I)
  | q + 1 => fun x =>
      (fun I => (F.effectiveCover K).toGen I.val (q + 1) (x.1 I),
        effectiveToGeneric (a + 1) q x.2)

def effectiveGenericPole (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Submodule K ((F.effectiveCover K).Gen V q) :=
  Submodule.span K ((F.effectiveCover K).toGen V q '' (↑(F.effectivePole m q V) : Set
    (F.effectiveInt q V)))

abbrev effectiveGenericBounded (b : ℕ → ℕ) :=
  CechTotal.Bounded K (fun q V => (F.effectiveCover K).Gen V q)
    (fun q V => F.effectiveGenericPole K (b q) q V)

def effectiveGenericInvariant (q : ℕ) (v : Set.powersetCard σ q →₀ K) :
    (F.effectiveCover K).GenCochain 0 q :=
  fun I => v.sum fun s a => a • (F.effectiveCover K).toGen I.val q
    (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val

theorem effectiveCover_isAdapted (hK : Function.Injective (algebraMap R K)) :
    (F.effectiveCover K).IsAdapted := by
  let hC := F.toricAdaptedCover_isAdapted K hK
  exact {
    restrictGen_comp := fun h h' q => hC.restrictGen_comp
      (Finset.image_subset_image h) (Finset.image_subset_image h') q
    restrictDiv_comp := fun h h' q => hC.restrictDiv_comp
      (Finset.image_subset_image h) (Finset.image_subset_image h') q
    restrictDivK_comp := fun h h' q => hC.restrictDivK_comp
      (Finset.image_subset_image h) (Finset.image_subset_image h') q
    toGen_restrict := fun h q x => hC.toGen_restrict (Finset.image_subset_image h) q x
    restrict_pole := fun h q m x hx => hC.restrict_pole (Finset.image_subset_image h) q m x hx
    d_restrict := fun h q x => hC.d_restrict (Finset.image_subset_image h) q x
    d_d := fun V q x => hC.d_d (F.effectiveInter V) q x
    restrict_log := fun h q x hx => hC.restrict_log (Finset.image_subset_image h) q x hx
    d_log := fun V q x hx => hC.d_log (F.effectiveInter V) q x hx
    res_restrict := fun h q x => hC.res_restrict (Finset.image_subset_image h) q x
    res_d := fun V q x => hC.res_d (F.effectiveInter V) q x
    res_d_zero := fun V x => hC.res_d_zero (F.effectiveInter V) x
    divToK_injective := fun V q => hC.divToK_injective (F.effectiveInter V) q
    divToK_restrict := fun h q x => hC.divToK_restrict (Finset.image_subset_image h) q x
    divToK_d := fun V q x => hC.divToK_d (F.effectiveInter V) q x
    dDivK_restrict := fun h q x => hC.dDivK_restrict (Finset.image_subset_image h) q x
    log_of_missesDivisor := fun V hV q x => hC.log_of_missesDivisor (F.effectiveInter V) hV q x
    res_of_missesDivisor := fun V hV q x => hC.res_of_missesDivisor (F.effectiveInter V) hV q x }


def effectiveLogChartModel (V : NonemptySet F.EffectivePiece) :
    LogChartModel (F.effectiveCover K) V :=
  LogChartModel.ofData (F.effectiveData V) (fun _ => LinearEquiv.refl R _)
    (fun _ => LinearEquiv.refl K _) (fun _ => LinearEquiv.refl R _)
    (fun _ => LinearEquiv.refl K _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private def effectiveGenericMap (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    F.effectiveInt q V →ₛₗ[algebraMap R K] (F.effectiveCover K).Gen V q :=
  (F.effectiveCover K).toGen V q

local instance effectiveGenAddCommGroup (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    AddCommGroup ((F.effectiveCover K).Gen V q) := (F.effectiveCover K).genAddCommGroup V q

local instance effectiveGenModule (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    Module K ((F.effectiveCover K).Gen V q) := (F.effectiveCover K).genModule V q

private def effectiveCochainToGeneric (a q : ℕ) :
    CechTotal.Cochain F.effectiveInt a q →ₛₗ[algebraMap R K]
      (F.effectiveCover K).GenCochain a q where
  toFun x I := F.effectiveGenericMap K I.val q (x I)
  map_add' _ _ := by ext I; exact map_add _ _ _
  map_smul' r x := by
    funext I
    exact (F.effectiveGenericMap K I.val q).map_smulₛₗ r (x I)

theorem effectiveToGeneric_zero (a q : ℕ) :
    F.effectiveToGeneric K a q 0 = 0 := by
  induction q generalizing a with
  | zero => funext I; exact map_zero _
  | succ q ih => exact Prod.ext (by funext I; exact map_zero _) (ih (a + 1))

theorem effectiveToGeneric_add (a q : ℕ) (x y : F.EffectiveTotal a q) :
    F.effectiveToGeneric K a q (x + y) =
      F.effectiveToGeneric K a q x + F.effectiveToGeneric K a q y := by
  induction q generalizing a with
  | zero => funext I; exact map_add _ _ _
  | succ q ih => exact Prod.ext (by funext I; exact map_add _ _ _) (ih (a + 1) _ _)

private theorem effectiveCochainToGeneric_d (a q : ℕ) (x : CechTotal.Cochain F.effectiveInt a q) :
    F.effectiveCochainToGeneric K a (q + 1)
        (CechTotal.derivative R F.effectiveInt F.effectiveD a q x) =
      (F.effectiveCover K).genDerivative a q (F.effectiveCochainToGeneric K a q x) := by
  funext I
  rfl

private theorem effectiveCochainToGeneric_delta (a q : ℕ)
    (x : CechTotal.Cochain F.effectiveInt a q) :
    F.effectiveCochainToGeneric K (a + 1) q
        (CechTotal.delta R F.effectiveInt F.effectiveRes a q x) =
      (F.effectiveCover K).genDelta a q (F.effectiveCochainToGeneric K a q x) := by
  funext I
  change F.effectiveGenericMap K I.val q (∑ i : I.val.val, _) = ∑ i : I.val.val, _
  rw [map_sum (F.effectiveGenericMap K I.val q)]
  simp only [LinearMap.map_smulₛₗ]
  apply Finset.sum_congr rfl
  intro i _
  rw [show F.effectiveGenericMap K I.val q
      (F.effectiveRes (I.face_subset i) q (x (I.face i))) =
    (F.effectiveCover K).restrictGen (I.face_subset i) q
      (F.effectiveGenericMap K (I.face i).val q (x (I.face i))) from
    ((F.restriction (Finset.image_subset_image (I.face_subset i))).genMap_toK K q _).symm]
  congr 1
  simp [FiniteOrderedCech.sign]

theorem effectiveToGeneric_head (a q : ℕ) (x : CechTotal.Cochain F.effectiveInt a q) :
    F.effectiveToGeneric K a q (CechTotal.head R F.effectiveInt a q x) =
      (F.effectiveCover K).genHead a q (fun I => (F.effectiveCover K).toGen I.val q (x I)) := by
  cases q with
  | zero => rfl
  | succ q =>
    exact Prod.ext rfl (F.effectiveToGeneric_zero K (a + 1) q)

set_option maxHeartbeats 500000 in
-- The componentwise equality compares the tensor-extended Cech differentials.
theorem effectiveToGeneric_differential (a q : ℕ) (x : F.EffectiveTotal a q) :
    F.effectiveToGeneric K a (q + 1) (F.effectiveDifferential a q x) =
      (F.effectiveCover K).genDifferential a q (F.effectiveToGeneric K a q x) := by
  induction q generalizing a with
  | zero =>
    change
      (F.effectiveCochainToGeneric K a 1
          ((-1 : R)^a • CechTotal.derivative R F.effectiveInt F.effectiveD a 0 x),
        F.effectiveCochainToGeneric K (a + 1) 0
          (CechTotal.delta R F.effectiveInt F.effectiveRes a 0 x)) =
      ((-1 : K)^a • (F.effectiveCover K).genDerivative a 0
        (F.effectiveCochainToGeneric K a 0 x),
        (F.effectiveCover K).genDelta a 0 (F.effectiveCochainToGeneric K a 0 x))
    apply Prod.ext
    · rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one]
      exact congrArg (fun z => (-1 : K)^a • z) (F.effectiveCochainToGeneric_d K a 0 x)
    · exact F.effectiveCochainToGeneric_delta K a 0 x
  | succ q ih =>
    change
      (F.effectiveCochainToGeneric K a (q + 2)
          ((-1 : R)^a • CechTotal.derivative R F.effectiveInt F.effectiveD a (q + 1) x.1),
        F.effectiveToGeneric K (a + 1) (q + 1)
          (CechTotal.head R F.effectiveInt (a + 1) (q + 1)
              (CechTotal.delta R F.effectiveInt F.effectiveRes a (q + 1) x.1) +
            F.effectiveDifferential (a + 1) q x.2)) =
      ((-1 : K)^a • (F.effectiveCover K).genDerivative a (q + 1)
        (F.effectiveCochainToGeneric K a (q + 1) x.1),
        (F.effectiveCover K).genHead (a + 1) (q + 1)
          ((F.effectiveCover K).genDelta a (q + 1) (F.effectiveCochainToGeneric K a (q + 1) x.1)) +
          (F.effectiveCover K).genDifferential (a + 1) q (F.effectiveToGeneric K (a + 1) q x.2))
    apply Prod.ext
    · rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one]
      exact congrArg (fun z => (-1 : K)^a • z) (F.effectiveCochainToGeneric_d K a (q + 1) x.1)
    · exact (F.effectiveToGeneric_add K (a + 1) (q + 1) _ _).trans
        (congrArg₂ (fun y z : (F.effectiveCover K).GenTotal (a + 1) (q + 1) => y + z)
          ((F.effectiveToGeneric_head K (a + 1) (q + 1) _).trans
            (congrArg ((F.effectiveCover K).genHead (a + 1) (q + 1))
              (F.effectiveCochainToGeneric_delta K a (q + 1) x.1)))
          (ih (a + 1) x.2))

private theorem effectiveD_regular (V : NonemptySet F.EffectivePiece) (q : ℕ)
    (x : F.effectiveInt q V) (hx : x ∈ F.effectivePole 0 q V) :
    F.effectiveD V q x ∈ F.effectivePole 0 (q + 1) V := by
  let D := F.effectiveData V
  have hp (q : ℕ) : F.effectivePole 0 q V =
      (LinearMap.range (reg R D.P D.A D.y q)).restrictScalars R := by
    simp only [effectivePole, pole, divide, pow_zero, one_smul]
    rfl
  rw [hp] at hx ⊢
  exact dE_mem_regular R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA q x hx

private theorem supported_zero_constant (z : AddMonoidAlgebra R (σ → ℤ))
    (hz : Toric.SupportedIn (Toric.newtonPolytope f) 0 z) :
    z = AddMonoidAlgebra.single 0 (z.coeff 0) := by
  classical
  have hs (w : σ → ℤ) (hw : w ∈ z.coeff.support) : w = 0 := by
    obtain ⟨v, hv, he⟩ := hz w hw
    have he' : Toric.exponentPoint w = 0 := by simpa using he.symm
    funext i
    have hi := congrFun he' i
    change (w i : ℝ) = 0 at hi
    exact_mod_cast hi
  apply AddMonoidAlgebra.coeff_injective
  ext w
  by_cases hw : w = 0
  · subst w; simp
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hw]
    exact Finsupp.notMem_support_iff.mp (fun h => hw (hs w h))

set_option maxHeartbeats 350000 in
-- The coefficient rewrite reduces the exterior basis and its fraction-field map.
private theorem effectiveInvariant_coeff (q : ℕ) (v : Set.powersetCard σ q →₀ R)
    (I : Index F.EffectivePiece 0) (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv 0 q I.val
      (F.effectiveDivide 0 q I.val ((F.effectiveFrame I.val q).repr.symm
        (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) v)))) s).val =
      algebraMap R (RationalFunctions (R := R) (σ := σ)) (v s) := by
  rw [effectivePoleEquiv_divide]
  simp only [Int.natCast_zero, zero_mul]
  change algebraMap (AddMonoidAlgebra R (σ → ℤ)) _ (AddMonoidAlgebra.single 0 1) * _ = _
  rw [show (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra R (σ → ℤ)) = 1 from rfl,
    map_one, one_mul, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  exact (F.chartToFraction _ _ _).commutes (v s)

private theorem coefficientToFraction_injective :
    Function.Injective (algebraMap R (RationalFunctions (R := R) (σ := σ))) := by
  intro a b h
  have hi : algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (algebraMap R (AddMonoidAlgebra R (σ → ℤ)) a) =
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (algebraMap R (AddMonoidAlgebra R (σ → ℤ)) b) := by
    simpa only [← IsScalarTower.algebraMap_apply] using h
  have hi' := IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ)) hi
  simpa using congrArg (fun z : AddMonoidAlgebra R (σ → ℤ) => z.coeff 0) hi'

private theorem effectiveInvariant_injective [Nonempty F.EffectivePiece] (q : ℕ) :
    Function.Injective (F.effectiveInvariant q) := by
  intro v w h
  let I := Index.singleton (Classical.choice (inferInstance : Nonempty F.EffectivePiece))
  have hv := congrFun h I
  ext s
  let vv : F.effectivePole 0 q I.val := F.effectiveDivide 0 q I.val
    ((F.effectiveFrame I.val q).repr.symm
      (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) v))
  let ww : F.effectivePole 0 q I.val := F.effectiveDivide 0 q I.val
    ((F.effectiveFrame I.val q).repr.symm
      (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) w))
  have he := congrArg (fun x : F.effectivePole 0 q I.val =>
    ((F.effectivePoleEquiv 0 q I.val x) s).val)
    (show vv = ww from Subtype.ext hv)
  dsimp only [vv, ww] at he
  exact coefficientToFraction_injective
    ((F.effectiveInvariant_coeff q v I s).symm.trans
      (he.trans (F.effectiveInvariant_coeff q w I s)))

variable [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

private theorem effectiveInvariant_d (q : ℕ) (v : Set.powersetCard σ q →₀ R) :
    CechTotal.derivative R F.effectiveInt F.effectiveD 0 q (F.effectiveInvariant q v) = 0 := by
  classical
  funext I
  let D := F.effectiveData I.val
  let b := F.effectiveFrame I.val q
  have he : b.repr.symm (Finsupp.mapRange (algebraMap R D.P) (map_zero _) v) =
      v.sum (fun s a => a • b s) := by
    exact Projective.ambient_basis_constant_sum b v
  change F.effectiveD I.val q
    (divide R D.P D.A D.y D.t q 0
      (b.repr.symm (Finsupp.mapRange (algebraMap R D.P) (map_zero _) v))) = 0
  rw [he]
  simp only [divide, pow_zero, one_smul]
  change dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q
    (reg R D.P D.A D.y q (v.sum (fun s a => a • b s))) = 0
  change logExteriorDerivative R D.A _ D.g D.eA D.hyA q
    (logFormMap R D.P D.y D.A q (v.sum (fun s a => a • b s))) = 0
  erw [← logFormMap_exteriorDerivative R D.P D.y D.f D.e D.hy D.A D.g D.eA D.hyA]
  have hd : dP R D.P D.y D.f D.e D.hy q (v.sum (fun s a => a • b s)) = 0 := by
    rw [Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul]
    change v s • logExteriorDerivative R _ _ _ _ _ q (b s) = 0
    rw [show logExteriorDerivative R D.P D.y D.f D.e D.hy q (b s) = 0 from
      by unfold b effectiveFrame D; exact character_exterior_closed _ _ _ _ q s, smul_zero]
  rw [hd, map_zero]

private theorem effective_regular_global (hf : FaceNondegenerate f) (q : ℕ)
    (x : CechTotal.Cochain F.effectiveInt 0 q)
    (hx : ∀ I, x I ∈ F.effectivePole 0 q I.val)
    (hclosed : CechTotal.delta R F.effectiveInt F.effectiveRes 0 q x = 0) :
    ∃ v : Set.powersetCard σ q →₀ R, x = F.effectiveInvariant q v := by
  classical
  obtain ⟨z, hz, _⟩ := F.effective_form_global_sections hf 0 q x hx hclosed
  let v : Set.powersetCard σ q →₀ R :=
    Finsupp.mapRange (fun p : AddMonoidAlgebra R (σ → ℤ) => p.coeff 0) (by simp) z
  refine ⟨v, ?_⟩
  funext I
  change (⟨x I, hx I⟩ : F.effectivePole 0 q I.val).val =
    (F.effectiveDivide 0 q I.val ((F.effectiveFrame I.val q).repr.symm
      (Finsupp.mapRange (algebraMap R (F.effectiveData I.val).P) (map_zero _) v))).val
  congr 1
  apply (F.effectivePoleEquiv 0 q I.val).injective
  apply Finsupp.ext
  intro s
  apply Subtype.ext
  have he : z s = algebraMap R (AddMonoidAlgebra R (σ → ℤ)) (v s) :=
    supported_zero_constant (z s) (hz.1 s)
  have ha : algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ))
      (z s) = algebraMap R (RationalFunctions (R := R) (σ := σ)) (v s) := by
    simpa only [← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (AddMonoidAlgebra R (σ → ℤ))
        (RationalFunctions (R := R) (σ := σ))) he
  exact (hz.2 I s).trans (ha.trans (F.effectiveInvariant_coeff q v I s).symm)

theorem effective_ambient_cohomology (hf : FaceNondegenerate f) (q : ℕ)
    (x : F.EffectiveTotal 0 q) (hx : F.effectiveBounded (fun _ => 0) 0 q x)
    (hclosed : F.effectiveDifferential 0 q x = 0) :
    ∃! v : Set.powersetCard σ q →₀ R,
      ∃ beta : CechTotal.Primitive F.effectiveInt 0 q,
        CechTotal.PrimitiveBounded R F.effectiveInt (fun q V => F.effectivePole 0 q V) 0 q beta ∧
        x = CechTotal.head R F.effectiveInt 0 q (F.effectiveInvariant q v) +
          CechTotal.primitiveDifferential R F.effectiveInt F.effectiveRes F.effectiveD 0 q
            beta := by
  exact CechTotal.ambient_of_rows R F.effectiveInt (fun q V => F.effectivePole 0 q V)
    F.effectiveRes F.effectiveD
    (fun {_ _ _} h h' q => F.effectiveRes_comp h h' q)
    (fun {_ _} h q x => F.effectiveD_res h q x) F.effectiveD_sq
    F.effectiveD_regular (fun a q x hx hc => F.effective_form_rows_exact hf 0 a q x hx hc)
    (fun q => Set.powersetCard σ q →₀ R) F.effectiveInvariant F.effectiveInvariant_injective
    (fun q eta heta hc => F.effective_regular_global hf q eta heta hc) F.effectiveInvariant_d
    q x hx hclosed


attribute [local instance] effectiveIntAddCommGroup effectiveIntModule

local instance regularAdd (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectivePole 0 q V) := Submodule.addCommGroup _

local instance regularModule (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectivePole 0 q V) := Submodule.module _

local instance genericRegularAdd (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectiveGenericPole K 0 q V) := Submodule.addCommGroup _

local instance genericRegularModule (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module K (F.effectiveGenericPole K 0 q V) := Submodule.module _

local instance regularCochainAdd (a q : ℕ) :
    AddCommGroup ((I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val) :=
  @Pi.addCommGroup _ _ (fun _ => Submodule.addCommGroup _)

local instance regularCochainModule (a q : ℕ) :
    Module R ((I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val) :=
  Pi.module _ _ _

local instance genericRegularRModule (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectiveGenericPole K 0 q V) :=
  Module.compHom _ (algebraMap R K)

local instance genericRegularTower (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    IsScalarTower R K (F.effectiveGenericPole K 0 q V) := IsScalarTower.of_compHom R K _

private def effectiveRegularForget (a q : ℕ)
    (x : (I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val) :
    CechTotal.Cochain F.effectiveInt a q := fun I => (x I).val

private def effectiveGenericRegularForget (a q : ℕ)
    (x : (I : Index F.EffectivePiece a) → F.effectiveGenericPole K 0 q I.val) :
    (F.effectiveCover K).GenCochain a q := fun I => (x I).val

private theorem effectiveGenericPole_baseChange (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    F.effectiveGenericPole K m q V = (F.effectivePole m q V).baseChange K := by
  erw [Submodule.baseChange_eq_span]
  rfl

private def effectiveRegularRes {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (q : ℕ) : F.effectivePole 0 q V →ₗ[R] F.effectivePole 0 q W :=
  (F.effectiveRes h q).restrict (by
    intro x hx
    exact (F.restriction (Finset.image_subset_image h)).intMap_mem_pole q 0 x hx)

private def effectiveRegularDelta (a q : ℕ) :
    ((I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val) →ₗ[R]
      ((I : Index F.EffectivePiece (a + 1)) → F.effectivePole 0 q I.val) :=
  FiniteOrderedCech.delta R (fun V => F.effectivePole 0 q V)
    (fun h => F.effectiveRegularRes h q) a

private theorem effectiveRegularDelta_coe (a q : ℕ)
    (x : (I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val) :
    (fun I => (F.effectiveRegularDelta a q x I).val) =
      CechTotal.delta R F.effectiveInt F.effectiveRes a q (fun I => (x I).val) := by
  funext I
  simp only [effectiveRegularDelta, FiniteOrderedCech.delta_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rfl

private theorem effectiveGenericRes_pole {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ)
    (x : (F.effectiveCover K).Gen V q) (hx : x ∈ F.effectiveGenericPole K m q V) :
    (F.effectiveCover K).restrictGen h q x ∈ F.effectiveGenericPole K m q W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have he := (F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)).genMap_toK K q y
    erw [he]
    exact Submodule.subset_span ⟨F.effectiveRes h q y,
      (F.restriction (Finset.image_subset_image h)).intMap_mem_pole q m y hy, rfl⟩
  | zero => exact (F.effectiveGenericPole K m q W).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using
      (F.effectiveGenericPole K m q W).add_mem ihx ihy
  | smul a x hx ih => simpa only [map_smul] using
      (F.effectiveGenericPole K m q W).smul_mem a ih

private def effectiveGenericRegularRes {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (q : ℕ) :
    F.effectiveGenericPole K 0 q V →ₗ[K] F.effectiveGenericPole K 0 q W :=
  ((F.effectiveCover K).restrictGen h q).restrict (F.effectiveGenericRes_pole K h 0 q)

private def effectiveGenericRegularDelta (a q : ℕ) :
    ((I : Index F.EffectivePiece a) → F.effectiveGenericPole K 0 q I.val) →ₗ[K]
      ((I : Index F.EffectivePiece (a + 1)) → F.effectiveGenericPole K 0 q I.val) :=
  FiniteOrderedCech.delta K (fun V => F.effectiveGenericPole K 0 q V)
    (fun h => F.effectiveGenericRegularRes K h q) a

private def effectiveRegularBaseChange (a q : ℕ) :
    (K ⊗[R] ((I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val)) ≃ₗ[K]
      ((I : Index F.EffectivePiece a) → F.effectiveGenericPole K 0 q I.val) :=
  TensorProduct.piRight R K K (fun I : Index F.EffectivePiece a => F.effectivePole 0 q I.val) ≪≫ₗ
    LinearEquiv.piCongrRight (fun I => (Submodule.toBaseChange.toLinearEquiv K
      (F.effectivePole 0 q I.val)) ≪≫ₗ
        LinearEquiv.ofEq _ _ (F.effectiveGenericPole_baseChange K 0 q I.val).symm)

private theorem effectiveRegularBaseChange_tmul (a q : ℕ) (c : K)
    (x : (I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val)
    (I : Index F.EffectivePiece a) :
    (F.effectiveRegularBaseChange K a q (c ⊗ₜ[R] x) I).val =
      c • (F.effectiveCover K).toGen I.val q (x I).val := by
  change c ⊗ₜ[R] (x I).val = c • (1 ⊗ₜ[R] (x I).val)
  erw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]


private theorem effectiveGenericRegularDelta_coe (a q : ℕ)
    (x : (I : Index F.EffectivePiece a) → F.effectiveGenericPole K 0 q I.val) :
    (fun I => (F.effectiveGenericRegularDelta K a q x I).val) =
      (F.effectiveCover K).genDelta a q (fun I => (x I).val) := by
  funext I
  simp only [effectiveGenericRegularDelta, FiniteOrderedCech.delta_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rfl

private theorem effectiveRegularBaseChange_delta (a q : ℕ)
    (x : K ⊗[R] ((I : Index F.EffectivePiece a) → F.effectivePole 0 q I.val)) :
    F.effectiveRegularBaseChange K (a + 1) q
        ((F.effectiveRegularDelta a q).baseChange K x) =
      F.effectiveGenericRegularDelta K a q (F.effectiveRegularBaseChange K a q x) := by
  have he : (F.effectiveRegularBaseChange K (a + 1) q).toLinearMap.comp
      ((F.effectiveRegularDelta a q).baseChange K) =
      (F.effectiveGenericRegularDelta K a q).comp
        (F.effectiveRegularBaseChange K a q).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c xx
    let u := F.effectiveRegularForget a q xx
    have hleft : F.effectiveGenericRegularForget K (a + 1) q
        (F.effectiveRegularBaseChange K (a + 1) q
          ((F.effectiveRegularDelta a q).baseChange K (c ⊗ₜ[R] xx))) =
        c • F.effectiveCochainToGeneric K (a + 1) q
          (CechTotal.delta R F.effectiveInt F.effectiveRes a q u) := by
      funext I
      exact (F.effectiveRegularBaseChange_tmul K (a + 1) q c
        (F.effectiveRegularDelta a q xx) I).trans
          (congrArg (fun z => c • F.effectiveGenericMap K I.val q z)
            (congrFun (F.effectiveRegularDelta_coe a q xx) I))
    have hmap : F.effectiveGenericRegularForget K a q
        (F.effectiveRegularBaseChange K a q (c ⊗ₜ[R] xx)) =
        c • F.effectiveCochainToGeneric K a q u := by
      funext I
      exact F.effectiveRegularBaseChange_tmul K a q c xx I
    have hright := (F.effectiveGenericRegularDelta_coe K a q
      (F.effectiveRegularBaseChange K a q (c ⊗ₜ[R] xx))).trans
      ((congrArg ((F.effectiveCover K).genDelta a q) hmap).trans
        ((((F.effectiveCover K).genDelta a q).map_smul c _).trans
          (congrArg (fun z => c • z) (F.effectiveCochainToGeneric_delta K a q u).symm)))
    funext I
    exact Subtype.ext (congrFun (hleft.trans hright.symm) I)
  exact LinearMap.congr_fun he x


private theorem effectiveRegularRows (hf : FaceNondegenerate f) (a q : ℕ) :
    Function.Exact (F.effectiveRegularDelta a q) (F.effectiveRegularDelta (a + 1) q) := by
  exact CechTotal.boundRows_exact R F.effectiveInt (fun q V => F.effectivePole 0 q V)
    F.effectiveRes
    (fun {_ _} h q x hx => (F.restriction (Finset.image_subset_image h)).intMap_mem_pole q 0 x hx)
    (fun a q x hx hc => F.effective_form_rows_exact hf 0 a q x hx hc)
    (fun {_ _ _} h h' q => F.effectiveRes_comp h h' q) a q

set_option synthInstance.maxHeartbeats 100000 in
-- Constructing the row witness synthesizes additive group structures on the generic cochains.
set_option maxHeartbeats 650000 in
-- Transporting exactness checks the tensor-extended cochain maps and their targets.
private theorem effectiveGenericRows (hf : FaceNondegenerate f) (a q : ℕ)
    (x : (F.effectiveCover K).GenCochain (a + 1) q)
    (hx : ∀ I, x I ∈ F.effectiveGenericPole K 0 q I.val)
    (hc : (F.effectiveCover K).genDelta (a + 1) q x = 0) :
    ∃ y : (F.effectiveCover K).GenCochain a q,
      (∀ I, y I ∈ F.effectiveGenericPole K 0 q I.val) ∧
      (F.effectiveCover K).genDelta a q y = x := by
  have hext : Function.Exact (⇑((F.effectiveRegularDelta a q).baseChange K))
      (⇑((F.effectiveRegularDelta (a + 1) q).baseChange K)) :=
    Module.Flat.lTensor_exact K (F.effectiveRegularRows hf a q)
  have hexg := Projective.ambient_exact_transport _ _
    (F.effectiveGenericRegularDelta K a q) (F.effectiveGenericRegularDelta K (a + 1) q)
    (F.effectiveRegularBaseChange K a q) (F.effectiveRegularBaseChange K (a + 1) q)
    (F.effectiveRegularBaseChange K (a + 2) q)
    (F.effectiveRegularBaseChange_delta K a q) (F.effectiveRegularBaseChange_delta K (a + 1) q) hext
  let xx : (I : Index F.EffectivePiece (a + 1)) → F.effectiveGenericPole K 0 q I.val :=
    fun I => ⟨x I, hx I⟩
  have hxx : F.effectiveGenericRegularDelta K (a + 1) q xx = 0 := by
    funext I
    exact Subtype.ext (congrFun ((F.effectiveGenericRegularDelta_coe K (a + 1) q xx).trans hc) I)
  obtain ⟨y, hy⟩ := (hexg xx).mp hxx
  refine ⟨fun I => (y I).val, fun I => (y I).property, ?_⟩
  exact (F.effectiveGenericRegularDelta_coe K a q y).symm.trans
    (congrArg (F.effectiveGenericRegularForget K (a + 1) q) hy)

private def effectiveRegularInvariant (q : ℕ) :
    (Set.powersetCard σ q →₀ R) →ₗ[R]
      ((I : Index F.EffectivePiece 0) → F.effectivePole 0 q I.val) :=
  Finsupp.linearCombination R (fun s I =>
    F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s))

private theorem effectiveRegularInvariant_coe (q : ℕ) (v : Set.powersetCard σ q →₀ R) :
    (fun I => (F.effectiveRegularInvariant q v I).val) = F.effectiveInvariant q v := by
  funext I
  let b := F.effectiveFrame I.val q
  let T := F.effectiveDivide 0 q I.val
  let family : Set.powersetCard σ q →
      ((I : Index F.EffectivePiece 0) → F.effectivePole 0 q I.val) :=
    fun s I => F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)
  have hp := (LinearMap.proj I :
      ((I : Index F.EffectivePiece 0) → F.effectivePole 0 q I.val) →ₗ[R]
        F.effectivePole 0 q I.val).map_finsupp_linearCombination (g := family) v
  have hm := T.map_finsupp_linearCombination (g := b) v
  have hn := congrArg T (Projective.ambient_basis_constant_sum b v)
  exact congrArg Subtype.val (hp.trans (hm.symm.trans hn.symm))

private theorem effectiveRegularInvariant_injective (q : ℕ) :
    Function.Injective (F.effectiveRegularInvariant q) := by
  intro v w h
  apply F.effectiveInvariant_injective q
  exact (F.effectiveRegularInvariant_coe q v).symm.trans
    ((congrArg (F.effectiveRegularForget 0 q) h).trans (F.effectiveRegularInvariant_coe q w))

private def effectiveCoefficientBaseChange (q : ℕ) :
    (K ⊗[R] (Set.powersetCard σ q →₀ R)) ≃ₗ[K] (Set.powersetCard σ q →₀ K) :=
  (Finsupp.basisSingleOne.baseChange K).repr

private def effectiveGenericRegularInvariant (q : ℕ) :
    (Set.powersetCard σ q →₀ K) →ₗ[K]
      ((I : Index F.EffectivePiece 0) → F.effectiveGenericPole K 0 q I.val) :=
  Finsupp.linearCombination K (fun s I =>
    ⟨(F.effectiveCover K).toGen I.val q
      (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val,
      Submodule.subset_span ⟨_,
        (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).property, rfl⟩⟩)

private theorem effectiveGenericRegularInvariant_coe (q : ℕ) (v : Set.powersetCard σ q →₀ K) :
    (fun I => (F.effectiveGenericRegularInvariant K q v I).val) =
      F.effectiveGenericInvariant K q v := by
  classical
  funext I
  simp only [effectiveGenericRegularInvariant, effectiveGenericInvariant,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Pi.smul_apply]

private theorem effectiveInvariant_baseChange (q : ℕ) :
    (F.effectiveGenericRegularInvariant K q).comp
      (effectiveCoefficientBaseChange (R := R) (σ := σ) K q).toLinearMap =
    (F.effectiveRegularBaseChange K 0 q).toLinearMap.comp
      ((F.effectiveRegularInvariant q).baseChange K) := by
  classical
  apply (Finsupp.basisSingleOne.baseChange K).ext
  intro s
  funext I
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    effectiveCoefficientBaseChange, Module.Basis.repr_self]
  simp only [Module.Basis.baseChange_apply, Finsupp.coe_basisSingleOne,
    effectiveGenericRegularInvariant, effectiveRegularInvariant,
    Finsupp.linearCombination_single, one_smul, LinearMap.baseChange_tmul,
    effectiveRegularBaseChange_tmul]

private theorem effectiveGenericInvariant_injective (q : ℕ) :
    Function.Injective (F.effectiveGenericInvariant K q) := by
  have hinj : Function.Injective ((F.effectiveRegularInvariant q).baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) _
      (F.effectiveRegularInvariant_injective q)
  have hcomp : Function.Injective ((F.effectiveGenericRegularInvariant K q).comp
      (effectiveCoefficientBaseChange (R := R) (σ := σ) K q).toLinearMap) := by
    exact (F.effectiveInvariant_baseChange K q).symm ▸
      (F.effectiveRegularBaseChange K 0 q).injective.comp hinj
  have hi : Function.Injective (F.effectiveGenericRegularInvariant K q) :=
    by
      intro v w h
      obtain ⟨a, rfl⟩ := (effectiveCoefficientBaseChange (R := R) (σ := σ) K q).surjective v
      obtain ⟨b, rfl⟩ := (effectiveCoefficientBaseChange (R := R) (σ := σ) K q).surjective w
      exact congrArg (effectiveCoefficientBaseChange (R := R) (σ := σ) K q) (hcomp h)
  intro v w h
  apply hi
  funext I
  apply Subtype.ext
  exact congrFun ((F.effectiveGenericRegularInvariant_coe K q v).trans
    (h.trans (F.effectiveGenericRegularInvariant_coe K q w).symm)) I

set_option maxHeartbeats 450000 in
-- Applying regular row exactness unfolds the degree-zero Cech cochains.
private theorem effectiveRegularKernel_le (hf : FaceNondegenerate f) (q : ℕ) :
    (F.effectiveRegularDelta 0 q).ker ≤ (F.effectiveRegularInvariant q).range := by
  intro eta heta
  have he : CechTotal.delta R F.effectiveInt F.effectiveRes 0 q
      (fun I => (eta I).val) = 0 :=
    (F.effectiveRegularDelta_coe 0 q eta).symm.trans
      (congrArg (F.effectiveRegularForget 1 q) (show F.effectiveRegularDelta 0 q eta = 0 from heta))
  obtain ⟨v, hv⟩ := F.effective_regular_global hf q
    (fun I => (eta I).val) (fun I => (eta I).property) he
  refine ⟨v, ?_⟩
  funext I
  exact Subtype.ext (congrFun ((F.effectiveRegularInvariant_coe q v).trans hv.symm) I)

private def effectiveRegularCoefficient (hf : FaceNondegenerate f) (q : ℕ) :
    (F.effectiveRegularDelta 0 q).ker →ₗ[R] (Set.powersetCard σ q →₀ R) :=
  (LinearEquiv.ofInjective (F.effectiveRegularInvariant q)
    (F.effectiveRegularInvariant_injective q)).symm.toLinearMap.comp
      (Submodule.inclusion (F.effectiveRegularKernel_le hf q))

private theorem effectiveRegularCoefficient_spec (hf : FaceNondegenerate f) (q : ℕ) :
    (F.effectiveRegularInvariant q).comp (F.effectiveRegularCoefficient hf q) =
      (F.effectiveRegularDelta 0 q).ker.subtype := by
  apply LinearMap.ext
  intro eta
  let e := LinearEquiv.ofInjective (F.effectiveRegularInvariant q)
    (F.effectiveRegularInvariant_injective q)
  exact congrArg Subtype.val (e.apply_symm_apply
    (Submodule.inclusion (F.effectiveRegularKernel_le hf q) eta))

private theorem effectiveGenericKernel_pullback (q : ℕ)
    (x : (F.effectiveCover K).GenCochain 0 q)
    (hx : ∀ I, x I ∈ F.effectiveGenericPole K 0 q I.val)
    (hc : (F.effectiveCover K).genDelta 0 q x = 0) :
    (F.effectiveRegularDelta 0 q).baseChange K
      ((F.effectiveRegularBaseChange K 0 q).symm (fun I => ⟨x I, hx I⟩)) = 0 := by
  let z := (F.effectiveRegularBaseChange K 0 q).symm (fun I => ⟨x I, hx I⟩)
  have he : F.effectiveRegularBaseChange K 0 q z = fun I => ⟨x I, hx I⟩ :=
    (F.effectiveRegularBaseChange K 0 q).apply_symm_apply _
  have hzero : F.effectiveGenericRegularDelta K 0 q (fun I => ⟨x I, hx I⟩) = 0 := by
    funext I
    exact Subtype.ext (congrFun ((F.effectiveGenericRegularDelta_coe K 0 q
      (fun I => ⟨x I, hx I⟩)).trans hc) I)
  apply (F.effectiveRegularBaseChange K 1 q).injective
  exact (F.effectiveRegularBaseChange_delta K 0 q z).trans
    ((congrArg (F.effectiveGenericRegularDelta K 0 q) he).trans
      (hzero.trans (map_zero (F.effectiveRegularBaseChange K 1 q).toLinearMap).symm))

private theorem effectiveGeneric_regular_global (hf : FaceNondegenerate f) (q : ℕ)
    (x : (F.effectiveCover K).GenCochain 0 q)
    (hx : ∀ I, x I ∈ F.effectiveGenericPole K 0 q I.val)
    (hc : (F.effectiveCover K).genDelta 0 q x = 0) :
    ∃ v : Set.powersetCard σ q →₀ K, x = F.effectiveGenericInvariant K q v := by
  let delta := F.effectiveRegularDelta 0 q
  let coeff := F.effectiveRegularCoefficient hf q
  let z := (F.effectiveRegularBaseChange K 0 q).symm (fun I => ⟨x I, hx I⟩)
  have hz : delta.baseChange K z = 0 := F.effectiveGenericKernel_pullback K q x hx hc
  obtain ⟨t, ht⟩ := Projective.ambient_baseChange_kernel_lift delta z hz
  let v := effectiveCoefficientBaseChange (R := R) (σ := σ) K q (coeff.baseChange K t)
  refine ⟨v, ?_⟩
  have hmap : (F.effectiveRegularInvariant q).baseChange K (coeff.baseChange K t) =
      delta.ker.subtype.baseChange K t :=
    Projective.ambient_baseChange_factor coeff (F.effectiveRegularInvariant q) delta.ker.subtype
      (F.effectiveRegularCoefficient_spec hf q) t
  have he : F.effectiveGenericRegularInvariant K q v = fun I => ⟨x I, hx I⟩ :=
    (LinearMap.congr_fun (F.effectiveInvariant_baseChange K q) (coeff.baseChange K t)).trans
      ((congrArg (F.effectiveRegularBaseChange K 0 q) hmap).trans
        ((congrArg (F.effectiveRegularBaseChange K 0 q) ht).trans
          ((F.effectiveRegularBaseChange K 0 q).apply_symm_apply _)))
  exact (congrArg (F.effectiveGenericRegularForget K 0 q) he).symm.trans
    (F.effectiveGenericRegularInvariant_coe K q v)

private theorem effectiveGenericD_regular (V : NonemptySet F.EffectivePiece) (q : ℕ)
    (x : (F.effectiveCover K).Gen V q) (hx : x ∈ F.effectiveGenericPole K 0 q V) :
    (F.effectiveCover K).d V q x ∈ F.effectiveGenericPole K 0 (q + 1) V := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have hd : (F.effectiveCover K).d V q ((F.effectiveCover K).toGen V q y) =
        (F.effectiveCover K).toGen V (q + 1) (F.effectiveD V q y) := rfl
    exact hd.symm ▸ Submodule.subset_span
      ⟨F.effectiveD V q y, F.effectiveD_regular V q y hy, rfl⟩
  | zero => exact ((F.effectiveCover K).d V q).map_zero.symm ▸
      (F.effectiveGenericPole K 0 (q + 1) V).zero_mem
  | add x y hx hy ihx ihy => exact ((F.effectiveCover K).d V q).map_add x y |>.symm ▸
      (F.effectiveGenericPole K 0 (q + 1) V).add_mem ihx ihy
  | smul a x hx ih => exact ((F.effectiveCover K).d V q).map_smul a x |>.symm ▸
      (F.effectiveGenericPole K 0 (q + 1) V).smul_mem a ih

private theorem effectiveGenericInvariant_d (q : ℕ) (v : Set.powersetCard σ q →₀ K) :
    (F.effectiveCover K).genDerivative 0 q (F.effectiveGenericInvariant K q v) = 0 := by
  classical
  funext I
  have hs (s : Set.powersetCard σ q) :
      F.effectiveD I.val q (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val = 0 := by
    have he : F.effectiveInvariant q (Finsupp.single s 1) I =
        (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val := by
      simp only [effectiveInvariant, Finsupp.mapRange_single, map_one,
        Module.Basis.repr_symm_single_one]
    exact (congrArg (F.effectiveD I.val q) he.symm).trans
      (congrFun (F.effectiveInvariant_d q (Finsupp.single s 1)) I)
  change (F.effectiveCover K).d I.val q
    (v.sum (fun s a => a • (F.effectiveCover K).toGen I.val q
      (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val)) = 0
  rw [Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_smul]
  have hd : (F.effectiveCover K).d I.val q
      ((F.effectiveCover K).toGen I.val q
        (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val) = 0 := by
    change (F.effectiveCover K).toGen I.val (q + 1)
      (F.effectiveD I.val q (F.effectiveDivide 0 q I.val (F.effectiveFrame I.val q s)).val) = 0
    exact (congrArg ((F.effectiveCover K).toGen I.val (q + 1)) (hs s)).trans (map_zero _)
  exact (congrArg (fun z => v s • z) hd).trans (smul_zero _)


theorem effective_generic_ambient_cohomology (hf : FaceNondegenerate f) (q : ℕ)
    (x : (F.effectiveCover K).GenTotal 0 q)
    (hx : F.effectiveGenericBounded K (fun _ => 0) 0 q x)
    (hclosed : (F.effectiveCover K).genDifferential 0 q x = 0) :
    ∃! v : Set.powersetCard σ q →₀ K,
      ∃ beta : CechTotal.Primitive (fun q V => (F.effectiveCover K).Gen V q) 0 q,
        CechTotal.PrimitiveBounded K (fun q V => (F.effectiveCover K).Gen V q)
          (fun q V => F.effectiveGenericPole K 0 q V) 0 q beta ∧
        x = (F.effectiveCover K).genHead 0 q (F.effectiveGenericInvariant K q v) +
          CechTotal.primitiveDifferential K (fun q V => (F.effectiveCover K).Gen V q)
            (F.effectiveCover K).restrictGen (F.effectiveCover K).d 0 q beta := by
  let hC := F.effectiveCover_isAdapted K (FaithfulSMul.algebraMap_injective R K)
  exact CechTotal.ambient_of_rows K (fun q V => (F.effectiveCover K).Gen V q)
    (fun q V => F.effectiveGenericPole K 0 q V)
    (F.effectiveCover K).restrictGen (F.effectiveCover K).d
    hC.restrictGen_comp hC.d_restrict hC.d_d
    (F.effectiveGenericD_regular K) (F.effectiveGenericRows K hf)
    (fun q => Set.powersetCard σ q →₀ K) (F.effectiveGenericInvariant K)
    (F.effectiveGenericInvariant_injective K) (F.effectiveGeneric_regular_global K hf)
    (F.effectiveGenericInvariant_d K) q x hx hclosed



private theorem effectivePole_zero (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    F.effectivePole 0 q V =
      (LinearMap.range (reg R (F.effectiveData V).P (F.effectiveData V).A
        (F.effectiveData V).y q)).restrictScalars R := by
  simp only [effectivePole, pole, divide, pow_zero, one_smul]
  rfl

private theorem effectiveRegular_le_log (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    F.effectivePole 0 q V ≤ F.effectiveLog q V := by
  cases q with
  | zero => exact le_refl _
  | succ q =>
    rw [F.effectivePole_zero]
    intro x hx
    change x ∈ LinearMap.range (reg R (F.effectiveData V).P (F.effectiveData V).A
      (F.effectiveData V).y (q + 1)) ⊔
      LinearMap.range (logWedge R (F.effectiveData V).P (F.effectiveData V).A
        (F.effectiveData V).y (F.effectiveData V).t q)
    exact Submodule.mem_sup_left hx

private theorem effectiveLog_toGeneric (q : ℕ) (V : NonemptySet F.EffectivePiece)
    (x : F.effectiveInt q V) (hx : x ∈ F.effectiveLog q V) :
    (F.effectiveCover K).toGen V q x ∈ (F.effectiveCover K).log V q :=
  Submodule.tmul_mem_baseChange_of_mem 1 hx

private theorem effectiveLogarithmic_toGeneric (a q : ℕ) (x : F.EffectiveTotal a q)
    (hx : F.effectiveLogarithmic a q x) :
    (F.effectiveCover K).TotalLogarithmic a q (F.effectiveToGeneric K a q x) := by
  induction q generalizing a with
  | zero => exact fun I => F.effectiveLog_toGeneric K 0 I.val _ (hx I)
  | succ q ih => exact ⟨fun I => F.effectiveLog_toGeneric K (q + 1) I.val _ (hx.1 I),
      ih (a + 1) x.2 hx.2⟩

private theorem effectiveBounded_toGeneric (a q : ℕ) (x : F.EffectiveTotal a q)
    (hx : F.effectiveBounded (fun _ => 0) a q x) :
    F.effectiveGenericBounded K (fun _ => 0) a q (F.effectiveToGeneric K a q x) := by
  induction q generalizing a with
  | zero => exact fun I => Submodule.subset_span ⟨x I, hx I, rfl⟩
  | succ q ih => exact ⟨fun I => Submodule.subset_span ⟨x.1 I, hx.1 I, rfl⟩,
      ih (a + 1) x.2 hx.2⟩

private theorem effectiveDifferential_log (a q : ℕ) (x : F.EffectiveTotal a q)
    (hx : F.effectiveLogarithmic a q x) :
    F.effectiveLogarithmic a (q + 1) (F.effectiveDifferential a q x) :=
  CechTotal.ambient_bounded_differential R F.effectiveInt F.effectiveLog F.effectiveRes F.effectiveD
    (fun {_ _} h q x hx => (F.restriction (Finset.image_subset_image h)).intMap_mem_L q x hx)
    (fun V q x hx => (F.effectiveData V).dE_mem_L q x hx) a q x hx

private theorem effectiveGenericResidue_kernel (V : NonemptySet F.EffectivePiece) (q : ℕ)
    (x : (F.effectiveCover K).Gen V (q + 1)) (hx : x ∈ (F.effectiveCover K).log V (q + 1))
    (hres : (F.effectiveCover K).residueMap V q x = 0) :
    x ∈ F.effectiveGenericPole K 0 (q + 1) V := by
  let D := F.effectiveData V
  have he := (F.effectiveCover K).residueMap_eq V q ⟨x, hx⟩
  have hr : D.resK K q ⟨x, hx⟩ = 0 := he.symm.trans hres
  have hreg := D.ambient_resK_zero K q ⟨x, hx⟩ hr
  have hp : F.effectiveGenericPole K 0 (q + 1) V =
      ((LinearMap.range (reg R D.P D.A D.y (q + 1))).restrictScalars R).baseChange K :=
    (F.effectiveGenericPole_baseChange K 0 (q + 1) V).trans
      (congrArg (Submodule.baseChange K) (F.effectivePole_zero (q + 1) V))
  exact hp.symm ▸ hreg

private theorem effectiveIntegralResidue_kernel (hK : Function.Injective (algebraMap R K))
    (V : NonemptySet F.EffectivePiece) (q : ℕ) (x : F.effectiveInt (q + 1) V)
    (hx : x ∈ F.effectiveLog (q + 1) V)
    (hres : (F.effectiveCover K).residueMap V q ((F.effectiveCover K).toGen V (q + 1) x) = 0) :
    x ∈ F.effectivePole 0 (q + 1) V := by
  let D := F.effectiveData V
  let xx : L R D.P D.A D.y D.t (q + 1) := ⟨x, hx⟩
  have he := (F.effectiveCover K).residueMap_eq V q
    ⟨(F.effectiveCover K).toGen V (q + 1) x, F.effectiveLog_toGeneric K (q + 1) V x hx⟩
  have hr : D.resK K q ⟨_, F.effectiveLog_toGeneric K (q + 1) V x hx⟩ = 0 :=
    he.symm.trans hres
  have ht := D.resK_tmul K q 1 xx
  have hz : divToK R K D.P D.y D.t q
      (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q xx) = 0 := ht.symm.trans hr
  have hz' : resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q xx = 0 :=
    D.divToK_injective K hK q (hz.trans (map_zero _).symm)
  exact (F.effectivePole_zero (q + 1) V).symm ▸ (D.ambient_resL_zero q xx).mp hz'

private theorem effectiveLocalResidue_lift (V : NonemptySet F.EffectivePiece) (q : ℕ)
    (z : (F.effectiveCover K).Div V q) :
    ∃ x : F.effectiveInt (q + 1) V, x ∈ F.effectiveLog (q + 1) V ∧
      (F.effectiveCover K).residueMap V q ((F.effectiveCover K).toGen V (q + 1) x) =
        (F.effectiveCover K).divToK V q z := by
  let D := F.effectiveData V
  obtain ⟨x, hx⟩ := D.ambient_resL_surjective q z
  refine ⟨x.val, x.property, ?_⟩
  have he := (F.effectiveCover K).residueMap_eq V q
    ⟨(F.effectiveCover K).toGen V (q + 1) x.val,
      F.effectiveLog_toGeneric K (q + 1) V x.val x.property⟩
  exact he.trans ((D.resK_tmul K q 1 x).trans
    (congrArg ((F.effectiveCover K).divToK V q) hx))

private theorem effectiveSignedResidue_top_zero (a q : ℕ)
    (x : (F.effectiveCover K).GenTotal a (q + 1))
    (hres : (F.effectiveCover K).signedResidue a q x = 0) :
    (F.effectiveCover K).residueCochain a q x.1 = 0 := by
  have hh : (-1 : K)^a • (F.effectiveCover K).residueCochain a q x.1 = 0 := by
    cases q with
    | zero => exact hres
    | succ q => exact congrArg Prod.fst hres
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero a (neg_ne_zero.mpr one_ne_zero))

private theorem effectiveGeneric_ambient_of_residue_zero (a q : ℕ)
    (x : (F.effectiveCover K).GenTotal a (q + 1))
    (hx : (F.effectiveCover K).TotalLogarithmic a (q + 1) x)
    (hres : (F.effectiveCover K).signedResidue a q x = 0) :
    F.effectiveGenericBounded K (fun _ => 0) a (q + 1) x := by
  induction q generalizing a with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro I
      exact F.effectiveGenericResidue_kernel K I.val 0 (x.1 I) (hx.1 I)
        (congrFun (F.effectiveSignedResidue_top_zero K a 0 x hres) I)
    · intro I
      change x.2 I ∈ F.effectiveGenericPole K 0 0 I.val
      have hx0 : x.2 I ∈ (F.effectivePole 0 0 I.val).baseChange K := hx.2 I
      exact (F.effectiveGenericPole_baseChange K 0 0 I.val).symm ▸ hx0
  | succ q ih =>
    exact ⟨fun I => F.effectiveGenericResidue_kernel K I.val (q + 1) (x.1 I) (hx.1 I)
        (congrFun (F.effectiveSignedResidue_top_zero K a (q + 1) x hres) I),
      ih (a + 1) x.2 hx.2 (congrArg Prod.snd hres)⟩

private theorem effectiveIntegral_ambient_of_residue_zero
    (hK : Function.Injective (algebraMap R K)) (a q : ℕ)
    (x : F.EffectiveTotal a (q + 1)) (hx : F.effectiveLogarithmic a (q + 1) x)
    (hres : (F.effectiveCover K).signedResidue a q (F.effectiveToGeneric K a (q + 1) x) = 0) :
    F.effectiveBounded (fun _ => 0) a (q + 1) x := by
  induction q generalizing a with
  | zero =>
    exact ⟨fun I => F.effectiveIntegralResidue_kernel K hK I.val 0 (x.1 I) (hx.1 I)
        (congrFun (F.effectiveSignedResidue_top_zero K a 0 _ hres) I), hx.2⟩
  | succ q ih =>
    exact ⟨fun I => F.effectiveIntegralResidue_kernel K hK I.val (q + 1) (x.1 I) (hx.1 I)
        (congrFun (F.effectiveSignedResidue_top_zero K a (q + 1) _ hres) I),
      ih (a + 1) x.2 hx.2 (congrArg Prod.snd hres)⟩

private theorem effectiveSignedResidue_cochain_lift (a q : ℕ)
    (z : (F.effectiveCover K).DivCochain a q) :
    ∃ x : CechTotal.Cochain F.effectiveInt a (q + 1),
      (∀ I, x I ∈ F.effectiveLog (q + 1) I.val) ∧
      (-1 : K)^a • (F.effectiveCover K).residueCochain a q
        (fun I => (F.effectiveCover K).toGen I.val (q + 1) (x I)) =
        (F.effectiveCover K).divCochainToK a q z := by
  classical
  choose x hx hr using fun I : Index F.EffectivePiece a =>
    F.effectiveLocalResidue_lift K I.val q ((-1 : R)^a • z I)
  refine ⟨x, hx, ?_⟩
  funext I
  have hsign : (-1 : K)^a * (-1 : K)^a = 1 := by
    rw [← pow_add, show a + a = 2 * a by omega, pow_mul]
    simp
  change (-1 : K)^a • (F.effectiveCover K).residueMap I.val q
      ((F.effectiveCover K).toGen I.val (q + 1) (x I)) =
    (F.effectiveCover K).divToK I.val q (z I)
  calc
    _ = (-1 : K)^a • (F.effectiveCover K).divToK I.val q ((-1 : R)^a • z I) :=
      congrArg (fun y => (-1 : K)^a • y) (hr I)
    _ = _ := by
      rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one, smul_smul, hsign, one_smul]

private theorem effectiveSignedResidue_lift (a q : ℕ) (z : (F.effectiveCover K).DivTotal a q) :
    ∃ x : F.EffectiveTotal a (q + 1), F.effectiveLogarithmic a (q + 1) x ∧
      (F.effectiveCover K).signedResidue a q (F.effectiveToGeneric K a (q + 1) x) =
        (F.effectiveCover K).divTotalToK a q z := by
  induction q generalizing a with
  | zero =>
    obtain ⟨x, hx, hr⟩ := F.effectiveSignedResidue_cochain_lift K a 0 z
    exact ⟨(x, 0), ⟨hx, CechTotal.ambient_bounded_zero R F.effectiveInt F.effectiveLog (a + 1) 0⟩,
      hr⟩
  | succ q ih =>
    obtain ⟨x, hx, hr⟩ := F.effectiveSignedResidue_cochain_lift K a (q + 1) z.1
    obtain ⟨y, hy, hs⟩ := ih (a + 1) z.2
    exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext hr hs⟩

private theorem effectiveGenericLog_sub (a q : ℕ) (x y : (F.effectiveCover K).GenTotal a q)
    (hx : (F.effectiveCover K).TotalLogarithmic a q x)
    (hy : (F.effectiveCover K).TotalLogarithmic a q y) :
    (F.effectiveCover K).TotalLogarithmic a q (x - y) := by
  induction q generalizing a with
  | zero => exact ((F.effectiveCover K).genLog a 0).sub_mem hx hy
  | succ q ih => exact ⟨((F.effectiveCover K).genLog a (q + 1)).sub_mem hx.1 hy.1,
      ih (a + 1) x.2 y.2 hx.2 hy.2⟩

private theorem effectiveInvariant_zero (q : ℕ) : F.effectiveInvariant q 0 = 0 := by
  funext I
  simp only [effectiveInvariant, Finsupp.mapRange_zero, map_zero, ZeroMemClass.coe_zero,
    Pi.zero_apply]


private theorem effectiveAmbient_acyclic (hf : FaceNondegenerate f) (q : ℕ)
    (hdim : Fintype.card σ < q + 1) (x : F.EffectiveTotal 0 (q + 1))
    (hx : F.effectiveBounded (fun _ => 0) 0 (q + 1) x)
    (hc : F.effectiveDifferential 0 (q + 1) x = 0) :
    ∃ beta : F.EffectiveTotal 0 q, F.effectiveBounded (fun _ => 0) 0 q beta ∧
      F.effectiveDifferential 0 q beta = x := by
  classical
  let : IsEmpty (Set.powersetCard σ (q + 1)) := ⟨fun s => by
    have hs : s.val.card ≤ Fintype.card σ := Finset.card_le_univ s.val
    have he : s.val.card = q + 1 := s.property
    omega⟩
  obtain ⟨v, ⟨beta, hbeta, he⟩, _⟩ := F.effective_ambient_cohomology hf (q + 1) x hx hc
  change F.EffectiveTotal 0 q at beta
  have hv : v = 0 := Subsingleton.elim _ _
  have hi : F.effectiveInvariant (q + 1) v = 0 :=
    (congrArg (F.effectiveInvariant (q + 1)) hv).trans (F.effectiveInvariant_zero (q + 1))
  have hh : CechTotal.head R F.effectiveInt 0 (q + 1) (F.effectiveInvariant (q + 1) v) = 0 :=
    (congrArg (CechTotal.head R F.effectiveInt 0 (q + 1)) hi).trans (map_zero _)
  refine ⟨beta, hbeta, ?_⟩
  exact (he.trans ((congrArg (fun t =>
    t + F.effectiveDifferential 0 q beta) hh).trans (zero_add _))).symm

variable [hFrac : IsFractionRing R K]

include hFrac in
theorem effective_closed_integral_lift (hf : FaceNondegenerate f)
    (n : ℕ) (hdim : Fintype.card σ = n + 1)
    (rho : (F.effectiveCover K).GenTotal 0 (n + 1))
    (hrho : (F.effectiveCover K).TotalLogarithmic 0 (n + 1) rho)
    (hclosed : (F.effectiveCover K).genDifferential 0 (n + 1) rho = 0)
    (z : (F.effectiveCover K).DivTotal 0 n)
    (hz : (F.effectiveCover K).divTotalToK 0 n z =
      (F.effectiveCover K).signedResidue 0 n rho) :
    ∃ lambda : F.EffectiveTotal 0 (n + 1),
      F.effectiveLogarithmic 0 (n + 1) lambda ∧
      F.effectiveDifferential 0 (n + 1) lambda = 0 ∧
      F.effectiveGenericBounded K (fun _ => 0) 0 (n + 1)
        (F.effectiveToGeneric K 0 (n + 1) lambda - rho) := by
  let C := F.effectiveCover K
  have hK := IsFractionRing.injective R K
  let hC := F.effectiveCover_isAdapted K hK
  obtain ⟨lambda0, hlambda0, hlift⟩ := F.effectiveSignedResidue_lift K 0 n z
  have hres : C.signedResidue 0 n (F.effectiveToGeneric K 0 (n + 1) lambda0) =
      C.signedResidue 0 n rho := hlift.trans hz
  have hlog : C.TotalLogarithmic 0 (n + 1) (F.effectiveToGeneric K 0 (n + 1) lambda0) :=
    F.effectiveLogarithmic_toGeneric K 0 (n + 1) lambda0 hlambda0
  have hdz : C.divKDifferential 0 n (C.signedResidue 0 n rho) = 0 := by
    have hs := C.signedResidue_differential hC 0 n rho hrho
    have hs0 := (congrArg (C.signedResidue 0 (n + 1)) hclosed).trans (map_zero _)
    exact neg_eq_zero.mp (hs.symm.trans hs0)
  have hdres : C.signedResidue 0 (n + 1)
      (F.effectiveToGeneric K 0 (n + 2) (F.effectiveDifferential 0 (n + 1) lambda0)) = 0 :=
    (congrArg (C.signedResidue 0 (n + 1))
      (F.effectiveToGeneric_differential K 0 (n + 1) lambda0)).trans
      ((C.signedResidue_differential hC 0 n _ hlog).trans
        ((congrArg (fun r => -C.divKDifferential 0 n r) hres).trans
          ((congrArg Neg.neg hdz).trans neg_zero)))
  have hdlog := F.effectiveDifferential_log 0 (n + 1) lambda0 hlambda0
  have hdb := F.effectiveIntegral_ambient_of_residue_zero K hK 0 (n + 1)
    (F.effectiveDifferential 0 (n + 1) lambda0) hdlog hdres
  have hdd : F.effectiveDifferential 0 (n + 2)
      (F.effectiveDifferential 0 (n + 1) lambda0) = 0 :=
    CechTotal.differential_sq_apply R F.effectiveInt F.effectiveRes F.effectiveD
      (fun {_ _ _} h h' q => F.effectiveRes_comp h h' q)
      (fun {_ _} h q x => F.effectiveD_res h q x) F.effectiveD_sq 0 (n + 1) lambda0
  have hdiffres : C.signedResidue 0 n
      (F.effectiveToGeneric K 0 (n + 1) lambda0 - rho) = 0 :=
    ((C.signedResidue 0 n).map_sub _ _).trans
      ((congrArg (fun t => t - C.signedResidue 0 n rho) hres).trans (sub_self _))
  have hamb : F.effectiveGenericBounded K (fun _ => 0) 0 (n + 1)
      (F.effectiveToGeneric K 0 (n + 1) lambda0 - rho) :=
    F.effectiveGeneric_ambient_of_residue_zero K 0 n _
      (F.effectiveGenericLog_sub K 0 (n + 1) _ _ hlog hrho) hdiffres
  let A (q : ℕ) := (CechTotal.ambient_boundedSubmodule R F.effectiveInt
    (fun q V => F.effectivePole 0 q V) 0 q).restrictScalars ℤ
  let log := (CechTotal.ambient_boundedSubmodule R F.effectiveInt F.effectiveLog
    0 (n + 1)).restrictScalars ℤ
  let d (q : ℕ) := (F.effectiveDifferential 0 q).restrictScalars ℤ
  let closed := (d (n + 2)).ker
  let A' := A (n + 2) ⊓ closed
  let b (q : ℕ) : F.EffectiveTotal 0 q →ₗ[ℤ] C.GenTotal 0 q :=
    AddMonoidHom.toIntLinearMap
      { toFun := F.effectiveToGeneric K 0 q
        map_zero' := F.effectiveToGeneric_zero K 0 q
        map_add' := F.effectiveToGeneric_add K 0 q }
  have hsq : ∀ q x, d (q + 1) (d q x) = 0 := by
    intro q x
    exact CechTotal.differential_sq_apply R F.effectiveInt F.effectiveRes F.effectiveD
      (fun {_ _ _} h h' q => F.effectiveRes_comp h h' q)
      (fun {_ _} h q x => F.effectiveD_res h q x) F.effectiveD_sq 0 q x
  have hAl : A (n + 1) ≤ log := by
    intro x hx
    exact CechTotal.ambient_bounded_mono R F.effectiveInt
      (fun q V => F.effectivePole 0 q V) F.effectiveLog F.effectiveRegular_le_log
      0 (n + 1) x hx
  let i := Submodule.inclusion hAl
  let i' := Submodule.inclusion (show A' ≤ closed from inf_le_right)
  let dm := ((d (n + 1)).domRestrict (A (n + 1))).codRestrict A' (by
    intro x
    exact ⟨CechTotal.ambient_bounded_differential R F.effectiveInt
      (fun q V => F.effectivePole 0 q V) F.effectiveRes F.effectiveD
      (fun {_ _} h q x hx => (F.restriction (Finset.image_subset_image h)).intMap_mem_pole q 0 x hx)
      (fun V q x hx => F.effectiveD_regular V q x hx) 0 (n + 1) x.val x.property,
      hsq (n + 1) x.val⟩)
  let dl := ((d (n + 1)).domRestrict log).codRestrict closed
    (fun x => hsq (n + 1) x.val)
  let ambient := (CechTotal.ambient_boundedSubmodule K (fun q V => C.Gen V q)
    (fun q V => F.effectiveGenericPole K 0 q V) 0 (n + 1)).restrictScalars ℤ
  obtain ⟨lambda, hlambda, hgeneric⟩ :=
    Projective.CommonResidue.exists_closed_lift_of_ambient_descent
    i i' dm dl ((b (n + 1)).comp log.subtype)
    ((b (n + 2)).comp closed.subtype) ((C.genDifferential 0 (n + 1)).restrictScalars ℤ)
    ambient (fun _ => rfl)
    (fun x => (F.effectiveToGeneric_differential K 0 (n + 1) x.val).symm)
    (fun x => F.effectiveBounded_toGeneric K 0 (n + 1) x.val x.property)
    (by
      intro x _
      obtain ⟨beta, hbeta, he⟩ := F.effectiveAmbient_acyclic hf (n + 1)
        (by omega) x.val x.property.1 x.property.2
      exact ⟨⟨beta, hbeta⟩, Subtype.ext he⟩)
    ⟨lambda0, hlambda0⟩ rho hclosed hamb ⟨⟨_, hdb, hdd⟩, rfl⟩
  exact ⟨lambda.val, lambda.property, congrArg Subtype.val hlambda, hgeneric⟩

end Projective.ToricChart.SmoothFan
