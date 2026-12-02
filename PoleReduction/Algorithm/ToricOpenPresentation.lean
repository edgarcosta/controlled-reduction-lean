import PoleReduction.Algorithm.ComputedToricComplements
import PoleReduction.Algorithm.ToricOutputContract

/-!
# Laurent quotient presentation of actual open cohomology

The map sends the separate pole-zero coordinate to the logarithmic volume form.
Each positive-pole summand is the scalar extension of its computed integral
complement, mapped by the actual Laurent pole class.
Batyrev's cited comparison specifies the graded kernels on these actual classes.
Under this comparison, the computed direct sums identify each associated grade.
Pole induction then proves the presentation of actual open cohomology.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open Projective.Toric
open Projective.ToricChart
open scoped BigOperators TensorProduct

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

local instance : Module W (ToricOpenCohomology I) :=
  Module.compHom _ (algebraMap W K)

local instance : IsScalarTower W K (ToricOpenCohomology I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def laurentDimensionEquiv (R : Type) [CommRing R] {a b : Nat} (h : a = b) :
    AddMonoidAlgebra R (Fin a -> Int) ≃ₐ[R] AddMonoidAlgebra R (Fin b -> Int) := by
  subst b
  exact AlgEquiv.refl

theorem laurentDimensionEquiv_apply (R : Type) [CommRing R]
    {a b : Nat} (h : a = b) (g : AddMonoidAlgebra R (Fin a -> Int)) :
    laurentDimensionEquiv R h g = h ▸ g := by
  subst b
  rfl

private theorem laurentDimensionEquiv_derivative_sum (R : Type) [CommRing R]
    {a b : Nat} (h : a = b) (g : Fin a -> AddMonoidAlgebra R (Fin a -> Int)) :
    laurentDimensionEquiv R h (∑ i, logDeriv i (g i)) =
      ∑ i, logDeriv i (laurentDimensionEquiv R h (g (Fin.cast h.symm i))) := by
  subst b
  rfl

theorem laurentDimensionEquiv_relation_sum (R : Type) [CommRing R]
    {a b : Nat} (h : a = b) (f : AddMonoidAlgebra R (Fin a -> Int))
    (g : Fin a -> AddMonoidAlgebra R (Fin a -> Int)) :
    laurentDimensionEquiv R h (∑ i, g i * logDeriv i f) =
      ∑ i, laurentDimensionEquiv R h (g (Fin.cast h.symm i)) *
        logDeriv i (laurentDimensionEquiv R h f) := by
  subst b
  rfl

/-- The input dimension is transported to the existing top-degree convention. -/
def toricNumeratorClass (m : Nat) :
    AddMonoidAlgebra W (Fin I.N -> Int) →ₗ[W] ToricOpenCohomology I :=
  { toFun := fun g => laurentPoleClass K (toricTopEquation I)
      (laurentDimensionEquiv W (Nat.sub_add_cancel I.dimension_pos).symm g) m
    map_add' := fun g h => by
      rw [map_add, laurentPoleClass_add]
    map_smul' := fun r g => by
      rw [map_smul, laurentPoleClass_smul]
      rfl }

@[simp] theorem toricNumeratorClass_one (m : Nat) :
    toricNumeratorClass I m 1 = laurentPoleClass K (toricTopEquation I) 1 m := by
  change laurentPoleClass K (toricTopEquation I)
    (laurentDimensionEquiv W (Nat.sub_add_cancel I.dimension_pos).symm 1) m = _
  rw [map_one]

theorem toricNumeratorClass_mul_equation
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) (m : Nat) :
    toricNumeratorClass I (m + 1) (toricLift I * g) = toricNumeratorClass I m g := by
  change laurentPoleClass K (toricTopEquation I)
    (laurentDimensionEquiv W (Nat.sub_add_cancel I.dimension_pos).symm (toricLift I * g))
      (m + 1) = _
  rw [map_mul]
  have he : laurentDimensionEquiv W (Nat.sub_add_cancel I.dimension_pos).symm
      (toricLift I) = toricTopEquation I := laurentDimensionEquiv_apply _ _ _
  rw [he, laurentPoleClass_mul_equation]
  rfl

theorem toricNumeratorClass_logarithmicReduction
    (g : Fin I.N -> AddMonoidAlgebra W (Fin I.N -> Int)) (m : Nat) :
    (m : K) • toricNumeratorClass I (m + 1) (∑ i, g i * logDeriv i (toricLift I)) =
      toricNumeratorClass I m (∑ i, logDeriv i (g i)) := by
  let h := (Nat.sub_add_cancel I.dimension_pos).symm
  change (m : K) • laurentPoleClass K (toricTopEquation I)
    (laurentDimensionEquiv W h _) (m + 1) =
      laurentPoleClass K (toricTopEquation I) (laurentDimensionEquiv W h _) m
  rw [laurentDimensionEquiv_relation_sum, laurentDimensionEquiv_derivative_sum]
  have he : laurentDimensionEquiv W h (toricLift I) = toricTopEquation I :=
    laurentDimensionEquiv_apply _ _ _
  rw [he]
  exact laurentPoleClass_logarithmicReduction K (toricTopEquation I) _ m

/-- Scalar extension uses the actual pole map on the integral complement. -/
def toricComplementClass (m : Nat) :
    (K ⊗[W] computedToricComplements I m) →ₗ[K] ToricOpenCohomology I :=
  LinearMap.liftBaseChange K
    ((toricNumeratorClass I m).comp
      ((supportedNumeratorSpace I W m).subtype.comp
        (computedToricComplements I m).subtype))

@[simp] theorem toricComplementClass_tmul (m : Nat) (a : K)
    (g : computedToricComplements I m) :
    toricComplementClass I m (a ⊗ₜ[W] g) = a • toricNumeratorClass I m g.val.val :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The pole-zero summand is separate from the complements C_1 through C_N. -/
abbrev ToricOpenPresentationSpace :=
  K × ((j : Fin I.N) -> K ⊗[W] computedToricComplements I (j.val + 1))

/-- Send the ambient volume and the computed complements to their pole classes. -/
def toricOpenPresentation : ToricOpenPresentationSpace I →ₗ[K] ToricOpenCohomology I where
  toFun x := x.1 • toricNumeratorClass I 0 1 +
    ∑ j : Fin I.N, toricComplementClass I (j.val + 1) (x.2 j)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
      smul_add, Finset.smul_sum, smul_smul, smul_eq_mul, RingHom.id_apply]

@[simp] theorem toricOpenPresentation_ambient (a : K) :
    toricOpenPresentation I (a, 0) = a • laurentPoleClass K (toricTopEquation I) 1 0 := by
  simp [toricOpenPresentation]

@[simp] theorem toricOpenPresentation_complement (j : Fin I.N)
    (g : K ⊗[W] computedToricComplements I (j.val + 1)) :
    toricOpenPresentation I (0, Pi.single j g) = toricComplementClass I (j.val + 1) g := by
  classical
  simp only [toricOpenPresentation, LinearMap.coe_mk, AddHom.coe_mk]
  rw [zero_smul, zero_add, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero]
  · simp

/-- The computed degree-one splitting leaves the remainder and ambient class. -/
theorem toricNumeratorClass_degree_one (g : supportedNumeratorSpace I W 1) :
    toricNumeratorClass I 1 g.val =
      toricComplementClass I 1 (1 ⊗ₜ[W] computedToricRemainder I 1 g) +
        algebraMap W K ((computedToricDivisionCoefficients I 1 g none).val.coeff 0) •
          laurentPoleClass K (toricTopEquation I) 1 0 := by
  have hf : toricNumeratorClass I 1 (toricLift I) = toricNumeratorClass I 0 1 := by
    simpa only [mul_one] using toricNumeratorClass_mul_equation I 1 0
  rw [computedToricDecomposition_degree_one I g, map_add, map_smul, hf,
    toricComplementClass_tmul, one_smul, toricNumeratorClass_one]
  rfl

/-- Each higher splitting reduces its relation part by one pole over K. -/
theorem toricNumeratorClass_higher_degree (m : Nat) (hm : 2 <= m)
    (g : supportedNumeratorSpace I W m) :
    toricNumeratorClass I m g.val =
      toricComplementClass I m (1 ⊗ₜ[W] computedToricRemainder I m g) +
        toricNumeratorClass I (m - 1) (computedToricDivisionCoefficients I m g none).val +
          ((m - 1 : Nat) : K)⁻¹ • toricNumeratorClass I (m - 1)
            (∑ i, logDeriv i (computedToricDivisionCoefficients I m g (some i)).val) := by
  have hpos : ((m - 1 : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel := toricNumeratorClass_logarithmicReduction I
    (fun i => (computedToricDivisionCoefficients I m g (some i)).val) (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 <= m)] at hrel
  have he := (eq_inv_smul_iff₀ hpos).mpr hrel
  have hf := toricNumeratorClass_mul_equation I
    (computedToricDivisionCoefficients I m g none).val (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 <= m)] at hf
  rw [computedToricDecomposition I m (by omega) g, ite_eq_right (by omega : m ≠ 1),
    map_add, map_add, hf, he,
    toricComplementClass_tmul, one_smul]

/-- Finite splitting spans all supported classes whose pole is at most N. -/
theorem toricOpenPresentation_lowPole (m : Nat) (hm : m <= I.N)
    (g : supportedNumeratorSpace I W m) :
    toricNumeratorClass I m g.val ∈ LinearMap.range (toricOpenPresentation I) := by
  suffices hall : ∀ m, m <= I.N -> ∀ g : supportedNumeratorSpace I W m,
      toricNumeratorClass I m g.val ∈ LinearMap.range (toricOpenPresentation I) from
    hall m hm g
  intro m
  induction m with
  | zero =>
      intro _ g
      have hz : ∀ {N : Nat} {Delta : Set (Fin N -> Real)}
          {f : AddMonoidAlgebra W (Fin N -> Int)}, 1 <= N ->
          SupportedIn Delta 0 f -> f = f.coeff 0 • 1 := by
        intro N Delta f hN hf
        cases N with
        | zero => omega
        | succ n =>
          simpa [AddMonoidAlgebra.one_def] using supportedIn_zero_is_constant hf
      rw [hz (f := g.val) I.dimension_pos g.property, map_smul, toricNumeratorClass_one]
      exact ⟨(algebraMap W K (g.val.coeff 0), 0), toricOpenPresentation_ambient I _⟩
  | succ k ih =>
      intro hk g
      have hr : toricComplementClass I (k + 1)
          (1 ⊗ₜ[W] computedToricRemainder I (k + 1) g) ∈
            LinearMap.range (toricOpenPresentation I) :=
        ⟨(0, Pi.single (⟨k, by omega⟩ : Fin I.N)
          (1 ⊗ₜ[W] computedToricRemainder I (k + 1) g)),
          toricOpenPresentation_complement I _ _⟩
      by_cases hk0 : k = 0
      · subst k
        rw [toricNumeratorClass_degree_one]
        exact (LinearMap.range (toricOpenPresentation I)).add_mem hr
          ⟨(_, 0), toricOpenPresentation_ambient I _⟩
      · have hdiv : SupportedIn (newtonPolytope I.equation) k
            (∑ i, logDeriv i (computedToricDivisionCoefficients I (k + 1) g (some i)).val) := by
          apply (supportedNumeratorSpace I W k).sum_mem
          intro i _
          have hs : ∀ {N : Nat} {Delta : Set (Fin N -> Real)}
              {f : AddMonoidAlgebra W (Fin N -> Int)}, 1 <= N ->
              SupportedIn Delta k f -> ∀ i, SupportedIn Delta k (logDeriv i f) := by
            intro N Delta f hN hf i
            cases N with
            | zero => omega
            | succ n => exact supportedIn_logarithmicDerivative hf i
          exact hs I.dimension_pos
            (computedToricDivisionCoefficients I (k + 1) g (some i)).property i
        rw [toricNumeratorClass_higher_degree I (k + 1) (by omega) g]
        exact (LinearMap.range (toricOpenPresentation I)).add_mem
          ((LinearMap.range (toricOpenPresentation I)).add_mem hr
            (ih (by omega) (computedToricDivisionCoefficients I (k + 1) g none)))
          ((LinearMap.range (toricOpenPresentation I)).smul_mem _
            (ih (by omega) ⟨_, hdiv⟩))

/-- Extend the actual supported numerator map to the fraction field. -/
def toricSupportedClass (m : Nat) :
    (K ⊗[W] supportedNumeratorSpace I W m) →ₗ[K] ToricOpenCohomology I :=
  LinearMap.liftBaseChange K
    ((toricNumeratorClass I m).comp (supportedNumeratorSpace I W m).subtype)

/-- The pole filtration is spanned by actual supported classes up to that pole. -/
def toricPoleFiltration (m : Nat) : Submodule K (ToricOpenCohomology I) :=
  Submodule.span K {x | ∃ d, d <= m ∧ ∃ g : supportedNumeratorSpace I W d,
    toricNumeratorClass I d g.val = x}

/-- Degree one has only the equation relation; higher degrees use its Jacobian. -/
def toricPoleRelations (m : Nat) : Submodule W (supportedNumeratorSpace I W m) :=
  if hm : m = 1 then hm.symm ▸ Submodule.span W
    {(⟨toricLift I, by
      change SupportedIn (newtonPolytope I.equation) 1 (toricLift I)
      rw [← (toricLift_newton I).1]
      exact supportedIn_newtonPolytope (toricLift I)⟩ : supportedNumeratorSpace I W 1)}
  else toricRelationSpace I (toricLift I) m

/-- Batyrev's filtered comparison for the specified Laurent equation.
See CHK, Section 3, printed page 226, after (3-1), citing Batyrev, Sections 6 and 7:
https://msp.org/obs/2019/2-1/obs-v2-n1-p14-s.pdf#page=7.
The graded kernel is the scalar extension of the actual equation relations. -/
structure ToricFilteredComparison : Prop where
  ambient_nonzero : toricNumeratorClass I 0 1 ≠ 0
  bounded : toricPoleFiltration I I.N = ⊤
  graded_kernel : ∀ m, 1 <= m -> m <= I.N ->
    ∀ x : K ⊗[W] supportedNumeratorSpace I W m,
      toricSupportedClass I m x ∈ toricPoleFiltration I (m - 1) ↔
        x ∈ LinearMap.range ((toricPoleRelations I m).subtype.baseChange K)

private theorem poleFiltration_mono {a b : Nat} (h : a <= b) :
    toricPoleFiltration I a <= toricPoleFiltration I b := by
  apply Submodule.span_mono
  rintro x ⟨d, hd, g, rfl⟩
  exact ⟨d, hd.trans h, g, rfl⟩

private theorem ambient_mem_filtration (m : Nat) :
    toricNumeratorClass I 0 1 ∈ toricPoleFiltration I m := by
  have hone : SupportedIn (newtonPolytope I.equation) 0
      (1 : AddMonoidAlgebra W (Fin I.N -> Int)) := by
    intro u hu
    have hu0 : u = 0 := by simpa [AddMonoidAlgebra.one_def] using hu
    subst u
    exact (laurentMonomials_complete I 0 0).mp (by simp [laurentMonomials_zero])
  exact Submodule.subset_span ⟨0, Nat.zero_le m, ⟨1, hone⟩, rfl⟩

private theorem complement_mem_filtration (m : Nat)
    (x : K ⊗[W] computedToricComplements I m) :
    toricComplementClass I m x ∈ toricPoleFiltration I m := by
  induction x using TensorProduct.inductionOn with
  | tmul a g =>
      rw [toricComplementClass_tmul]
      exact (toricPoleFiltration I m).smul_mem a
        (Submodule.subset_span ⟨m, le_rfl, g.val, rfl⟩)
  | add x y hx hy =>
      rw [map_add]
      exact (toricPoleFiltration I m).add_mem hx hy

private theorem tensor_complement_disjoint {R A M : Type} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (p q : Submodule R M) (hpq : IsCompl p q) (x : A ⊗[R] p)
    (hx : p.subtype.baseChange A x ∈ LinearMap.range (q.subtype.baseChange A)) :
    x = 0 := by
  obtain ⟨y, hy⟩ := hx
  have he := congrArg ((p.projectionOnto q hpq).baseChange A) hy
  change ((p.projectionOnto q hpq).baseChange A ∘ₗ q.subtype.baseChange A) y =
    ((p.projectionOnto q hpq).baseChange A ∘ₗ p.subtype.baseChange A) x at he
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    Submodule.projectionOnto_comp_subtype_eq_zero, Submodule.projectionOnto_comp_subtype,
    LinearMap.baseChange_zero, LinearMap.baseChange_id] at he
  exact he.symm

/-- The computed direct sum and the cited kernel identify each complement symbol. -/
theorem toricComplementClass_symbol_injective
    (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (m : Nat) (hm : 1 <= m) (hmN : m <= I.N)
    (x : K ⊗[W] computedToricComplements I m)
    (hx : toricComplementClass I m x ∈ toricPoleFiltration I (m - 1)) : x = 0 := by
  have he : (toricSupportedClass I m).comp
      ((computedToricComplements I m).subtype.baseChange K) = toricComplementClass I m := by
    ext x
    rfl
  have hker := (hcomp.graded_kernel m hm hmN
    ((computedToricComplements I m).subtype.baseChange K x)).mp (by
      rw [← LinearMap.comp_apply, he]
      exact hx)
  apply tensor_complement_disjoint _ _ _ x hker
  by_cases hm1 : m = 1
  · subst m
    simpa [toricPoleRelations] using computedToricComplements_degree_one I
  · simpa only [toricPoleRelations, dite_eq_right hm1] using
      computedToricComplements_higher_degree I hcheck m (by omega) (by omega)

/-- The complement symbol takes values in the actual pole-filtration subquotient. -/
def toricComplementSymbol (m : Nat) :
    (K ⊗[W] computedToricComplements I m) →ₗ[K]
      (toricPoleFiltration I m ⧸
        (toricPoleFiltration I (m - 1)).comap (toricPoleFiltration I m).subtype) :=
  ((toricPoleFiltration I (m - 1)).comap (toricPoleFiltration I m).subtype).mkQ.comp
    ((toricComplementClass I m).codRestrict _ (complement_mem_filtration I m))

private theorem filtration_split (m : Nat) (hm : 1 <= m) :
    toricPoleFiltration I m <= toricPoleFiltration I (m - 1) ⊔
      LinearMap.range (toricComplementClass I m) := by
  apply Submodule.span_le.mpr
  rintro x ⟨d, hd, g, rfl⟩
  by_cases hdm : d = m
  · subst d
    have hr : toricComplementClass I m (1 ⊗ₜ[W] computedToricRemainder I m g) ∈
        toricPoleFiltration I (m - 1) ⊔ LinearMap.range (toricComplementClass I m) :=
      Submodule.mem_sup_right ⟨_, rfl⟩
    by_cases hm1 : m = 1
    · subst m
      rw [toricNumeratorClass_degree_one]
      exact Submodule.add_mem _ hr (Submodule.mem_sup_left
        ((toricPoleFiltration I 0).smul_mem _ (by
          simpa only [toricNumeratorClass_one] using ambient_mem_filtration I 0)))
    · have hdiv : SupportedIn (newtonPolytope I.equation) (m - 1)
          (∑ i, logDeriv i (computedToricDivisionCoefficients I m g (some i)).val) := by
        apply (supportedNumeratorSpace I W (m - 1)).sum_mem
        intro i _
        have hs : ∀ {N : Nat} {Delta : Set (Fin N -> Real)}
            {f : AddMonoidAlgebra W (Fin N -> Int)}, 1 <= N ->
            SupportedIn Delta (m - 1) f ->
              ∀ i, SupportedIn Delta (m - 1) (logDeriv i f) := by
          intro N Delta f hN hf i
          cases N with
          | zero => omega
          | succ n => exact supportedIn_logarithmicDerivative hf i
        exact hs I.dimension_pos (computedToricDivisionCoefficients I m g (some i)).property i
      rw [toricNumeratorClass_higher_degree I m (by omega) g]
      exact Submodule.add_mem _
        (Submodule.add_mem _ hr (Submodule.mem_sup_left
          (Submodule.subset_span ⟨m - 1, le_rfl,
            computedToricDivisionCoefficients I m g none, rfl⟩)))
        (Submodule.mem_sup_left ((toricPoleFiltration I (m - 1)).smul_mem _
          (Submodule.subset_span ⟨m - 1, le_rfl, ⟨_, hdiv⟩, rfl⟩)))
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨d, by omega, g, rfl⟩)

/-- Finite splitting and the cited graded kernel identify each associated grade. -/
theorem toricComplementSymbol_bijective
    (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (m : Nat) (hm : 1 <= m) (hmN : m <= I.N) :
    Function.Bijective (toricComplementSymbol I m) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply toricComplementClass_symbol_injective I hcheck hcomp m hm hmN x
    exact (Submodule.Quotient.mk_eq_zero
      ((toricPoleFiltration I (m - 1)).comap (toricPoleFiltration I m).subtype)).mp hx
  · intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro z
    obtain ⟨a, ha, b, ⟨x, rfl⟩, hz⟩ :=
      Submodule.mem_sup.mp (filtration_split I m hm z.property)
    refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
    change toricComplementClass I m x - z.val ∈ toricPoleFiltration I (m - 1)
    rw [← hz]
    simpa only [sub_add_cancel_right, sub_self, zero_sub] using
      (toricPoleFiltration I (m - 1)).neg_mem ha

/-- Bounded pole spanning and graded independence give the actual presentation. -/
theorem toricOpenPresentation_bijective
    (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) :
    Function.Bijective (toricOpenPresentation I) := by
  classical
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    have hind : ∀ m, m <= I.N -> ∀ x : ToricOpenPresentationSpace I,
        (∀ j : Fin I.N, m <= j.val -> x.2 j = 0) ->
        toricOpenPresentation I x = 0 -> x = 0 := by
      intro m
      induction m with
      | zero =>
          intro _ x htail hx
          have hv : x.2 = 0 := funext fun j => htail j (Nat.zero_le _)
          have ha : x.1 = 0 := by
            have hz : x.1 • toricNumeratorClass I 0 1 = 0 := by
              simpa [toricOpenPresentation, hv] using hx
            exact (smul_eq_zero.mp hz).resolve_right hcomp.ambient_nonzero
          exact Prod.ext ha hv
      | succ k ih =>
          intro hm x htail hx
          let j : Fin I.N := ⟨k, by omega⟩
          have hlower : x.1 • toricNumeratorClass I 0 1 +
              ∑ i ∈ Finset.univ.erase j,
                toricComplementClass I (i.val + 1) (x.2 i) ∈ toricPoleFiltration I k := by
            apply (toricPoleFiltration I k).add_mem
              ((toricPoleFiltration I k).smul_mem _ (ambient_mem_filtration I k))
            apply (toricPoleFiltration I k).sum_mem
            intro i hi
            by_cases hki : k + 1 <= i.val
            · rw [htail i hki, map_zero]
              exact (toricPoleFiltration I k).zero_mem
            · have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              have hlt : i.val + 1 <= k := by
                have hv : i.val ≠ k := fun he => hne (Fin.ext he)
                omega
              exact poleFiltration_mono I hlt (complement_mem_filtration I _ _)
          have hj : toricComplementClass I (k + 1) (x.2 j) ∈
              toricPoleFiltration I k := by
            have he := Finset.sum_erase_add Finset.univ
              (fun i : Fin I.N => toricComplementClass I (i.val + 1) (x.2 i))
              (Finset.mem_univ j)
            have hz : toricComplementClass I (k + 1) (x.2 j) =
                -(x.1 • toricNumeratorClass I 0 1 +
                  ∑ i ∈ Finset.univ.erase j,
                    toricComplementClass I (i.val + 1) (x.2 i)) := by
              change x.1 • toricNumeratorClass I 0 1 + _ = 0 at hx
              rw [← he] at hx
              change x.1 • toricNumeratorClass I 0 1 +
                (_ + toricComplementClass I (k + 1) (x.2 j)) = 0 at hx
              exact eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using hx)
            rw [hz]
            exact (toricPoleFiltration I k).neg_mem hlower
          have hjzero : x.2 j = 0 := toricComplementClass_symbol_injective I
            hcheck hcomp (k + 1) (by omega) hm (x.2 j) (by simpa using hj)
          apply ih (by omega) x _ hx
          intro i hi
          by_cases he : i = j
          · subst i
            exact hjzero
          · exact htail i (by
              have hv : i.val ≠ k := fun hk => he (Fin.ext hk)
              omega)
    intro x hx
    exact hind I.N le_rfl x (fun j hj => False.elim (by omega)) hx
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hcomp.bounded]
    apply Submodule.span_le.mpr
    rintro x ⟨m, hm, g, rfl⟩
    exact toricOpenPresentation_lowPole I m hm g

end Projective.VerifiedAlgorithm
