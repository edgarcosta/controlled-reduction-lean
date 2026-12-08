import PoleReduction.Algorithm.ToricOpenPresentation
import PoleReduction.Toric.ToricTheorem
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Computed integral coordinates on open Laurent cohomology

The ambient logarithmic volume comes first, followed by the selected numerators
in pole and monomial order. The checked presentation proves these actual classes
form a basis. Its integral span is the bounded-pole lattice since the reduction
divisions at poles 2 through N are units when p > N.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Module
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

/-- Transport numerators to the existing top-degree convention. -/
def toricTopNumerator : AddMonoidAlgebra W (Fin I.N -> Int) ≃ₐ[W]
    AddMonoidAlgebra W (Fin (I.N - 1 + 1) -> Int) :=
  laurentDimensionEquiv W (Nat.sub_add_cancel I.dimension_pos).symm

@[simp] theorem toricTopNumerator_equation :
    toricTopNumerator I (toricLift I) = toricTopEquation I := by
  exact laurentDimensionEquiv_apply W _ _

theorem toricTopNumerator_supported (m : Nat)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) :
    SupportedIn (newtonPolytope (toricTopEquation I)) m (toricTopNumerator I g) ↔
      SupportedIn (newtonPolytope I.equation) m g := by
  rw [← toricTopNumerator_equation]
  have he : ∀ {a b : Nat} (h : a = b) (f g : AddMonoidAlgebra W (Fin a -> Int)),
      SupportedIn (newtonPolytope (laurentDimensionEquiv W h f)) m
          (laurentDimensionEquiv W h g) ↔
        SupportedIn (newtonPolytope f) m g := by
    intro a b h f g
    subst b
    rfl
  rw [toricTopNumerator, he, (toricLift_newton I).1]

@[simp] theorem toricTopNumerator_class (m : Nat)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) :
    laurentPoleClass K (toricTopEquation I) (toricTopNumerator I g) m =
      toricNumeratorClass I m g := rfl

/-- Pole zero is separate; positive poles retain the selected row order. -/
abbrev ComputedToricIndex := Option (Σ j : Fin I.N, ToricComplementRows I (j.val + 1))

instance : LinearOrder (ComputedToricIndex I) :=
  LinearOrder.lift'
    (fun i : ComputedToricIndex I => toLex (match i with
      | none => (0, 0)
      | some ⟨j, row⟩ => (j.val + 1, row.val.val))) (by
    intro i j h
    cases i with
    | none => cases j with
      | none => rfl
      | some j =>
        have he := congrArg Prod.fst h
        change 0 = j.1.val + 1 at he
        omega
    | some i => cases j with
      | none =>
        have he := congrArg Prod.fst h
        change i.1.val + 1 = 0 at he
        omega
      | some j =>
        have hij : i.1 = j.1 := Fin.ext (by
          have he := congrArg Prod.fst h
          change i.1.val + 1 = j.1.val + 1 at he
          omega)
        rcases i with ⟨i, x⟩
        rcases j with ⟨j, y⟩
        dsimp at hij
        subst j
        congr 2
        exact Subtype.ext (Fin.ext (congrArg Prod.snd h)))

def computedToricPole : ComputedToricIndex I -> Nat
  | none => 0
  | some ⟨j, _⟩ => j.val + 1

/-- Coordinates on each complement use the already computed matrix inverse. -/
def computedToricComplementEquiv (m : Nat) :
    (ToricComplementRows I m -> W) ≃ₗ[W] computedToricComplements I m :=
  (computedComplementEquiv C (toricRelationMatrix I (toricLift I) m)).trans
    ((supportedCoordinates I W m).submoduleMap
      (computedIntegralComplement C (toricRelationMatrix I (toricLift I) m)))

def computedToricComplementBasis (m : Nat) :
    Basis (ToricComplementRows I m) W (computedToricComplements I m) :=
  (Pi.basisFun W _).map (computedToricComplementEquiv I m)

theorem computedToricComplementBasis_numerator (m : Nat) (row : ToricComplementRows I m) :
    (computedToricComplementBasis I m row).val.val =
      AddMonoidAlgebra.single ((laurentMonomials I m).get row.val) 1 := by
  classical
  change (supportedSynthesis I W m
    ((complementColumns C (toricRelationMatrix I (toricLift I) m)).mulVec
      ((Pi.basisFun W _) row))).val = _
  rw [Pi.basisFun_apply]
  have he : (complementColumns C (toricRelationMatrix I (toricLift I) m)).mulVec
      (Pi.single row 1) = Pi.single row.val 1 := by
    ext i
    simp [complementColumns, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply]
  rw [he]
  simp [supportedSynthesis, Pi.single_apply, apply_ite]

def computedToricNumerator : ComputedToricIndex I ->
    AddMonoidAlgebra W (Fin (I.N - 1 + 1) -> Int)
  | none => 1
  | some ⟨j, row⟩ => toricTopNumerator I
      (computedToricComplementBasis I (j.val + 1) row).val.val

private def ambientIndexEquiv (α : Type) : Unit ⊕ α ≃ Option α :=
  ((Equiv.optionEquivSumPUnit α).trans (Equiv.sumComm α Unit)).symm

def computedToricPresentationBasis :
    Basis (ComputedToricIndex I) K (ToricOpenPresentationSpace I) :=
  ((Basis.singleton Unit K).prod (Pi.basis (fun j : Fin I.N =>
    (computedToricComplementBasis I (j.val + 1)).baseChange K))).reindex
      (ambientIndexEquiv _)

theorem computedToricComplementBasis_coordinates (m : Nat)
    (b : supportedNumeratorSpace I W m) (row : ToricComplementRows I m) :
    (computedToricComplementBasis I m).repr (computedToricRemainder I m b) row =
      computedToricRemainderCoordinates I m b row := by
  have he : computedToricRemainder I m b =
      computedToricComplementEquiv I m (computedToricRemainderCoordinates I m b) := rfl
  rw [he]
  simp [computedToricComplementBasis]

/-- Embed the computed remainder coordinates at their specified positive pole. -/
def computedToricSplitCoordinates (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1)) : ComputedToricIndex I →₀ W :=
  Finsupp.embDomain ((Function.Embedding.sigmaMk j).trans Function.Embedding.some)
    (Finsupp.equivFunOnFinite.symm (computedToricRemainderCoordinates I (j.val + 1) b))

theorem computedToricSplitCoordinates_pole (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1))
    (i : ComputedToricIndex I) (hi : i ∈ (computedToricSplitCoordinates I j b).support) :
    computedToricPole I i = j.val + 1 := by
  rw [computedToricSplitCoordinates, Finsupp.support_embDomain] at hi
  obtain ⟨row, _, rfl⟩ := Finset.mem_map.mp hi
  rfl

theorem computedToricSplitCoordinates_sum (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1)) :
    (computedToricSplitCoordinates I j b).sum (fun i c => c • computedToricNumerator I i) =
      toricTopNumerator I (computedToricRemainder I (j.val + 1) b).val.val := by
  classical
  rw [computedToricSplitCoordinates, Finsupp.sum_embDomain]
  rw [Finsupp.sum_fintype _ _ (fun _ => by exact zero_smul W _)]
  have he := congrArg (fun x : computedToricComplements I (j.val + 1) =>
    toricTopNumerator I x.val.val)
      ((computedToricComplementBasis I (j.val + 1)).sum_repr
        (computedToricRemainder I (j.val + 1) b))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    computedToricComplementBasis_coordinates, Finsupp.coe_equivFunOnFinite_symm,
    Function.Embedding.trans_apply, Function.Embedding.some_apply,
    Function.Embedding.sigmaMk_apply, computedToricNumerator] using he

theorem computedToricNumerator_supported (i : ComputedToricIndex I) :
    SupportedIn (newtonPolytope (toricTopEquation I)) (computedToricPole I i)
      (computedToricNumerator I i) := by
  cases i with
  | none =>
    change SupportedIn _ 0 1
    rw [← map_one (toricTopNumerator I), toricTopNumerator_supported]
    exact one_mem_supportedNumeratorSpace I W
  | some i =>
    exact (toricTopNumerator_supported I _ _).mpr
      (computedToricComplementBasis I _ i.2).val.property

theorem computedToricPole_le (i : ComputedToricIndex I) :
    computedToricPole I i <= I.N - 1 + 1 := by
  rw [Nat.sub_add_cancel I.dimension_pos]
  cases i with
  | none => exact Nat.zero_le _
  | some i => exact Nat.succ_le_of_lt i.1.isLt

private theorem topNumerator_relation
    (g : Fin I.N -> AddMonoidAlgebra W (Fin I.N -> Int)) :
    toricTopNumerator I (∑ i, g i * logDeriv i (toricLift I)) =
      ∑ i : Fin (I.N - 1 + 1),
        toricTopNumerator I (g (Fin.cast (Nat.sub_add_cancel I.dimension_pos) i)) *
          logarithmicDerivative i (toricTopEquation I) := by
  have ht := laurentDimensionEquiv_relation_sum W
    (Nat.sub_add_cancel I.dimension_pos).symm (toricLift I) g
  change toricTopNumerator I _ = ∑ i,
    toricTopNumerator I (g (Fin.cast (Nat.sub_add_cancel I.dimension_pos) i)) *
      logDeriv i (toricTopNumerator I (toricLift I)) at ht
  rw [toricTopNumerator_equation] at ht
  exact ht

theorem computedToricSplit (j : Fin I.N)
    (b : supportedNumeratorSpace I W (j.val + 1)) :
    toricTopNumerator I b.val =
      (computedToricSplitCoordinates I j b).sum (fun i c => c • computedToricNumerator I i) +
        toricTopEquation I * toricTopNumerator I
          (computedToricDivisionCoefficients I (j.val + 1) b none).val +
        if j.val + 1 = 1 then 0 else ∑ i : Fin (I.N - 1 + 1),
          toricTopNumerator I (computedToricDivisionCoefficients I (j.val + 1) b
            (some (Fin.cast (Nat.sub_add_cancel I.dimension_pos) i))).val *
              logarithmicDerivative i (toricTopEquation I) := by
  rw [computedToricSplitCoordinates_sum, computedToricDecomposition I _ (by omega) b,
    map_add, map_add, map_mul, toricTopNumerator_equation]
  congr 1
  split_ifs
  · exact map_zero _
  · exact topNumerator_relation I _

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)

def computedToricCohomologyBasis :
    Basis (ComputedToricIndex I) K (ToricOpenCohomology I) :=
  (computedToricPresentationBasis I).map
    (LinearEquiv.ofBijective (toricOpenPresentation I)
      (toricOpenPresentation_bijective I hcheck hcomp))

theorem computedToricCohomologyBasis_represents (i : ComputedToricIndex I) :
    computedToricCohomologyBasis I hcheck hcomp i =
      laurentPoleClass K (toricTopEquation I)
        (computedToricNumerator I i) (computedToricPole I i) := by
  classical
  cases i with
  | none =>
    simp [computedToricCohomologyBasis, computedToricPresentationBasis,
      Basis.reindex_apply, ambientIndexEquiv, computedToricNumerator, computedToricPole]
  | some i =>
    rcases i with ⟨j, row⟩
    simp [computedToricCohomologyBasis, computedToricPresentationBasis,
      Basis.reindex_apply, ambientIndexEquiv, computedToricNumerator, computedToricPole]

/-- The actual basis and its integral splitting witnesses are computed above. -/
def computedToricBasis : IntegralToricBasis K (toricTopEquation I) (ComputedToricIndex I) where
  pole := computedToricPole I
  numerator := computedToricNumerator I
  supported := computedToricNumerator_supported I
  pole_le := computedToricPole_le I
  basis := computedToricCohomologyBasis I hcheck hcomp
  represents := computedToricCohomologyBasis_represents I hcheck hcomp
  constant := ⟨Finsupp.single none 1, by simp [computedToricPole], by
    simp [computedToricNumerator]⟩
  split := by
    intro k hk hkN h hh
    let b : supportedNumeratorSpace I W k :=
      ⟨(toricTopNumerator I).symm h, (toricTopNumerator_supported I k _).mp (by
        change SupportedIn _ k ((toricTopNumerator I) ((toricTopNumerator I).symm h))
        rw [AlgEquiv.apply_symm_apply]
        exact hh)⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let j : Fin I.N := ⟨k, by have := I.dimension_pos; omega⟩
    refine ⟨computedToricSplitCoordinates I j b,
      toricTopNumerator I (computedToricDivisionCoefficients I (k + 1) b none).val,
      fun i => toricTopNumerator I (computedToricDivisionCoefficients I (k + 1) b
        (some (Fin.cast (Nat.sub_add_cancel I.dimension_pos) i))).val,
      computedToricSplitCoordinates_pole I j b, ?_, ?_, ?_⟩
    · exact (toricTopNumerator_supported I _ _).mpr
        (computedToricDivisionCoefficients I (k + 1) b none).property
    · intro i
      exact (toricTopNumerator_supported I _ _).mpr
        (computedToricDivisionCoefficients I (k + 1) b _).property
    · simpa only [b, AlgEquiv.apply_symm_apply] using computedToricSplit I j b

theorem computedToricBasis_ambient_coordinates :
    (computedToricBasis I hcheck hcomp).basis.repr
      (laurentPoleClass K (toricTopEquation I) 1 0) = Finsupp.single none 1 := by
  have he := (computedToricBasis I hcheck hcomp).represents none
  change (computedToricBasis I hcheck hcomp).basis none =
    laurentPoleClass K (toricTopEquation I) 1 0 at he
  rw [← he, Basis.repr_self]

/-- The pole classes, ambient coordinate, and splitting maps are specified together. -/
theorem computedToricBasis_spec :
    (computedToricBasis I hcheck hcomp).pole = computedToricPole I ∧
    (computedToricBasis I hcheck hcomp).numerator = computedToricNumerator I ∧
    (computedToricBasis I hcheck hcomp).basis = computedToricCohomologyBasis I hcheck hcomp ∧
    (∀ i, (computedToricBasis I hcheck hcomp).basis i =
      laurentPoleClass K (toricTopEquation I) (computedToricNumerator I i)
        (computedToricPole I i)) ∧
    (computedToricBasis I hcheck hcomp).basis.repr
      (laurentPoleClass K (toricTopEquation I) 1 0) = Finsupp.single none 1 ∧
    (∀ (j : Fin I.N) (row : ToricComplementRows I (j.val + 1)),
      computedToricNumerator I (some ⟨j, row⟩) = toricTopNumerator I
        (AddMonoidAlgebra.single ((laurentMonomials I (j.val + 1)).get row.val) 1)) ∧
    (Finsupp.single none (1 : W)).sum (fun i c => c • computedToricNumerator I i) = 1 ∧
    (∀ (j : Fin I.N) (b : supportedNumeratorSpace I W (j.val + 1)),
      (∀ i ∈ (computedToricSplitCoordinates I j b).support,
        (computedToricBasis I hcheck hcomp).pole i = j.val + 1) ∧
      toricTopNumerator I b.val =
        (computedToricSplitCoordinates I j b).sum (fun i c => c • computedToricNumerator I i) +
          toricTopEquation I * toricTopNumerator I
            (computedToricDivisionCoefficients I (j.val + 1) b none).val +
          if j.val + 1 = 1 then 0 else ∑ i : Fin (I.N - 1 + 1),
            toricTopNumerator I (computedToricDivisionCoefficients I (j.val + 1) b
              (some (Fin.cast (Nat.sub_add_cancel I.dimension_pos) i))).val *
                logarithmicDerivative i (toricTopEquation I)) := by
  refine ⟨rfl, rfl, rfl, (computedToricBasis I hcheck hcomp).represents,
    computedToricBasis_ambient_coordinates I hcheck hcomp, ?_, ?_, ?_⟩
  · intro j row
    exact congrArg (toricTopNumerator I) (computedToricComplementBasis_numerator I _ row)
  · simp [computedToricNumerator]
  · intro j b
    exact ⟨computedToricSplitCoordinates_pole I j b, computedToricSplit I j b⟩

/-- The integral span retains the ambient volume and all selected positive poles. -/
def toricOpenLattice : Submodule W (ToricOpenCohomology I) :=
  Submodule.span W (Set.range fun i : ComputedToricIndex I =>
    laurentPoleClass K (toricTopEquation I) (computedToricNumerator I i) (computedToricPole I i))

include hcheck hcomp in
/-- The input condition p > N makes every low-pole reduction division integral. -/
theorem toricOpenLattice_eq_boundedPole : toricOpenLattice I = toricPoleLattice I := by
  classical
  let B := computedToricBasis I hcheck hcomp
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨computedToricPole I i, computedToricNumerator I i,
      (by simpa only [Nat.sub_add_cancel I.dimension_pos] using computedToricPole_le I i),
      computedToricNumerator_supported I i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, g, hm, hg, rfl⟩
    have hc := integralCoordinates_supported K (toricTopEquation I) B C.p
      (fun k hk => Projective.DifferentialForms.witt_natCast_isUnit_of_not_dvd k hk)
      (by have := I.characteristic_gt; have := I.dimension_pos; omega) m
      (by have := I.dimension_pos; omega) g hg
    choose a ha using hc
    rw [← B.basis.sum_repr (laurentPoleClass K (toricTopEquation I) g m)]
    apply Submodule.sum_mem
    intro i _
    rw [← ha i]
    exact (toricOpenLattice I).smul_mem (a i)
      (Submodule.subset_span ⟨i, (B.represents i).symm⟩)

private theorem topEquation_geometry :
    toricTopEquation I ≠ 0 ∧ FaceNondegenerate (toricTopEquation I) ∧
      ∀ v, v ∈ (toricTopEquation I).coeff.support ->
        exponentPoint v ∈ (newtonPolytope (toricTopEquation I)).extremePoints Real ->
          IsUnit ((toricTopEquation I).coeff v) := by
  have hne : toricLift I ≠ 0 := by
    intro hz
    have hr := toricLift_residue I
    rw [hz, map_zero] at hr
    obtain ⟨x, hx⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top Real
      (Fin I.N -> Real) (Fin I.N -> Real) I.full_dimensional
    simp [← hr, newtonPolytope] at hx
  have he : ∀ {a b : Nat} (h : a = b) (f : AddMonoidAlgebra W (Fin a -> Int)),
      f ≠ 0 -> FaceNondegenerate f ->
      (∀ v, v ∈ f.coeff.support -> exponentPoint v ∈ (newtonPolytope f).extremePoints Real ->
        IsUnit (f.coeff v)) ->
      laurentDimensionEquiv W h f ≠ 0 ∧ FaceNondegenerate (laurentDimensionEquiv W h f) ∧
        ∀ v, v ∈ (laurentDimensionEquiv W h f).coeff.support ->
          exponentPoint v ∈ (newtonPolytope (laurentDimensionEquiv W h f)).extremePoints Real ->
            IsUnit ((laurentDimensionEquiv W h f).coeff v) := by
    intro a b h f h0 hf hv
    subst b
    exact ⟨h0, hf, hv⟩
  rw [← toricTopNumerator_equation]
  exact he _ _ hne (toricLift_faceNondegenerate I) (toricLift_newton I).2

/-- The geometric pole bound clears coordinates in the constructed basis by e_N(m). -/
theorem computedToricCoordinates
    (g : AddMonoidAlgebra W (Fin (I.N - 1 + 1) -> Int)) (m : Nat)
    (hg : SupportedIn (newtonPolytope (toricTopEquation I)) m g) (i : ComputedToricIndex I) :
    ∃ a : W, algebraMap W K a = (computedToricBasis I hcheck hcomp).basis.repr
      ((C.p : K) ^ poleExponent C.p I.N m •
        laurentPoleClass K (toricTopEquation I) g m) i := by
  obtain ⟨h0, hf, hv⟩ := topEquation_geometry I
  simpa only [Nat.sub_add_cancel I.dimension_pos] using
    toric_coordinates K (toricTopEquation I) h0 hf hv C.p
      (fun k hk => Projective.DifferentialForms.witt_natCast_isUnit_of_not_dvd k hk)
      (by have := I.characteristic_gt; have := I.dimension_pos; omega)
      (computedToricBasis I hcheck hcomp) g m hg i

end Projective.VerifiedAlgorithm
