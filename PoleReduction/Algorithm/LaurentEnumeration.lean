import PoleReduction.Algorithm.ToricInput
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Interval
import Mathlib.Order.PiLex
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Ordered Laurent numerator coordinates

Integer boxes and facet inequalities enumerate the lattice points of each
Newton dilation. Pole zero has the single exponent zero. Strict inequalities
for nonzero facet normals enumerate the topological interior.
-/

namespace Projective.VerifiedAlgorithm

open Projective.Toric
open scoped BigOperators Pointwise

variable {C : CoefficientInput} (I : ToricInput C)

/-- The specified integer box, scaled by the pole order. -/
def laurentBox (m : Nat) : Finset (Fin I.N -> Int) :=
  Fintype.piFinset fun i => Finset.Icc ((m : Int) * I.lower i) ((m : Int) * I.upper i)

/-- Test the supplied inequalities using integer arithmetic. -/
def laurentInequalities (m : Nat) (u : Fin I.N -> Int) : Prop :=
  forall j, dotProduct (I.facetNormal j) u <= (m : Int) * I.facetBound j

instance (m : Nat) (u : Fin I.N -> Int) : Decidable (laurentInequalities I m u) :=
  inferInstanceAs (Decidable (forall j,
    dotProduct (I.facetNormal j) u <= (m : Int) * I.facetBound j))

private instance lexDecidable (N : Nat) :
    DecidableRel (fun u v : Fin N -> Int => toLex u <= toLex v) :=
  fun u v => decidable_of_iff
    (u = v ∨ exists i, (forall j, j < i -> u j = v j) /\ u i < v i) (by
      change _ <-> toLex u <= toLex v
      rw [le_iff_eq_or_lt]
      rfl)

private instance lexAntisymm (N : Nat) :
    Std.Antisymm (fun u v : Fin N -> Int => toLex u <= toLex v) :=
  ⟨fun _ _ h h' => congrArg ofLex (le_antisymm h h')⟩

private instance lexTrans (N : Nat) :
    IsTrans (Fin N -> Int) (fun u v => toLex u <= toLex v) :=
  ⟨fun _ _ _ => le_trans⟩

private instance lexTotal (N : Nat) :
    Std.Total (fun u v : Fin N -> Int => toLex u <= toLex v) :=
  ⟨fun u v => le_total (toLex u) (toLex v)⟩

/-- Lattice points in the supplied box, sorted in coordinate lexicographic order. -/
def laurentMonomials (m : Nat) : List (Fin I.N -> Int) :=
  ((laurentBox I m).filter (laurentInequalities I m)).sort
    (fun u v => toLex u <= toLex v)

theorem laurentMonomials_nodup (m : Nat) : (laurentMonomials I m).Nodup :=
  Finset.sort_nodup _ _

theorem laurentMonomials_ordered (m : Nat) :
    (laurentMonomials I m).Pairwise (fun u v => toLex u <= toLex v) :=
  Finset.pairwise_sort _ _

private theorem dot_cast (a u : Fin I.N -> Int) :
    dotProduct (exponentPoint a) (exponentPoint u) = (dotProduct a u : Int) := by
  simp [dotProduct, exponentPoint, Int.cast_sum, Int.cast_mul]

/-- Positive dilations scale the constants in the input inequalities. -/
theorem laurentDilation_inequalities {m : Nat} (hm : 0 < m) (x : Fin I.N -> Real) :
    Membership.mem ((m : Real) • newtonPolytope I.equation) x <->
      forall j, dotProduct (exponentPoint (I.facetNormal j)) x <=
        (m : Real) * (I.facetBound j : Real) := by
  have hm' : (0 : Real) < m := by exact_mod_cast hm
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have h := hy
    rw [I.inequalities_valid] at h
    simpa only [dotProduct_smul, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (h j) hm'.le
  · intro hx
    refine ⟨(m : Real)⁻¹ • x, ?_, smul_inv_smul₀ hm'.ne' x⟩
    rw [I.inequalities_valid]
    intro j
    simp only [dotProduct_smul, smul_eq_mul]
    exact (inv_mul_le_iff₀ hm').mpr (hx j)

/-- Every lattice point of the dilation lies in the scaled integer box. -/
theorem laurentBox_complete (m : Nat) (u : Fin I.N -> Int)
    (hu : Membership.mem ((m : Real) • newtonPolytope I.equation) (exponentPoint u)) :
    Membership.mem (laurentBox I m) u := by
  rcases hu with ⟨x, hx, he⟩
  rw [laurentBox, Fintype.mem_piFinset]
  intro i
  have h := I.box_valid x hx i
  have hei := congrFun he i
  change (m : Real) * x i = (u i : Real) at hei
  have hm : (0 : Real) <= m := Nat.cast_nonneg _
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (show (m : Real) * (I.lower i : Real) <= (u i : Real) by
      rw [<- hei]
      exact mul_le_mul_of_nonneg_left h.1 hm)
  · exact_mod_cast (show (u i : Real) <= (m : Real) * (I.upper i : Real) by
      rw [<- hei]
      exact mul_le_mul_of_nonneg_left h.2 hm)

/-- Enumeration agrees with the actual Newton dilation, also at pole zero. -/
theorem laurentMonomials_complete (m : Nat) (u : Fin I.N -> Int) :
    Membership.mem (laurentMonomials I m) u <->
      Membership.mem ((m : Real) • newtonPolytope I.equation) (exponentPoint u) := by
  rw [laurentMonomials, Finset.mem_sort, Finset.mem_filter]
  by_cases hm : m = 0
  · subst m
    have hne := AffineSubspace.nonempty_of_affineSpan_eq_top Real
      (Fin I.N -> Real) (Fin I.N -> Real) I.full_dimensional
    simp only [laurentBox, Nat.cast_zero, zero_mul, Finset.Icc_self,
      Fintype.piFinset_singleton, Finset.mem_singleton, laurentInequalities,
      Set.zero_smul_set hne]
    constructor
    · rintro ⟨rfl, _⟩
      exact funext (fun _ => Int.cast_zero)
    · intro h
      have hu : u = 0 := by
        funext i
        have := congrFun (Set.mem_singleton_iff.mp h) i
        simpa [exponentPoint] using this
      subst u
      exact ⟨rfl, by simp [dotProduct]⟩
  · rw [laurentDilation_inequalities I (Nat.pos_of_ne_zero hm)]
    have hcast : (forall j, dotProduct (exponentPoint (I.facetNormal j)) (exponentPoint u) <=
        (m : Real) * (I.facetBound j : Real)) <-> laurentInequalities I m u := by
      unfold laurentInequalities
      simp only [dot_cast]
      constructor <;> intro h j <;> exact_mod_cast h j
    rw [hcast]
    exact ⟨And.right, fun h => ⟨laurentBox_complete I m u
      ((laurentDilation_inequalities I (Nat.pos_of_ne_zero hm) _).mpr (hcast.mpr h)), h⟩⟩

/-- Strict facet tests, retaining any constant inequalities in the presentation. -/
def interiorInequalities (m : Nat) (u : Fin I.N -> Int) : Prop :=
  forall j, if I.facetNormal j = 0 then 0 <= (m : Int) * I.facetBound j
    else dotProduct (I.facetNormal j) u < (m : Int) * I.facetBound j

instance (m : Nat) (u : Fin I.N -> Int) : Decidable (interiorInequalities I m u) :=
  inferInstanceAs (Decidable (forall j, if I.facetNormal j = 0 then
    0 <= (m : Int) * I.facetBound j else
      dotProduct (I.facetNormal j) u < (m : Int) * I.facetBound j))

/-- Interior lattice points in the same order; the zero dilation has empty interior. -/
def interiorMonomials (m : Nat) : List (Fin I.N -> Int) :=
  if m = 0 then [] else (laurentMonomials I m).filter (interiorInequalities I m)

theorem interiorMonomials_nodup (m : Nat) : (interiorMonomials I m).Nodup := by
  unfold interiorMonomials
  split
  · exact List.nodup_nil
  · exact (laurentMonomials_nodup I m).filter _

theorem interiorMonomials_ordered (m : Nat) :
    (interiorMonomials I m).Pairwise (fun u v => toLex u <= toLex v) := by
  unfold interiorMonomials
  split
  · exact List.Pairwise.nil
  · exact (laurentMonomials_ordered I m).filter _

private theorem interior_halfspace (a : Fin I.N -> Int) (b : Real) :
    interior {x : Fin I.N -> Real | dotProduct (exponentPoint a) x <= b} =
      {x | if a = 0 then 0 <= b else dotProduct (exponentPoint a) x < b} := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : 0 <= b <;> simp [exponentPoint, dotProduct, hb]
  · let l : ContinuousLinearMap (RingHom.id Real) (Fin I.N -> Real) Real :=
      { toFun := dotProduct (exponentPoint a)
        map_add' := dotProduct_add _
        map_smul' := by intro c x; simp [dotProduct_smul]
        cont := by unfold dotProduct; fun_prop }
    have hl : Function.Surjective l := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      have hi' : (a i : Real) ≠ 0 := by exact_mod_cast hi
      intro y
      refine ⟨Pi.single i (y / (a i : Real)), ?_⟩
      change dotProduct (exponentPoint a) (Pi.single i (y / (a i : Real))) = y
      simp [dotProduct, exponentPoint, Pi.single_apply, mul_div_cancel₀ _ hi']
    have h := l.interior_preimage hl (Set.Iic b)
    simpa only [Set.preimage, Set.mem_Iic, Set.mem_Iio, interior_Iic, ha, ite_false, l,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] using h

private theorem interior_dilation {m : Nat} (hm : 0 < m) :
    interior ((m : Real) • newtonPolytope I.equation) =
      {x | forall j, if I.facetNormal j = 0 then 0 <= (m : Real) * I.facetBound j
        else dotProduct (exponentPoint (I.facetNormal j)) x <
          (m : Real) * I.facetBound j} := by
  have he : (m : Real) • newtonPolytope I.equation =
      ⋂ j, {x | dotProduct (exponentPoint (I.facetNormal j)) x <=
        (m : Real) * I.facetBound j} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, laurentDilation_inequalities I hm]
  rw [he, interior_iInter_of_finite]
  simp_rw [interior_halfspace]
  ext x
  simp

/-- The strict enumeration is exactly the topological interior lattice points. -/
theorem interiorMonomials_complete (m : Nat) (u : Fin I.N -> Int) :
    Membership.mem (interiorMonomials I m) u <->
      Membership.mem (interior ((m : Real) • newtonPolytope I.equation))
        (exponentPoint u) := by
  by_cases hm : m = 0
  · subst m
    let : Nonempty (Fin I.N) := ⟨⟨0, I.dimension_pos⟩⟩
    have hne := AffineSubspace.nonempty_of_affineSpan_eq_top Real
      (Fin I.N -> Real) (Fin I.N -> Real) I.full_dimensional
    have hz : (0 : Set (Fin I.N -> Real)) = {0} := rfl
    simp [interiorMonomials, Set.zero_smul_set hne, hz, interior_singleton]
  · rw [interiorMonomials, ite_eq_right hm, List.mem_filter]
    simp only [decide_eq_true_eq]
    have ht : Membership.mem (interior ((m : Real) • newtonPolytope I.equation))
        (exponentPoint u) <-> interiorInequalities I m u := by
      rw [interior_dilation I (Nat.pos_of_ne_zero hm)]
      change (forall j, _) <-> forall j, _
      apply forall_congr'
      intro j
      by_cases hj : I.facetNormal j = 0 <;>
        simp only [hj, ite_true, ite_false, dot_cast] <;> norm_cast
    rw [<- ht, laurentMonomials_complete]
    exact ⟨And.right, fun h => ⟨interior_subset h, h⟩⟩

/-- The zero exponent is retained at pole zero. -/
theorem laurentMonomials_zero : laurentMonomials I 0 = [0] := by
  have hb : laurentBox I 0 = {0} := by
    simp only [laurentBox, Nat.cast_zero, zero_mul, Finset.Icc_self,
      Fintype.piFinset_singleton]
    rfl
  have hi : laurentInequalities I 0 0 := by simp [laurentInequalities, dotProduct]
  simp only [laurentMonomials, hb, Finset.filter_singleton, hi, ite_true,
    Finset.sort_singleton]

noncomputable section

variable (R : Type*) [CommRing R]

/-- The existing Laurent algebra restricted by the Newton support condition. -/
def supportedNumeratorSpace (m : Nat) :
    Submodule R (AddMonoidAlgebra R (Fin I.N -> Int)) :=
  AddMonoidAlgebra.supported R R
    {u | Membership.mem ((m : Real) • newtonPolytope I.equation) (exponentPoint u)}

theorem mem_supportedNumeratorSpace (m : Nat)
    (g : AddMonoidAlgebra R (Fin I.N -> Int)) :
    Membership.mem (supportedNumeratorSpace I R m) g <->
      SupportedIn (newtonPolytope I.equation) m g := Iff.rfl

/-- The constant numerator belongs to pole zero. -/
theorem one_mem_supportedNumeratorSpace :
    Membership.mem (supportedNumeratorSpace I R 0) 1 := by
  intro u hu
  have he : u = 0 := by
    change Membership.mem (Finsupp.single (0 : Fin I.N -> Int) (1 : R)).support u at hu
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  exact (laurentMonomials_complete I 0 0).mp (by rw [laurentMonomials_zero]; simp)

/-- Synthesis forms the finite Laurent sum at the displayed exponents. -/
def supportedSynthesis (m : Nat) (c : Fin (laurentMonomials I m).length -> R) :
    supportedNumeratorSpace I R m :=
  ⟨Finset.univ.sum (fun i => AddMonoidAlgebra.single ((laurentMonomials I m).get i) (c i)), by
    apply Submodule.sum_mem
    intro i _
    change forall u,
      Membership.mem (Finsupp.single ((laurentMonomials I m).get i) (c i)).support u -> _
    intro u hu
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst u
    exact (laurentMonomials_complete I m _).mp (List.get_mem _ i)⟩

theorem supportedSynthesis_coeff (m : Nat) (c : Fin (laurentMonomials I m).length -> R)
    (j : Fin (laurentMonomials I m).length) :
    (supportedSynthesis I R m c).val.coeff ((laurentMonomials I m).get j) = c j := by
  classical
  have hi (i : Fin (laurentMonomials I m).length) :
      (laurentMonomials I m).get i = (laurentMonomials I m).get j <-> i = j :=
    (laurentMonomials_nodup I m).get_inj_iff
  simp only [supportedSynthesis, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hi, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Coefficients and finite Laurent sums are inverse support-preserving maps. -/
def supportedCoordinates (m : Nat) :
    LinearEquiv (RingHom.id R) (Fin (laurentMonomials I m).length -> R)
      (supportedNumeratorSpace I R m) where
  toFun := supportedSynthesis I R m
  invFun g i := g.val.coeff ((laurentMonomials I m).get i)
  left_inv c := by
    funext i
    exact supportedSynthesis_coeff I R m c i
  right_inv g := by
    classical
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro u
    by_cases hu : Membership.mem (laurentMonomials I m) u
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
      rw [<- hi, supportedSynthesis_coeff]
    · have hz (b : supportedNumeratorSpace I R m) : b.val.coeff u = 0 := by
        by_contra hb
        exact hu ((laurentMonomials_complete I m u).mpr
          (b.property (Finsupp.mem_support_iff.mpr hb)))
      rw [hz, hz]
  map_add' c d := by
    apply Subtype.ext
    simp [supportedSynthesis, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    simp [supportedSynthesis, Finset.smul_sum, AddMonoidAlgebra.smul_single]

@[simp]
theorem supportedCoordinates_coeff (m : Nat)
    (c : Fin (laurentMonomials I m).length -> R)
    (i : Fin (laurentMonomials I m).length) :
    (supportedCoordinates I R m c).val.coeff ((laurentMonomials I m).get i) = c i :=
  supportedSynthesis_coeff I R m c i

@[simp]
theorem supportedCoordinates_symm_apply (m : Nat)
    (g : supportedNumeratorSpace I R m) (i : Fin (laurentMonomials I m).length) :
    (supportedCoordinates I R m).symm g i =
      g.val.coeff ((laurentMonomials I m).get i) := rfl

end

end Projective.VerifiedAlgorithm
