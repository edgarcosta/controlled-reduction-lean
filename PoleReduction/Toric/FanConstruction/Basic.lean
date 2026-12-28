import PoleReduction.Toric.ToricFan
import PoleReduction.Toric.ToricSupport
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Data.Finset.Max

/-!
# Lattice cones and complete smooth fans

Lattice bases describe smooth cones, their intersections, and fan refinements.
The coordinate orthants give a complete fan. Star subdivision and integer weight
costs provide the data used to refine a fan to one adapted to finitely many weights.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
namespace Projective.ToricChart.FanConstruction

variable {I : Type u} [Fintype I] [DecidableEq I]
abbrev Lattice (I : Type u) := I -> Int
abbrev LatticeBasis (I : Type u) [Fintype I] := Module.Basis I Int (Lattice I)

def InCone (b : LatticeBasis I) (w : Lattice I) : Prop :=
  forall i, 0 <= b.repr w i

def Compatible (b c : LatticeBasis I) : Prop :=
  forall w, InCone b w -> InCone c w ->
    forall i, Not (Membership.mem (Set.range c) (b i)) -> b.repr w i = 0

structure Fan (I : Type u) [Fintype I] where
  cones : Finset (LatticeBasis I)
  inter : forall b, Membership.mem cones b -> forall c, Membership.mem cones c -> Compatible b c
  complete : forall w, exists b, Membership.mem cones b /\ InCone b w

def Refines (G F : Fan I) : Prop :=
  forall b, Membership.mem G.cones b -> exists c, Membership.mem F.cones c /\
    forall w, InCone b w -> InCone c w

def Coherent (b : LatticeBasis I) (u : Lattice I) : Prop :=
  (forall i, 0 <= dotProduct u (b i)) \/ (forall i, dotProduct u (b i) <= 0)

def Adapted (F : Fan I) (U : Finset (Lattice I)) : Prop :=
  forall b, Membership.mem F.cones b -> forall u, Membership.mem U u -> Coherent b u

def addRay (b : LatticeBasis I) (i j : I) : LatticeBasis I := by
  classical
  exact if h : i = j then b else
    b.map (LinearEquiv.transvection (f := b.coord i) (v := b j)
      (by simp [Module.Basis.coord_apply, h]))

def HasRays (b : LatticeBasis I) (r s : Lattice I) : Prop :=
  Membership.mem (Set.range b) r /\ Membership.mem (Set.range b) s /\ Not (r = s)

def children (b : LatticeBasis I) (r s : Lattice I) : Finset (LatticeBasis I) := by
  classical
  exact if HasRays b r s then
    ((Finset.univ : Finset (Prod I I)).filter
      (fun ij => b ij.1 = r /\ b ij.2 = s /\ Not (ij.1 = ij.2))).biUnion
        (fun ij => {addRay b ij.1 ij.2, addRay b ij.2 ij.1})
  else {b}

def starCones (F : Fan I) (r s : Lattice I) : Finset (LatticeBasis I) := by
  classical
  exact F.cones.biUnion (fun b => children b r s)

def positivePeak (a : I -> Int) : Nat := Finset.univ.sup (fun i => (a i).toNat)
def negativePeak (a : I -> Int) : Nat := Finset.univ.sup (fun i => (-a i).toNat)
def width (a : I -> Int) : Nat := positivePeak a + negativePeak a
def extremeCount (a : I -> Int) : Nat := by
  classical
  exact (Finset.univ.filter (fun i => a i = (positivePeak a : Int) \/
    a i = -(negativePeak a : Int))).card
def score (a : I -> Int) : Nat := width a * (Fintype.card I + 1) + extremeCount a
def Mixed (a : I -> Int) : Prop := exists i j, 0 < a i /\ a j < 0
def weights (b : LatticeBasis I) (u : Lattice I) : I -> Int :=
  fun i => dotProduct u (b i)
def cost (F : Fan I) (u : Lattice I) : Nat :=
  F.cones.sum (fun b => 3 ^ score (weights b u))

def MaximalPair (F : Fan I) (u r s : Lattice I) : Prop :=
  (exists b, Membership.mem F.cones b /\ HasRays b r s) /\
  0 < dotProduct u r /\ dotProduct u s < 0 /\
  forall b, Membership.mem F.cones b -> Mixed (weights b u) ->
    width (weights b u) <= (dotProduct u r).toNat + (-dotProduct u s).toNat

def Differences (S : Finset (Lattice I)) : Finset (Lattice I) := by
  classical
  exact (S.product S).image (fun p => p.1 - p.2)

end Projective.ToricChart.FanConstruction

namespace Projective.ToricChart.FanConstruction

variable {I : Type u} [Fintype I] [DecidableEq I]

def orthantBasis (s : I -> Bool) : LatticeBasis I :=
  (Pi.basisFun Int I).unitsSMul (fun i => if s i then (1 : Units Int) else -1)

omit [DecidableEq I] in
theorem orthantBasis_repr (s : I -> Bool) (w : Lattice I) (i : I) :
    (orthantBasis s).repr w i = if s i then w i else -w i := by
  simp only [orthantBasis, Module.Basis.repr_unitsSMul, Pi.basisFun_repr]
  cases s i <;> simp [Units.smul_def]

theorem orthantBasis_compatible (s t : I -> Bool) :
    Compatible (orthantBasis s) (orthantBasis t) := by
  intro w hs ht i hi
  have hst : Not (s i = t i) := by
    intro h
    apply hi
    refine Exists.intro i ?_
    simp only [orthantBasis, Module.Basis.unitsSMul_apply, h]
  have hs' := hs i
  have ht' := ht i
  rw [orthantBasis_repr] at hs' ht'
  rw [orthantBasis_repr]
  cases hsi : s i <;> cases hti : t i <;> simp_all
  all_goals omega

def orthantFan (I : Type u) [Fintype I] [DecidableEq I] : Fan I := by
  classical
  refine {
    cones := Finset.univ.image (orthantBasis (I := I))
    inter := ?_
    complete := ?_
  }
  . intro b hb c hc
    cases Finset.mem_image.mp hb with
    | intro s hs =>
      cases Finset.mem_image.mp hc with
      | intro t ht =>
        rw [<- hs.2, <- ht.2]
        exact orthantBasis_compatible s t
  . intro w
    refine Exists.intro (orthantBasis (fun i => decide (0 <= w i))) (And.intro ?_ ?_)
    . exact Finset.mem_image.mpr (Exists.intro _ (And.intro (Finset.mem_univ _) rfl))
    . intro i
      rw [orthantBasis_repr]
      by_cases hi : 0 <= w i <;> simp [hi]
      omega

theorem orthants_exist (I : Type u) [Fintype I] [DecidableEq I] :
    Nonempty (Fan I) := by
  exact Nonempty.intro (orthantFan I)

theorem refines_trans (I : Type u) [Fintype I] [DecidableEq I] :
    forall (F G H : Fan I), Refines H G -> Refines G F -> Refines H F := by
  intro F G H hHG hGF b hb
  obtain ⟨c, hc, hbc⟩ := hHG b hb
  obtain ⟨d, hd, hcd⟩ := hGF c hc
  exact ⟨d, hd, fun w hw => hcd w (hbc w hw)⟩

theorem inCone_basis (b : LatticeBasis I) (i : I) : InCone b (b i) := by
  intro j
  simp only [Module.Basis.repr_self_apply]
  split <;> norm_num

omit [DecidableEq I] in
theorem dotProduct_eq_sum_repr (b : LatticeBasis I) (u w : Lattice I) :
    dotProduct u w = Finset.univ.sum (fun i => b.repr w i * dotProduct u (b i)) := by
  conv_lhs => rw [<- b.sum_repr w]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem coherent_of_cone_subset (b c : LatticeBasis I)
    (hbc : forall w, InCone b w -> InCone c w) (u : Lattice I)
    (hu : Coherent c u) : Coherent b u := by
  rcases hu with hu | hu
  . left
    intro i
    rw [dotProduct_eq_sum_repr c u (b i)]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hbc _ (inCone_basis b i) j) (hu j)
  . right
    intro i
    rw [dotProduct_eq_sum_repr c u (b i)]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hbc _ (inCone_basis b i) j) (hu j)

theorem adapted_of_refines (I : Type u) [Fintype I] [DecidableEq I] :
    forall (F G : Fan I) (U : Finset (Lattice I)),
      Refines G F -> Adapted F U -> Adapted G U := by
  intro F G U hGF hFU b hb u hu
  obtain ⟨c, hc, hbc⟩ := hGF b hb
  exact coherent_of_cone_subset b c hbc u (hFU c hc u hu)

end Projective.ToricChart.FanConstruction
