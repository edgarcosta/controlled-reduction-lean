import PoleReduction.DifferentialForms.CommonResidue.RecordedDescent
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Signed residues in the divisor total complex

The residue changes the sign of the exterior differential. Multiplying its
component in Cech degree `a` by `(-1)^a` therefore gives a map of total
complexes of degree minus one, with `Res T = -T Res`.
-/

noncomputable section
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Projective.CommonResidue.AdaptedCover
open FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

abbrev DivKCochain (a q : ℕ) := CechTotal.Cochain (fun q σ => C.DivK σ q) a q
abbrev DivKTotal (a q : ℕ) := CechTotal.Total (fun q σ => C.DivK σ q) a q
abbrev divKDelta := CechTotal.delta K (fun q σ => C.DivK σ q) C.restrictDivK
abbrev divKDerivative := CechTotal.derivative K (fun q σ => C.DivK σ q) C.dDivK
abbrev divKHead := CechTotal.head K (fun q σ => C.DivK σ q)
abbrev divKDifferential :=
  CechTotal.differential K (fun q σ => C.DivK σ q) C.restrictDivK C.dDivK

/-- A linear extension of residue; its value on logarithmic forms is the given residue. -/
def residueMap (σ : NonemptySet ι) (q : ℕ) : C.Gen σ (q + 1) →ₗ[K] C.DivK σ q :=
  Classical.choose (C.res σ q).exists_extend

theorem residueMap_eq (σ : NonemptySet ι) (q : ℕ) (x : C.log σ (q + 1)) :
    C.residueMap σ q x = C.res σ q x :=
  congrArg (fun f => f x) (Classical.choose_spec (C.res σ q).exists_extend)

/-- Apply residue separately on each intersection. -/
def residueCochain (a q : ℕ) : C.GenCochain a (q + 1) →ₗ[K] C.DivKCochain a q :=
  FiniteOrderedCech.map K _ _ (fun σ => C.residueMap σ q) a

@[simp]
theorem residueCochain_apply (a q : ℕ) (x : C.GenCochain a (q + 1)) (I : Index ι a) :
    C.residueCochain a q x I = C.residueMap I.val q (x I) := rfl

/-- Signed residues omit the terminal function component. -/
def signedResidue (a q : ℕ) : C.GenTotal a (q + 1) →ₗ[K] C.DivKTotal a q :=
  match q with
  | 0 => ((-1 : K)^a • C.residueCochain a 0).comp (LinearMap.fst K _ _)
  | q + 1 =>
      (((-1 : K)^a • C.residueCochain a (q + 1)).comp (LinearMap.fst K _ _)).prod
        ((signedResidue (a + 1) q).comp (LinearMap.snd K _ _))

@[simp]
theorem signedResidue_zero (a : ℕ) (x : C.GenTotal a 1) :
    C.signedResidue a 0 x = (-1 : K)^a • C.residueCochain a 0 x.1 := rfl

@[simp]
theorem signedResidue_succ (a q : ℕ) (x : C.GenTotal a (q + 2)) :
    C.signedResidue a (q + 1) x =
      ((-1 : K)^a • C.residueCochain a (q + 1) x.1,
        C.signedResidue (a + 1) q x.2) := rfl

/-- Residue of an included positive-degree component is included in the divisor diagonal. -/
theorem signedResidue_head (a q : ℕ) (x : C.GenCochain a (q + 1)) :
    C.signedResidue a q (C.genHead a (q + 1) x) =
      C.divKHead a q ((-1 : K)^a • C.residueCochain a q x) := by
  cases q <;> simp only [genHead, divKHead, CechTotal.head_succ, CechTotal.head_zero,
    signedResidue_zero, signedResidue_succ, map_zero]

variable (hC : C.IsAdapted)
include hC

/-- Restriction commutes with residue on logarithmic cochains. -/
theorem residueCochain_delta (a q : ℕ) (x : C.GenCochain a (q + 1))
    (hx : x ∈ C.genLog a (q + 1)) :
    C.residueCochain (a + 1) q (C.genDelta a (q + 1) x) =
      C.divKDelta a q (C.residueCochain a q x) := by
  funext I
  have hx' := C.genDelta_log hC a (q + 1) x hx I
  rw [residueCochain_apply, residueMap_eq C I.val q ⟨_, hx'⟩]
  have he : (⟨C.genDelta a (q + 1) x I, hx'⟩ : C.log I.val (q + 1)) =
      ∑ i : I.val.val, FiniteOrderedCech.sign K I.val.val i.val •
        (⟨C.restrictGen (I.face_subset i) (q + 1) (x (I.face i)),
          hC.restrict_log _ _ _ (hx (I.face i))⟩ : C.log I.val (q + 1)) := by
    apply Subtype.ext
    simp [genDelta, CechTotal.delta, FiniteOrderedCech.delta_apply]
  rw [he, map_sum]
  change _ = ∑ i : I.val.val, _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hC.res_restrict (I.face_subset i) q ⟨x (I.face i), hx (I.face i)⟩]
  congr 1
  rw [residueCochain_apply, residueMap_eq C _ q ⟨_, hx (I.face i)⟩]

/-- The exterior differentials anticommute with residue on logarithmic forms. -/
theorem residueCochain_derivative (a q : ℕ) (x : C.GenCochain a (q + 1))
    (hx : x ∈ C.genLog a (q + 1)) :
    C.residueCochain a (q + 1) (C.genDerivative a (q + 1) x) =
      -C.divKDerivative a q (C.residueCochain a q x) := by
  funext I
  change C.residueMap I.val (q + 1) (C.d I.val (q + 1) (x I)) = _
  rw [residueMap_eq C _ _ ⟨_, hC.d_log _ _ _ (hx I)⟩, hC.res_d I.val q ⟨x I, hx I⟩]
  change -C.dDivK I.val q (C.res I.val q ⟨_, hx I⟩) =
    -C.dDivK I.val q (C.residueMap I.val q (x I))
  rw [residueMap_eq C _ _ ⟨_, hx I⟩]

/-- The differential of a logarithmic function has zero residue. -/
theorem residueCochain_derivative_zero (a : ℕ) (x : C.GenCochain a 0)
    (hx : x ∈ C.genLog a 0) :
    C.residueCochain a 0 (C.genDerivative a 0 x) = 0 := by
  funext I
  change C.residueMap I.val 0 (C.d I.val 0 (x I)) = 0
  rw [residueMap_eq C _ _ ⟨_, hC.d_log _ _ _ (hx I)⟩]
  exact hC.res_d_zero I.val ⟨_, hx I⟩

/-- The terminal function contributes no residue to its total boundary. -/
theorem signedResidue_functionDifferential (a : ℕ) (x : C.GenCochain a 0)
    (hx : x ∈ C.genLog a 0) :
    C.signedResidue a 0 (C.genDifferential a 0 x) = 0 := by
  change (-1 : K)^a • C.residueCochain a 0
    ((-1 : K)^a • C.genDerivative a 0 x) = 0
  rw [map_smul, residueCochain_derivative_zero C hC a x hx, smul_zero, smul_zero]

/-- On logarithmic diagonals, signed residue anticommutes with the total differential. -/
theorem signedResidue_differential (a q : ℕ) (x : C.GenTotal a (q + 1))
    (hx : C.TotalLogarithmic a (q + 1) x) :
    C.signedResidue a (q + 1) (C.genDifferential a (q + 1) x) =
      -C.divKDifferential a q (C.signedResidue a q x) := by
  induction q generalizing a with
  | zero =>
    change
      ((-1 : K)^a • C.residueCochain a 1
          ((-1 : K)^a • C.genDerivative a 1 x.1),
        C.signedResidue (a + 1) 0
          (C.genHead (a + 1) 1 (C.genDelta a 1 x.1) +
            C.genDifferential (a + 1) 0 x.2)) =
        -((-1 : K)^a • C.divKDerivative a 0
            ((-1 : K)^a • C.residueCochain a 0 x.1),
          C.divKDelta a 0 ((-1 : K)^a • C.residueCochain a 0 x.1))
    apply Prod.ext
    · simp only [Prod.fst_neg, map_smul, residueCochain_derivative C hC a 0 x.1 hx.1,
        smul_neg]
    · rw [map_add, signedResidue_head,
        signedResidue_functionDifferential C hC (a + 1) x.2 hx.2, add_zero]
      simp only [divKHead, CechTotal.head_zero,
        residueCochain_delta C hC a 0 x.1 hx.1, pow_succ, mul_neg_one,
        neg_smul, map_smul, Prod.snd_neg]
  | succ q ih =>
    change
      ((-1 : K)^a • C.residueCochain a (q + 2)
          ((-1 : K)^a • C.genDerivative a (q + 2) x.1),
        C.signedResidue (a + 1) (q + 1)
          (C.genHead (a + 1) (q + 2) (C.genDelta a (q + 2) x.1) +
            C.genDifferential (a + 1) (q + 1) x.2)) =
        -((-1 : K)^a • C.divKDerivative a (q + 1)
            ((-1 : K)^a • C.residueCochain a (q + 1) x.1),
          C.divKHead (a + 1) (q + 1)
              (C.divKDelta a (q + 1) ((-1 : K)^a • C.residueCochain a (q + 1) x.1)) +
            C.divKDifferential (a + 1) q (C.signedResidue (a + 1) q x.2))
    apply Prod.ext
    · simp only [Prod.fst_neg, map_smul,
        residueCochain_derivative C hC a (q + 1) x.1 hx.1, smul_neg]
    · rw [map_add, signedResidue_head, ih (a + 1) x.2 hx.2]
      simp only [residueCochain_delta C hC a (q + 1) x.1 hx.1,
        pow_succ, mul_neg_one, neg_smul, map_smul, map_neg,
        Prod.snd_neg, neg_add_rev]
      exact add_comm _ _

/-- A logarithmic total cocycle has a signed residue cocycle on the divisor. -/
theorem signedResidue_cocycle (a q : ℕ) (x : C.GenTotal a (q + 1))
    (hx : C.TotalLogarithmic a (q + 1) x)
    (hclosed : C.genDifferential a (q + 1) x = 0) :
    C.divKDifferential a q (C.signedResidue a q x) = 0 := by
  have h := C.signedResidue_differential hC a q x hx
  rw [hclosed, map_zero] at h
  exact neg_eq_zero.mp h.symm

end Projective.CommonResidue.AdaptedCover
