import PoleReduction.Algorithm.ComputedToricBasis
import PoleReduction.Algorithm.ToricFrobeniusSeries

/-!
# Interior Laurent classes and compact residue

The interior quotient uses actual Laurent top forms modulo exact forms.
Its image is the interior space in the compact output contract. Equation
relations vanish before passing to cohomology, and differential relations
vanish in cohomology. Each enumerated pole has a finite matrix in the computed
open basis.

The supplied compact primitive identification is modeled on Batyrev-Cox,
Proposition 11.6, public preprint pp. 36-37, and Batyrev's interior image.
The rigid identification is assumed. The map called residue here goes from
compact classes to the open interior image; AKR's geometric residue goes back.
The p-action retains p^(-1), and the q-action retains q^(-1).
These rational comparisons give no integral lattice bound.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Projective.DifferentialForms
open scoped BigOperators Pointwise Matrix

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "U" => LaurentComplementPresentation W K (toricTopEquation I)
local notation "D" => CHK.torusDenominator K (presentationEquation W K (toricTopEquation I))

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

local instance compactInteriorCharZero : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

local instance compactInteriorWittModule : Module W (ToricOpenCohomology I) :=
  Module.compHom _ (algebraMap W K)

local instance compactInteriorScalarTower : IsScalarTower W K (ToricOpenCohomology I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- These are actual top forms, with interior-supported numerators at each pole. -/
def compactInteriorForms : Submodule K (Forms K U (I.N - 1 + 1)) :=
  Submodule.span K {w | exists m : Nat, exists g,
    (forall u, u ∈ g.coeff.support ->
      exponentPoint u ∈ interior ((m : Real) • newtonPolytope (toricTopEquation I))) ∧
      w = laurentPoleForm W K (toricTopEquation I) g m}

def compactInteriorClass : compactInteriorForms I →ₗ[K] ToricOpenCohomology I :=
  (topDeRhamClass K U D (I.N - 1) (by simp)).comp (compactInteriorForms I).subtype

def compactInteriorSpace : Submodule K (ToricOpenCohomology I) :=
  LinearMap.range (compactInteriorClass I)

theorem compactInteriorSpace_eq : compactInteriorSpace I = toricInteriorSpace I := by
  unfold compactInteriorSpace compactInteriorClass
  rw [LinearMap.range_comp, Submodule.range_subtype]
  change (compactInteriorForms I).map (topDeRhamClass K U D (I.N - 1) (by simp)) = _
  rw [compactInteriorForms, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨w, ⟨m, g, hg, rfl⟩, rfl⟩
    exact ⟨m, g, hg, rfl⟩
  · rintro ⟨m, g, hg, rfl⟩
    exact ⟨_, ⟨m, g, hg, rfl⟩, rfl⟩

/-- Relations in the interior module are the actual de Rham boundaries. -/
def compactInteriorRelations : Submodule K (compactInteriorForms I) :=
  (exactDifferentialSpan K U (I.N - 1)).comap (compactInteriorForms I).subtype

theorem compactInteriorClass_ker :
    LinearMap.ker (compactInteriorClass I) = compactInteriorRelations I := by
  ext w
  change topDeRhamClass K U D (I.N - 1) (by simp) w.val = 0 ↔
    w.val ∈ exactDifferentialSpan K U (I.N - 1)
  have he := topDeRhamClass_eq_iff K U D (I.N - 1) (by simp) w.val 0
  simpa only [map_zero, sub_zero] using he

abbrev CompactInteriorQuotient := compactInteriorForms I ⧸ compactInteriorRelations I

/-- The first isomorphism theorem identifies this quotient with its actual image. -/
def compactInteriorQuotientEquiv : CompactInteriorQuotient I ≃ₗ[K] compactInteriorSpace I :=
  (Submodule.quotEquivOfEq _ _ (compactInteriorClass_ker I).symm).trans
    (compactInteriorClass I).quotKerEquivRange

theorem compactInteriorQuotientEquiv_mk (w : compactInteriorForms I) :
    (compactInteriorQuotientEquiv I ((compactInteriorRelations I).mkQ w)).val =
      compactInteriorClass I w := rfl

theorem compactInterior_boundary (w : compactInteriorForms I)
    (hw : w.val ∈ exactDifferentialSpan K U (I.N - 1)) :
    compactInteriorClass I w = 0 := by
  change topDeRhamClass K U D (I.N - 1) (by simp) w.val = 0
  have he := (topDeRhamClass_eq_iff K U D (I.N - 1) (by simp) w.val 0).mpr
    (by simpa only [sub_zero] using hw)
  simpa only [map_zero] using he

private theorem topNumerator_interior (m : Nat)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) :
    (forall u, u ∈ (toricTopNumerator I g).coeff.support ->
      exponentPoint u ∈ interior ((m : Real) • newtonPolytope (toricTopEquation I))) ↔
    (forall u, u ∈ g.coeff.support ->
      exponentPoint u ∈ interior ((m : Real) • newtonPolytope I.equation)) := by
  have he : ∀ {a b : Nat} (h : a = b) (f g : AddMonoidAlgebra W (Fin a -> Int)),
      (forall u, u ∈ (laurentDimensionEquiv W h g).coeff.support ->
        exponentPoint u ∈ interior ((m : Real) •
          newtonPolytope (laurentDimensionEquiv W h f))) ↔
      (forall u, u ∈ g.coeff.support ->
        exponentPoint u ∈ interior ((m : Real) • newtonPolytope f)) := by
    intro a b h f g
    subst b
    rfl
  rw [← toricTopNumerator_equation, toricTopNumerator, he, (toricLift_newton I).1]

/-- The columns retain the existing order of interior monomials. -/
def compactInteriorPoleMap (m : Nat) :
    (Fin (interiorMonomials I m).length -> K) →ₗ[K] ToricOpenCohomology I :=
  (Pi.basisFun K _).constr K (fun j => toricNumeratorClass I m
    (AddMonoidAlgebra.single ((interiorMonomials I m).get j) 1))

theorem compactInteriorPoleMap_apply (m : Nat)
    (c : Fin (interiorMonomials I m).length -> K) :
    compactInteriorPoleMap I m c = ∑ j, c j • toricNumeratorClass I m
      (AddMonoidAlgebra.single ((interiorMonomials I m).get j) 1) := by
  simp [compactInteriorPoleMap]

theorem compactInteriorPoleMap_mem (m : Nat)
    (c : Fin (interiorMonomials I m).length -> K) :
    compactInteriorPoleMap I m c ∈ compactInteriorSpace I := by
  rw [compactInteriorSpace_eq, compactInteriorPoleMap_apply]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [← toricTopNumerator_class]
  apply toricInteriorClass_mem
  apply (topNumerator_interior I m _).mpr
  intro u hu
  have huj : u = (interiorMonomials I m).get j := by
    simpa using hu
  subst u
  exact (interiorMonomials_complete I m _).mp (List.get_mem _ _)

theorem compactInteriorSpace_span :
    compactInteriorSpace I = ⨆ m, LinearMap.range (compactInteriorPoleMap I m) := by
  classical
  apply le_antisymm
  · rw [compactInteriorSpace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨m, g, hg, rfl⟩
    let g₀ := (toricTopNumerator I).symm g
    have hg₀ : ∀ u, u ∈ g₀.coeff.support ->
        exponentPoint u ∈ interior ((m : Real) • newtonPolytope I.equation) :=
      (topNumerator_interior I m g₀).mp (by simpa only [g₀, AlgEquiv.apply_symm_apply] using hg)
    have he : laurentPoleClass K (toricTopEquation I) g m =
        toricNumeratorClass I m g₀ := by
      rw [← toricTopNumerator_class, AlgEquiv.apply_symm_apply]
    rw [he, ← AddMonoidAlgebra.sum_coeff_single g₀]
    change toricNumeratorClass I m
      (∑ u ∈ g₀.coeff.support, AddMonoidAlgebra.single u (g₀.coeff u)) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro u hu
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((interiorMonomials_complete I m u).mpr (hg₀ u hu))
    apply Submodule.mem_iSup_of_mem m
    refine ⟨Pi.single j (algebraMap W K (g₀.coeff u)), ?_⟩
    rw [compactInteriorPoleMap_apply]
    simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hj]
    have hs : AddMonoidAlgebra.single u (g₀.coeff u) =
        g₀.coeff u • AddMonoidAlgebra.single u (1 : W) := by
      simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    exact ((toricNumeratorClass I m).map_smul (g₀.coeff u)
      (AddMonoidAlgebra.single u 1)).symm
  · apply iSup_le
    intro m x hx
    obtain ⟨c, rfl⟩ := hx
    exact compactInteriorPoleMap_mem I m c

def compactInteriorNumerator (m : Nat) (j : Fin (interiorMonomials I m).length) :
    supportedNumeratorSpace I W m :=
  ⟨AddMonoidAlgebra.single ((interiorMonomials I m).get j) 1, by
    intro u hu
    have huj : u = (interiorMonomials I m).get j := by simpa using hu
    subst u
    change exponentPoint ((interiorMonomials I m).get j) ∈
      (m : Real) • newtonPolytope I.equation
    exact interior_subset ((interiorMonomials_complete I m _).mp (List.get_mem _ _))⟩

/-- Evaluate the existing reduction schedule and divide its stated factorial factor. -/
def compactInteriorMatrix (m : Nat) :
    Matrix (ComputedToricIndex I) (Fin (interiorMonomials I m).length) K :=
  fun i j =>
    let g := compactInteriorNumerator I m j
    if hm : m <= I.N then toricTerminalCoordinates I m hm g i
    else (((m - 1).factorial / (I.N - 1).factorial : K)⁻¹) *
      toricTerminalCoordinates I I.N le_rfl (toricReduction I m (by omega) g) i

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)

theorem compactInteriorMatrix_eq_toMatrix (m : Nat) :
    compactInteriorMatrix I m =
      LinearMap.toMatrix (Pi.basisFun K _) (computedToricCohomologyBasis I hcheck hcomp)
        (compactInteriorPoleMap I m) := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hj : compactInteriorPoleMap I m ((Pi.basisFun K _) j) =
      toricNumeratorClass I m (compactInteriorNumerator I m j).val := by
    simp [compactInteriorPoleMap, compactInteriorNumerator]
  rw [hj]
  by_cases hm : m <= I.N
  · simp only [compactInteriorMatrix, dite_eq_left hm]
    rw [← toricTerminalCoordinates_spec I m hm (compactInteriorNumerator I m j)]
    exact (congrArg (fun c : ComputedToricIndex I →₀ K => c i)
      (toricCoordinateClass_coordinates I hcheck hcomp _)).symm
  · simp only [compactInteriorMatrix, dite_eq_right hm]
    have he := congrArg (fun c : ComputedToricIndex I →₀ K => c i)
      (toricReduction_coordinates I hcheck hcomp m (by omega)
        (compactInteriorNumerator I m j))
    have hn : ((m - 1).factorial / (I.N - 1).factorial : K) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    change ((m - 1).factorial / (I.N - 1).factorial : K) *
      (computedToricCohomologyBasis I hcheck hcomp).repr
        (toricNumeratorClass I m (compactInteriorNumerator I m j).val) i =
      toricTerminalCoordinates I I.N le_rfl
        (toricReduction I m (by omega) (compactInteriorNumerator I m j)) i at he
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem compactInteriorMatrix_spec (m : Nat)
    (c : Fin (interiorMonomials I m).length -> K) :
    compactInteriorMatrix I m *ᵥ c =
      (computedToricCohomologyBasis I hcheck hcomp).equivFun
        (compactInteriorPoleMap I m c) := by
  have he : ((Pi.basisFun K (Fin (interiorMonomials I m).length)).repr c :
      Fin (interiorMonomials I m).length -> K) = c := by
    ext j
    exact Pi.basisFun_repr K _ c j
  simpa only [compactInteriorMatrix_eq_toMatrix I hcheck hcomp, he,
    Module.Basis.equivFun_apply] using
    LinearMap.toMatrix_mulVec_repr (Pi.basisFun K _)
      (computedToricCohomologyBasis I hcheck hcomp) (compactInteriorPoleMap I m) c

include hcheck hcomp in
theorem compactInteriorMatrix_kernel (m : Nat)
    (c : Fin (interiorMonomials I m).length -> K) :
    compactInteriorPoleMap I m c = 0 ↔ compactInteriorMatrix I m *ᵥ c = 0 := by
  rw [compactInteriorMatrix_spec]
  exact (map_eq_zero_iff (computedToricCohomologyBasis I hcheck hcomp).equivFun
    (computedToricCohomologyBasis I hcheck hcomp).equivFun.injective).symm

variable (T : ToricOutputContract I)

/-- Primitive middle cohomology is the quotient by inherited middle classes. -/
abbrev CompactPrimitiveCohomology :=
  T.comparison.compact.homology (I.N - 1) ⧸
    LinearMap.range (T.comparison.restriction (I.N - 1))

def compactPrimitiveFrobenius : Module.End K (CompactPrimitiveCohomology I T) :=
  (LinearMap.range (T.comparison.restriction (I.N - 1))).mapQ
    (LinearMap.range (T.comparison.restriction (I.N - 1)))
    (T.comparison.compactFrobenius (I.N - 1)) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨T.comparison.ambientFrobenius (I.N - 1) x,
        T.comparison.restriction_frobenius (I.N - 1) x⟩)

def compactResidueEquiv : compactInteriorSpace I ≃ₗ[K] CompactPrimitiveCohomology I T :=
  (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)).trans
    T.comparison.primitiveComparison.symm

theorem compactResidue_kernel :
    LinearMap.ker T.comparison.residue =
      LinearMap.range (T.comparison.restriction (I.N - 1)) := by
  ext z
  change T.comparison.residue z = 0 ↔ _
  rw [← T.comparison.primitiveComparison_residue]
  rw [map_eq_zero_iff _ T.comparison.primitiveComparison.injective]
  exact Submodule.Quotient.mk_eq_zero _

theorem compactResidue_surjective : Function.Surjective T.comparison.residue := by
  intro x
  obtain ⟨y, hy⟩ := T.comparison.primitiveComparison.surjective x
  obtain ⟨z, rfl⟩ := (LinearMap.range
    (T.comparison.restriction (I.N - 1))).mkQ_surjective y
  exact ⟨z, (T.comparison.primitiveComparison_residue z).symm.trans hy⟩

/-- The quotient map, its actual image, and the cited compact identification compose. -/
def compactQuotientResidueEquiv :
    CompactInteriorQuotient I ≃ₗ[K] CompactPrimitiveCohomology I T :=
  (compactInteriorQuotientEquiv I).trans (compactResidueEquiv I T)

def compactResiduePoleMap (m : Nat) :
    (Fin (interiorMonomials I m).length -> K) →ₗ[K] CompactPrimitiveCohomology I T :=
  (compactResidueEquiv I T).toLinearMap.comp
    ((compactInteriorPoleMap I m).codRestrict _ (compactInteriorPoleMap_mem I m))

theorem compactResiduePoleMap_kernel (m : Nat) :
    LinearMap.ker (compactResiduePoleMap I T m) =
      LinearMap.ker (compactInteriorPoleMap I m) := by
  ext c
  change compactResidueEquiv I T _ = 0 ↔ compactInteriorPoleMap I m c = 0
  rw [map_eq_zero_iff _ (compactResidueEquiv I T).injective, Subtype.ext_iff]
  rfl

/-- A compact basis is supplied explicitly; extraction constructs it in a later step. -/
def compactResidueMatrix {ι : Type} [Fintype ι]
    (b : Module.Basis ι K (CompactPrimitiveCohomology I T)) (m : Nat) :
    Matrix ι (Fin (interiorMonomials I m).length) K :=
  LinearMap.toMatrix (Pi.basisFun K _) b (compactResiduePoleMap I T m)

theorem compactResidueMatrix_spec {ι : Type} [Fintype ι]
    (b : Module.Basis ι K (CompactPrimitiveCohomology I T)) (m : Nat)
    (c : Fin (interiorMonomials I m).length -> K) :
    compactResidueMatrix I T b m *ᵥ c = b.equivFun (compactResiduePoleMap I T m c) := by
  have he : ((Pi.basisFun K (Fin (interiorMonomials I m).length)).repr c :
      Fin (interiorMonomials I m).length -> K) = c := by
    ext j
    exact Pi.basisFun_repr K _ c j
  simpa only [compactResidueMatrix, he, Module.Basis.equivFun_apply] using
    LinearMap.toMatrix_mulVec_repr (Pi.basisFun K _) b (compactResiduePoleMap I T m) c

theorem compactResidueEquiv_residue (x : T.comparison.compact.homology (I.N - 1)) :
    compactResidueEquiv I T
      ((LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)).symm (T.comparison.residue x)) =
        (LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ x := by
  apply T.comparison.primitiveComparison.injective
  rw [T.comparison.primitiveComparison_residue]
  simp only [compactResidueEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem compactResidue_qFrobenius (x : compactInteriorSpace I) :
    compactResidueEquiv I T
      ((LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)).symm
        (toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
          (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x))) =
      compactPrimitiveFrobenius I T (compactResidueEquiv I T x) := by
  have he : ∀ y : CompactPrimitiveCohomology I T,
      T.comparison.primitiveComparison (compactPrimitiveFrobenius I T y) =
        toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
          (T.comparison.primitiveComparison y) := by
    intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro z
    change T.comparison.primitiveComparison
      ((LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ
        (T.comparison.compactFrobenius (I.N - 1) z)) =
      toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
        (T.comparison.primitiveComparison
          ((LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ z))
    rw [T.comparison.primitiveComparison_residue, T.comparison.primitiveComparison_residue]
    exact T.comparison.residue_frobenius z
  apply T.comparison.primitiveComparison.injective
  rw [he]
  apply Subtype.ext
  simp [compactResidueEquiv]

/-- The Laurent p-action is tied to CHK (4-1), p. 228.
AKR, Proposition 2.4.1(b), public preprint p. 14, gives the residue Tate twist.
Compatibility with the supplied inverse primitive identification remains
an input on these specified maps. -/
structure CompactPResidueComparison where
  openFrobenius : ToricOpenCohomology I →+ ToricOpenCohomology I
  open_semilinear : ∀ (c : W) x,
    openFrobenius (c • x) = WittVector.frobenius c • openFrobenius x
  dwork : LaurentDworkComparison I openFrobenius
  primitiveFrobenius : CompactPrimitiveCohomology I T →+ CompactPrimitiveCohomology I T
  residue_frobenius : ∀ z : T.comparison.compact.homology (I.N - 1),
    (T.comparison.primitiveComparison (primitiveFrobenius
      ((LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ z))).val =
        (C.p : K)⁻¹ • openFrobenius (T.comparison.residue z).val

variable (P : CompactPResidueComparison I T)

theorem compactResidue_frobenius_class (x : compactInteriorSpace I) :
    (T.comparison.primitiveComparison (P.primitiveFrobenius (compactResidueEquiv I T x))).val =
      (C.p : K)⁻¹ • P.openFrobenius x.val := by
  have he : ∀ y : CompactPrimitiveCohomology I T,
      (T.comparison.primitiveComparison (P.primitiveFrobenius y)).val =
        (C.p : K)⁻¹ • P.openFrobenius (T.comparison.primitiveComparison y).val := by
    intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro z
    change (T.comparison.primitiveComparison (P.primitiveFrobenius
      ((LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ z))).val =
      (C.p : K)⁻¹ • P.openFrobenius (T.comparison.primitiveComparison
        ((LinearMap.range (T.comparison.restriction (I.N - 1))).mkQ z)).val
    rw [T.comparison.primitiveComparison_residue]
    exact P.residue_frobenius z
  rw [he]
  simp [compactResidueEquiv]

theorem compactNormalizedPFrobenius_mem (x : compactInteriorSpace I) :
    (C.p : K)⁻¹ • P.openFrobenius x.val ∈ compactInteriorSpace I := by
  apply (compactInteriorSpace_eq I).ge
  rw [← compactResidue_frobenius_class I T P x]
  exact (T.comparison.primitiveComparison
    (P.primitiveFrobenius (compactResidueEquiv I T x))).property

/-- Supplied semilinear Laurent Dwork action and normalized interior preservation.
CHK (4-1), p. 228, gives the series. Interior preservation is separate;
the compact adapter derives it from the supplied primitive residue comparison. -/
structure LaurentInteriorFrobeniusComparison where
  openFrobenius : ToricOpenCohomology I →+ ToricOpenCohomology I
  open_semilinear : ∀ (c : W) x,
    openFrobenius (c • x) = WittVector.frobenius c • openFrobenius x
  dwork : LaurentDworkComparison I openFrobenius
  interior_preserved : ∀ x : compactInteriorSpace I,
    (C.p : K)⁻¹ • openFrobenius x.val ∈ compactInteriorSpace I

/-- The normalized Laurent p-action restricted to the actual interior space. -/
def interiorNormalizedPFrobenius (L : LaurentInteriorFrobeniusComparison I) :
    compactInteriorSpace I →+ compactInteriorSpace I where
  toFun x := ⟨(C.p : K)⁻¹ • L.openFrobenius x.val, L.interior_preserved x⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [smul_add]

/-- The compact residue comparison supplies the Laurent comparison. -/
def compactLaurentComparison : LaurentInteriorFrobeniusComparison I where
  openFrobenius := P.openFrobenius
  open_semilinear := P.open_semilinear
  dwork := P.dwork
  interior_preserved := compactNormalizedPFrobenius_mem I T P

/-- Normalize the actual p-action by the Tate factor before restricting to V. -/
def compactNormalizedPFrobenius : compactInteriorSpace I →+ compactInteriorSpace I :=
  interiorNormalizedPFrobenius I (compactLaurentComparison I T P)

theorem compactResidue_frobenius (x : compactInteriorSpace I) :
    compactResidueEquiv I T (compactNormalizedPFrobenius I T P x) =
      P.primitiveFrobenius (compactResidueEquiv I T x) := by
  apply T.comparison.primitiveComparison.injective
  apply Subtype.ext
  rw [compactResidue_frobenius_class I T P x]
  simp [compactResidueEquiv, compactNormalizedPFrobenius, interiorNormalizedPFrobenius,
    compactLaurentComparison]

end Projective.VerifiedAlgorithm
