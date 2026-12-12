import PoleReduction.DifferentialForms.CommonResidue.GeometricSheafCover
import PoleReduction.DifferentialForms.CommonResidue.RecordedForms

/-!
# The geometric input to common residue reduction

A global integral pole section restricts compatibly to the actual affine
intersections. Its generic degree-zero Čech cochain is therefore closed.
For a top form its exterior derivative vanishes because the next
meromorphic degree is zero.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.FiniteOrderedCech

private theorem index_eq_pair
    {ι : Type} [LinearOrder ι] (I : Index ι 1) :
    ∃ (i j : ι) (hij : i < j), I = Index.pair i j hij := by
  have hc : I.val.val.card = 2 := I.property
  obtain ⟨i, j, hne, hI⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨i, j, hij, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI
  · refine ⟨j, i, hji, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI.trans (Finset.pair_comm i j)

private theorem delta_zero_of_pair_restrictions
    {ι : Type} [LinearOrder ι]
    (K : Type) [CommRing K]
    (M : NonemptySet ι → Type)
    [∀ I, AddCommGroup (M I)] [∀ I, Module K (M I)]
    (res : ∀ {I J : NonemptySet ι},
      I.val ≤ J.val → LinearMap (RingHom.id K) (M I) (M J))
    (u : Cochains M 0)
    (hu : ∀ (i j : ι) (hij : i < j),
      res (Index.singleton_subset_pair_right i j hij) (u (Index.singleton j)) =
        res (Index.singleton_subset_pair_left i j hij) (u (Index.singleton i))) :
    delta K M res 0 u = 0 := by
  funext I
  obtain ⟨i, j, hij, rfl⟩ := index_eq_pair I
  change delta K M res 0 u (Index.pair i j hij) = 0
  rw [delta_zero_pair, hu, sub_self]

section IntegralRestriction

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)

/-- Restrict the integral global pole section to an actual intersection. -/
def restrictedPoleSection (q m : Nat) (omega : PS G Top.top q m)
    (sigma : NonemptySet (Fin A.card)) :
    PS G (inter G A sigma).val q m :=
  sectionRestrict G (PoleSheaf G q m) le_top omega

/-- Include a restricted integral pole section in meromorphic sections. -/
def restrictedPoleValue (q m : Nat) (omega : PS G Top.top q m)
    (sigma : NonemptySet (Fin A.card)) : ES G (inter G A sigma).val q :=
  poleToE G (inter G A sigma).val q m
    (restrictedPoleSection G A q m omega sigma)

/-- The integral degree-zero Čech cochain of the global pole section. -/
def restrictedPoleCochain (q m : Nat) (omega : PS G Top.top q m) :
    Cochains (fun sigma => ES G (inter G A sigma).val q) 0 :=
  fun I => restrictedPoleValue G A q m omega I.val

theorem restrictedPoleSection_restrict (q m : Nat)
    (omega : PS G Top.top q m)
    {sigma tau : NonemptySet (Fin A.card)} (h : sigma.val ≤ tau.val) :
    restrictPS G (inter_antitone G A h) q m
        (restrictedPoleSection G A q m omega sigma) =
      restrictedPoleSection G A q m omega tau := by
  change sectionRestrict G (PoleSheaf G q m)
      (inter_antitone G A h)
      (sectionRestrict G (PoleSheaf G q m) le_top omega) =
    sectionRestrict G (PoleSheaf G q m) le_top omega
  exact congrArg (fun f => f omega)
    (sectionRestrict_comp G (PoleSheaf G q m)
      le_top (inter_antitone G A h))

end IntegralRestriction

section GenericRestriction

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K]
  [IsDomain R] [IsFractionRing R K]

theorem restrictedPoleCochain_mem (q m : Nat) (omega : PS G Top.top q m)
    (I : Index (Fin A.card) 0) :
    restrictedPoleCochain G A q m omega I ∈
      (geometricSheafCover G A K).pole I.val q m := by
  change poleToE G (inter G A I.val).val q m
      (restrictedPoleSection G A q m omega I.val) ∈
    LinearMap.range (poleToE G (inter G A I.val).val q m)
  exact ⟨restrictedPoleSection G A q m omega I.val, rfl⟩

theorem restrictedPoleValue_restrict (q m : Nat)
    (omega : PS G Top.top q m)
    {sigma tau : NonemptySet (Fin A.card)} (h : sigma.val ≤ tau.val) :
    (geometricSheafCover G A K).restrictInt h q
        (restrictedPoleValue G A q m omega sigma) =
      restrictedPoleValue G A q m omega tau := by
  change restrictES G (inter_antitone G A h) q
      (poleToE G (inter G A sigma).val q m
        (restrictedPoleSection G A q m omega sigma)) =
    poleToE G (inter G A tau).val q m
      (restrictedPoleSection G A q m omega tau)
  rw [poleToE_restrict G (inter G A sigma) (inter G A tau)
    (inter_antitone G A h) q m
    (restrictedPoleSection G A q m omega sigma)]
  exact congrArg (poleToE G (inter G A tau).val q m)
    (restrictedPoleSection_restrict G A q m omega h)

/-- Restriction composition gives the Čech closedness input to common residue. -/
theorem restrictedPoleCochain_genDelta
    (q m : Nat) (omega : PS G Top.top q m) :
    (geometricSheafCover G A K).genDelta 0 q
      (fun I => (geometricSheafCover G A K).toGen I.val q
        (restrictedPoleCochain G A q m omega I)) = 0 := by
  let C := geometricSheafCover G A K
  have hC : C.IsAdapted := geometricSheafCover_isAdapted G K A
  change delta K (fun sigma => C.Gen sigma q)
    (fun h => C.restrictGen h q) 0
    (fun I => C.toGen I.val q (restrictedPoleCochain G A q m omega I)) = 0
  apply delta_zero_of_pair_restrictions
  intro i j hij
  have hr := hC.toGen_restrict
    (Index.singleton_subset_pair_right i j hij) q
    (restrictedPoleCochain G A q m omega (Index.singleton j))
  have hl := hC.toGen_restrict
    (Index.singleton_subset_pair_left i j hij) q
    (restrictedPoleCochain G A q m omega (Index.singleton i))
  have hvalues := (restrictedPoleValue_restrict G A K q m omega
      (Index.singleton_subset_pair_right i j hij)).trans
    (restrictedPoleValue_restrict G A K q m omega
      (Index.singleton_subset_pair_left i j hij)).symm
  exact hr.symm.trans ((congrArg (C.toGen (Index.pair i j hij).val q) hvalues).trans hl)

/-- The exterior derivative of a top meromorphic form has zero target. -/
theorem restrictedPoleCochain_d (m : Nat)
    (omega : PS G Top.top n m) (I : Index (Fin A.card) 0) :
    (geometricSheafCover G A K).d I.val n
      ((geometricSheafCover G A K).toGen I.val n
        (restrictedPoleCochain G A n m omega I)) = 0 := by
  exact @Subsingleton.elim (ESK G K (inter G A I.val) (n + 1))
    (meromorphic_above_dimension G (inter G A I.val) K) _ _

end GenericRestriction

end Projective.CommonResidue.GeometricSNC
