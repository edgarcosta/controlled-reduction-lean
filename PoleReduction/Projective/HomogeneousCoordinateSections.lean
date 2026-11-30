import PoleReduction.Projective.LaurentCoordinateRegularity
import PoleReduction.DifferentialForms.KoszulGradedPieces

/-! # Compatible homogeneous sections on the coordinate cover

Sections are defined independently as tuples in the actual coordinate
localizations, having the stated integer degree and agreeing in the common
Laurent ring. The coefficient reconstruction proves that these sections are
exactly homogeneous polynomials. This is the algebraic twisted-section model;
its identification with bounded-pole top differential forms is separate.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R]
attribute [local instance 2000] Submodule.module

/-- Laurent expressions supported in one integer total degree. -/
def homogeneousLaurentSubmodule (q : ℤ) : Submodule R (CHK.LaurentRing (ι := ι) R) :=
  AddMonoidAlgebra.supported R R {v : ι → ℤ | ∑ i, v i = q}

omit [DecidableEq ι] in
theorem mem_homogeneousLaurentSubmodule_iff (q : ℤ) (h : CHK.LaurentRing (ι := ι) R) :
    h ∈ homogeneousLaurentSubmodule R q ↔ LaurentHomogeneous R h q := by
  simp only [homogeneousLaurentSubmodule, AddMonoidAlgebra.mem_supported,
    Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq,
    LaurentHomogeneous]

/-- Actual coordinate-localization sections with homogeneous degree and overlap agreement. -/
def homogeneousCoordinateSections (q : ℤ) :
    Submodule R (∀ i : ι, Localization.Away (X i : MvPolynomial ι R)) where
  carrier := {w | (∀ i, coordinateLocalizationToLaurent R i (w i) ∈
      homogeneousLaurentSubmodule R q) ∧
    ∀ i j, coordinateLocalizationToLaurent R i (w i) =
      coordinateLocalizationToLaurent R j (w j)}
  zero_mem' := by constructor <;> simp
  add_mem' {w z} hw hz := by
    constructor
    · intro i
      change coordinateLocalizationToLaurent R i (w i + z i) ∈ _
      rw [map_add]
      exact (homogeneousLaurentSubmodule R q).add_mem (hw.1 i) (hz.1 i)
    · intro i j
      simp only [Pi.add_apply, map_add, hw.2 i j, hz.2 i j]
  smul_mem' r w hw := by
    constructor
    · intro i
      change coordinateLocalizationToLaurent R i (r • w i) ∈ _
      rw [map_smul]
      exact (homogeneousLaurentSubmodule R q).smul_mem r (hw.1 i)
    · intro i j
      simp only [Pi.smul_apply, map_smul, hw.2 i j]

/-- A homogeneous polynomial restricts to its literal images in all coordinate localizations. -/
def homogeneousPolynomialSection (q : ℤ) :
    Koszul.coefficientSpace R ι q →ₗ[R] homogeneousCoordinateSections R (ι := ι) q where
  toFun b := ⟨fun i => algebraMap (MvPolynomial ι R)
      (Localization.Away (X i : MvPolynomial ι R)) b.val, by
    constructor
    · intro i
      rw [coordinateLocalizationToLaurent_base, mem_homogeneousLaurentSubmodule_iff]
      exact polynomialToLaurent_homogeneous R b.val q b.property
    · intro i j
      rw [coordinateLocalizationToLaurent_base, coordinateLocalizationToLaurent_base]⟩
  map_add' b c := by
    apply Subtype.ext
    funext i
    exact map_add _ b.val c.val
  map_smul' r b := by
    apply Subtype.ext
    funext i
    exact (Algebra.algHom R (MvPolynomial ι R)
      (Localization.Away (X i : MvPolynomial ι R))).toLinearMap.map_smul r b.val

/-- No two homogeneous polynomials give the same compatible localized section. -/
theorem homogeneousPolynomialSection_injective [Nonempty ι] (q : ℤ) :
    Function.Injective (homogeneousPolynomialSection R (ι := ι) q) := by
  intro b c h
  let i : ι := Classical.choice inferInstance
  have hi := congrArg (fun w : homogeneousCoordinateSections R (ι := ι) q =>
    coordinateLocalizationToLaurent R i (w.val i)) h
  change coordinateLocalizationToLaurent R i
      (algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) b.val) =
    coordinateLocalizationToLaurent R i
      (algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) c.val) at hi
  rw [coordinateLocalizationToLaurent_base, coordinateLocalizationToLaurent_base] at hi
  exact Subtype.ext (CHK.polynomialToLaurent_injective R hi)

/-- Every compatible homogeneous coordinate-localization section is polynomial. -/
theorem homogeneousPolynomialSection_surjective [Nontrivial ι] (q : ℤ) :
    Function.Surjective (homogeneousPolynomialSection R (ι := ι) q) := by
  intro w
  let i : ι := Classical.choice inferInstance
  let h := coordinateLocalizationToLaurent R i (w.val i)
  have hhom : LaurentHomogeneous R h q :=
    (mem_homogeneousLaurentSubmodule_iff R q h).mp (w.property.1 i)
  have hreg : ∀ j, h ∈ Set.range (coordinateLocalizationToLaurent R j) := by
    intro j
    exact ⟨w.val j, w.property.2 j i⟩
  obtain ⟨b, hb, -⟩ :=
    existsUnique_homogeneous_polynomial_of_coordinate_localizations R h q hhom hreg
  refine ⟨⟨b, hb.1⟩, ?_⟩
  apply Subtype.ext
  funext j
  apply coordinateLocalizationToLaurent_injective R j
  change coordinateLocalizationToLaurent R j
      (algebraMap (MvPolynomial ι R) (Localization.Away (X j : MvPolynomial ι R)) b) =
    coordinateLocalizationToLaurent R j (w.val j)
  rw [coordinateLocalizationToLaurent_base, hb.2]
  exact w.property.2 i j

/-- Compatible homogeneous sections on all actual coordinate localizations are
linearly equivalent to the corresponding homogeneous polynomial piece. -/
def homogeneousCoordinateSectionsEquiv [Nontrivial ι] (q : ℤ) :
    Koszul.coefficientSpace R ι q ≃ₗ[R] homogeneousCoordinateSections R (ι := ι) q :=
  LinearEquiv.ofBijective (homogeneousPolynomialSection R q)
    ⟨homogeneousPolynomialSection_injective R q, homogeneousPolynomialSection_surjective R q⟩

@[simp]
theorem homogeneousCoordinateSectionsEquiv_apply [Nontrivial ι] (q : ℤ)
    (b : Koszul.coefficientSpace R ι q) (i : ι) :
    (homogeneousCoordinateSectionsEquiv R q b).val i =
      algebraMap (MvPolynomial ι R) (Localization.Away (X i : MvPolynomial ι R)) b.val := rfl

/-- Negative-degree compatible homogeneous coordinate sections are zero. -/
theorem homogeneousCoordinateSections_eq_zero_of_negative [Nontrivial ι]
    (q : ℤ) (hq : q < 0) (w : homogeneousCoordinateSections R (ι := ι) q) : w = 0 := by
  apply Subtype.ext
  funext i
  apply coordinateLocalizationToLaurent_injective R i
  change coordinateLocalizationToLaurent R i (w.val i) = coordinateLocalizationToLaurent R i 0
  rw [map_zero]
  apply homogeneous_laurent_eq_zero_of_chart_regular_of_negative R _ q hq
  · exact (mem_homogeneousLaurentSubmodule_iff R q _).mp (w.property.1 i)
  · intro j
    apply (mem_range_coordinateLocalizationToLaurent_iff R _ j).mp
    exact ⟨w.val j, w.property.2 j i⟩

end Projective
