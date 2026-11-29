import PoleReduction.DifferentialForms.GradedMonomialBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Integral monomial bases from actual coefficient extension

Coefficient extension acts on the actual polynomial quotient and its integer
homogeneous pieces. An integral spanning family of monomial classes remains
spanning after any coefficient extension. Comparing its cardinality with the
dimension on an injective field fiber then proves integral independence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators TensorProduct

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable {R S K σ ι β : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Coefficient extension carries the given generated ideal into the generated
ideal of the extended polynomials. -/
theorem generatedIdeal_le_comap_coefficientExtension
    (g : ι → MvPolynomial σ R) :
    Ideal.span (Set.range g) ≤
      (Ideal.span (Set.range fun i => map (algebraMap R S) (g i))).comap
        (mapAlgHom (Algebra.ofId R S)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span (Set.mem_range_self i)

/-- The actual map of polynomial quotients induced by coefficient extension. -/
def quotientCoefficientExtension (g : ι → MvPolynomial σ R) :
    (MvPolynomial σ R ⧸ Ideal.span (Set.range g)) →ₐ[R]
      MvPolynomial σ S ⧸
        Ideal.span (Set.range fun i => map (algebraMap R S) (g i)) :=
  Ideal.quotientMapₐ _ (mapAlgHom (Algebra.ofId R S))
    (generatedIdeal_le_comap_coefficientExtension g)

@[simp]
theorem quotientCoefficientExtension_mkQ (g : ι → MvPolynomial σ R)
    (h : MvPolynomial σ R) :
    quotientCoefficientExtension (S := S) g ((Ideal.span (Set.range g)).mkQ h) =
      (Ideal.span (Set.range fun i => map (algebraMap R S) (g i))).mkQ
        (map (algebraMap R S) h) := rfl

/-- Coefficient extension restricts to the actual degree-q quotient image. -/
def quotientPieceCoefficientExtension (g : ι → MvPolynomial σ R) (q : ℤ) :
    quotientPiece (Ideal.span (Set.range g)) q →ₗ[R]
      quotientPiece (Ideal.span (Set.range fun i => map (algebraMap R S) (g i))) q where
  toFun z := ⟨quotientCoefficientExtension g z.val, by
    obtain ⟨h, hh⟩ := z.property
    have hmap : (map (algebraMap R S) h.val).IsWeightedHomogeneous (1 : σ → ℤ) q := by
      intro u hu
      apply h.property
      intro hz
      exact hu (by rw [coeff_map, hz, map_zero])
    refine ⟨⟨map (algebraMap R S) h.val, hmap⟩, ?_⟩
    rw [← hh]
    rfl⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul (quotientCoefficientExtension g).toLinearMap a x.val)

@[simp]
theorem quotientPieceCoefficientExtension_monomial
    (g : ι → MvPolynomial σ R) (q : ℤ) (u : degreeMonomials σ q) :
    quotientPieceCoefficientExtension (S := S) g q
        (quotientMonomial R σ (Ideal.span (Set.range g)) q u) =
      quotientMonomial S σ
        (Ideal.span (Set.range fun i => map (algebraMap R S) (g i))) q u := by
  apply Subtype.ext
  change quotientCoefficientExtension (S := S) g
      ((Ideal.span (Set.range g)).mkQ (monomial u.val 1)) = _
  rw [quotientCoefficientExtension_mkQ, map_monomial, map_one]
  rfl

/-- An integral monomial spanning family spans the actual quotient piece after
coefficient extension. No flatness or field hypothesis is used here. -/
theorem quotientMonomial_span_coefficientExtension [Finite β]
    (g : ι → MvPolynomial σ R) (q : ℤ) (u : β → degreeMonomials σ q)
    (hspan : Submodule.span R
      (Set.range fun i => quotientMonomial R σ (Ideal.span (Set.range g)) q (u i)) = ⊤) :
    Submodule.span S (Set.range fun i => quotientMonomial S σ
      (Ideal.span (Set.range fun j => map (algebraMap R S) (g j))) q (u i)) = ⊤ := by
  classical
  let := Fintype.ofFinite β
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range fun j => map (algebraMap R S) (g j))
  let F := quotientPieceCoefficientExtension (S := S) g q
  apply top_le_iff.mp
  rw [← quotientMonomial_span S σ J q]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have hv : quotientMonomial R σ I q v ∈
      Submodule.span R (Set.range fun i => quotientMonomial R σ I q (u i)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
  have he := congrArg F ha
  have he' : (∑ i, algebraMap R S (a i) • quotientMonomial S σ J q (u i)) =
      quotientMonomial S σ J q v := by
    simpa only [F, I, J, map_sum, map_smul, quotientPieceCoefficientExtension_monomial,
      algebraMap_smul] using he
  rw [← he']
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Field K] [Algebra R K]

/-- The field-fiber Hilbert count upgrades actual integral monomial generators
to an independent family. Coefficient injectivity is stated explicitly. -/
theorem quotientMonomial_linearIndependent_of_field_dimension [Finite β]
    (hinj : Function.Injective (algebraMap R K))
    (g : ι → MvPolynomial σ R) (q : ℤ) (u : β → degreeMonomials σ q)
    (hspan : Submodule.span R
      (Set.range fun i => quotientMonomial R σ (Ideal.span (Set.range g)) q (u i)) = ⊤)
    (hdim : Nat.card β = Module.finrank K (quotientPiece
      (Ideal.span (Set.range fun j => map (algebraMap R K) (g j))) q)) :
    LinearIndependent R (fun i =>
      quotientMonomial R σ (Ideal.span (Set.range g)) q (u i)) := by
  classical
  let := Fintype.ofFinite β
  let F := quotientPieceCoefficientExtension (S := K) g q
  have hli : LinearIndependent K (fun i => quotientMonomial K σ
      (Ideal.span (Set.range fun j => map (algebraMap R K) (g j))) q (u i)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · exact (quotientMonomial_span_coefficientExtension (S := K) g q u hspan).ge
    · simpa only [Nat.card_eq_fintype_card] using hdim
  have hli' : LinearIndependent R (fun i => F
      (quotientMonomial R σ (Ideal.span (Set.range g)) q (u i))) := by
    have h := hli.restrict_scalars (R := R) (by simpa only [Algebra.smul_def, mul_one] using hinj)
    simpa only [F, quotientPieceCoefficientExtension_monomial] using h
  exact hli'.of_comp F

end Projective.Koszul
