import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Smooth.Flat

/-!
# Finite presentation through a faithfully flat etale cover

An etale algebra has a model over a finitely generated integer subalgebra.
A finite refinement makes that model faithfully flat. Tensoring with the original
base then reduces source descent to faithfully flat base-change descent.
-/

noncomputable section

open scoped TensorProduct

namespace Projective.CommonResidue

theorem faithfullyFlat_tensorProduct_of_range_subset
    {A E B : Type*} [CommRing A] [CommRing E] [CommRing B]
    [Algebra A E] [Algebra A B] [Module.Flat A E]
    (h : Set.range (PrimeSpectrum.comap (algebraMap A B)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A E))) :
    Module.FaithfullyFlat B (B ⊗[A] E) := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let r := PrimeSpectrum.comap (algebraMap A B) p
  let k := r.asIdeal.ResidueField
  let K := p.asIdeal.ResidueField
  let : Algebra k K :=
    (Ideal.ResidueField.map r.asIdeal p.asIdeal (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A k K := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (Ideal.ResidueField.map_algebraMap r.asIdeal p.asIdeal
      (algebraMap A B) rfl a).symm)
  have : Nontrivial (k ⊗[A] E) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap r).mpr (h ⟨p, rfl⟩)
  have : Nontrivial (K ⊗[k] (k ⊗[A] E)) := inferInstance
  have : Nontrivial (K ⊗[A] E) :=
    (Algebra.TensorProduct.cancelBaseChange A k K K E).symm.toEquiv.nontrivial
  have : Nontrivial (K ⊗[B] (B ⊗[A] E)) :=
    (Algebra.TensorProduct.cancelBaseChange A B K K E).toEquiv.nontrivial
  exact (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mp inferInstance

theorem faithfullyFlat_tensorProduct_of_map_span_eq_top
    {A E B : Type*} [CommRing A] [CommRing E] [CommRing B]
    [Algebra A E] [Algebra A B] [Module.Flat A E]
    (s : Set A)
    (himage : (PrimeSpectrum.zeroLocus s)ᶜ =
      Set.range (PrimeSpectrum.comap (algebraMap A E)))
    (hspan : Ideal.map (algebraMap A B) (Ideal.span s) = ⊤) :
    Module.FaithfullyFlat B (B ⊗[A] E) := by
  apply faithfullyFlat_tensorProduct_of_range_subset
  rintro _ ⟨p, rfl⟩
  rw [← himage]
  intro hp
  have hle : Ideal.map (algebraMap A B) (Ideal.span s) ≤ p.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    exact hp
  rw [hspan] at hle
  exact p.isPrime.ne_top (top_le_iff.mp hle)

universe u

set_option backward.isDefEq.respectTransparency false in
theorem exists_finitePresentation_faithfullyFlat_refinement
    {A : Type u} {E P : Type*} [CommRing A] [CommRing E] [CommRing P]
    [Algebra A E] [Algebra A P]
    [Module.Flat A E] [Algebra.FinitePresentation A E]
    [Module.FaithfullyFlat P (P ⊗[A] E)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra B P),
      IsScalarTower A B P ∧ Algebra.FinitePresentation A B ∧
        Module.FaithfullyFlat B (B ⊗[A] E) := by
  classical
  obtain ⟨s, hs⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp
    ⟨isCompact_range (PrimeSpectrum.continuous_comap (algebraMap A E)),
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range⟩
  have hcover (p : PrimeSpectrum P) : PrimeSpectrum.comap (algebraMap A P) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap A E)) := by
    obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := P) (B := P ⊗[A] E) p
    refine ⟨PrimeSpectrum.comap Algebra.TensorProduct.includeRight.toRingHom q, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply,
      ← Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap,
      PrimeSpectrum.comap_comp_apply]
    rfl
  have hspan : Ideal.map (algebraMap A P) (Ideal.span (s : Set A)) = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := hcover p
    rw [← hs] at hh
    apply hh
    intro a ha
    exact hp (Ideal.mem_map_of_mem _ (Ideal.subset_span ha))
  have hone : (1 : P) ∈ Ideal.span (algebraMap A P '' (s : Set A)) := by
    rw [← Ideal.map_span, hspan]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (R := P)).mp hone
  let T := MvPolynomial s A
  let t : T := ∑ i : s, MvPolynomial.X i * MvPolynomial.C (i : A) - 1
  let I : Ideal T := Ideal.span {t}
  let B := T ⧸ I
  let g : T →ₐ[A] P := MvPolynomial.aeval c
  have hX (i : s) : g (MvPolynomial.X i) = c i := MvPolynomial.aeval_X c i
  have hC (a : A) : g (MvPolynomial.C a) = algebraMap A P a :=
    MvPolynomial.aeval_C c a
  have ht : g t = 0 := by
    simp only [t, map_sub, map_sum, map_mul, hX, hC, map_one, sub_eq_zero]
    simpa only [smul_eq_mul] using hc
  have hI : I ≤ RingHom.ker g.toRingHom := by
    change Ideal.span {t} ≤ RingHom.ker g.toRingHom
    rw [Ideal.span_le]
    rintro x (rfl : x = t)
    exact ht
  let f : B →ₐ[A] P := Ideal.Quotient.liftₐ I g hI
  let : Algebra B P := f.toRingHom.toAlgebra
  have htower : IsScalarTower A B P :=
    IsScalarTower.of_algebraMap_eq' (R := A) (S := B) (A := P) (by
      ext a
      exact (f.commutes a).symm)
  have hfp : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton t)
  have hB : Ideal.map (algebraMap A B) (Ideal.span (s : Set A)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrel : (∑ i : s, (Ideal.Quotient.mk I (MvPolynomial.X i)) *
        algebraMap A B (i : A)) = 1 := by
      have ht0 : Ideal.Quotient.mk I t = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
      have hC' (a : A) : Ideal.Quotient.mk I (MvPolynomial.C a) =
          algebraMap A B a := rfl
      simpa only [t, map_sub, map_sum, map_mul, map_one, hC', sub_eq_zero] using ht0
    rw [← hrel]
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_left
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span i.property)
  exact ⟨B, inferInstance, inferInstance, inferInstance, htower, hfp,
    faithfullyFlat_tensorProduct_of_map_span_eq_top (s : Set A) hs hB⟩

theorem finitePresentation_of_faithfullyFlat_tensor_equiv
    {R A P E Q : Type*}
    [CommRing R] [CommRing A] [CommRing P] [CommRing E] [CommRing Q]
    [Algebra R A] [Algebra R P] [Algebra A P] [IsScalarTower R A P]
    [Algebra R E] [Algebra A E] [IsScalarTower R A E]
    [Algebra R Q] [Module.FaithfullyFlat A E]
    [Algebra.FinitePresentation R A] [Algebra.FiniteType R E]
    [Algebra.FinitePresentation R Q]
    (e : E ⊗[A] P ≃ₐ[R] Q) : Algebra.FinitePresentation R P := by
  have : Algebra.FinitePresentation R (E ⊗[A] P) :=
    Algebra.FinitePresentation.equiv e.symm
  have : Algebra.FinitePresentation E (E ⊗[A] P) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R E _
  have : Algebra.FinitePresentation A P :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat E
  exact Algebra.FinitePresentation.trans R A P

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem finitePresentation_of_faithfullyFlat_etale_comp
    {R P Q : Type}
    [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q]
    [IsScalarTower R P Q]
    [Module.FaithfullyFlat P Q] [Algebra.Etale P Q]
    [Algebra.FinitePresentation R Q] : Algebra.FinitePresentation R P := by
  obtain ⟨A₀, E₀, _, _, hfg, het, ⟨e₀⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ P Q
  have : Algebra.FiniteType ℤ A₀ := ⟨A₀.fg_top.mpr hfg⟩
  have : Algebra.FinitePresentation ℤ A₀ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.FaithfullyFlat P (P ⊗[A₀] E₀) :=
    Module.FaithfullyFlat.of_linearEquiv P _ e₀.symm.toLinearEquiv
  obtain ⟨A₁, _, _, _, htower, hfp, hff⟩ :=
    exists_finitePresentation_faithfullyFlat_refinement (A := A₀) (E := E₀) (P := P)
  let : Algebra ℤ A₁ := inferInstance
  have : IsScalarTower ℤ A₀ A₁ := inferInstance
  have : Algebra.FinitePresentation ℤ A₁ :=
    Algebra.FinitePresentation.trans ℤ A₀ A₁
  let E₁ := A₁ ⊗[A₀] E₀
  let T := A₁ ⊗[ℤ] R
  let f : T →ₐ[A₁] P :=
    (algebraMap R P).toIntAlgHom.liftEquiv ℤ A₁ R P
  let : Algebra T P := f.toRingHom.toAlgebra
  have : IsScalarTower A₁ T P := IsScalarTower.of_algebraMap_eq' (R := A₁) (S := T) (A := P) (by
    ext a
    exact (f.commutes a).symm)
  have : IsScalarTower R T P := IsScalarTower.of_algebraMap_eq' (R := R) (S := T) (A := P) (by
    ext r
    change algebraMap R P r = (1 : A₁) • algebraMap R P r
    rw [one_smul])
  have : Algebra.FinitePresentation R T :=
    Algebra.FinitePresentation.equiv (Algebra.TensorProduct.commRight ℤ R A₁)
  let E := T ⊗[A₁] E₁
  have : Module.FaithfullyFlat T E := inferInstance
  have : Algebra.FinitePresentation T E := inferInstance
  have : Algebra.FinitePresentation R E := Algebra.FinitePresentation.trans R T E
  let eP : P ⊗[T] E ≃ₐ[P] Q :=
    (Algebra.TensorProduct.cancelBaseChange A₁ T P P E₁).trans
      ((Algebra.TensorProduct.cancelBaseChange A₀ A₁ P P E₀).trans e₀.symm)
  let eR : E ⊗[T] P ≃ₐ[R] Q :=
    ((Algebra.TensorProduct.comm T E P).restrictScalars R).trans (eP.restrictScalars R)
  exact finitePresentation_of_faithfullyFlat_tensor_equiv (A := T) (E := E) eR

end Projective.CommonResidue
