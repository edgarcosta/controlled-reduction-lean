import PoleReduction.Projective.FilteredIndependence
import PoleReduction.Projective.PrimitiveExactNumerator
import PoleReduction.Projective.WittJacobianQuotient
import PoleReduction.Projective.ComplementNumeratorNaturality
import PoleReduction.DifferentialForms.GriffithsNumeratorLattice

/-! # The filtered step in Griffiths independence

The actual global numerator maps, denominator raising, and Euler's identity
instantiate the general filtered-independence lemma. This file isolates the
kernel-control input. GlobalExactNumerator supplies that input from the
representation and pole lowering of actual global primitives.

The Witt specialization uses the already proved independent selected
monomials in the actual field-fiber Jacobian quotient. It does not substitute
Jacobian independence for de Rham independence: the global kernel criterion
is an explicit, separate input to the filtered argument.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 2048
open MvPolynomial AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

section Field

variable (K : Type u) [Field K] [CharZero K] {n d : ℕ}
variable (f : Coordinates K (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

omit [CharZero K] in
/-- Homogeneous numerators mapped directly to actual global cohomology. -/
def globalNumeratorClassMap (m : ℕ) : complementNumeratorSpace K n d m →ₗ[K]
    (complementGlobalDeRhamComplex K f hf hd).homology (n + 1) :=
  (complementGlobalTopClass K f hf hd).comp (complementGlobalNumeratorLinear K f hf hd m)

/-- Global kernel control upgrades the independent Jacobian leading classes
to independent actual de Rham classes, across all pole orders. -/
theorem globalNumeratorFamily_linearIndependent_of_kernel_control
    (hkernel : ∀ (m : ℕ) (b : complementNumeratorSpace K n d m),
      complementGlobalTopClass K f hf hd (complementGlobalNumeratorLinear K f hf hd m b) = 0 →
        b.val ∈ Ideal.span (Set.range fun i => pderiv i f))
    {ι : ℕ → Type*} (b : ∀ m, ι m → complementNumeratorSpace K n d m)
    (hli : ∀ m, LinearIndependent K (fun i =>
      (Ideal.span (Set.range fun j => pderiv j f)).mkQ (b m i).val)) :
    LinearIndependent K (fun i : Σ m, ι m =>
      complementGlobalTopClass K f hf hd
        (complementGlobalNumeratorLinear K f hf hd i.1 (b i.1 i.2))) := by
  let J := Ideal.span (Set.range fun j => pderiv j f)
  let C := globalNumeratorClassMap K f hf hd
  let q := fun m : ℕ => Koszul.quotientProjection J ((m : ℤ) * d - (n + 2 : ℕ))
  apply sigma_linearIndependent_of_kernel_control C q (complementNumeratorRaise K f hf)
  · intro m
    ext b
    change complementGlobalTopClass K f hf hd
      (complementGlobalNumeratorLinear K f hf hd (m + 1) (complementNumeratorRaise K f hf m b)) = _
    rw [complementGlobalNumeratorLinear_raise]
    rfl
  · intro m
    ext b
    change J.mkQ (f * b.val) = 0
    exact (Submodule.Quotient.mk_eq_zero J).mpr
      (Ideal.mul_mem_right b.val J (homogeneous_equation_mem_jacobian K f hf hd))
  · intro m b hb
    change J.mkQ b.val = 0
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hkernel m b hb)
  · exact hli

end Field

section Witt

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable (K : Type u) [Field K] [Algebra (WittVector p k) K] {n d : ℕ}
local notation "W" => WittVector p k
variable (f : MvPolynomial (Fin (n + 2)) (WittVector p k))
  (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
  [hSmooth : Smooth (divisorToBase (WittVector p k) (n + 1) f hf)] (hpd : ¬p ∣ d)
include hf h0 hpd hSmooth

/-- Actual integral high-degree vanishing gives coordinate powers in the
Jacobian ideal on every field fiber. The criterion is derived from smoothness. -/
theorem wittJacobian_coordinate_powers_on_field :
    ∀ i : Fin (n + 2), ∃ e : ℕ,
      X i ^ e ∈ Ideal.span (Set.range fun j => pderiv j (map (algebraMap W K) f)) := by
  intro i
  let e := (n + 2) * (d - 2) + 1
  have he : (X i ^ e : MvPolynomial (Fin (n + 2)) W).IsHomogeneous e := by
    simpa only [one_mul] using (isHomogeneous_X W i).pow e
  have hmem := Koszul.wittJacobian_homogeneous_mem_above_of_smooth f hf h0 hpd
    (X i ^ e) e he (by change (n + 2) * (d - 2) < (n + 2) * (d - 2) + 1; omega)
  have himage := Koszul.generatedIdeal_le_comap_coefficientExtension
    (S := K) (fun j => pderiv j f) hmem
  refine ⟨e, ?_⟩
  change map (algebraMap W K) (X i ^ e) ∈
    Ideal.span (Set.range fun j => map (algebraMap W K) (pderiv j f)) at himage
  simpa only [map_pow, map_X, pderiv_map] using himage

/-- Smoothness and the prime-to-degree condition prevent the equation from
vanishing identically on any receiving field fiber. -/
theorem wittEquation_map_ne_zero : map (algebraMap W K) f ≠ 0 := by
  intro hz
  obtain ⟨e, he⟩ := wittJacobian_coordinate_powers_on_field K f hf h0 hpd (0 : Fin (n + 2))
  have hJ : Ideal.span (Set.range fun j => pderiv j (map (algebraMap W K) f)) = ⊥ := by
    simp only [hz, map_zero, Set.range_const, Ideal.span_singleton_zero]
  rw [hJ, Ideal.mem_bot] at he
  exact (pow_ne_zero e (X_ne_zero (0 : Fin (n + 2)))) he

variable [CharZero K] (hd : 0 < d)

/-- The full family of selected Witt monomials is independent in field
cohomology as soon as the actual global exact kernel is controlled. -/
theorem wittGriffithsNumeratorClass_sigma_linearIndependent_of_kernel_control
    (hkernel : ∀ (m : ℕ) (b : complementNumeratorSpace K n d m),
      complementGlobalTopClass K (map (algebraMap W K) f) (hf.map (algebraMap W K)) hd
        (complementGlobalNumeratorLinear K (map (algebraMap W K) f)
          (hf.map (algebraMap W K)) hd m b) = 0 →
        b.val ∈ Ideal.span (Set.range fun i => pderiv i (map (algebraMap W K) f))) :
    LinearIndependent K (fun i : Σ m : ℕ,
      Koszul.wittJacobianMonomialIndex f ((m : ℤ) * d - (n + 2 : ℕ)) =>
        wittGriffithsNumeratorClass K f hf hd i.1 i.2) := by
  let g := map (algebraMap W K) f
  let J := Ideal.span (Set.range fun i => pderiv i g)
  let b := fun (m : ℕ) (i : Koszul.wittJacobianMonomialIndex f
      ((m : ℤ) * d - (n + 2 : ℕ))) =>
    complementNumeratorMap W K m
      (Koszul.wittJacobianMonomialLift f ((m : ℤ) * d - (n + 2 : ℕ)) i)
  have hli (m : ℕ) : LinearIndependent K (fun i => J.mkQ (b m i).val) := by
    let q : ℤ := (m : ℤ) * d - (n + 2 : ℕ)
    let J' := Ideal.span (Set.range fun i => map (algebraMap W K) (pderiv i f))
    have hJ : J = J' := by simp only [J, g, J', pderiv_map]
    have h := (Koszul.wittJacobianFieldMonomialClass_linearIndependent K f hf h0 hpd q).map'
      (Koszul.quotientPiece J' q).subtype (Submodule.ker_subtype _)
    rw [hJ]
    convert h using 1
    funext i
    change J'.mkQ (map (algebraMap W K) (monomial i.val.val 1)) = J'.mkQ (monomial i.val.val 1)
    rw [map_monomial, map_one]
  have h := globalNumeratorFamily_linearIndependent_of_kernel_control K g
    (hf.map (algebraMap W K)) hd hkernel b hli
  convert h using 1
  funext i
  exact complementNumeratorClass_eq_mapped_global W K f hf hd i.1
    (Koszul.wittJacobianMonomialLift f _ i.2)

/-- Restriction to the actual finite selected Griffiths family. -/
theorem wittGriffithsNumeratorFamily_linearIndependent_of_kernel_control
    (hkernel : ∀ (m : ℕ) (b : complementNumeratorSpace K n d m),
      complementGlobalTopClass K (map (algebraMap W K) f) (hf.map (algebraMap W K)) hd
        (complementGlobalNumeratorLinear K (map (algebraMap W K) f)
          (hf.map (algebraMap W K)) hd m b) = 0 →
        b.val ∈ Ideal.span (Set.range fun i => pderiv i (map (algebraMap W K) f)))
    (r : ℕ) : LinearIndependent K (wittGriffithsNumeratorFamily K f hf hd r) := by
  let emb : wittGriffithsNumeratorIndex (d := d) f r →
      (Σ m : ℕ, Koszul.wittJacobianMonomialIndex f ((m : ℤ) * d - (n + 2 : ℕ))) :=
    fun i => ⟨i.1.val, i.2⟩
  have hemb : Function.Injective emb := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hij : i = j := Fin.ext (congrArg Sigma.fst he)
    subst j
    have hxy : x = y := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    subst y
    rfl
  exact (wittGriffithsNumeratorClass_sigma_linearIndependent_of_kernel_control
    K f hf h0 hpd hd hkernel).comp emb hemb

end Witt

end Projective.DifferentialForms
