import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Exterior powers commute with arbitrary scalar extension

For any commutative algebra `R -> A` and any `R`-module `M`, the exterior
power of `A tensor_R M` is the base change of the exterior power of `M`.
The construction uses square-zero exterior generators and their pairwise
anticommutation, without inverting 2 or assuming flatness or freeness.
-/

noncomputable section

open scoped TensorProduct BigOperators

namespace Projective.ExteriorBaseChange

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The generator map into the scalar extension of the original exterior algebra. -/
def vectorToTensorAlgebra : A ⊗[R] M →ₗ[A] A ⊗[R] ExteriorAlgebra R M :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ExteriorAlgebra.ι R)

@[simp]
theorem vectorToTensorAlgebra_tmul (a : A) (m : M) :
    vectorToTensorAlgebra R A M (a ⊗ₜ[R] m) = a ⊗ₜ[R] ExteriorAlgebra.ι R m := rfl

private theorem vectorToTensorAlgebra_anticomm (x y : A ⊗[R] M) :
    vectorToTensorAlgebra R A M x * vectorToTensorAlgebra R A M y +
      vectorToTensorAlgebra R A M y * vectorToTensorAlgebra R A M x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | tmul b n =>
      rw [vectorToTensorAlgebra_tmul, vectorToTensorAlgebra_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a,
        ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
    | add y z hy hz =>
      rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hz, add_zero]
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]

/-- Square-zero generators remain square-zero under scalar extension,
including in characteristic two. -/
theorem vectorToTensorAlgebra_square_zero (x : A ⊗[R] M) :
    vectorToTensorAlgebra R A M x * vectorToTensorAlgebra R A M x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [vectorToTensorAlgebra_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero]
    exact vectorToTensorAlgebra_anticomm R A M x y

/-- The characteristic-free exterior-algebra map used in each homogeneous degree. -/
def toTensorAlgebra : ExteriorAlgebra A (A ⊗[R] M) →ₐ[A] A ⊗[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.lift A ⟨vectorToTensorAlgebra R A M, vectorToTensorAlgebra_square_zero R A M⟩

@[simp]
theorem toTensorAlgebra_ι_tmul (a : A) (m : M) :
    toTensorAlgebra R A M (ExteriorAlgebra.ι A (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] ExteriorAlgebra.ι R m := by
  rw [toTensorAlgebra, ExteriorAlgebra.lift_ι_apply, vectorToTensorAlgebra_tmul]

theorem toTensorAlgebra_ιMulti_one (q : ℕ) (v : Fin q → M) :
    toTensorAlgebra R A M (ExteriorAlgebra.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i)) =
      (1 : A) ⊗ₜ[R] ExteriorAlgebra.ιMulti R q v := by
  change toTensorAlgebra R A M
    (ExteriorAlgebra.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i)) =
    (Algebra.TensorProduct.includeRight : ExteriorAlgebra R M →ₐ[R]
      A ⊗[R] ExteriorAlgebra R M) (ExteriorAlgebra.ιMulti R q v)
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn,
    Function.comp_def, toTensorAlgebra_ι_tmul, Algebra.TensorProduct.includeRight_apply]

/-- A homogeneous-degree projection supplied by the alternating universal property. -/
def degreeProjection (q : ℕ) : ExteriorAlgebra R M →ₗ[R] ⋀[R]^q M :=
  ExteriorAlgebra.liftAlternating (Function.update 0 q (exteriorPower.ιMulti R q))

@[simp]
theorem degreeProjection_ιMulti (q : ℕ) (v : Fin q → M) :
    degreeProjection R M q (ExteriorAlgebra.ιMulti R q v) = exteriorPower.ιMulti R q v := by
  simp [degreeProjection]

/-- The exterior power of the scalar extension mapped to the scalar-extended exterior power. -/
def toTensor (q : ℕ) : (⋀[A]^q (A ⊗[R] M)) →ₗ[A] A ⊗[R] (⋀[R]^q M) :=
  (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
    (degreeProjection R M q)).comp
    ((toTensorAlgebra R A M).toLinearMap.comp (Submodule.subtype _))

@[simp]
theorem toTensor_ιMulti_one (q : ℕ) (v : Fin q → M) :
    toTensor R A M q (exteriorPower.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i)) =
      (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R q v := by
  change TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
    (degreeProjection R M q)
      (toTensorAlgebra R A M
        (ExteriorAlgebra.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i))) = _
  rw [toTensorAlgebra_ιMulti_one, TensorProduct.AlgebraTensorModule.map_tmul,
    LinearMap.id_apply, degreeProjection_ιMulti]

/-- Alternating inclusion of the original module into the scalar-extended exterior power. -/
def inclusionAlternating (q : ℕ) : M [⋀^Fin q]→ₗ[R] (⋀[A]^q (A ⊗[R] M)) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti A q).toMultilinearMap.restrictScalars R).compLinearMap
      (fun _ => TensorProduct.mk R A M 1)
  map_eq_zero_of_eq' _v _i _j hv hij :=
    (exteriorPower.ιMulti A q).map_eq_zero_of_eq _ (congrArg (fun m => (1 : A) ⊗ₜ[R] m) hv) hij

/-- Extension of the original exterior inclusion by the scalar tensor universal property. -/
def fromTensor (q : ℕ) : A ⊗[R] (⋀[R]^q M) →ₗ[A] ⋀[A]^q (A ⊗[R] M) :=
  (exteriorPower.alternatingMapLinearEquiv (inclusionAlternating R A M q)).liftBaseChange A

@[simp]
theorem fromTensor_tmul_ιMulti (q : ℕ) (a : A) (v : Fin q → M) :
    fromTensor R A M q (a ⊗ₜ[R] exteriorPower.ιMulti R q v) =
      a • exteriorPower.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i) := by
  rw [fromTensor, LinearMap.liftBaseChange_tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem span_one_tmul :
    Submodule.span A (Set.range (fun m : M => (1 : A) ⊗ₜ[R] m)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have h := Submodule.smul_mem
      (Submodule.span A (Set.range (fun m : M => (1 : A) ⊗ₜ[R] m))) a
      (Submodule.subset_span ⟨m, rfl⟩)
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem toTensor_fromTensor (q : ℕ) (x : A ⊗[R] (⋀[R]^q M)) :
    toTensor R A M q (fromTensor R A M q x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R q (M := M))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      rw [fromTensor_tmul_ιMulti, map_smul, toTensor_ιMulti_one]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul r w _ hw => simp only [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem fromTensor_toTensor (q : ℕ) (x : ⋀[A]^q (A ⊗[R] M)) :
    fromTensor R A M q (toTensor R A M q x) = x := by
  have h : (fromTensor R A M q).comp (toTensor R A M q) = LinearMap.id := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
      (exteriorPower.ιMulti_span_of_span A q (A ⊗[R] M) (span_one_tmul R A M))).mpr
    rintro ⟨_, v, hv, rfl⟩
    change fromTensor R A M q (toTensor R A M q (exteriorPower.ιMulti A q v)) =
      exteriorPower.ιMulti A q v
    choose u hu using fun i => hv ⟨i, rfl⟩
    have he : v = fun i => (1 : A) ⊗ₜ[R] u i := funext (fun i => (hu i).symm)
    rw [he, toTensor_ιMulti_one, fromTensor_tmul_ιMulti, one_smul]
  exact LinearMap.congr_fun h x

/-- Exterior powers commute with arbitrary extension of scalars, in every degree. -/
def equiv (q : ℕ) : (⋀[A]^q (A ⊗[R] M)) ≃ₗ[A] A ⊗[R] (⋀[R]^q M) :=
  LinearEquiv.ofLinearMap (toTensor R A M q) (fromTensor R A M q)
    (by apply LinearMap.ext; intro x; exact toTensor_fromTensor R A M q x)
    (by apply LinearMap.ext; intro x; exact fromTensor_toTensor R A M q x)

@[simp]
theorem equiv_ιMulti_one (q : ℕ) (v : Fin q → M) :
    equiv R A M q (exteriorPower.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i)) =
      (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R q v :=
  toTensor_ιMulti_one R A M q v

/-- Pure tensor wedges include the product of all scalar coefficients. -/
theorem equiv_ιMulti_tmul (q : ℕ) (a : Fin q → A) (v : Fin q → M) :
    equiv R A M q (exteriorPower.ιMulti A q (fun i => a i ⊗ₜ[R] v i)) =
      (∏ i, a i) ⊗ₜ[R] exteriorPower.ιMulti R q v := by
  have h : (fun i => a i ⊗ₜ[R] v i) = fun i => a i • ((1 : A) ⊗ₜ[R] v i) := by
    funext i
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, AlternatingMap.map_smul_univ, map_smul, equiv_ιMulti_one]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp]
theorem equiv_symm_tmul_ιMulti (q : ℕ) (a : A) (v : Fin q → M) :
    (equiv R A M q).symm (a ⊗ₜ[R] exteriorPower.ιMulti R q v) =
      a • exteriorPower.ιMulti A q (fun i => (1 : A) ⊗ₜ[R] v i) :=
  fromTensor_tmul_ιMulti R A M q a v

/-- Degree zero is the scalar extension of the scalar ring, including the unit. -/
@[simp]
theorem equiv_degreeZero (a : A) :
    equiv R A M 0 ((exteriorPower.zeroEquiv A (A ⊗[R] M)).symm a) =
      a ⊗ₜ[R] (exteriorPower.zeroEquiv R M).symm 1 := by
  have hA : (exteriorPower.zeroEquiv A (A ⊗[R] M)).symm a =
      a • exteriorPower.ιMulti A 0 (fun i => (1 : A) ⊗ₜ[R] (Fin.elim0 i : M)) := by
    apply (exteriorPower.zeroEquiv A (A ⊗[R] M)).injective
    simp
  have hR : (exteriorPower.zeroEquiv R M).symm 1 =
      exteriorPower.ιMulti R 0 (fun i => (Fin.elim0 i : M)) := by
    apply (exteriorPower.zeroEquiv R M).injective
    simp
  rw [hA, hR, map_smul, equiv_ιMulti_one]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Projective.ExteriorBaseChange
