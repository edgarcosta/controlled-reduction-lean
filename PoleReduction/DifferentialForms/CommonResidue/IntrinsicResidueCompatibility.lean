import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarExtension

/-! The coordinate residue agrees with the intrinsic residue sequence.
Scalar extension carries its integral values to the generic logarithmic stage. -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Projective.CommonResidue.Intrinsic

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective fun p : P => t * p)
private theorem resL_apply (q : ℕ) (x : L R P A y t (q + 1))
    (w : LogForms R P y q)
    (hw : logGenerator R P A y t q w = classOf R P A y (q + 1) x.val) :
    resL R P A y t hyS ht q x = logFormMap R P y (P ⧸ Ideal.span {t}) q w := by
  have h : logClass R P A y t q x = logGeneratorInRange R P A y t q w :=
    Subtype.ext hw.symm
  change residueEquiv R P A y t hyS ht q (logClass R P A y t q x) = _
  rw [h]
  exact residue_generator R P A y t hyS ht q w

private theorem resL_eq_of_properties (q : ℕ)
    (res : L R P A y t (q + 1) →ₗ[R]
      LogForms R (P ⧸ Ideal.span {t}) (fun i => algebraMap P (P ⧸ Ideal.span {t}) (y i)) q)
    (hreg : ∀ z, z.val ∈ LinearMap.range (reg R P A y (q + 1)) → res z = 0)
    (hres : ∀ w : LogForms R P y q, ∀ hw : logWedge R P A y t q w ∈ L R P A y t (q + 1),
      res ⟨_, hw⟩ = logFormMap R P y (P ⧸ Ideal.span {t}) q w)
    (x : L R P A y t (q + 1)) : resL R P A y t hyS ht q x = res x := by
  obtain ⟨w, hw⟩ := (logClass R P A y t q x).property
  have hwedge : logWedge R P A y t q w ∈ L R P A y t (q + 1) :=
    Submodule.mem_sup_right ⟨w, rfl⟩
  have hz : x.val - logWedge R P A y t q w ∈
      LinearMap.range (reg R P A y (q + 1)) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change classOf R P A y (q + 1) (x.val - logWedge R P A y t q w) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hw.symm
  have hzero := hreg (x - ⟨_, hwedge⟩) hz
  rw [map_sub] at hzero
  exact (resL_apply R P A y t hyS ht q x w hw).trans
    ((hres w hwedge).symm.trans (sub_eq_zero.mp hzero).symm)

variable [Finite I] [Algebra.FormallySmooth (MvPolynomial I R) P]
set_option maxHeartbeats 800000 in
-- The two constructions use different quotient presentations.
private theorem resL_eq_intrinsic_residue (q : ℕ)
    (x : L R P (Localization.Away t) y t (q + 1)) :
    resL R P (Localization.Away t) y t hyS ht q x =
      (Projective.CommonResidue.exists_surjective_residue_with_regular_kernel R P y hyS t ht
        q).choose x := by
  have hr := (Projective.CommonResidue.exists_surjective_residue_with_regular_kernel R P y hyS t ht
    q).choose_spec
  apply resL_eq_of_properties R P (Localization.Away t) y t hyS ht q
    ((Projective.CommonResidue.exists_surjective_residue_with_regular_kernel R P y hyS t ht
      q).choose.restrictScalars R)
  · intro z hz
    exact (hr.2.1 z).mpr hz
  · intro w hw
    obtain ⟨hw', h⟩ := hr.2.2 w
    exact h

variable (K : Type*) [CommRing K] [Algebra R K] [Module.Flat R K]
set_option maxHeartbeats 800000 in
-- The tensor image is identified with the extended logarithmic submodule.
set_option maxRecDepth 2048 in
-- The scalar-extended residue comparison exceeds the default recursion depth.
/-- The scalar residue extends the residue supplied by the intrinsic sequence. -/
theorem resK_intrinsic_tmul (q : ℕ) (a : K)
    (x : L R P (Localization.Away t) y t (q + 1)) :
    resK R K P (Localization.Away t) y t hyS ht q
      ⟨a ⊗ₜ[R] x.val, Submodule.tmul_mem_baseChange_of_mem a x.property⟩ =
      a ⊗ₜ[R] (Projective.CommonResidue.exists_surjective_residue_with_regular_kernel R P y hyS t ht
        q).choose x := by
  change ((resL R P (Localization.Away t) y t hyS ht q).baseChange K)
    ((Submodule.toBaseChange.toLinearEquiv K
      ((L R P (Localization.Away t) y t (q + 1)).restrictScalars R)).symm
        ⟨a ⊗ₜ[R] x.val, _⟩) = _
  exact (congrArg
    ((resL R P (Localization.Away t) y t hyS ht q).baseChange K)
    (Submodule.toBaseChange.toLinearEquiv_symm_apply K
      ((L R P (Localization.Away t) y t (q + 1)).restrictScalars R) a
        ⟨x.val, x.property⟩)).trans
      ((LinearMap.baseChange_tmul _ a _).trans
        (congrArg (fun z => a ⊗ₜ[R] z) (resL_eq_intrinsic_residue R P y t hyS ht q x)))

end Projective.CommonResidue.Intrinsic
