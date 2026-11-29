import PoleReduction.DifferentialForms.CommonResidue.LogarithmicResidue

/-! # Comparison with the degree-one logarithmic residue

The residue of the enlarged logarithmic presentation agrees with the
coefficient of its new logarithmic symbol modulo `t`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)

/-- The principal part of an enlarged-boundary form lies in the geometric logarithmic image. -/
def boundaryPrincipalPart (q : ℕ) :
    LogForms R P (LogResidueOne.boundary P y t) (q + 1) →ₗ[P]
      LinearMap.range (logGenerator R P A y t q) :=
  ((classOf R P A y (q + 1)).comp (boundaryFormMap R P A y t (q + 1))).codRestrict _ (by
    intro w
    apply (mem_L_iff R P A y t q _).mp
    rw [← range_boundaryFormMap]
    exact ⟨w, rfl⟩)

private theorem oneEquiv_symm (v : LogCotangent R P (LogResidueOne.boundary P y t)) :
    (exteriorPower.oneEquiv P (LogCotangent R P (LogResidueOne.boundary P y t))).symm v =
      exteriorPower.ιMulti P 1 (fun _ => v) := by
  apply (exteriorPower.oneEquiv P _).injective
  simp

private theorem boundaryPrincipalPart_d (a : P) :
    boundaryPrincipalPart R P A y t 0
      (exteriorPower.ιMulti P 1
        (fun _ => LogCotangent.d R P (LogResidueOne.boundary P y t) a)) = 0 := by
  apply Subtype.ext
  change classOf R P A y 1 (boundaryFormMap R P A y t 1 _) = 0
  rw [boundaryFormMap_ιMulti]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨exteriorPower.ιMulti P 1 (fun _ => LogCotangent.d R P y a),
    by rw [reg, logFormMap_ιMulti]; simp only [boundaryRestriction_d]⟩

private theorem boundaryPrincipalPart_some (i : I) :
    boundaryPrincipalPart R P A y t 0
      (exteriorPower.ιMulti P 1
        (fun _ => LogCotangent.dlog R P (LogResidueOne.boundary P y t) (some i))) = 0 := by
  apply Subtype.ext
  change classOf R P A y 1 (boundaryFormMap R P A y t 1 _) = 0
  rw [boundaryFormMap_ιMulti]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨exteriorPower.ιMulti P 1 (fun _ => LogCotangent.dlog R P y i),
    by rw [reg, logFormMap_ιMulti]; simp only [boundaryRestriction_dlog_some]⟩

private theorem boundaryPrincipalPart_none :
    boundaryPrincipalPart R P A y t 0
      (exteriorPower.ιMulti P 1
        (fun _ => LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)) =
      logGeneratorInRange R P A y t 0
        (exteriorPower.ιMulti P 0 (fun i => Fin.elim0 i)) := by
  apply Subtype.ext
  change classOf R P A y 1 (boundaryFormMap R P A y t 1 _) =
    classOf R P A y 1 (divide R P A y t 1 1
      (logWedgeLeft R P y 0 (LogCotangent.d R P y t)
        (exteriorPower.ιMulti P 0 (fun i => Fin.elim0 i))))
  rw [boundaryFormMap_ιMulti, logWedgeLeft_ιMulti]
  change classOf R P A y 1 _ = classOf R P A y 1
    (IsLocalization.Away.invSelf (S := A) t ^ 1 • logFormMap R P y A 1 _)
  rw [logFormMap_ιMulti, pow_one]
  have hl : (fun _ : Fin 1 => boundaryRestriction R P A y t
      (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)) =
      Fin.cons (IsLocalization.Away.invSelf (S := A) t •
        LogCotangent.restrictionLinear R P y A (LogCotangent.d R P y t))
        (fun i => LogCotangent.restrictionLinear R P y A (Fin.elim0 i)) := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.elim0 i) i
    exact boundaryRestriction_dlog_none R P A y t
  rw [hl, ← logWedgeLeft_ιMulti, map_smul, LinearMap.smul_apply, logWedgeLeft_ιMulti]
  rfl

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

set_option maxHeartbeats 2000000 in
-- The residue equivalence retains several scalar actions.
/-- Residue retains linearity over the original algebra through its divisor quotient. -/
theorem residue_smul (q : ℕ) (a : P) (x : LinearMap.range (logGenerator R P A y t q)) :
    residueEquiv R P A y t hyS ht f e hy q (a • x) =
      a • residueEquiv R P A y t hyS ht f e hy q x := by
  obtain ⟨w, hw⟩ := x.property
  have hx : logGeneratorInRange R P A y t q w = x := Subtype.ext hw
  rw [← hx, ← map_smul, residue_generator, residue_generator, map_smul]

/-- The intrinsic residue bundled with its original-algebra linearity. -/
def residueAlgebraLinear (q : ℕ) : LinearMap.range (logGenerator R P A y t q) →ₗ[P]
    LogForms R C yC q where
  toFun := residueEquiv R P A y t hyS ht f e hy q
  map_add' := (residueEquiv R P A y t hyS ht f e hy q).map_add
  map_smul' := residue_smul R P A y t hyS ht f e hy q

private def degreeOneResidue : LogCotangent R P (LogResidueOne.boundary P y t) →ₗ[P] C :=
  ((exteriorPower.zeroEquiv C (LogCotangent R C yC)).toLinearMap.restrictScalars P).comp
    ((residueAlgebraLinear R P A y t hyS ht f e hy 0).comp
      ((boundaryPrincipalPart R P A y t 0).comp
        (exteriorPower.oneEquiv P
          (LogCotangent R P (LogResidueOne.boundary P y t))).symm.toLinearMap))

set_option maxHeartbeats 2000000 in
-- The comparison crosses the two degree-zero scalar identifications.
/-- The residue equivalence in degree one agrees with the presentation residue. -/
theorem residueEquiv_eq_residueOne (w : LogCotangent R P (LogResidueOne.boundary P y t)) :
    exteriorPower.zeroEquiv C (LogCotangent R C yC)
      (residueEquiv R P A y t hyS ht f e hy 0
        (boundaryPrincipalPart R P A y t 0
          ((exteriorPower.oneEquiv P (LogCotangent R P (LogResidueOne.boundary P y t))).symm w))) =
      LogResidueOne.residue R P y t w := by
  have h : degreeOneResidue R P A y t hyS ht f e hy = LogResidueOne.residue R P y t := by
    apply LogCotangent.linearMap_ext_d
    · intro a
      change exteriorPower.zeroEquiv C (LogCotangent R C yC)
        (residueEquiv R P A y t hyS ht f e hy 0 (boundaryPrincipalPart R P A y t 0 _)) = _
      simp only [LinearEquiv.coe_coe]
      erw [oneEquiv_symm, boundaryPrincipalPart_d, map_zero, map_zero, LogResidueOne.residue_d]
    · intro i
      cases i with
      | some i =>
        change exteriorPower.zeroEquiv C (LogCotangent R C yC)
          (residueEquiv R P A y t hyS ht f e hy 0 (boundaryPrincipalPart R P A y t 0 _)) = _
        simp only [LinearEquiv.coe_coe]
        erw [oneEquiv_symm, boundaryPrincipalPart_some, map_zero, map_zero,
          LogResidueOne.residue_dlog_some]
      | none =>
        let z : LogForms R P y 0 := exteriorPower.ιMulti P 0 (fun i => Fin.elim0 i)
        let r := residueEquiv R P A y t hyS ht f e hy 0
        let E := exteriorPower.zeroEquiv C (LogCotangent R C yC)
        let B := boundaryPrincipalPart R P A y t 0
        change E (r (B ((exteriorPower.oneEquiv P
          (LogCotangent R P (LogResidueOne.boundary P y t))).symm
            (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)))) = _
        have h1 := oneEquiv_symm R P y t
          (LogCotangent.dlog R P (LogResidueOne.boundary P y t) none)
        have h2 := boundaryPrincipalPart_none R P A y t
        have h3 := residue_generator R P A y t hyS ht f e hy 0 z
        have h4 := logFormMap_ιMulti R P y C 0 (fun i => Fin.elim0 i)
        exact (congrArg (fun x => E (r (B x))) h1).trans
          ((congrArg (fun x => E (r x)) h2).trans
            ((congrArg E h3).trans ((congrArg E h4).trans
              ((exteriorPower.zeroEquiv_ιMulti _).trans
                (LogResidueOne.residue_dlog_none R P y t).symm))))
  exact LinearMap.congr_fun h w

set_option maxHeartbeats 2000000 in
-- The residue comparison retains the quotient scalar action.
include hyS ht f e hy in
/-- The degree-one principal-part kernel is the original logarithmic cotangent image. -/
theorem ker_boundaryPrincipalPart_one :
    LinearMap.ker ((boundaryPrincipalPart R P A y t 0).comp
      (exteriorPower.oneEquiv P
        (LogCotangent R P (LogResidueOne.boundary P y t))).symm.toLinearMap) =
      LinearMap.range (LogResidueOne.inclusion R P y t) := by
  rw [← LogResidueOne.ker_residue]
  ext w
  change boundaryPrincipalPart R P A y t 0
    ((exteriorPower.oneEquiv P (LogCotangent R P (LogResidueOne.boundary P y t))).symm w) = 0 ↔
      LogResidueOne.residue R P y t w = 0
  rw [← residueEquiv_eq_residueOne R P A y t hyS ht f e hy w,
    LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

end Projective.CommonResidue
