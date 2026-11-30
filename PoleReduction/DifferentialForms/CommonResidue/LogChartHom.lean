import PoleReduction.DifferentialForms.CommonResidue.LogChartDivisor

/-! # Morphisms of logarithmic chart data

A chart morphism changes the divisor equation by a unit and each boundary equation
into a unit or a unit multiple of a boundary equation. The induced maps on forms
compose, preserve pole bounds, and commute with differentials and residue.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

noncomputable section
open MvPolynomial
open scoped TensorProduct
universe u


namespace Projective.CommonResidue

attribute [local irreducible] residueEquiv resL LogChartData.dDiv
  Projective.CommonResidue.resK

section Pullback

variable {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
  [Algebra R B] {I I' : Type*} (y : I → A) (y' : I' → B)

/-- An element that is a unit or a unit multiple of a boundary equation `y' j`. -/
def IsBoundaryMultiple (z : B) : Prop :=
  IsUnit z ∨ ∃ j, ∃ v : Bˣ, z = v * y' j

/-- The logarithmic symbol `dlog z` of a unit multiple `z = v y'_j` of a boundary
equation, `dlog y'_j + v^(-1) dv`, or of a unit `z`, `z^(-1) dz`. -/
def boundarySymbol (z : B) : LogCotangent R B y' := by
  classical
  exact if h : ∃ j, ∃ v : Bˣ, z = v * y' j then
      LogCotangent.dlog R B y' h.choose +
        (↑(h.choose_spec.choose⁻¹) : B) • LogCotangent.d R B y' (h.choose_spec.choose : B)
    else Ring.inverse z • LogCotangent.d R B y' z

/-- A unit multiple of a boundary equation satisfies the logarithmic relation. -/
theorem unit_mul_boundary_relation (v : Bˣ) (j : I') :
    ((v : B) * y' j) •
        (LogCotangent.dlog R B y' j +
          (↑v⁻¹ : B) • LogCotangent.d R B y' (v : B)) =
      LogCotangent.d R B y' ((v : B) * y' j) := by
  have hc : ((v : B) * y' j) * (↑v⁻¹ : B) = y' j := by
    rw [mul_assoc, mul_comm (y' j) (↑v⁻¹ : B), ← mul_assoc,
      Units.mul_inv, one_mul]
  rw [smul_add, mul_smul, LogCotangent.relation, smul_smul, hc,
    Derivation.leibniz]

/-- The chosen boundary symbol satisfies its logarithmic differential relation. -/
theorem smul_boundarySymbol (z : B) (hz : IsBoundaryMultiple y' z) :
    z • boundarySymbol (R := R) y' z = LogCotangent.d R B y' z := by
  classical
  unfold boundarySymbol
  split_ifs with h
  · let j : I' := h.choose
    let v : Bˣ := h.choose_spec.choose
    have hv : z = (v : B) * y' j := h.choose_spec.choose_spec
    change z • (LogCotangent.dlog R B y' j +
      (↑v⁻¹ : B) • LogCotangent.d R B y' (v : B)) = _
    rw [hv]
    exact unit_mul_boundary_relation y' v j
  · have hu : IsUnit z := Or.resolve_right hz h
    rw [smul_smul, Ring.mul_inverse_cancel z hu, one_smul]

/-- Change of the boundary equations on a fixed ring, from `z` to `y'`. -/
def boundaryChange (z : I → B) (hz : ∀ i, IsBoundaryMultiple y' (z i)) :
    LogCotangent R B z →ₗ[B] LogCotangent R B y' :=
  LogCotangent.lift (LogCotangent.d R B y') (fun i => boundarySymbol y' (z i))
    (fun i => smul_boundarySymbol y' (z i) (hz i))

/-- Pullback of logarithmic forms along `psi`, followed by the change of boundary from
the images `psi (y i)` to `y'`. -/
def logPullback (ψ : A →ₐ[R] B) (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (q : ℕ) :
    LogForms R A y q →ₗ[R] LogForms R B y' q :=
  ((exteriorPower.map q (boundaryChange y' (fun i => ψ (y i)) hψ)).restrictScalars R).comp
    (logFormMapOfHom R A B y ψ q)

/-- Boundary multiples act injectively when the boundary equations do. -/
theorem isSMulRegular_boundaryMultiple
    (hreg : ∀ j, IsSMulRegular (LogCotangent R B y') (y' j))
    (z : B) (hz : IsBoundaryMultiple y' z) :
    IsSMulRegular (LogCotangent R B y') z := by
  rcases hz with hu | ⟨j, v, rfl⟩
  · exact hu.isSMulRegular _
  · exact (v.isSMulRegular _).mul (hreg j)

/-- The logarithmic relation uniquely determines a boundary symbol. -/
theorem boundarySymbol_unique
    (hreg : ∀ j, IsSMulRegular (LogCotangent R B y') (y' j))
    (z : B) (hz : IsBoundaryMultiple y' z) (s : LogCotangent R B y')
    (hs : z • s = LogCotangent.d R B y' z) :
    s = boundarySymbol (R := R) y' z := by
  apply isSMulRegular_boundaryMultiple y' hreg z hz
  exact hs.trans (smul_boundarySymbol y' z hz).symm

/-- Regular boundary actions let a map of cotangent modules be determined by exact forms. -/
theorem logCotangent_linearMap_ext_of_regular
    {M : Type*} [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M] {J : Type*} (z : J → B)
    (hreg : ∀ i, IsSMulRegular M (z i))
    (F G : LogCotangent R B z →ₗ[B] M)
    (hd : ∀ b, F (LogCotangent.d R B z b) = G (LogCotangent.d R B z b)) :
    F = G := by
  apply LogCotangent.linearMap_ext_d F G hd
  intro i
  apply hreg i
  calc
    z i • F (LogCotangent.dlog R B z i) =
        F (z i • LogCotangent.dlog R B z i) := (F.map_smul _ _).symm
    _ = F (LogCotangent.d R B z (z i)) :=
      congrArg F (LogCotangent.relation R B z i)
    _ = G (LogCotangent.d R B z (z i)) := hd (z i)
    _ = G (z i • LogCotangent.dlog R B z i) :=
      congrArg G (LogCotangent.relation R B z i).symm
    _ = z i • G (LogCotangent.dlog R B z i) := G.map_smul _ _

/-- Pullback is semilinear over the given homomorphism of rings. -/
theorem logPullback_smul (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (q : ℕ)
    (a : A) (w : LogForms R A y q) :
    logPullback y y' ψ hψ q (a • w) =
      ψ a • logPullback y y' ψ hψ q w := by
  unfold logPullback
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    logFormMapOfHom_smul, map_smul]

/-- Pullback replaces each differential generator by its geometric image. -/
theorem logPullback_weightedLogWedge (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (q : ℕ)
    (a : A) (v : Fin q → Sum A I) :
    logPullback y y' ψ hψ q (weightedLogWedge R A y q a v) =
      ψ a • exteriorPower.ιMulti B q
        (fun j => Sum.elim (fun b => LogCotangent.d R B y' (ψ b))
          (fun i => boundarySymbol (R := R) y' (ψ (y i))) (v j)) := by
  unfold logPullback
  dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [logFormMapOfHom_weightedLogWedge R A B y ψ q a v]
  simp only [weightedLogWedge, map_smul]
  rw [exteriorPower.map_apply_ιMulti]
  apply congrArg (fun s : Fin q → LogCotangent R B y' =>
    ψ a • exteriorPower.ιMulti B q s)
  funext j
  cases hv : v j <;>
    simp only [Function.comp_apply, hv, Sum.map_inl, Sum.map_inr,
      logDifferentialGenerator, boundaryChange, LogCotangent.lift_d,
      LogCotangent.lift_dlog, Sum.elim_inl, Sum.elim_inr, id_eq]

/-- Pullback commutes with left exterior multiplication by an exact one-form. -/
theorem logPullback_wedge_d (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (q : ℕ)
    (a : A) (w : LogForms R A y q) :
    logPullback y y' ψ hψ (q + 1)
        (logWedgeLeft R A y q (LogCotangent.d R A y a) w) =
      logWedgeLeft R B y' q (LogCotangent.d R B y' (ψ a))
        (logPullback y y' ψ hψ q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv b v =>
    change logPullback y y' ψ hψ (q + 1)
      (logWedgeLeft R A y q (logDifferentialGenerator R A y (.inl a))
        (weightedLogWedge R A y q b v)) = _
    rw [logWedgeLeft_weightedLogWedge, logPullback_weightedLogWedge,
      logPullback_weightedLogWedge, map_smul, logWedgeLeft_ιMulti]
    apply congrArg (fun s : Fin (q + 1) → LogCotangent R B y' =>
      ψ b • exteriorPower.ιMulti B (q + 1) s)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

end Pullback

section ClosedLogOneForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

/-- The derivative of the inverse of a unit follows from the product rule. -/
theorem logCotangent_d_unit_inv (v : Aˣ) :
    LogCotangent.d R A y (↑v⁻¹ : A) =
      -(((↑v⁻¹ : A) * (↑v⁻¹ : A)) • LogCotangent.d R A y (v : A)) := by
  have hp : (v : A) • LogCotangent.d R A y (↑v⁻¹ : A) +
      (↑v⁻¹ : A) • LogCotangent.d R A y (v : A) = 0 := by
    rw [← Derivation.leibniz, Units.mul_inv, Derivation.map_one_eq_zero]
  have hd : (v : A) • LogCotangent.d R A y (↑v⁻¹ : A) =
      -((↑v⁻¹ : A) • LogCotangent.d R A y (v : A)) :=
    eq_neg_of_add_eq_zero_left hp
  have hi := congrArg (fun x : LogCotangent R A y => (↑v⁻¹ : A) • x) hd
  simpa only [smul_neg, smul_smul, Units.inv_mul, one_smul] using hi

variable [Finite I] {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A] (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- A one-form is closed when its left wedge satisfies the signed product rule. -/
def ClosedLogOneForm (s : LogCotangent R A y) : Prop :=
  ∀ (q : ℕ) (w : LogForms R A y q),
    logExteriorDerivative R A y f e hy (q + 1) (logWedgeLeft R A y q s w) =
      -(logWedgeLeft R A y (q + 1) s
        (logExteriorDerivative R A y f e hy q w))

/-- The ordinary and logarithmic differential generators are closed. -/
theorem closedLogOneForm_generator (v : Sum A I) :
    ClosedLogOneForm R A y f e hy (logDifferentialGenerator R A y v) := by
  intro q w
  exact logExteriorDerivative_wedge_generator R A y f e hy q v w

/-- A sum of closed one-forms is closed. -/
theorem closedLogOneForm_add (s t : LogCotangent R A y)
    (hs : ClosedLogOneForm R A y f e hy s)
    (ht : ClosedLogOneForm R A y f e hy t) :
    ClosedLogOneForm R A y f e hy (s + t) := by
  intro q w
  simp only [map_add, LinearMap.add_apply, hs q w, ht q w, neg_add]

/-- The logarithmic differential of a unit is closed. -/
theorem closedLogOneForm_unit (v : Aˣ) :
    ClosedLogOneForm R A y f e hy
      ((↑v⁻¹ : A) • LogCotangent.d R A y (v : A)) := by
  intro q w
  have hd : logExteriorDerivative R A y f e hy (q + 1)
      (logWedgeLeft R A y q (LogCotangent.d R A y (v : A)) w) =
      -(logWedgeLeft R A y (q + 1) (LogCotangent.d R A y (v : A))
        (logExteriorDerivative R A y f e hy q w)) :=
    logExteriorDerivative_wedge_generator R A y f e hy q (.inl (v : A)) w
  simp only [map_smul, LinearMap.smul_apply]
  rw [logExteriorDerivative_smul, logCotangent_d_unit_inv, hd]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    logWedgeLeft_self, smul_zero, neg_zero, zero_add, smul_neg]

/-- A boundary symbol is closed, independently of its chosen representation. -/
theorem closedLogOneForm_boundarySymbol
    (hreg : ∀ i, IsSMulRegular (LogCotangent R A y) (y i))
    (z : A) (hz : IsBoundaryMultiple y z) :
    ClosedLogOneForm R A y f e hy (boundarySymbol (R := R) y z) := by
  rcases hz with hu | ⟨i, v, rfl⟩
  · obtain ⟨v, rfl⟩ := hu
    have hs : (↑v⁻¹ : A) • LogCotangent.d R A y (v : A) =
        boundarySymbol (R := R) y (v : A) := by
      apply boundarySymbol_unique y hreg (v : A) (Or.inl v.isUnit)
      rw [smul_smul, Units.mul_inv, one_smul]
    rw [← hs]
    exact closedLogOneForm_unit R A y f e hy v
  · have hs : LogCotangent.dlog R A y i +
        (↑v⁻¹ : A) • LogCotangent.d R A y (v : A) =
        boundarySymbol (R := R) y ((v : A) * y i) := by
      apply boundarySymbol_unique y hreg ((v : A) * y i)
        (Or.inr ⟨i, v, rfl⟩)
      exact unit_mul_boundary_relation y v i
    rw [← hs]
    exact closedLogOneForm_add R A y f e hy _ _
      (closedLogOneForm_generator R A y f e hy (.inr i))
      (closedLogOneForm_unit R A y f e hy v)

/-- An exterior product of closed one-forms has zero derivative. -/
theorem logExteriorDerivative_iotaMulti_closed (q : ℕ)
    (s : Fin q → LogCotangent R A y)
    (hs : ∀ j, ClosedLogOneForm R A y f e hy (s j)) :
    logExteriorDerivative R A y f e hy q (exteriorPower.ιMulti A q s) = 0 := by
  induction q with
  | zero =>
      have hw : weightedLogWedge R A y 0 1 (fun j => Fin.elim0 j) =
          exteriorPower.ιMulti A 0 s := by
        simp only [weightedLogWedge, one_smul]
        congr 1
        funext j
        exact Fin.elim0 j
      rw [← hw, logExteriorDerivative_generator]
      simp only [weightedLogWedge, one_smul]
      apply (exteriorPower.ιMulti A 1).map_coord_zero 0
      simp only [Function.comp_apply, Fin.cons_zero, logDifferentialGenerator,
        Derivation.map_one_eq_zero]
  | succ q ih =>
      have ht : logExteriorDerivative R A y f e hy q
          (exteriorPower.ιMulti A q (Fin.tail s)) = 0 :=
        ih (Fin.tail s) (fun j => hs j.succ)
      rw [← Fin.cons_self_tail s, ← logWedgeLeft_ιMulti, hs 0, ht,
        map_zero, neg_zero]

/-- Differentiating a weighted exterior product of closed forms differentiates its weight. -/
theorem logExteriorDerivative_smul_iotaMulti_closed (q : ℕ) (a : A)
    (s : Fin q → LogCotangent R A y)
    (hs : ∀ j, ClosedLogOneForm R A y f e hy (s j)) :
    logExteriorDerivative R A y f e hy q (a • exteriorPower.ιMulti A q s) =
      logWedgeLeft R A y q (LogCotangent.d R A y a) (exteriorPower.ιMulti A q s) := by
  rw [logExteriorDerivative_smul,
    logExteriorDerivative_iotaMulti_closed R A y f e hy q s hs,
    smul_zero, add_zero]

end ClosedLogOneForms

section PullbackDifferential

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I I' : Type*} [Finite I] [Finite I']
  (y : I → A) (y' : I' → B)
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ R) B] [IsScalarTower R (MvPolynomial τ R) B]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ R) [IsLocalization.Away g B]
  (e : I ↪ σ) (e' : I' ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))
  (hy' : ∀ i, y' i = algebraMap (MvPolynomial τ R) B (MvPolynomial.X (e' i)))

/-- Pullback commutes with the exterior derivative in any logarithmic coordinates. -/
theorem logExteriorDerivative_logPullback (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i)))
    (hreg : ∀ j, IsSMulRegular (LogCotangent R B y') (y' j))
    (q : ℕ) (w : LogForms R A y q) :
    logExteriorDerivative R B y' g e' hy' q (logPullback y y' ψ hψ q w) =
      logPullback y y' ψ hψ (q + 1)
        (logExteriorDerivative R A y f e hy q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    let s : Fin q → LogCotangent R B y' := fun j =>
      Sum.elim (fun b => LogCotangent.d R B y' (ψ b))
        (fun i => boundarySymbol (R := R) y' (ψ (y i))) (v j)
    have hs : ∀ j, ClosedLogOneForm R B y' g e' hy' (s j) := by
      intro j
      rcases hv : v j with b | i
      · change ClosedLogOneForm R B y' g e' hy'
          (Sum.elim (fun b => LogCotangent.d R B y' (ψ b))
            (fun i => boundarySymbol (R := R) y' (ψ (y i))) (v j))
        rw [hv]
        exact closedLogOneForm_generator R B y' g e' hy' (.inl (ψ b))
      · change ClosedLogOneForm R B y' g e' hy'
          (Sum.elim (fun b => LogCotangent.d R B y' (ψ b))
            (fun i => boundarySymbol (R := R) y' (ψ (y i))) (v j))
        rw [hv]
        exact closedLogOneForm_boundarySymbol R B y' g e' hy'
          hreg (ψ (y i)) (hψ i)
    rw [logPullback_weightedLogWedge, logExteriorDerivative_generator,
      logPullback_weightedLogWedge]
    change logExteriorDerivative R B y' g e' hy' q
      (ψ a • exteriorPower.ιMulti B q s) = _
    rw [logExteriorDerivative_smul_iotaMulti_closed R B y' g e' hy' q (ψ a) s hs,
      map_one, one_smul, logWedgeLeft_ιMulti]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

end PullbackDifferential

section PullbackFunctoriality

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {I J J' : Type*} (y : I → A) (y' : J → B) (y'' : J' → C)

/-- A boundary equation is a unit multiple of itself. -/
theorem isBoundaryMultiple_self (i : I) : IsBoundaryMultiple y (y i) := by
  refine Or.inr ⟨i, 1, ?_⟩
  rw [Units.val_one, one_mul]

/-- A boundary symbol for a boundary equation is its logarithmic generator. -/
theorem boundarySymbol_self
    (hreg : ∀ i, IsSMulRegular (LogCotangent R A y) (y i)) (i : I) :
    boundarySymbol (R := R) y (y i) = LogCotangent.dlog R A y i := by
  exact (boundarySymbol_unique y hreg (y i) (isBoundaryMultiple_self y i)
    (LogCotangent.dlog R A y i) (LogCotangent.relation R A y i)).symm

/-- The semilinear map on logarithmic cotangent modules underlying pullback. -/
def logCotangentPullback (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) :
    LogCotangent R A y →ₗ[R] LogCotangent R B y' := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  exact ((boundaryChange y' (fun i => ψ (y i)) hψ).restrictScalars R).comp
    ((LogCotangent.restrictionLinear R A y B).restrictScalars R)

/-- The cotangent pullback preserves ordinary differentials. -/
theorem logCotangentPullback_d (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (a : A) :
    logCotangentPullback y y' ψ hψ (LogCotangent.d R A y a) =
      LogCotangent.d R B y' (ψ a) := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  change boundaryChange y' (fun i => ψ (y i)) hψ
    (LogCotangent.restrictionLinear R A y B (LogCotangent.d R A y a)) = _
  rw [LogCotangent.restrictionLinear_d]
  exact LogCotangent.lift_d _ _ _ (ψ a)

/-- The cotangent pullback sends logarithmic generators to boundary symbols. -/
theorem logCotangentPullback_dlog (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i))) (i : I) :
    logCotangentPullback y y' ψ hψ (LogCotangent.dlog R A y i) =
      boundarySymbol (R := R) y' (ψ (y i)) := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  change boundaryChange y' (fun i => ψ (y i)) hψ
    (LogCotangent.restrictionLinear R A y B (LogCotangent.dlog R A y i)) = _
  rw [LogCotangent.restrictionLinear_dlog]
  exact LogCotangent.lift_dlog _ _ _ i

/-- The cotangent pullback is semilinear over its homomorphism of rings. -/
theorem logCotangentPullback_smul (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i)))
    (a : A) (s : LogCotangent R A y) :
    logCotangentPullback y y' ψ hψ (a • s) =
      ψ a • logCotangentPullback y y' ψ hψ s := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  change boundaryChange y' (fun i => ψ (y i)) hψ
      (LogCotangent.restrictionLinear R A y B (a • s)) =
    ψ a • boundaryChange y' (fun i => ψ (y i)) hψ
      (LogCotangent.restrictionLinear R A y B s)
  rw [map_smul, ← IsScalarTower.algebraMap_smul B a, map_smul]
  rfl

/-- Cotangent pullback preserves boundary symbols by their defining relation. -/
theorem logCotangentPullback_boundarySymbol (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i)))
    (hreg : ∀ j, IsSMulRegular (LogCotangent R B y') (y' j))
    (z : A) (hz : IsBoundaryMultiple y z) (hψz : IsBoundaryMultiple y' (ψ z)) :
    logCotangentPullback y y' ψ hψ (boundarySymbol (R := R) y z) =
      boundarySymbol (R := R) y' (ψ z) := by
  apply boundarySymbol_unique y' hreg (ψ z) hψz
  calc
    ψ z • logCotangentPullback y y' ψ hψ (boundarySymbol (R := R) y z) =
        logCotangentPullback y y' ψ hψ
          (z • boundarySymbol (R := R) y z) :=
      (logCotangentPullback_smul y y' ψ hψ z _).symm
    _ = logCotangentPullback y y' ψ hψ (LogCotangent.d R A y z) := by
      rw [smul_boundarySymbol y z hz]
    _ = LogCotangent.d R B y' (ψ z) := logCotangentPullback_d y y' ψ hψ z

/-- Pullback on a decomposable exterior product is induced by cotangent pullback. -/
theorem logPullback_ιMulti (ψ : A →ₐ[R] B)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i)))
    (q : ℕ) (s : Fin q → LogCotangent R A y) :
    logPullback y y' ψ hψ q (exteriorPower.ιMulti A q s) =
      exteriorPower.ιMulti B q (fun j => logCotangentPullback y y' ψ hψ (s j)) := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  have hF (w : LogForms R A y q) :
      logFormMapOfHom R A B y ψ q w = logFormMap R A y B q w := by
    induction w using logForms_induction R A y q with
    | hz => simp only [map_zero]
    | ha w z hw hz => simp only [map_add, hw, hz]
    | hv a v =>
      exact (logFormMapOfHom_weightedLogWedge R A B y ψ q a v).trans
        (logFormMap_weightedLogWedge R A y B q a v).symm
  calc
    logPullback y y' ψ hψ q (exteriorPower.ιMulti A q s) =
        (exteriorPower.map q (boundaryChange y' (fun i => ψ (y i)) hψ))
          (logFormMap R A y B q (exteriorPower.ιMulti A q s)) := by
      change (exteriorPower.map q (boundaryChange y' (fun i => ψ (y i)) hψ))
          (logFormMapOfHom R A B y ψ q (exteriorPower.ιMulti A q s)) = _
      rw [hF]
    _ = exteriorPower.ιMulti B q
        (fun j => boundaryChange y' (fun i => ψ (y i)) hψ
          (LogCotangent.restrictionLinear R A y B (s j))) := by
      rw [logFormMap_ιMulti]
      exact exteriorPower.map_apply_ιMulti (n := q)
        (boundaryChange y' (fun i => ψ (y i)) hψ) _
    _ = exteriorPower.ιMulti B q
        (fun j => logCotangentPullback y y' ψ hψ (s j)) := rfl

/-- Pullback composes whenever the boundary equations in the target act regularly. -/
theorem logPullback_comp (ψ : A →ₐ[R] B) (χ : B →ₐ[R] C) (θ : A →ₐ[R] C)
    (hψ : ∀ i, IsBoundaryMultiple y' (ψ (y i)))
    (hχ : ∀ j, IsBoundaryMultiple y'' (χ (y' j)))
    (hθ : ∀ i, IsBoundaryMultiple y'' (θ (y i)))
    (hcomp : θ = χ.comp ψ)
    (hreg : ∀ j, IsSMulRegular (LogCotangent R C y'') (y'' j))
    (q : ℕ) (w : LogForms R A y q) :
    logPullback y' y'' χ hχ q (logPullback y y' ψ hψ q w) =
      logPullback y y'' θ hθ q w := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    rw [logPullback_weightedLogWedge, logPullback_smul, logPullback_ιMulti,
      logPullback_weightedLogWedge]
    have ha : χ (ψ a) = θ a := (AlgHom.congr_fun hcomp a).symm
    rw [ha]
    apply congrArg (fun z : LogForms R C y'' q => θ a • z)
    apply congrArg (exteriorPower.ιMulti C q)
    funext j
    rcases hv : v j with b | i
    · simp only [hv, Sum.elim_inl, logCotangentPullback_d]
      exact congrArg (LogCotangent.d R C y'') (AlgHom.congr_fun hcomp b).symm
    · simp only [hv, Sum.elim_inr]
      have heq : χ (ψ (y i)) = θ (y i) := (AlgHom.congr_fun hcomp (y i)).symm
      have hzi : IsBoundaryMultiple y'' (χ (ψ (y i))) := by
        rw [heq]
        exact hθ i
      rw [← heq]
      exact logCotangentPullback_boundarySymbol y' y'' χ hχ hreg
        (ψ (y i)) (hψ i) hzi

variable [Algebra A B] [IsScalarTower R A B]

/-- Pullback by an algebra map with unchanged boundary is the usual form restriction. -/
theorem logPullback_algebraMap
    (hreg : ∀ i, IsSMulRegular
      (LogCotangent R B (fun i => algebraMap A B (y i))) (algebraMap A B (y i)))
    (q : ℕ) (w : LogForms R A y q) :
    logPullback y (fun i => algebraMap A B (y i))
      (IsScalarTower.toAlgHom R A B)
      (fun i => isBoundaryMultiple_self (fun j => algebraMap A B (y j)) i) q w =
      logFormMap R A y B q w := by
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    rw [logPullback_weightedLogWedge, logFormMap_weightedLogWedge]
    change algebraMap A B a • exteriorPower.ιMulti B q _ =
      algebraMap A B a • exteriorPower.ιMulti B q _
    apply congrArg (fun z : LogForms R B (fun i => algebraMap A B (y i)) q =>
      algebraMap A B a • z)
    apply congrArg (exteriorPower.ιMulti B q)
    funext j
    rcases hv : v j with b | i
    · simp only [hv, Function.comp_apply, Sum.map_inl, Sum.elim_inl,
        logDifferentialGenerator]
      rfl
    · simp only [hv, Function.comp_apply, Sum.map_inr, Sum.elim_inr,
        logDifferentialGenerator]
      exact boundarySymbol_self (fun i => algebraMap A B (y i)) hreg i

end PullbackFunctoriality

/-- A morphism of chart data: the restriction from an open to a smaller one, possibly in
other coordinates. The equation of the divisor changes by a unit, and every boundary
equation becomes a unit or a unit multiple of a boundary equation. -/
structure LogChartHom {R : Type u} [CommRing R] (D D' : LogChartData R) where
  toAlgHom : D.P →ₐ[R] D'.P
  map_t : ∃ v : D'.Pˣ, toAlgHom D.t = v * D'.t
  map_y : ∀ i, IsBoundaryMultiple D'.y (toAlgHom (D.y i))

namespace LogChartHom

variable {R : Type u} [CommRing R] {D D' D'' : LogChartData R} (φ : LogChartHom D D')

/-- The equation of `D` becomes a unit on the complement of the divisor of `D'`. -/
theorem isUnit_map_t :
    IsUnit (((IsScalarTower.toAlgHom R D'.P D'.A).comp φ.toAlgHom) D.t) := by
  obtain ⟨v, hv⟩ := φ.map_t
  change IsUnit (algebraMap D'.P D'.A (φ.toAlgHom D.t))
  rw [hv, map_mul]
  exact (v.isUnit.map (algebraMap D'.P D'.A)).mul
    (IsLocalization.Away.algebraMap_isUnit D'.t)

/-- The morphism on the complements of the divisors. -/
def toAlgHomA : D.A →ₐ[R] D'.A :=
  IsLocalization.Away.liftAlgHom D.t φ.isUnit_map_t

/-- The map on complements extends the map on regular functions. -/
theorem toAlgHomA_algebraMap (a : D.P) :
    φ.toAlgHomA (algebraMap D.P D.A a) =
      algebraMap D'.P D'.A (φ.toAlgHom a) := by
  change IsLocalization.Away.lift D.t φ.isUnit_map_t
    (algebraMap D.P D.A a) = _
  exact IsLocalization.Away.lift_eq D.t φ.isUnit_map_t a

/-- The boundary equations remain boundary multiples on the divisor complement. -/
theorem map_yA (i : D.I) :
    IsBoundaryMultiple (fun j => algebraMap D'.P D'.A (D'.y j))
      (φ.toAlgHomA (algebraMap D.P D.A (D.y i))) := by
  rw [φ.toAlgHomA_algebraMap]
  rcases φ.map_y i with hu | ⟨j, v, hv⟩
  · exact Or.inl (hu.map (algebraMap D'.P D'.A))
  · refine Or.inr ⟨j, Units.map (algebraMap D'.P D'.A).toMonoidHom v, ?_⟩
    change algebraMap D'.P D'.A (φ.toAlgHom (D.y i)) =
      algebraMap D'.P D'.A (v : D'.P) * algebraMap D'.P D'.A (D'.y j)
    rw [hv, map_mul]

/-- The chart morphism carries the divisor ideal into the target divisor ideal. -/
theorem map_t_mem (a : D.P) (ha : a ∈ Ideal.span {D.t}) :
    ((Ideal.Quotient.mkₐ R (Ideal.span {D'.t})).comp φ.toAlgHom) a = 0 := by
  change Ideal.Quotient.mk (Ideal.span {D'.t}) (φ.toAlgHom a) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v, hv⟩ := φ.map_t
  apply Ideal.mem_span_singleton.mpr
  refine ⟨(v : D'.P) * φ.toAlgHom b, ?_⟩
  rw [map_mul, hv, mul_assoc]
  exact mul_left_comm (v : D'.P) D'.t (φ.toAlgHom b)

/-- The morphism on the divisors. -/
def toAlgHomC : (D.P ⧸ Ideal.span {D.t}) →ₐ[R] (D'.P ⧸ Ideal.span {D'.t}) :=
  Ideal.Quotient.liftₐ (Ideal.span {D.t})
    ((Ideal.Quotient.mkₐ R (Ideal.span {D'.t})).comp φ.toAlgHom) φ.map_t_mem

/-- The map on divisors extends the map on regular functions. -/
theorem toAlgHomC_algebraMap (a : D.P) :
    φ.toAlgHomC (algebraMap D.P (D.P ⧸ Ideal.span {D.t}) a) =
      algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (φ.toAlgHom a) := by
  rfl

/-- Boundary equations restrict to boundary multiples on the divisor. -/
theorem map_yC (i : D.I) :
    IsBoundaryMultiple (fun j => algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (D'.y j))
      (φ.toAlgHomC (algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i))) := by
  rw [φ.toAlgHomC_algebraMap]
  rcases φ.map_y i with hu | ⟨j, v, hv⟩
  · exact Or.inl (hu.map (algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t})))
  · refine Or.inr ⟨j,
      Units.map (algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t})).toMonoidHom v, ?_⟩
    change algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (φ.toAlgHom (D.y i)) =
      algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (v : D'.P) *
        algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (D'.y j)
    rw [hv, map_mul]

/-- Restriction of regular forms. -/
def regMap (q : ℕ) : D.RegForms q →ₗ[R] D'.RegForms q :=
  logPullback D.y D'.y φ.toAlgHom φ.map_y q

/-- Restriction of forms with poles along the divisor. -/
def intMap (q : ℕ) : D.IntForms q →ₗ[R] D'.IntForms q :=
  logPullback _ _ φ.toAlgHomA φ.map_yA q

/-- Restriction of divisor forms. -/
def divMap (q : ℕ) : D.DivForms q →ₗ[R] D'.DivForms q :=
  logPullback _ _ φ.toAlgHomC φ.map_yC q

variable (K : Type u) [Field K] [Algebra R K]

/-- Restriction of generic forms. -/
def genMap (q : ℕ) : EK R K D.P D.A D.y q →ₗ[K] EK R K D'.P D'.A D'.y q :=
  (φ.intMap q).baseChange K

/-- Restriction of generic divisor forms. -/
def divKMap (q : ℕ) : H R K D.P D.y D.t q →ₗ[K] H R K D'.P D'.y D'.t q :=
  (φ.divMap q).baseChange K

/-- Generic restriction extends restriction of integral forms. -/
theorem genMap_toK (q : ℕ) (x : D.IntForms q) :
    φ.genMap K q (toK R K D.P D.A D.y q x) = toK R K D'.P D'.A D'.y q (φ.intMap q x) := by
  simp [genMap, toK]

/-- Generic divisor restriction extends restriction of integral divisor forms. -/
theorem divKMap_divToK (q : ℕ) (x : D.DivForms q) :
    φ.divKMap K q (divToK R K D.P D.y D.t q x) = divToK R K D'.P D'.y D'.t q (φ.divMap q x) := by
  simp [divKMap, divToK]

/-- Restriction commutes with the inclusion of regular forms. -/
theorem intMap_reg (q : ℕ) (w : D.RegForms q) :
    φ.intMap q (reg R D.P D.A D.y q w) = reg R D'.P D'.A D'.y q (φ.regMap q w) := by
  let yA : D.I → D.A := fun i => algebraMap D.P D.A (D.y i)
  let yA' : D'.I → D'.A := fun i => algebraMap D'.P D'.A (D'.y i)
  let α : D.P →ₐ[R] D.A := IsScalarTower.toAlgHom R D.P D.A
  let β : D'.P →ₐ[R] D'.A := IsScalarTower.toAlgHom R D'.P D'.A
  let θ : D.P →ₐ[R] D'.A := φ.toAlgHomA.comp α
  have hθ : ∀ i, IsBoundaryMultiple yA' (θ (D.y i)) := by
    intro i
    exact φ.map_yA i
  have hcomp : θ = β.comp φ.toAlgHom := by
    apply AlgHom.ext
    intro a
    exact φ.toAlgHomA_algebraMap a
  have h₁ := logPullback_comp D.y yA yA' α φ.toAlgHomA θ
    (fun i => isBoundaryMultiple_self yA i) φ.map_yA hθ rfl
    D'.isSMulRegular_boundary q w
  have h₂ := logPullback_comp D.y D'.y yA' φ.toAlgHom β θ
    φ.map_y (fun i => isBoundaryMultiple_self yA' i) hθ hcomp
    D'.isSMulRegular_boundary q w
  have hs := logPullback_algebraMap (R := R) (B := D.A) D.y
    D.isSMulRegular_boundary q w
  have ht := logPullback_algebraMap (R := R) (B := D'.A) D'.y
    D'.isSMulRegular_boundary q (φ.regMap q w)
  exact (congrArg (logPullback yA yA' φ.toAlgHomA φ.map_yA q) hs.symm).trans
    (h₁.trans (h₂.symm.trans ht))

/-- Restriction is semilinear for the regular function rings. -/
theorem intMap_smul (q : ℕ) (a : D.P) (w : D.IntForms q) :
    φ.intMap q (a • w) = φ.toAlgHom a • φ.intMap q w := by
  rw [← IsScalarTower.algebraMap_smul D.A a w]
  change logPullback _ _ φ.toAlgHomA φ.map_yA q
      (algebraMap D.P D.A a • w) = _
  rw [logPullback_smul, φ.toAlgHomA_algebraMap,
    IsScalarTower.algebraMap_smul]
  rfl

set_option maxHeartbeats 400000 in
-- Elaborating chart maps and their scalar actions exceeds the default budget.
/-- Restriction keeps the ordinary pole bound: the equation changes by a unit. -/
theorem intMap_mem_pole (q s : ℕ) (x : D.IntForms q) (hx : x ∈ pole R D.P D.A D.y D.t q s) :
    φ.intMap q x ∈ pole R D'.P D'.A D'.y D'.t q s := by
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨v, hv⟩ := φ.map_t
  let a : D'.P := (↑(v⁻¹) : D'.P) ^ s
  have hva : (v : D'.P) ^ s * a = 1 := by
    dsimp only [a]
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hu : IsUnit (algebraMap D'.P D'.A ((φ.toAlgHom D.t) ^ s)) := by
    rw [map_pow]
    exact φ.isUnit_map_t.pow s
  have hcancel : Function.Injective
      (fun z : D'.IntForms q => (φ.toAlgHom D.t) ^ s • z) := by
    intro z₁ z₂ hz
    apply hu.isSMulRegular (D'.IntForms q)
    simpa only [IsScalarTower.algebraMap_smul] using hz
  refine ⟨a • φ.regMap q w, ?_⟩
  apply hcancel
  calc
    (φ.toAlgHom D.t) ^ s •
        divide R D'.P D'.A D'.y D'.t q s (a • φ.regMap q w) =
        (v : D'.P) ^ s •
          (D'.t ^ s • divide R D'.P D'.A D'.y D'.t q s
            (a • φ.regMap q w)) := by
      rw [hv, mul_pow, mul_smul]
    _ = (v : D'.P) ^ s •
        reg R D'.P D'.A D'.y q (a • φ.regMap q w) := by
      rw [divide_denom]
    _ = reg R D'.P D'.A D'.y q (φ.regMap q w) := by
      rw [map_smul, smul_smul, hva, one_smul]
    _ = φ.intMap q (reg R D.P D.A D.y q w) := (φ.intMap_reg q w).symm
    _ = φ.intMap q
        (D.t ^ s • divide R D.P D.A D.y D.t q s w) := by
      rw [divide_denom]
    _ = (φ.toAlgHom D.t) ^ s •
        φ.intMap q (divide R D.P D.A D.y D.t q s w) := by
      rw [φ.intMap_smul, map_pow]

/-- Restriction to the divisor commutes with restriction. -/
theorem divMap_logFormMap (q : ℕ) (w : D.RegForms q) :
    φ.divMap q (logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) q w) =
      logFormMap R D'.P D'.y (D'.P ⧸ Ideal.span {D'.t}) q (φ.regMap q w) := by
  let C := D.P ⧸ Ideal.span {D.t}
  let C' := D'.P ⧸ Ideal.span {D'.t}
  let yC : D.I → C := fun i => algebraMap D.P C (D.y i)
  let yC' : D'.I → C' := fun i => algebraMap D'.P C' (D'.y i)
  let α : D.P →ₐ[R] C := IsScalarTower.toAlgHom R D.P C
  let β : D'.P →ₐ[R] C' := IsScalarTower.toAlgHom R D'.P C'
  let θ : D.P →ₐ[R] C' := φ.toAlgHomC.comp α
  have hθ : ∀ i, IsBoundaryMultiple yC' (θ (D.y i)) := by
    intro i
    exact φ.map_yC i
  have hcomp : θ = β.comp φ.toAlgHom := by
    apply AlgHom.ext
    intro a
    exact φ.toAlgHomC_algebraMap a
  have h₁ := logPullback_comp D.y yC yC' α φ.toAlgHomC θ
    (fun i => isBoundaryMultiple_self yC i) φ.map_yC hθ rfl
    D'.isSMulRegular_divisor_boundary q w
  have h₂ := logPullback_comp D.y D'.y yC' φ.toAlgHom β θ
    φ.map_y (fun i => isBoundaryMultiple_self yC' i) hθ hcomp
    D'.isSMulRegular_divisor_boundary q w
  have hs := logPullback_algebraMap (R := R) (B := C) D.y
    D.isSMulRegular_divisor_boundary q w
  have ht := logPullback_algebraMap (R := R) (B := C') D'.y
    D'.isSMulRegular_divisor_boundary q (φ.regMap q w)
  exact (congrArg (logPullback yC yC' φ.toAlgHomC φ.map_yC q) hs.symm).trans
    (h₁.trans (h₂.symm.trans ht))

/-- Pullback commutes with wedging on the left by the differential of a function. -/
theorem regMap_wedge_d (q : ℕ) (a : D.P) (w : D.RegForms q) :
    φ.regMap (q + 1) (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y a) w) =
      logWedgeLeft R D'.P D'.y q (LogCotangent.d R D'.P D'.y (φ.toAlgHom a))
        (φ.regMap q w) :=
  logPullback_wedge_d D.y D'.y φ.toAlgHom φ.map_y q a w

/-- Changing the divisor equation adds a regular logarithmic differential. -/
theorem intMap_logWedge (q : ℕ) (w : D.RegForms q) (v : D'.Pˣ)
    (hv : φ.toAlgHom D.t = v * D'.t) :
    φ.intMap (q + 1) (logWedge R D.P D.A D.y D.t q w) =
      logWedge R D'.P D'.A D'.y D'.t q (φ.regMap q w) +
        reg R D'.P D'.A D'.y (q + 1)
          ((↑(v⁻¹) : D'.P) • logWedgeLeft R D'.P D'.y q
            (LogCotangent.d R D'.P D'.y (v : D'.P)) (φ.regMap q w)) := by
  let z : D'.RegForms q := φ.regMap q w
  have hden : D.t • logWedge R D.P D.A D.y D.t q w =
      reg R D.P D.A D.y (q + 1)
        (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w) := by
    simpa only [logWedge, LinearMap.comp_apply, pow_one] using
      divide_denom R D.P D.A D.y D.t (q + 1) 1
        (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w)
  have hden' : D'.t • logWedge R D'.P D'.A D'.y D'.t q z =
      reg R D'.P D'.A D'.y (q + 1)
        (logWedgeLeft R D'.P D'.y q (LogCotangent.d R D'.P D'.y D'.t) z) := by
    simpa only [logWedge, LinearMap.comp_apply, pow_one] using
      divide_denom R D'.P D'.A D'.y D'.t (q + 1) 1
        (logWedgeLeft R D'.P D'.y q (LogCotangent.d R D'.P D'.y D'.t) z)
  have hmul : φ.toAlgHom D.t •
      (logWedge R D'.P D'.A D'.y D'.t q z +
        reg R D'.P D'.A D'.y (q + 1)
          ((↑(v⁻¹) : D'.P) • logWedgeLeft R D'.P D'.y q
            (LogCotangent.d R D'.P D'.y (v : D'.P)) z)) =
      reg R D'.P D'.A D'.y (q + 1)
        (logWedgeLeft R D'.P D'.y q
          (LogCotangent.d R D'.P D'.y (φ.toAlgHom D.t)) z) := by
    simp only [hv, Derivation.leibniz, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, mul_smul]
    rw [hden', smul_comm (v : D'.P) D'.t]
    simp only [smul_smul, Units.mul_inv, one_smul]
  have hinj : IsSMulRegular (D'.IntForms (q + 1)) (φ.toAlgHom D.t) :=
    (isSMulRegular_algebraMap_iff D'.A).mp
      (φ.isUnit_map_t.isSMulRegular (D'.IntForms (q + 1)))
  apply hinj
  calc
    φ.toAlgHom D.t • φ.intMap (q + 1) (logWedge R D.P D.A D.y D.t q w) =
        φ.intMap (q + 1) (D.t • logWedge R D.P D.A D.y D.t q w) :=
      (φ.intMap_smul (q + 1) D.t _).symm
    _ = φ.intMap (q + 1) (reg R D.P D.A D.y (q + 1)
          (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w)) :=
      congrArg (φ.intMap (q + 1)) hden
    _ = reg R D'.P D'.A D'.y (q + 1)
          (φ.regMap (q + 1)
            (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w)) :=
      φ.intMap_reg (q + 1) _
    _ = reg R D'.P D'.A D'.y (q + 1)
          (logWedgeLeft R D'.P D'.y q
            (LogCotangent.d R D'.P D'.y (φ.toAlgHom D.t)) z) := by
      rw [φ.regMap_wedge_d]
    _ = _ := hmul.symm

/-- Pullback preserves integral forms logarithmic along the divisor. -/
theorem intMap_mem_L (q : ℕ) (x : D.IntForms q)
    (hx : x ∈ L R D.P D.A D.y D.t q) :
    φ.intMap q x ∈ L R D'.P D'.A D'.y D'.t q := by
  cases q with
  | zero =>
    obtain ⟨w, hw⟩ := hx
    have hx' : reg R D.P D.A D.y 0 w = x := by
      simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
    refine ⟨φ.regMap 0 w, ?_⟩
    calc
      divide R D'.P D'.A D'.y D'.t 0 0 (φ.regMap 0 w) =
          reg R D'.P D'.A D'.y 0 (φ.regMap 0 w) := by
        simp only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]
      _ = φ.intMap 0 (reg R D.P D.A D.y 0 w) := (φ.intMap_reg 0 w).symm
      _ = φ.intMap 0 x := congrArg (φ.intMap 0) hx'
  | succ q =>
    obtain ⟨a, ha, b, hb, hx⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    obtain ⟨v, hv⟩ := φ.map_t
    rw [← hx, map_add, φ.intMap_reg, φ.intMap_logWedge q w v hv]
    apply Submodule.add_mem
    · exact (show LinearMap.range (reg R D'.P D'.A D'.y (q + 1)) ≤
          L R D'.P D'.A D'.y D'.t (q + 1) from le_sup_left) ⟨_, rfl⟩
    · apply Submodule.add_mem
      · exact (show LinearMap.range (logWedge R D'.P D'.A D'.y D'.t q) ≤
            L R D'.P D'.A D'.y D'.t (q + 1) from le_sup_right) ⟨_, rfl⟩
      · exact (show LinearMap.range (reg R D'.P D'.A D'.y (q + 1)) ≤
            L R D'.P D'.A D'.y D'.t (q + 1) from le_sup_left) ⟨_, rfl⟩

private theorem classOf_reg_add (E : LogChartData R) (q : ℕ)
    (a : E.RegForms (q + 1)) (w : E.IntForms (q + 1)) :
    classOf R E.P E.A E.y (q + 1) (reg R E.P E.A E.y (q + 1) a + w) =
      classOf R E.P E.A E.y (q + 1) w := by
  exact ((classOf R E.P E.A E.y (q + 1)).map_add _ _).trans
    ((congrArg (fun z : Q R E.P E.A E.y (q + 1) =>
      z + classOf R E.P E.A E.y (q + 1) w)
      (E.classOf_eq_zero_of_mem_regular (q + 1)
        (reg R E.P E.A E.y (q + 1) a) ⟨a, rfl⟩)).trans (zero_add _))

private theorem classOf_intMap_logWedge (q : ℕ) (w : D.RegForms q) :
    classOf R D'.P D'.A D'.y (q + 1)
      (φ.intMap (q + 1) (logWedge R D.P D.A D.y D.t q w)) =
      logGenerator R D'.P D'.A D'.y D'.t q (φ.regMap q w) := by
  obtain ⟨v, hv⟩ := φ.map_t
  rw [φ.intMap_logWedge q w v hv,
    (classOf R D'.P D'.A D'.y (q + 1)).map_add]
  exact (congrArg (fun z : Q R D'.P D'.A D'.y (q + 1) =>
      classOf R D'.P D'.A D'.y (q + 1)
        (logWedge R D'.P D'.A D'.y D'.t q (φ.regMap q w)) + z)
      (D'.classOf_eq_zero_of_mem_regular (q + 1) _ ⟨_, rfl⟩)).trans (add_zero _)

set_option maxHeartbeats 400000 in
-- Elaborating chart maps and their scalar actions exceeds the default budget.
/-- Pullback commutes with the integral residue. -/
theorem resL_intMap (q : ℕ) (x : L R D.P D.A D.y D.t (q + 1)) :
    resL R D'.P D'.A D'.y D'.t D'.hyS D'.ht D'.f D'.e D'.hy q
        ⟨φ.intMap (q + 1) x, φ.intMap_mem_L (q + 1) x x.property⟩ =
      φ.divMap q (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q x) := by
  obtain ⟨a, ha, b, hb, hx⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  have hc : classOf R D.P D.A D.y (q + 1) x =
      logGenerator R D.P D.A D.y D.t q w :=
    (congrArg (classOf R D.P D.A D.y (q + 1)) hx.symm).trans
      (classOf_reg_add D q a _)
  have hdc : classOf R D'.P D'.A D'.y (q + 1) (φ.intMap (q + 1) x) =
      logGenerator R D'.P D'.A D'.y D'.t q (φ.regMap q w) := by
    refine (congrArg (fun z : D.IntForms (q + 1) =>
      classOf R D'.P D'.A D'.y (q + 1) (φ.intMap (q + 1) z)) hx.symm).trans ?_
    rw [(φ.intMap (q + 1)).map_add, φ.intMap_reg (q + 1) a]
    exact (classOf_reg_add D' q (φ.regMap (q + 1) a) _).trans
      (φ.classOf_intMap_logWedge q w)
  exact (D'.resL_eq_logFormMap q _ _ hdc).trans
    ((φ.divMap_logFormMap q w).symm.trans
      (congrArg (φ.divMap q) (D.resL_eq_logFormMap q x w hc).symm))

/-- Pullback of regular forms commutes with the integral exterior derivative. -/
theorem dP_regMap (q : ℕ) (w : D.RegForms q) :
    dP R D'.P D'.y D'.f D'.e D'.hy q (φ.regMap q w) =
      φ.regMap (q + 1) (dP R D.P D.y D.f D.e D.hy q w) := by
  exact logExteriorDerivative_logPullback R D.P D'.P D.y D'.y
    D.f D'.f D.e D'.e D.hy D'.hy φ.toAlgHom φ.map_y
    D'.isSMulRegular_regular_boundary q w

set_option maxHeartbeats 400000 in
-- Elaborating chart maps and their scalar actions exceeds the default budget.
private theorem dDiv_divMap (q : ℕ) :
    (D'.dDiv q).comp (φ.divMap q) = (φ.divMap (q + 1)).comp (D.dDiv q) := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := logDivisorRestriction_surjective R D.P D.y D.t q z
  change D'.dDiv q
    (φ.divMap q (logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) q w)) = _
  calc
    _ = D'.dDiv q
        (logFormMap R D'.P D'.y (D'.P ⧸ Ideal.span {D'.t}) q (φ.regMap q w)) :=
      congrArg (D'.dDiv q) (φ.divMap_logFormMap q w)
    _ = logFormMap R D'.P D'.y (D'.P ⧸ Ideal.span {D'.t}) (q + 1)
        (dP R D'.P D'.y D'.f D'.e D'.hy q (φ.regMap q w)) :=
      D'.dDiv_logFormMap q (φ.regMap q w)
    _ = logFormMap R D'.P D'.y (D'.P ⧸ Ideal.span {D'.t}) (q + 1)
        (φ.regMap (q + 1) (dP R D.P D.y D.f D.e D.hy q w)) :=
      congrArg (logFormMap R D'.P D'.y (D'.P ⧸ Ideal.span {D'.t}) (q + 1))
        (φ.dP_regMap q w)
    _ = φ.divMap (q + 1)
        (logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) (q + 1)
          (dP R D.P D.y D.f D.e D.hy q w)) :=
      (φ.divMap_logFormMap (q + 1) _).symm
    _ = _ := congrArg (φ.divMap (q + 1)) (D.dDiv_logFormMap q w).symm

set_option maxHeartbeats 400000 in
-- Elaborating chart maps and their scalar actions exceeds the default budget.
/-- Restriction commutes with the divisor differential. -/
theorem dDivK_divKMap (q : ℕ) (x : H R K D.P D.y D.t q) :
    D'.dDivK K q (φ.divKMap K q x) = φ.divKMap K (q + 1) (D.dDivK K q x) := by
  have hd := φ.dDiv_divMap q
  have hb := congrArg
    (fun F : D.DivForms q →ₗ[R] D'.DivForms (q + 1) => F.baseChange K) hd
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
  exact LinearMap.congr_fun hb x

/-- The induced homomorphisms on complements compose. -/
theorem toAlgHomA_comp (f : LogChartHom D D') (g : LogChartHom D' D'')
    (h : LogChartHom D D'') (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom) :
    g.toAlgHomA.comp f.toAlgHomA = h.toAlgHomA := by
  apply IsLocalization.algHom_ext (Submonoid.powers D.t)
  apply AlgHom.ext
  intro a
  change g.toAlgHomA (f.toAlgHomA (algebraMap D.P D.A a)) =
    h.toAlgHomA (algebraMap D.P D.A a)
  rw [f.toAlgHomA_algebraMap, g.toAlgHomA_algebraMap, h.toAlgHomA_algebraMap]
  exact congrArg (algebraMap D''.P D''.A) (AlgHom.congr_fun hφ a).symm

/-- The induced homomorphisms on divisors compose. -/
theorem toAlgHomC_comp (f : LogChartHom D D') (g : LogChartHom D' D'')
    (h : LogChartHom D D'') (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom) :
    g.toAlgHomC.comp f.toAlgHomC = h.toAlgHomC := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change g.toAlgHomC
      (f.toAlgHomC (algebraMap D.P (D.P ⧸ Ideal.span {D.t}) a)) =
    h.toAlgHomC (algebraMap D.P (D.P ⧸ Ideal.span {D.t}) a)
  rw [f.toAlgHomC_algebraMap, g.toAlgHomC_algebraMap, h.toAlgHomC_algebraMap]
  exact congrArg (algebraMap D''.P (D''.P ⧸ Ideal.span {D''.t}))
    (AlgHom.congr_fun hφ a).symm

/-- Restriction of forms with poles composes. -/
theorem intMap_comp (f : LogChartHom D D') (g : LogChartHom D' D'')
    (h : LogChartHom D D'') (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom)
    (q : ℕ) : (g.intMap q).comp (f.intMap q) = h.intMap q := by
  apply LinearMap.ext
  intro w
  exact logPullback_comp
    (fun i => algebraMap D.P D.A (D.y i))
    (fun i => algebraMap D'.P D'.A (D'.y i))
    (fun i => algebraMap D''.P D''.A (D''.y i))
    f.toAlgHomA g.toAlgHomA h.toAlgHomA f.map_yA g.map_yA h.map_yA
    (toAlgHomA_comp f g h hφ).symm D''.isSMulRegular_boundary q w

/-- Restriction of divisor forms is functorial. -/
theorem divMap_comp (f : LogChartHom D D') (g : LogChartHom D' D'') (h : LogChartHom D D'')
    (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom) (q : ℕ) :
    (g.divMap q).comp (f.divMap q) = h.divMap q := by
  apply LinearMap.ext
  intro w
  exact logPullback_comp
    (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i))
    (fun i => algebraMap D'.P (D'.P ⧸ Ideal.span {D'.t}) (D'.y i))
    (fun i => algebraMap D''.P (D''.P ⧸ Ideal.span {D''.t}) (D''.y i))
    f.toAlgHomC g.toAlgHomC h.toAlgHomC f.map_yC g.map_yC h.map_yC
    (toAlgHomC_comp f g h hφ).symm D''.isSMulRegular_divisor_boundary q w

/-- Restriction of generic divisor forms is functorial. -/
theorem divKMap_comp (f : LogChartHom D D') (g : LogChartHom D' D'') (h : LogChartHom D D'')
    (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom) (q : ℕ) :
    (g.divKMap K q).comp (f.divKMap K q) = h.divKMap K q := by
  change ((g.divMap q).baseChange K).comp ((f.divMap q).baseChange K) =
    (h.divMap q).baseChange K
  rw [← LinearMap.baseChange_comp, divMap_comp f g h hφ q]

/-- Restriction of generic forms is functorial. -/
theorem genMap_comp (f : LogChartHom D D') (g : LogChartHom D' D'') (h : LogChartHom D D'')
    (hφ : h.toAlgHom = g.toAlgHom.comp f.toAlgHom) (q : ℕ) :
    (g.genMap K q).comp (f.genMap K q) = h.genMap K q := by
  change ((g.intMap q).baseChange K).comp ((f.intMap q).baseChange K) =
    (h.intMap q).baseChange K
  rw [← LinearMap.baseChange_comp, intMap_comp f g h hφ q]

variable [Module.Flat R K]

/-- Restriction commutes with the generic differential. -/
theorem dK_genMap (q : ℕ) (x : EK R K D.P D.A D.y q) :
    D'.dK K q (φ.genMap K q x) = φ.genMap K (q + 1) (D.dK K q x) := by
  have hd :
      (dE R D'.A (fun i => algebraMap D'.P D'.A (D'.y i))
        D'.g D'.eA D'.hyA q).comp (φ.intMap q) =
      (φ.intMap (q + 1)).comp
        (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q) := by
    apply LinearMap.ext
    intro w
    exact logExteriorDerivative_logPullback R D.A D'.A
      (fun i => algebraMap D.P D.A (D.y i))
      (fun i => algebraMap D'.P D'.A (D'.y i))
      D.g D'.g D.eA D'.eA D.hyA D'.hyA φ.toAlgHomA φ.map_yA
      D'.isSMulRegular_boundary q w
  have hb := congrArg
    (fun F : D.IntForms q →ₗ[R] D'.IntForms (q + 1) => F.baseChange K) hd
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
  exact LinearMap.congr_fun hb x

/-- Restriction keeps forms logarithmic along the divisor. -/
theorem genMap_mem_LK (q : ℕ) (x : EK R K D.P D.A D.y q) (hx : x ∈ D.LK K q) :
    φ.genMap K q x ∈ D'.LK K q := by
  exact ChartBaseChange.map_mem K
    ((L R D.P D.A D.y D.t q).restrictScalars R)
    ((L R D'.P D'.A D'.y D'.t q).restrictScalars R)
    (φ.intMap q) (φ.intMap_mem_L q) x hx

set_option maxHeartbeats 400000 in
-- Elaborating chart maps and their scalar actions exceeds the default budget.
/-- Restriction commutes with the residue. -/
theorem resK_genMap (q : ℕ) (x : D.LK K (q + 1)) :
    D'.resK K q ⟨φ.genMap K (q + 1) x, φ.genMap_mem_LK K (q + 1) x x.property⟩ =
      φ.divKMap K q (D.resK K q x) := by
  let f : D.LK K (q + 1) →ₗ[K] D'.LK K (q + 1) :=
    ((φ.genMap K (q + 1)).comp (D.LK K (q + 1)).subtype).codRestrict
      (D'.LK K (q + 1)) (fun z => φ.genMap_mem_LK K (q + 1) z z.property)
  have heq : (D'.resK K q).comp f = (φ.divKMap K q).comp (D.resK K q) := by
    apply ChartBaseChange.ext K
      ((L R D.P D.A D.y D.t (q + 1)).restrictScalars R)
    intro a m
    change ↥(L R D.P D.A D.y D.t (q + 1)) at m
    have hf : f ⟨a ⊗ₜ[R] (m : D.IntForms (q + 1)),
          Submodule.tmul_mem_baseChange_of_mem a m.property⟩ =
        ⟨a ⊗ₜ[R] φ.intMap (q + 1) m,
          Submodule.tmul_mem_baseChange_of_mem a
            (φ.intMap_mem_L (q + 1) m m.property)⟩ := by
      apply Subtype.ext
      exact LinearMap.baseChange_tmul (φ.intMap (q + 1)) a m
    change D'.resK K q (f ⟨a ⊗ₜ[R] (m : D.IntForms (q + 1)), _⟩) =
      φ.divKMap K q (D.resK K q ⟨a ⊗ₜ[R] (m : D.IntForms (q + 1)), _⟩)
    rw [hf]
    exact (D'.resK_tmul K q a ⟨_, φ.intMap_mem_L (q + 1) m m.property⟩).trans
      ((congrArg (fun z : D'.DivForms q => a ⊗ₜ[R] z) (φ.resL_intMap q m)).trans
        ((LinearMap.baseChange_tmul (φ.divMap q) a _).symm.trans
          (congrArg (φ.divKMap K q) (D.resK_tmul K q a m).symm)))
  exact LinearMap.congr_fun heq x

end LogChartHom

end Projective.CommonResidue
