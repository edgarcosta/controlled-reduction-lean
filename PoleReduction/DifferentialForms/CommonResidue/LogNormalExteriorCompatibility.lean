import PoleReduction.DifferentialForms.CommonResidue.LogNormalExterior

/-! # Generator and truncation formulas for logarithmic normal coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

open scoped Pointwise

namespace Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P) [Algebra (MvPolynomial I R) P]
  [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)

set_option maxHeartbeats 800000 in
-- The finite quotient actions require additional normalization.
/-- Polynomial representatives with the same function-jet images give the same mixed wedge. -/
theorem logNormalExteriorEquiv_weightedLogWedge_of_images (q r : ℕ)
    (a : P) (v : Fin q → Sum P I) (u : Polynomial C) (w : Fin q → Sum (Polynomial C) I)
    (ha : NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r
      (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ a)
    (hv : ∀ i, (w i).map
      (fun p => NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r
        (Ideal.Quotient.mk _ p)) id = (v i).map (Ideal.Quotient.mk _) id) :
    logNormalExteriorEquiv R P y hyS t ht q r
      (Submodule.Quotient.mk (weightedLogWedge R P y q a v)) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q u w) := by
  let e := LogNormalCoordinates.normalCoordinateEquiv (R := R) (I := I) t ht r
  let F := LogNormalExterior.finiteComparison R P y t q r
  let G := LogNormalExterior.finiteComparison R (Polynomial C) yPoly Polynomial.X q r
  have he := LogNormalCoordinates.normalCoordinateEquiv_boundary_apply y hyS t ht r
  have hs := (e.symm_apply_eq.mp
    (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter (MvPolynomial I R) P t ht r)).symm
  let H := LogNormalExterior.jetEquiv R
    (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r)
    (fun i => algebraMap (Polynomial C)
      (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r) (yPoly i))
    (LogFiniteJet.Thickening P t r) (fun i => algebraMap P (LogFiniteJet.Thickening P t r) (y i))
    e he
    (NormalJets.normalParameter (Polynomial.X : Polynomial C) r)
    (NormalJets.normalParameter t r) hs q r
  change G.symm (H.symm (F
    (Submodule.Quotient.mk (weightedLogWedge R P y q a v)))) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q u w)
  apply G.symm_apply_eq.mpr
  apply H.symm_apply_eq.mpr
  have hF := LogNormalExterior.finiteComparison_weightedLogWedge R P y t q r a v
  have hG := LogNormalExterior.finiteComparison_weightedLogWedge R (Polynomial C) yPoly
    Polynomial.X q r u w
  have hH := LogNormalExterior.jetEquiv_weightedLogWedge R
    (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r)
    (fun i => algebraMap (Polynomial C)
      (LogFiniteJet.Thickening (Polynomial C) Polynomial.X r) (yPoly i))
    (LogFiniteJet.Thickening P t r) (fun i => algebraMap P (LogFiniteJet.Thickening P t r) (y i))
    e he (NormalJets.normalParameter (Polynomial.X : Polynomial C) r)
    (NormalJets.normalParameter t r) hs q r (Ideal.Quotient.mk _ u)
    (fun i => (w i).map (Ideal.Quotient.mk _) id)
  refine hF.trans (Eq.trans ?_ ((congrArg H hG).trans hH).symm)
  apply congrArg Submodule.Quotient.mk
  have ha' : e (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ a := ha
  rw [ha']
  congr 1
  funext i
  have hv' : (w i).map (fun p => e (Ideal.Quotient.mk _ p)) id =
      (v i).map (Ideal.Quotient.mk _) id := hv i
  convert hv'.symm using 1
  cases w i <;> rfl

/-- Exact factors use the chosen polynomial lifts, and dlog factors retain their labels. -/
theorem logNormalExteriorEquiv_weightedLogWedge_of_lifts (q r : ℕ)
    (u : P → Polynomial C)
    (hu : ∀ a, NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r
      (Ideal.Quotient.mk _ (u a)) = Ideal.Quotient.mk _ a)
    (a : P) (v : Fin q → Sum P I) :
    logNormalExteriorEquiv R P y hyS t ht q r
      (Submodule.Quotient.mk (weightedLogWedge R P y q a v)) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q (u a)
        (fun i => (v i).map u id)) := by
  apply logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht q r
    a v (u a) _ (hu a)
  intro i
  cases v i with
  | inl b => exact congrArg Sum.inl (hu b)
  | inr j => rfl

/-- Boundary dlog wedges become constant polynomial logarithmic forms. -/
theorem logNormalExteriorEquiv_dlog_wedge (q r : ℕ) (v : Fin q → I) :
    logNormalExteriorEquiv R P y hyS t ht q r
      (Submodule.Quotient.mk (weightedLogWedge R P y q 1 (fun i => Sum.inr (v i)))) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q 1
        (fun i => Sum.inr (v i))) := by
  apply logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht q r
  · simp only [map_one]
  · intro i
    rfl

/-- The normal differential remains first, and the boundary dlog factors remain constant. -/
theorem logNormalExteriorEquiv_normal_dlog_wedge (q r : ℕ) (v : Fin q → I) :
    logNormalExteriorEquiv R P y hyS t ht (q + 1) r
      (Submodule.Quotient.mk (weightedLogWedge R P y (q + 1) 1
        (Fin.cons (Sum.inl t) (fun i => Sum.inr (v i))))) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 1) 1
        (Fin.cons (Sum.inl Polynomial.X) (fun i => Sum.inr (v i)))) := by
  apply logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht (q + 1) r
  · simp only [map_one]
  · intro i
    refine Fin.cases ?_ (fun j => rfl) i
    apply congrArg Sum.inl
    exact ((NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r).symm_apply_eq.mp
      (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter
        (MvPolynomial I R) P t ht r)).symm

set_option maxHeartbeats 800000 in
-- The finite quotient actions require additional normalization.
/-- Truncation commutes with boundary-fixed logarithmic normal coordinates. -/
theorem logNormalExteriorEquiv_truncate (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : QuotSMulTop (t ^ n) (LogForms R P y q)) :
    LogFiniteExterior.truncate R (Polynomial C) yPoly Polynomial.X q h
        (logNormalExteriorEquiv R P y hyS t ht q n x) =
      logNormalExteriorEquiv R P y hyS t ht q m
        (LogFiniteExterior.truncate R P y t q h x) := by
  classical
  choose u hu using exists_logNormalLift R P (I := I) t ht n
  let F :=
    ((LogFiniteExterior.truncate R (Polynomial C) yPoly Polynomial.X q h).restrictScalars R).comp
    (logNormalExteriorEquiv R P y hyS t ht q n).toLinearMap
  let G := (logNormalExteriorEquiv R P y hyS t ht q m).toLinearMap.comp
    ((LogFiniteExterior.truncate R P y t q h).restrictScalars R)
  have hw (w : LogForms R P y q) : F (Submodule.Quotient.mk w) = G (Submodule.Quotient.mk w) := by
    induction w using logForms_induction R P y q with
    | hz => simp
    | ha w z hw hz => simp only [Submodule.Quotient.mk_add, map_add, hw, hz]
    | hv a v =>
      have hh := logNormalExteriorEquiv_weightedLogWedge_of_lifts R P y hyS t ht q n u hu a v
      have hl := logNormalExteriorEquiv_weightedLogWedge_of_lifts R P y hyS t ht q m u
        (fun a => NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
          (MvPolynomial I R) P t ht h a (u a) (hu a)) a v
      exact (congrArg (LogFiniteExterior.truncate R (Polynomial C) yPoly Polynomial.X q h) hh).trans
        hl.symm
  exact Quotient.inductionOn' (p := fun z => F z = G z) x hw

set_option maxHeartbeats 800000 in
-- The finite quotient actions require additional normalization.
/-- Multiplication by the normal equation becomes multiplication by the polynomial variable. -/
theorem logNormalExteriorEquiv_parameter_smul (q r : ℕ)
    (x : QuotSMulTop (t ^ r) (LogForms R P y q)) :
    logNormalExteriorEquiv R P y hyS t ht q r (t • x) =
      (Polynomial.X : Polynomial C) • logNormalExteriorEquiv R P y hyS t ht q r x := by
  classical
  choose u hu using exists_logNormalLift R P (I := I) t ht r
  let N := logNormalExteriorEquiv R P y hyS t ht q r
  let j := (t ^ r • (⊤ : Submodule P (LogForms R P y q))).mkQ
  let k := ((Polynomial.X : Polynomial C) ^ r •
    (⊤ : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q))).mkQ
  let h : Polynomial C →+* NormalJets.Jet P (Ideal.span {t}) r :=
    (NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r).toRingHom.comp
      (Ideal.Quotient.mk _)
  have hX : h Polynomial.X = Ideal.Quotient.mk _ t :=
    ((NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r).symm_apply_eq.mp
      (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter
        (MvPolynomial I R) P t ht r)).symm
  have hw (w : LogForms R P y q) :
      N (t • j w) = (Polynomial.X : Polynomial C) • N (j w) := by
    induction w using logForms_induction R P y q with
    | hz => simp
    | ha w z hw hz => simp only [map_add, smul_add, hw, hz]
    | hv a v =>
      have hc : h (Polynomial.X * u a) = Ideal.Quotient.mk _ (t * a) := by
        calc
          _ = h Polynomial.X * h (u a) := map_mul h _ _
          _ = Ideal.Quotient.mk _ t * Ideal.Quotient.mk _ a := congrArg₂ (· * ·) hX (hu a)
          _ = Ideal.Quotient.mk _ (t * a) := (map_mul (Ideal.Quotient.mk _) t a).symm
      have hf := logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht q r
        (t * a) v (Polynomial.X * u a) (fun i => (v i).map u id) hc
        (fun i => by cases v i with
          | inl b => exact congrArg Sum.inl (hu b)
          | inr l => rfl)
      have hg := logNormalExteriorEquiv_weightedLogWedge_of_lifts R P y hyS t ht q r u hu a v
      have htaw : (t • weightedLogWedge R P y q a v : LogForms R P y q) = weightedLogWedge R P y q (t * a) v := by
        simp only [weightedLogWedge, smul_smul]
      have hXaw : ((Polynomial.X : Polynomial C) • weightedLogWedge R (Polynomial C) yPoly q
          (u a) (fun i => (v i).map u id) : LogForms R (Polynomial C) yPoly q) =
          weightedLogWedge R (Polynomial C) yPoly q
            (Polynomial.X * u a) (fun i => (v i).map u id) := by
        simp only [weightedLogWedge, smul_smul]
      exact (congrArg N ((j.map_smul t _).symm.trans (congrArg j htaw))).trans
        (hf.trans ((congrArg ((Polynomial.X : Polynomial C) • ·) hg).trans
          ((k.map_smul Polynomial.X _).symm.trans (congrArg k hXaw))).symm)
  let F := N.toLinearMap.comp
    (Algebra.lsmul R R (A := P) (QuotSMulTop (t ^ r) (LogForms R P y q)) t)
  let G := (Algebra.lsmul R R (A := Polynomial C)
    (QuotSMulTop ((Polynomial.X : Polynomial C) ^ r)
      (LogForms R (Polynomial C) yPoly q)) Polynomial.X).comp N.toLinearMap
  change F x = G x
  exact Quotient.inductionOn' (p := fun z => F z = G z) x hw

end Projective.CommonResidue
