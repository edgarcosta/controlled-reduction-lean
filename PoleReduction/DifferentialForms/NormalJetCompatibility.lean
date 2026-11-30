import PoleReduction.DifferentialForms.NormalJetDifferentials
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Compatible cotangent normal coordinates

The selected finite normal-coordinate maps preserve multiplication by lifted
coefficients and commute with every cotangent truncation. Function jets at
index `m` have modulus `t^(m+1)`, whereas the cotangent jet has modulus `t^m`.
All statements include `m = 0`. The construction uses the original selected
sections; it asserts no compatibility between independently chosen charts.
-/

noncomputable section

namespace Projective.NormalJetDifferentials

open scoped Pointwise
open FiniteJetCotangent

variable (R : Type*) [CommRing R]
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

section ScalarChange

variable (A B) [Algebra A B] [IsScalarTower R A B]

/-- The scalar-identification map retains multiplication by coefficients. -/
theorem scalarJetEquiv_smul (t : A) (m : Nat) (a : A)
    (x : QuotSMulTop (t ^ m) (KaehlerDifferential R B)) :
    scalarJetEquiv R A B t m (a • x) =
      algebraMap A B a • scalarJetEquiv R A B t m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (a • w) =
    Submodule.Quotient.mk (algebraMap A B a • w)
  rw [IsScalarTower.algebraMap_smul]

end ScalarChange

/-- Cotangent transport is semilinear under its actual algebra map. -/
theorem jetEquivOfAlgEquiv_smul (e : A ≃ₐ[R] B) (t : A) (u : B)
    (hu : e t = u) (m : Nat) (a : A) (x : RegularJet R A t m) :
    jetEquivOfAlgEquiv R e t u hu m (a • x) =
      e a • jetEquivOfAlgEquiv R e t u hu m x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (mapOfHom R e.toAlgHom (a • w)) =
    Submodule.Quotient.mk (e a • mapOfHom R e.toAlgHom w)
  rw [mapOfHom_smul]
  rfl

variable (A)

/-- The finite comparison retains multiplication by an original coefficient. -/
theorem finiteComparison_smul (t : A) (m : Nat) (a : A)
    (x : RegularJet R A t m) :
    finiteComparison R A t m (a • x) =
      Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1)) a •
        finiteComparison R A t m x := by
  change scalarJetEquiv R A (Thickening A t m) t m
      (FiniteJetCotangent.equiv R A t m (a • x)) = _
  rw [map_smul, scalarJetEquiv_smul]
  rfl

/-- The inverse finite comparison retains multiplication by a lifted coefficient. -/
theorem finiteComparison_symm_smul (t : A) (m : Nat) (a : A)
    (x : RegularJet R (Thickening A t m) (NormalJets.normalParameter t m) m) :
    (finiteComparison R A t m).symm
        (Ideal.Quotient.mk ((Ideal.span {t}) ^ (m + 1)) a • x) =
      a • (finiteComparison R A t m).symm x := by
  apply (finiteComparison R A t m).injective
  rw [LinearEquiv.apply_symm_apply, finiteComparison_smul,
    LinearEquiv.apply_symm_apply]

/-- The powers of a principal parameter give decreasing submodules. -/
theorem cotangentMultiples_antitone (t : A) :
    Antitone (fun m : Nat => t ^ m • (⊤ : Submodule A (KaehlerDifferential R A))) := by
  intro m n h w hw
  rw [Submodule.mem_smul_pointwise_iff_exists] at hw ⊢
  obtain ⟨v, _, rfl⟩ := hw
  refine ⟨t ^ (n - m) • v, trivial, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]

/-- Truncation of the original cotangent module, with the exact exponent index. -/
def cotangentTruncate (t : A) {m n : Nat} (h : m ≤ n) :
    RegularJet R A t n →ₗ[R] RegularJet R A t m :=
  (Submodule.factor (cotangentMultiples_antitone R A t h)).restrictScalars R

@[simp]
theorem cotangentTruncate_mk (t : A) {m n : Nat} (h : m ≤ n)
    (w : KaehlerDifferential R A) :
    cotangentTruncate R A t h (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk w := rfl

/-- Weighted exact differentials also detect maps out of cotangent jets. -/
theorem cotangentLinearMap_ext (t : A) (m : Nat) {M : Type*}
    [AddCommGroup M] [Module R M]
    (F G : RegularJet R A t m →ₗ[R] M)
    (h : ∀ a b : A, F (Submodule.Quotient.mk (a • KaehlerDifferential.D R A b)) =
      G (Submodule.Quotient.mk (a • KaehlerDifferential.D R A b))) : F = G := by
  let Q : KaehlerDifferential R A →ₗ[R] RegularJet R A t m :=
    (t ^ m • (⊤ : Submodule A (KaehlerDifferential R A))).mkQ.restrictScalars R
  have he : F.comp Q = G.comp Q := linearMap_ext R _ _ h
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact LinearMap.congr_fun he w

variable (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- A polynomial lift at a higher function order remains a lift at every lower order. -/
theorem normalCoordinateEquiv_lift_truncate {m n : Nat} (h : m ≤ n)
    (a : A) (u : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht n (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a) :
    NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a := by
  have he := AlgHom.congr_fun (NormalJets.normalCoordinateEquiv_truncate R t ht h)
    (Ideal.Quotient.mk _ u)
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hu,
    NormalJets.truncate_mk] using he.symm

/-- The normal cotangent comparison preserves multiplication by any coefficient
and a polynomial lift through the actual function-coordinate equivalence. -/
theorem normalCotangentEquiv_smul_of_lift (m : Nat) (a : A)
    (u : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a) (x : RegularJet R A t m) :
    normalCotangentEquiv R A t ht m (a • x) =
      u • normalCotangentEquiv R A t ht m x := by
  have hu' : (NormalJets.normalCoordinateEquiv R t ht m).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ u :=
    (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr hu.symm
  simp only [normalCotangentEquiv, LinearEquiv.trans_apply, finiteComparison_smul,
    jetEquivOfAlgEquiv_smul, hu', finiteComparison_symm_smul]

/-- Differentiating a polynomial lift at one extra function order gives the
actual normal-coordinate image of an original differential. -/
theorem normalCotangentEquiv_mk_D_of_lift (m : Nat) (a : A)
    (u : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a) :
    normalCotangentEquiv R A t ht m
        (Submodule.Quotient.mk (KaehlerDifferential.D R A a)) =
      Submodule.Quotient.mk
        (KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) u) := by
  have hu' : (NormalJets.normalCoordinateEquiv R t ht m).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ u :=
    (NormalJets.normalCoordinateEquiv R t ht m).symm_apply_eq.mpr hu.symm
  simp only [normalCotangentEquiv, LinearEquiv.trans_apply, finiteComparison_mk_D,
    jetEquivOfAlgEquiv_mk_D, hu', finiteComparison_symm_mk_D]

/-- Weighted exact forms have the expected normal-coordinate expression, with
both coefficients lifted at the same higher function order. -/
theorem normalCotangentEquiv_mk_smul_D_of_lifts (m : Nat) (a b : A)
    (u v : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a)
    (hv : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ v) =
      Ideal.Quotient.mk _ b) :
    normalCotangentEquiv R A t ht m
        (Submodule.Quotient.mk (a • KaehlerDifferential.D R A b)) =
      Submodule.Quotient.mk
        (u • KaehlerDifferential.D R (Polynomial (A ⧸ Ideal.span {t})) v) := by
  rw [Submodule.Quotient.mk_smul,
    normalCotangentEquiv_smul_of_lift R A t ht m a u hu,
    normalCotangentEquiv_mk_D_of_lift R A t ht m b v hv]
  rfl

/-- The selected normal cotangent equivalences commute with every truncation.
No positive-order hypothesis is imposed. -/
theorem normalCotangentEquiv_truncate {m n : Nat} (h : m ≤ n) :
    (cotangentTruncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X h).comp
        (normalCotangentEquiv R A t ht n).toLinearMap =
      (normalCotangentEquiv R A t ht m).toLinearMap.comp
        (cotangentTruncate R A t h) := by
  apply cotangentLinearMap_ext R A t n
  intro a b
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
    ((NormalJets.normalCoordinateEquiv R t ht n).symm (Ideal.Quotient.mk _ a))
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
    ((NormalJets.normalCoordinateEquiv R t ht n).symm (Ideal.Quotient.mk _ b))
  have hu' : NormalJets.normalCoordinateEquiv R t ht n (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a := by rw [hu, AlgEquiv.apply_symm_apply]
  have hv' : NormalJets.normalCoordinateEquiv R t ht n (Ideal.Quotient.mk _ v) =
      Ideal.Quotient.mk _ b := by rw [hv, AlgEquiv.apply_symm_apply]
  have hum := normalCoordinateEquiv_lift_truncate R A t ht h a u hu'
  have hvm := normalCoordinateEquiv_lift_truncate R A t ht h b v hv'
  change cotangentTruncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X h
      (normalCotangentEquiv R A t ht n
        (Submodule.Quotient.mk (a • KaehlerDifferential.D R A b))) =
    normalCotangentEquiv R A t ht m
      (cotangentTruncate R A t h
        (Submodule.Quotient.mk (a • KaehlerDifferential.D R A b)))
  simp only [normalCotangentEquiv_mk_smul_D_of_lifts R A t ht n a b u v hu' hv',
    cotangentTruncate_mk,
    normalCotangentEquiv_mk_smul_D_of_lifts R A t ht m a b u v hum hvm]

/-- The same compatibility as an equality on individual finite cotangent classes. -/
theorem normalCotangentEquiv_truncate_apply {m n : Nat} (h : m ≤ n)
    (x : RegularJet R A t n) :
    cotangentTruncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X h
        (normalCotangentEquiv R A t ht n x) =
      normalCotangentEquiv R A t ht m (cotangentTruncate R A t h x) :=
  LinearMap.congr_fun (normalCotangentEquiv_truncate R A t ht h) x

/-- The inverse normal cotangent equivalences also commute with every truncation. -/
theorem normalCotangentEquiv_symm_truncate_apply {m n : Nat} (h : m ≤ n)
    (x : RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X n) :
    cotangentTruncate R A t h ((normalCotangentEquiv R A t ht n).symm x) =
      (normalCotangentEquiv R A t ht m).symm
        (cotangentTruncate R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X h x) := by
  apply (normalCotangentEquiv R A t ht m).injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [LinearEquiv.apply_symm_apply] using
    (normalCotangentEquiv_truncate_apply R A t ht h
      ((normalCotangentEquiv R A t ht n).symm x)).symm

/-- The coefficient-ring equivalence at the cotangent exponent. At exponent
zero both coefficient rings are zero; positive exponents use the already
selected function coordinates. -/
def normalCotangentScalarEquiv (m : Nat) :
    (A ⧸ Ideal.span {t ^ m}) ≃ₐ[R]
      (Polynomial (A ⧸ Ideal.span {t}) ⧸
        Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) ^ m}) := by
  cases m with
  | zero =>
    haveI : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := by
      simp only [pow_zero, Ideal.span_singleton_one]
      infer_instance
    haveI : Subsingleton (Polynomial (A ⧸ Ideal.span {t}) ⧸
        Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) ^ 0}) := by
      simp only [pow_zero, Ideal.span_singleton_one]
      infer_instance
    exact default
  | succ k =>
    exact (Ideal.quotientEquivAlgOfEq R (Ideal.span_singleton_pow t (k + 1)).symm).trans
      ((NormalJets.normalCoordinateEquiv R t ht k).symm.trans
        (Ideal.quotientEquivAlgOfEq R
          (Ideal.span_singleton_pow
            (Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) (k + 1))))

/-- A lift at the higher function order computes the intrinsic lower scalar map. -/
theorem normalCotangentScalarEquiv_mk_of_lift (m : Nat) (a : A)
    (u : Polynomial (A ⧸ Ideal.span {t}))
    (hu : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a) :
    normalCotangentScalarEquiv R A t ht m (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ u := by
  cases m with
  | zero =>
    have : Subsingleton (Polynomial (A ⧸ Ideal.span {t}) ⧸
        Ideal.span {(Polynomial.X : Polynomial (A ⧸ Ideal.span {t})) ^ 0}) := by
      simp only [pow_zero, Ideal.span_singleton_one]
      infer_instance
    exact Subsingleton.elim _ _
  | succ k =>
    have hlow := normalCoordinateEquiv_lift_truncate R A t ht (Nat.le_succ k) a u hu
    have hinv : (NormalJets.normalCoordinateEquiv R t ht k).symm
        (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ u :=
      (NormalJets.normalCoordinateEquiv R t ht k).symm_apply_eq.mpr hlow.symm
    simp only [normalCotangentScalarEquiv, AlgEquiv.trans_apply,
      Ideal.quotientEquivAlgOfEq_mk, hinv]

/-- Intrinsic semilinearity over the coefficient quotients of exponent `m`.
The quotient actions are mathlib's standard actions on scalar module quotients. -/
theorem normalCotangentEquiv_smul (m : Nat) (a : A ⧸ Ideal.span {t ^ m})
    (x : RegularJet R A t m) :
    normalCotangentEquiv R A t ht m (a • x) =
      normalCotangentScalarEquiv R A t ht m a •
        normalCotangentEquiv R A t ht m x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
    ((NormalJets.normalCoordinateEquiv R t ht m).symm (Ideal.Quotient.mk _ a))
  have hu' : NormalJets.normalCoordinateEquiv R t ht m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a := by rw [hu, AlgEquiv.apply_symm_apply]
  rw [normalCotangentScalarEquiv_mk_of_lift R A t ht m a u hu']
  change normalCotangentEquiv R A t ht m (a • x) =
    u • normalCotangentEquiv R A t ht m x
  exact normalCotangentEquiv_smul_of_lift R A t ht m a u hu' x

instance normalCotangentScalarEquiv_invPair (m : Nat) :
    RingHomInvPair (normalCotangentScalarEquiv R A t ht m).toRingEquiv.toRingHom
      (normalCotangentScalarEquiv R A t ht m).toRingEquiv.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (normalCotangentScalarEquiv R A t ht m).toRingEquiv

instance normalCotangentScalarEquiv_symm_invPair (m : Nat) :
    RingHomInvPair (normalCotangentScalarEquiv R A t ht m).toRingEquiv.symm.toRingHom
      (normalCotangentScalarEquiv R A t ht m).toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (normalCotangentScalarEquiv R A t ht m).toRingEquiv

/-- The existing normal cotangent equivalence, now retaining its full
semilinearity under the actual finite coefficient-ring equivalence. -/
def normalCotangentSemilinearEquiv (m : Nat) :
    RegularJet R A t m ≃ₛₗ[(normalCotangentScalarEquiv R A t ht m).toRingEquiv.toRingHom]
      RegularJet R (Polynomial (A ⧸ Ideal.span {t})) Polynomial.X m where
  __ := (normalCotangentEquiv R A t ht m).toAddEquiv
  map_smul' := normalCotangentEquiv_smul R A t ht m

@[simp]
theorem normalCotangentSemilinearEquiv_apply (m : Nat) (x : RegularJet R A t m) :
    normalCotangentSemilinearEquiv R A t ht m x = normalCotangentEquiv R A t ht m x := rfl

end Projective.NormalJetDifferentials
