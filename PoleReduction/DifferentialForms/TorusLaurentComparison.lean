import PoleReduction.DifferentialForms.LaurentCoordinates
import PoleReduction.DifferentialForms.TorusLocalization

/-! # Comparing the polynomial torus complement with the localized Laurent coordinate ring -/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace CHK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (R : Type*) [CommRing R] (f : MvPolynomial ι R)

/-- Localization of the actual Laurent polynomial algebra at the specified polynomial equation. -/
abbrev LaurentComplementRing := Localization.Away (polynomialToLaurent R f)

/-- The actual Laurent coordinate unit after restricting to the hypersurface complement. -/
def localizedLaurentCoordinateUnit (i : ι) : (LaurentComplementRing R f)ˣ :=
  Units.map (algebraMap (LaurentRing (ι := ι) R) (LaurentComplementRing R f)).toMonoidHom
    (laurentCoordinateUnit R i)

omit [Fintype ι] in
@[simp] theorem localizedLaurentCoordinateUnit_val (i : ι) :
    (localizedLaurentCoordinateUnit R f i : LaurentComplementRing R f) =
      algebraMap (LaurentRing (ι := ι) R) (LaurentComplementRing R f)
        (laurentCoordinateUnit R i : LaurentRing (ι := ι) R) := rfl

omit [Fintype ι] in
theorem localizedLaurent_aeval (g : MvPolynomial ι R) :
    MvPolynomial.aeval (fun i => (localizedLaurentCoordinateUnit R f i :
      LaurentComplementRing R f)) g =
      algebraMap (LaurentRing (ι := ι) R) (LaurentComplementRing R f)
        (polynomialToLaurent R g) := by
  have h : MvPolynomial.aeval (fun i => (localizedLaurentCoordinateUnit R f i :
      LaurentComplementRing R f)) =
      (Algebra.algHom R (LaurentRing (ι := ι) R) (LaurentComplementRing R f)).comp
        (polynomialToLaurent R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
    rfl
  exact AlgHom.congr_fun h g

omit [DecidableEq ι] in
theorem torus_aeval (g : MvPolynomial ι R) :
    MvPolynomial.aeval (fun i => (torusCoordinateUnit R f i : TorusRing R f)) g =
      algebraMap (MvPolynomial ι R) (TorusRing R f) g := by
  have h : MvPolynomial.aeval (fun i => (torusCoordinateUnit R f i : TorusRing R f)) =
      Algebra.algHom R (MvPolynomial ι R) (TorusRing R f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
    rfl
  exact AlgHom.congr_fun h g

/-- The universal torus-complement map to the actual localized Laurent algebra. -/
def torusToLaurent : TorusRing R f →ₐ[R] LaurentComplementRing R f :=
  torusLift R f _ (localizedLaurentCoordinateUnit R f) (by
    rw [localizedLaurent_aeval]
    exact IsLocalization.Away.algebraMap_isUnit _)

/-- The reverse map evaluates Laurent coordinates at the actual polynomial-localization units. -/
def laurentToTorus : LaurentComplementRing R f →ₐ[R] TorusRing R f :=
  IsLocalization.Away.liftAlgHom (polynomialToLaurent R f)
    (f := evalAlgHom R (TorusRing R f) (torusCoordinateUnit R f)) (by
      rw [eval_polynomialToLaurent, torus_aeval]
      exact torus_equation_isUnit R f)

@[simp] theorem torusToLaurent_coordinate (i : ι) :
    torusToLaurent R f (torusCoordinateUnit R f i : TorusRing R f) =
      (localizedLaurentCoordinateUnit R f i : LaurentComplementRing R f) :=
  torusLift_coordinate R f _ _ _ i

@[simp] theorem laurentToTorus_base (g : LaurentRing (ι := ι) R) :
    laurentToTorus R f (algebraMap (LaurentRing (ι := ι) R) (LaurentComplementRing R f) g) =
      evalAlgHom R (TorusRing R f) (torusCoordinateUnit R f) g := by
  simp [laurentToTorus]

@[simp] theorem laurentToTorus_coordinate (i : ι) :
    laurentToTorus R f (localizedLaurentCoordinateUnit R f i : LaurentComplementRing R f) =
      (torusCoordinateUnit R f i : TorusRing R f) := by
  rw [localizedLaurentCoordinateUnit_val, laurentToTorus_base]
  simp [evalAlgHom, monomialHom, laurentCoordinateUnit, latticeUnit]

theorem laurentToTorus_comp_torusToLaurent :
    (laurentToTorus R f).comp (torusToLaurent R f) = AlgHom.id R (TorusRing R f) := by
  apply torusHom_ext R f _
  intro i
  rw [← torusCoordinateUnit_val]
  simp only [AlgHom.comp_apply, AlgHom.id_apply, torusToLaurent_coordinate,
    laurentToTorus_coordinate]

theorem torusToLaurent_comp_laurentToTorus :
    (torusToLaurent R f).comp (laurentToTorus R f) =
      AlgHom.id R (LaurentComplementRing R f) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (polynomialToLaurent R f))
  apply laurentHom_ext R
  intro i
  change torusToLaurent R f (laurentToTorus R f
    (localizedLaurentCoordinateUnit R f i : LaurentComplementRing R f)) =
      (localizedLaurentCoordinateUnit R f i : LaurentComplementRing R f)
  rw [laurentToTorus_coordinate, torusToLaurent_coordinate]

/-- The two standard presentations of the actual affine torus hypersurface complement agree over R. -/
def torusLaurentEquiv : TorusRing R f ≃ₐ[R] LaurentComplementRing R f where
  __ := torusToLaurent R f
  invFun := laurentToTorus R f
  left_inv z := AlgHom.congr_fun (laurentToTorus_comp_torusToLaurent R f) z
  right_inv z := AlgHom.congr_fun (torusToLaurent_comp_laurentToTorus R f) z

/-- The integral polynomial array evaluates to its actual image on the scalar-extended torus. -/
theorem eval_polynomialToLaurent_torus_map (K : Type*) [CommRing K] [Algebra R K]
    (g : MvPolynomial ι R) :
    eval R (TorusRing K (MvPolynomial.map (algebraMap R K) f))
        (torusCoordinateUnit K (MvPolynomial.map (algebraMap R K) f))
        (polynomialToLaurent R g).coeff =
      algebraMap (MvPolynomial ι K) (TorusRing K (MvPolynomial.map (algebraMap R K) f))
        (MvPolynomial.map (algebraMap R K) g) := by
  rw [eval_polynomialToLaurent_map R K, torus_aeval]

end CHK
