import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.LocalizedDifferentialBasis

/-!
# Faithful form pullback between compatible polynomial localizations

For the actual localized coordinate exterior bases, pullback applies the
coefficient algebra map to every coefficient. An injective algebra map
therefore gives injective pullback of forms in every exterior degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency true
open scoped BigOperators
open MvPolynomial KaehlerDifferential

namespace Projective.DifferentialForms

universe u v w
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  {sigma : Type w} [hsigma : Finite sigma] [LinearOrder sigma]
  [Algebra (MvPolynomial sigma R) A] [IsScalarTower R (MvPolynomial sigma R) A]
  [Algebra (MvPolynomial sigma R) B] [IsScalarTower R (MvPolynomial sigma R) B]
  (f g : MvPolynomial sigma R) [IsLocalization.Away f A] [IsLocalization.Away g B]
  (h : A →ₐ[R] B)
  (hpoly : ∀ b : MvPolynomial sigma R, h (algebraMap (MvPolynomial sigma R) A b) =
    algebraMap (MvPolynomial sigma R) B b)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

include hpoly in
omit [Finite sigma] in
/-- Actual pullback carries each original coordinate exterior basis vector to its counterpart. -/
theorem formMapOfHom_localizedCoordinateExteriorBasis (q : Nat)
    (s : Set.powersetCard sigma q) :
    formMapOfHom R A B h q ((localizedCoordinateBasis R A f).exteriorPower q s) =
      (localizedCoordinateBasis R B g).exteriorPower q s := by
  have ha : (localizedCoordinateBasis R A f).exteriorPower q s =
      exteriorPower.ιMulti A q (fun j => D R A
        (algebraMap (MvPolynomial sigma R) A (X (Set.powersetCard.ofFinEmbEquiv.symm s j)))) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext j
    exact localizedCoordinateBasis_apply R A f _
  have hb : (localizedCoordinateBasis R B g).exteriorPower q s =
      exteriorPower.ιMulti B q (fun j => D R B
        (algebraMap (MvPolynomial sigma R) B (X (Set.powersetCard.ofFinEmbEquiv.symm s j)))) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext j
    exact localizedCoordinateBasis_apply R B g _
  rw [ha, hb, formMapOfHom_exact_wedge]
  congr 1
  funext j
  exact congrArg (D R B) (hpoly _)

include hpoly hsigma in
/-- Pullback applies the actual algebra map to each exterior coefficient. -/
theorem formMapOfHom_localizedCoordinateCoefficient (q : Nat) (w : Forms R A q)
    (s : Set.powersetCard sigma q) :
    ((localizedCoordinateBasis R B g).exteriorPower q).repr (formMapOfHom R A B h q w) s =
      h (((localizedCoordinateBasis R A f).exteriorPower q).repr w s) := by
  classical
  let := Fintype.ofFinite sigma
  let bA := (localizedCoordinateBasis R A f).exteriorPower q
  let bB := (localizedCoordinateBasis R B g).exteriorPower q
  change bB.repr (formMapOfHom R A B h q w) s = h (bA.repr w s)
  conv_lhs => rw [← bA.sum_repr w]
  have hbmap (t : Set.powersetCard sigma q) :
      formMapOfHom R A B h q (bA t) = bB t :=
    formMapOfHom_localizedCoordinateExteriorBasis R A B f g h hpoly q t
  simp only [map_sum, formMapOfHom_smul, hbmap, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

include f g hpoly hsigma in
/-- Faithful algebra pullback between these actual localizations is faithful on all forms. -/
theorem formMapOfHom_injective_of_localizedCoordinates
    (hh : Function.Injective h) (q : Nat) : Function.Injective (formMapOfHom R A B h q) := by
  intro x y hxy
  apply ((localizedCoordinateBasis R A f).exteriorPower q).repr.injective
  apply Finsupp.ext
  intro s
  apply hh
  rw [← formMapOfHom_localizedCoordinateCoefficient R A B f g h hpoly,
    ← formMapOfHom_localizedCoordinateCoefficient R A B f g h hpoly, hxy]

end Projective.DifferentialForms
