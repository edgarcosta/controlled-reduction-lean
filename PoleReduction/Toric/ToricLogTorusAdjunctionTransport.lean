import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Abstract transport for the torus adjunction comparison

The isomorphism projection and the adjunction equations are combined with
the module sheaves and component morphisms kept as parameters.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricLogTorusAdjunctionTransport

universe u v w

/-- Expose a three-factor comparison with a separately identified middle map. -/
theorem hom_of_eq_trans_three_middle
    {C : Type u} [Category.{v} C] {W X Y Z : C}
    (e : W ≅ Z) (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z)
    (he : e = a ≪≫ b ≪≫ c) (m : X ⟶ Y) (hb : b.hom = m) :
    e.hom = a.hom ≫ m ≫ c.hom := by
  rw [he]
  simp only [Iso.trans_hom, hb]

/-- An intrinsic pushforward followed by a target comparison is adjoint to
the composite restriction map, using the supplied independent equations. -/
theorem pushforward_adjoint
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (L N P : Y.Modules)
    (a : M.restrict j ⟶ L) (b : L ⟶ N) (c : N ⟶ P)
    (t : M.restrict j ⟶ P)
    (g : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (p : M ⟶ (Scheme.Modules.pushforward j).obj P)
    (ht : t = a ≫ b ≫ c)
    (hg : g = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ a ≫ b))
    (hp : p = g ≫ (Scheme.Modules.pushforward j).map c) :
    p = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M P
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ t) := by
  rw [hp, hg, ← Adjunction.homEquiv_naturality_right, ht]
  simp only [Category.assoc]

/-- Equality transports retain their values across equal endpoint presentations. -/
theorem eqToHom_heq
    {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (p : X = Y) (p' : X' = Y') (hX : X = X') (hY : Y = Y') :
    HEq (eqToHom p) (eqToHom p') := by
  cases hX
  cases hY
  rfl

/-- The intrinsic logarithmic pushforward respects an equal target boundary. -/
theorem pushforwardTo_boundary_heq
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R))
    (B : LabelledCartierBoundary.{0, v} X) (j : Y ⟶ X)
    (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : j ≫ pX = pY)
    (C C' : LabelledCartierBoundary.{0, w} Y)
    (k : B.J → C.J) (k' : B.J → C'.J)
    (hC : ∀ l, (C.component (k l)).val = (B.component l).val.comap j)
    (hC' : ∀ l, (C'.component (k' l)).val = (B.component l).val.comap j)
    (hB : C = C') (hk : HEq k k') (q : Nat) :
    HEq (GeometricCohomology.omegaLogPushforwardTo pX B j pY hp C k hC q)
      (GeometricCohomology.omegaLogPushforwardTo pX B j pY hp C' k' hC' q) := by
  cases hB
  cases hk
  rfl

/-- The pullback adjunction respects equal target-module presentations. -/
theorem pullback_homEquiv_heq
    {X Y : Scheme} (j : Y ⟶ X) (M : X.Modules) (N N' : Y.Modules)
    (hN : N = N')
    (a : (Scheme.Modules.pullback j).obj M ⟶ N)
    (a' : (Scheme.Modules.pullback j).obj M ⟶ N') (ha : HEq a a') :
    HEq ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N a)
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N' a') := by
  cases hN
  cases ha
  rfl

#print axioms hom_of_eq_trans_three_middle
#print axioms pushforward_adjoint
#print axioms eqToHom_heq
#print axioms pushforwardTo_boundary_heq
#print axioms pullback_homEquiv_heq

end Projective.ToricLogTorusAdjunctionTransport
