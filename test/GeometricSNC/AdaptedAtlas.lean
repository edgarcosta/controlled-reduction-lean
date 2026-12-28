import PoleReduction.DifferentialForms.CommonResidue.GeometricAdaptedAtlas

/-! Atlas existence and adaptedness of nonempty index families, including empty opens. -/

open AlgebraicGeometry Projective.CommonResidue Projective.CommonResidue.GeometricSNC

local infixr:35 " AND " => And

example : (forall {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n),
    Nonempty (FiniteAdaptedAtlas G)) := @exists_finiteAdaptedAtlas

example : (forall {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
    (A : FiniteAdaptedAtlas G) (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card)),
    Good (beta G) G.boundary G.transverse (inter G A.toFiniteAffineCover s)) := @inter_good

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

example : exists A : FiniteAdaptedAtlas G,
    (forall x : G.X, exists i, Membership.mem (A.member i).val x) AND
    (forall s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card),
      Nonempty (AdaptedChartOn G (inter G A.toFiniteAffineCover s))) := by
  cases exists_finiteAdaptedAtlas G with
  | intro A => exact Exists.intro A (And.intro A.covers (fun s => inter_good G A s))

example (A : FiniteAdaptedAtlas G)
    (s : Projective.FiniteOrderedCech.NonemptySet (Fin A.card))
    (i j : s.val) (h : Disjoint (A.member i.val).val (A.member j.val).val) :
    (inter G A.toFiniteAffineCover s).val = Bot.bot AND
      Good (beta G) G.boundary G.transverse (inter G A.toFiniteAffineCover s) := by
  refine And.intro ?_ (inter_good G A s)
  rw [inter_val]
  apply le_antisymm _ bot_le
  exact (le_inf (iInf_le _ i) (iInf_le _ j)).trans h.le_bot

example [Subsingleton R] (G : RelativeStrictSNCPair R 0) :
    Nonempty (FiniteAdaptedAtlas G) := exists_finiteAdaptedAtlas G

#print axioms exists_finiteAdaptedAtlas
#print axioms inter_good
