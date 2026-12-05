import PoleReduction.DifferentialForms.CommonResidue.StrictSNCCoordinates

/-! The geometric strict SNC hypotheses give the existing pointwise etale-coordinate witness. -/

open AlgebraicGeometry CategoryTheory Projective.CommonResidue
  Projective.CommonResidue.GeometricSNC

local infixr:35 " AND " => And

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

example (x : G.X) (hD : Not (Membership.mem G.transverse.support x)) :
    exists U : G.X.affineOpens, Membership.mem U.val x AND
      G.transverse.ideal U = Top.top AND
      exists y : G.J -> AffineSections G.X U,
        (forall j, (G.boundary j).ideal U = Ideal.span {y j}) AND
        (forall j, Not (Membership.mem (G.boundary j).support x) ->
          (G.boundary j).ideal U = Top.top) := by
  have h := G.exists_simultaneous_equations x
  let U := h.choose
  have hx := h.choose_spec.1
  let y := h.choose_spec.2.choose
  let t := h.choose_spec.2.choose_spec.choose
  have he := h.choose_spec.2.choose_spec.choose_spec
  refine Exists.intro U (And.intro hx (And.intro ?_
    (Exists.intro y (And.intro (fun j => (he.1 j).1) ?_))))
  next => rw [he.2.1, he.2.2.2.2 hD, Ideal.span_singleton_one]
  next => intro j hj; rw [(he.1 j).1, he.2.2.2.1 j hj, Ideal.span_singleton_one]

example (x : G.X) (s : Finset G.J)
    (hx : forall j, Membership.mem s j -> Membership.mem (G.boundary j).support x)
    (hD : Membership.mem G.transverse.support x) :
    s.card + 1 <= n AND SmoothOfRelativeDimension (n - (s.card + 1))
      (CategoryStruct.comp (closedInclusion (Max.max (s.sup G.boundary) G.transverse))
        G.toBase) := G.transverseStrata_at s x hx hD

example (x : G.X) (s : Finset G.J)
    (hx : forall j, Membership.mem s j -> Membership.mem (G.boundary j).support x) :
    s.card <= n AND SmoothOfRelativeDimension (n - s.card)
      (CategoryStruct.comp (closedInclusion (s.sup G.boundary)) G.toBase) :=
  G.boundaryStrata_at s x hx

example (U : G.X.affineOpens) :
    let : Algebra R (AffineSections G.X U) := (baseOn (beta G) U).toAlgebra
    Algebra.Smooth R (AffineSections G.X U) := G.smooth_baseOn U

#print axioms RelativeStrictSNCPair.exists_simultaneous_equations
#print axioms RelativeStrictSNCPair.smooth_baseOn
#print axioms RelativeStrictSNCPair.boundaryStrata_at
#print axioms RelativeStrictSNCPair.transverseStrata_at

example (x : G.X) : SNCAt (beta G) G.boundary G.transverse x :=
  relativeStrictSNC_SNCAt G x

#print axioms relativeStrictSNC_SNCAt
