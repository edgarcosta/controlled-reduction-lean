import PoleReduction.Toric.ToricChartGluing
import PoleReduction.DifferentialForms.CommonResidue.LogChartHom
import PoleReduction.DifferentialForms.CommonResidue.TheoremLogCharts

/-! # The toric adapted cover and its common residue theorem

Principal-open refinements of the cone charts give logarithmic chart data on every
intersection. Monomial coordinate changes induce restriction maps, so these data
form an adapted cover with identity chart models. The common residue theorem
then applies to the toric cover.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u



/-! ## Part F: the toric adapted cover -/

namespace Projective.ToricChart

open Projective.CommonResidue FiniteOrderedCech

-- The lakefile value; the cover's tensor-product instances need it under plain `lean`.
set_option maxSynthPendingDepth 3

variable {R : Type u} [CommRing R] {σ : Type u}

/-- Chart data on `D(g)` with boundary coordinates `J`. The divisor is assumed formally
smooth over the boundary polynomial ring. A unit partial derivative supplies this proof
in `toricLogChartData`. -/
def boundaryChartData [IsDomain R] [Fintype σ] [LinearOrder σ] (J : Finset σ)
    (g s : MvPolynomial σ R)
    (hsmooth : letI := boundaryAlgebra J g
      Algebra.FormallySmooth (MvPolynomial J R) (Localization.Away g ⧸
        Ideal.span {algebraMap (MvPolynomial σ R) (Localization.Away g) s}))
    (hs : s ≠ 0) : LogChartData R :=
  letI := boundaryAlgebra J g
  haveI := boundaryAlgebra_isScalarTower J g
  haveI := hsmooth
  { P := Localization.Away g
    A := Localization.Away (algebraMap (MvPolynomial σ R) (Localization.Away g) s)
    I := J
    σ := σ
    τ := σ
    y := fun i => algebraMap (MvPolynomial σ R) (Localization.Away g) (X i.val)
    f := g
    g := g * s
    e := Function.Embedding.subtype _
    eA := Function.Embedding.subtype _
    hy := fun _ => rfl
    hyA := fun _ => (IsScalarTower.algebraMap_apply _ _ _ _).symm
    t := algebraMap (MvPolynomial σ R) (Localization.Away g) s
    hyS := fun i => boundaryAlgebra_X J g i
    ht := equation_mul_injective g s hs }

/-- Where the equation is a unit the divisor is empty, hence formally smooth over
anything. -/
theorem formallySmooth_quotient_of_isUnit (J : Finset σ) (g s : MvPolynomial σ R)
    (hunit : IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) s)) :
    letI := boundaryAlgebra J g
    Algebra.FormallySmooth (MvPolynomial J R)
      (Localization.Away g ⧸
        Ideal.span {algebraMap (MvPolynomial σ R) (Localization.Away g) s}) := by
  letI := boundaryAlgebra J g
  let Q := Localization.Away g ⧸
    Ideal.span {algebraMap (MvPolynomial σ R) (Localization.Away g) s}
  letI : Subsingleton Q :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hunit)
  letI : Subsingleton (KaehlerDifferential (MvPolynomial J R) Q) :=
    Module.subsingleton Q _
  change Algebra.FormallySmooth (MvPolynomial J R) Q
  exact
    { projective_kaehlerDifferential :=
        ⟨⟨0, fun _ => Subsingleton.elim _ _⟩⟩
      subsingleton_h1Cotangent := Module.subsingleton Q _ }

namespace SmoothFan

variable [Fintype σ] [LinearOrder σ] {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

/-- A piece of the principal-open refinement of one cone chart. -/
structure Piece where
  /-- The cone whose chart contains the piece. -/
  cone : F.Cone
  /-- The boundary coordinates and the inverted function of the piece. -/
  index : CoverIndex σ

/-- Pieces are pairs of a cone and a refinement index. -/
def Piece.equivProd : F.Piece ≃ F.Cone × CoverIndex σ where
  toFun a := (a.cone, a.index)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F.Piece := Fintype.ofEquiv _ (Piece.equivProd F).symm

/-- Any linear order on the pieces serves to order the cover. -/
noncomputable instance : LinearOrder F.Piece :=
  LinearOrder.lift' (Fintype.equivFin F.Piece) (Fintype.equivFin F.Piece).injective

namespace Piece

variable {F}

/-- The boundary coordinates of a piece. -/
abbrev J (a : F.Piece) : Finset σ := a.index.1.1

/-- The inverted function of a piece: `none` for the equation, `some k` for a partial
derivative. -/
abbrev dir (a : F.Piece) : Option σ := a.index.1.2

/-- The element of the chart of `a.cone` whose principal open is the piece. -/
def element (a : F.Piece) : MvPolynomial σ R :=
  coverElement (F.equation a.cone) a.J a.dir

end Piece

/-- The piece `D(s_c)` of the chart of `c`: the fixed neighborhood `W` of the paper. -/
def fixedPiece (c : F.Cone) : F.Piece :=
  ⟨c, ⟨(Finset.univ, none), by simp⟩⟩

/-- The fixed piece inverts the cone chart equation. -/
theorem fixedPiece_element (c : F.Cone) : (F.fixedPiece c).element = F.equation c :=
  coverElement_univ_none _

/-- Face nondegeneracy makes the pieces of every chart cover it. -/
theorem span_pieces_eq_top (hf : FaceNondegenerate f) (c : F.Cone) :
    Ideal.span (Set.range (fun a : CoverIndex σ => coverElement (F.equation c) a.1.1 a.1.2)) =
      ⊤ :=
  span_coverElement_eq_top _ (F.chartTransverse_equation hf c)

/-- The piece `a` in the coordinates of the chart `c`: the overlap equation of `c` with
`a.cone` times a numerator of the transported element of `a`. -/
def pieceElement (c : F.Cone) (a : F.Piece) : MvPolynomial σ R :=
  F.overlapElement c a.cone *
    (IsLocalization.Away.sec (F.overlapElement c a.cone) (F.transition c a.cone a.element)).1

-- The numerator calculation constructs and compares maps out of a localization.
/-- `pieceElement c a` is a unit at `x` exactly when both overlap conditions hold.
Every coordinate outside the common rays is a unit, and `a.element` is a unit at the
transported point. -/
theorem isUnit_aeval_pieceElement_iff {B : Type*} [CommRing B] [Algebra R B] (c : F.Cone)
    (a : F.Piece) (x : σ → B) :
    IsUnit (aeval x (F.pieceElement c a)) ↔
      (∀ i ∉ F.commonRays c a.cone, IsUnit (x i)) ∧
        IsUnit (aeval (F.transitionPoint c a.cone x) a.element) := by
  have hov :
      IsUnit (aeval x (F.overlapElement c a.cone)) ↔
        ∀ i ∉ F.commonRays c a.cone, IsUnit (x i) := by
    simp only [overlapElement, map_prod, aeval_X, IsUnit.prod_iff, Finset.mem_compl]
  have hnum (ho : IsUnit (aeval x (F.overlapElement c a.cone))) :
      IsUnit (aeval x
        (IsLocalization.Away.sec (F.overlapElement c a.cone)
          (F.transition c a.cone a.element)).1) ↔
        IsUnit (aeval (F.transitionPoint c a.cone x) a.element) := by
    let φ : Localization.Away (F.overlapElement c a.cone) →ₐ[R] B :=
      IsLocalization.Away.liftAlgHom (F.overlapElement c a.cone) ho
    have hφ (p : MvPolynomial σ R) :
        φ (algebraMap (MvPolynomial σ R)
          (Localization.Away (F.overlapElement c a.cone)) p) = aeval x p := by
      exact IsLocalization.Away.lift_eq
        (S := Localization.Away (F.overlapElement c a.cone)) (F.overlapElement c a.cone)
        (g := (aeval x : MvPolynomial σ R →ₐ[R] B).toRingHom) ho p
    have hcoords : (fun j => φ (F.overlapPoint c a.cone j)) = x := by
      funext j
      change φ (algebraMap (MvPolynomial σ R)
        (Localization.Away (F.overlapElement c a.cone)) (X j)) = x j
      rw [hφ, aeval_X]
    have hhom :
        φ.comp (F.transition c a.cone) =
          aeval (F.transitionPoint c a.cone x) := by
      apply MvPolynomial.algHom_ext
      intro j
      change φ (aeval (F.transitionPoint c a.cone (F.overlapPoint c a.cone))
        (X j)) = aeval (F.transitionPoint c a.cone x) (X j)
      simp only [aeval_X]
      calc
        φ (F.transitionPoint c a.cone (F.overlapPoint c a.cone) j) =
            F.transitionPoint c a.cone
              (fun i => φ (F.overlapPoint c a.cone i)) j :=
          F.map_transitionPoint φ.toRingHom c a.cone (F.overlapPoint c a.cone)
            (F.isUnit_overlapPoint c a.cone) j
        _ = F.transitionPoint c a.cone x j := by rw [hcoords]
    have ht :
        φ (F.transition c a.cone a.element) =
          aeval (F.transitionPoint c a.cone x) a.element := by
      exact congrArg (fun ψ : MvPolynomial σ R →ₐ[R] B => ψ a.element) hhom
    have hsec :
        aeval (F.transitionPoint c a.cone x) a.element *
            aeval x (F.overlapElement c a.cone) ^
              (IsLocalization.Away.sec (F.overlapElement c a.cone)
                (F.transition c a.cone a.element)).2 =
          aeval x
            (IsLocalization.Away.sec (F.overlapElement c a.cone)
              (F.transition c a.cone a.element)).1 := by
      have hs := congrArg φ
        (IsLocalization.Away.sec_spec (F.overlapElement c a.cone)
          (F.transition c a.cone a.element))
      simpa only [map_mul, hφ, map_pow, ht] using hs
    constructor
    · intro hn
      have hm :
          IsUnit (aeval (F.transitionPoint c a.cone x) a.element *
            aeval x (F.overlapElement c a.cone) ^
              (IsLocalization.Away.sec (F.overlapElement c a.cone)
                (F.transition c a.cone a.element)).2) := by
        rw [hsec]
        exact hn
      exact (IsUnit.mul_iff.mp hm).1
    · intro he
      rw [← hsec]
      exact he.mul (IsUnit.pow _ ho)
  rw [pieceElement, map_mul, IsUnit.mul_iff]
  constructor
  · rintro ⟨ho, hn⟩
    exact ⟨hov.mp ho, (hnum ho).mp hn⟩
  · rintro ⟨hx, he⟩
    have ho : IsUnit (aeval x (F.overlapElement c a.cone)) := hov.mpr hx
    exact ⟨ho, (hnum ho).mpr he⟩

/-- The least piece of an intersection: the intersection is written in its chart, with
its boundary coordinates. -/
def rep (V : NonemptySet F.Piece) : F.Piece := V.val.min' V.property

/-- The representative piece belongs to the intersection index. -/
theorem rep_mem (V : NonemptySet F.Piece) : F.rep V ∈ V.val :=
  Finset.min'_mem _ _

/-- The intersection of the pieces of `V`, as a principal open of the chart of its least
piece. -/
def interElement (V : NonemptySet F.Piece) : MvPolynomial σ R :=
  ∏ a ∈ V.val, F.pieceElement (F.rep V).cone a

/-- The coordinates of the chart of the least piece on the intersection. -/
abbrev interPoint (V : NonemptySet F.Piece) : σ → Localization.Away (F.interElement V) :=
  fun i => algebraMap (MvPolynomial σ R) _ (X i)

/-- Evaluation at the intersection point is the polynomial localization map. -/
theorem aeval_interPoint (V : NonemptySet F.Piece) (p : MvPolynomial σ R) :
    aeval (F.interPoint V) p =
      algebraMap (MvPolynomial σ R) (Localization.Away (F.interElement V)) p := by
  have heval :
      aeval (F.interPoint V) =
        Algebra.algHom R (MvPolynomial σ R) (Localization.Away (F.interElement V)) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X (F.interPoint V) i
  exact AlgHom.congr_fun heval p

/-- Every piece denominator is a unit on the intersection containing that piece. -/
theorem isUnit_inter_piece (V : NonemptySet F.Piece) (a : F.Piece) (ha : a ∈ V.val) :
    IsUnit (aeval (F.interPoint V) (F.pieceElement (F.rep V).cone a)) := by
  have hdiv : F.pieceElement (F.rep V).cone a ∣ F.interElement V :=
    Finset.dvd_prod_of_mem _ ha
  rw [F.aeval_interPoint V]
  exact isUnit_of_dvd_unit
    (map_dvd (algebraMap (MvPolynomial σ R) (Localization.Away (F.interElement V))) hdiv)
    (IsLocalization.Away.algebraMap_isUnit (F.interElement V))

/-- A piece in an intersection supplies overlap units and a unit transported element. -/
theorem inter_piece_data (V : NonemptySet F.Piece) (a : F.Piece) (ha : a ∈ V.val) :
    (∀ i ∉ F.commonRays (F.rep V).cone a.cone, IsUnit (F.interPoint V i)) ∧
      IsUnit (aeval (F.transitionPoint (F.rep V).cone a.cone (F.interPoint V)) a.element) :=
  (F.isUnit_aeval_pieceElement_iff (F.rep V).cone a (F.interPoint V)).mp
    (F.isUnit_inter_piece V a ha)

/-- The element of the representative piece is a unit in its own intersection chart. -/
theorem isUnit_inter_rep_element (V : NonemptySet F.Piece) :
    IsUnit (aeval (F.interPoint V) (F.rep V).element) := by
  have hu := (F.inter_piece_data V (F.rep V) (F.rep_mem V)).2
  rw [F.transitionPoint_self (F.rep V).cone (F.interPoint V)] at hu
  exact hu

/-- The coordinates outside the representative boundary are units on the intersection. -/
theorem isUnit_inter_nonboundary (V : NonemptySet F.Piece) (i : σ)
    (hi : i ∉ (F.rep V).J) : IsUnit (F.interPoint V i) := by
  let φ : Localization.Away (F.rep V).element →+*
      Localization.Away (F.interElement V) :=
    IsLocalization.Away.lift (F.rep V).element
      (g := (aeval (F.interPoint V)).toRingHom)
      (F.isUnit_inter_rep_element V)
  have hXi :
      IsUnit (algebraMap (MvPolynomial σ R)
        (Localization.Away (F.rep V).element) (X i)) :=
    isUnit_X_coverElement (F.equation (F.rep V).cone) (F.rep V).J
      (F.rep V).dir i hi
  simpa only [φ, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X] using hXi.map φ

/-- Units outside two overlaps remain units outside the overlap of the other cones. -/
theorem isUnit_transitionPoint_to_third {B : Type*} [CommRing B]
    (c c' c'' : F.Cone) (x : σ → B)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i))
    (hz : ∀ i ∉ F.commonRays c c'', IsUnit (x i)) :
    ∀ j ∉ F.commonRays c' c'', IsUnit (F.transitionPoint c c' x j) := by
  intro j hj
  by_cases hcommon : j ∈ F.commonRays c' c
  · rcases F.mem_commonRays.mp hcommon with ⟨i, hij⟩
    have hi : i ∉ F.commonRays c c'' := by
      intro hi
      rcases F.mem_commonRays.mp hi with ⟨k, hki⟩
      exact hj (F.mem_commonRays.mpr ⟨k, hki.trans hij⟩)
    rcases F.transitionPoint_common c c' x hx i j hij.symm with ⟨v, hv⟩
    rw [hv]
    exact v.isUnit.mul (hz i hi)
  · exact F.isUnit_transitionPoint c c' x hx j hcommon

/-- The divisor on every intersection is formally smooth over the polynomial ring in
the representative boundary coordinates. The Jacobian criterion applies when the
representative piece inverts a partial derivative outside the boundary. When it inverts
the equation, the divisor is empty. -/
theorem formallySmooth_inter (V : NonemptySet F.Piece) :
    letI := boundaryAlgebra (F.rep V).J (F.interElement V)
    Algebra.FormallySmooth (MvPolynomial (F.rep V).J R)
      (Localization.Away (F.interElement V) ⧸ Ideal.span
        {algebraMap (MvPolynomial σ R) (Localization.Away (F.interElement V))
          (F.equation (F.rep V).cone)}) := by
  letI := boundaryAlgebra (F.rep V).J (F.interElement V)
  have hu : IsUnit (aeval (F.interPoint V) (F.rep V).element) :=
    F.isUnit_inter_rep_element V
  cases hd : (F.rep V).dir with
  | none =>
      have hm : IsUnit
          (aeval (F.interPoint V) (∏ j ∈ (F.rep V).Jᶜ, (X j : MvPolynomial σ R)) *
            aeval (F.interPoint V) (F.equation (F.rep V).cone)) := by
        simpa only [Piece.element, hd, coverElement, map_mul] using hu
      have hs : IsUnit (aeval (F.interPoint V) (F.equation (F.rep V).cone)) :=
        (IsUnit.mul_iff.mp hm).2
      rw [F.aeval_interPoint V] at hs
      exact formallySmooth_quotient_of_isUnit (F.rep V).J (F.interElement V)
        (F.equation (F.rep V).cone) hs
  | some k =>
      have hm : IsUnit
          (aeval (F.interPoint V) (∏ j ∈ (F.rep V).Jᶜ, (X j : MvPolynomial σ R)) *
            aeval (F.interPoint V) (pderiv k (F.equation (F.rep V).cone))) := by
        simpa only [Piece.element, hd, coverElement, map_mul] using hu
      have hs :
          IsUnit (aeval (F.interPoint V) (pderiv k (F.equation (F.rep V).cone))) :=
        (IsUnit.mul_iff.mp hm).2
      rw [F.aeval_interPoint V] at hs
      have hk : k ∉ (F.rep V).J := (F.rep V).index.property k hd
      exact formallySmooth_quotient_of_isUnit_pderiv (F.rep V).J
        (F.interElement V) (F.equation (F.rep V).cone) k hk hs

variable [IsDomain R]

/-- The chart data on an intersection of pieces. -/
def chartData (V : NonemptySet F.Piece) : LogChartData R :=
  boundaryChartData (F.rep V).J (F.interElement V) (F.equation (F.rep V).cone)
    (F.formallySmooth_inter V) (F.equation_ne_zero _)

/-- The intersection over `V` maps to the smaller intersection over a superset `W` of `V`. -/
theorem isUnit_restriction {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val) :
    IsUnit (aeval (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W))
      (F.interElement V)) := by
  have hx :
      ∀ i ∉ F.commonRays (F.rep W).cone (F.rep V).cone,
        IsUnit (F.interPoint W i) :=
    (F.inter_piece_data W (F.rep V) (h (F.rep_mem V))).1
  change IsUnit (aeval
    (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W))
    (∏ a ∈ V.val, F.pieceElement (F.rep V).cone a))
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro a ha
  have haW :
      (∀ i ∉ F.commonRays (F.rep W).cone a.cone, IsUnit (F.interPoint W i)) ∧
        IsUnit (aeval (F.transitionPoint (F.rep W).cone a.cone (F.interPoint W))
          a.element) :=
    F.inter_piece_data W a (h ha)
  apply (F.isUnit_aeval_pieceElement_iff (F.rep V).cone a
    (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W))).mpr
  refine ⟨F.isUnit_transitionPoint_to_third (F.rep W).cone (F.rep V).cone a.cone
    (F.interPoint W) hx haW.1, ?_⟩
  have ht :
      F.transitionPoint (F.rep V).cone a.cone
          (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W)) =
        F.transitionPoint (F.rep W).cone a.cone (F.interPoint W) :=
    F.transitionPoint_trans (F.rep W).cone (F.rep V).cone a.cone
      (F.interPoint W) (fun i hi => hi.elim (hx i) (haW.1 i))
  rw [ht]
  exact haW.2

/-- Restriction of functions from the intersection over `V` to the one over a superset
`W` of `V`, by the monomial change of coordinates. -/
def restrictionAlgHom {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val) :
    Localization.Away (F.interElement V) →ₐ[R] Localization.Away (F.interElement W) :=
  IsLocalization.Away.liftAlgHom (F.interElement V) (F.isUnit_restriction h)

/-- Restriction of a polynomial is evaluation at the transported intersection point. -/
theorem restrictionAlgHom_map {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val)
    (p : MvPolynomial σ R) :
    F.restrictionAlgHom h
        (algebraMap (MvPolynomial σ R) (Localization.Away (F.interElement V)) p) =
      aeval (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W)) p := by
  exact IsLocalization.Away.lift_eq (F.interElement V)
    (g := (aeval (F.transitionPoint (F.rep W).cone (F.rep V).cone
      (F.interPoint W))).toRingHom) (F.isUnit_restriction h) p

/-- Restriction sends each intersection coordinate to its monomial transform. -/
theorem restrictionAlgHom_interPoint {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val)
    (i : σ) :
    F.restrictionAlgHom h (F.interPoint V i) =
      F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W) i := by
  change F.restrictionAlgHom h
    (algebraMap (MvPolynomial σ R) (Localization.Away (F.interElement V)) (X i)) = _
  rw [F.restrictionAlgHom_map h, aeval_X]

/-- Restriction changes the equation of the divisor by the unit character
`chi^(v - v')`. -/
theorem restriction_map_t {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val) :
    ∃ v : (Localization.Away (F.interElement W))ˣ,
      F.restrictionAlgHom h (algebraMap _ _ (F.equation (F.rep V).cone)) =
        v * algebraMap _ _ (F.equation (F.rep W).cone) := by
  have hx :
      ∀ i ∉ F.commonRays (F.rep W).cone (F.rep V).cone,
        IsUnit (F.interPoint W i) :=
    (F.inter_piece_data W (F.rep V) (h (F.rep_mem V))).1
  obtain ⟨v, hv⟩ := F.isUnit_equationCharacter (F.rep W).cone (F.rep V).cone
    (F.interPoint W) hx
  refine ⟨v, ?_⟩
  rw [F.restrictionAlgHom_map h,
    F.aeval_transitionPoint_equation (F.rep W).cone (F.rep V).cone (F.interPoint W) hx,
    F.aeval_interPoint W, hv]

/-- Restriction sends each boundary coordinate to a unit or to a unit multiple of a
boundary coordinate. -/
theorem restriction_map_y {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val) (i : (F.chartData V).I) :
    IsBoundaryMultiple (F.chartData W).y (F.restrictionAlgHom h ((F.chartData V).y i)) := by
  change (F.rep V).J at i
  change IsBoundaryMultiple
    (fun j : (F.rep W).J => F.interPoint W j.val)
    (F.restrictionAlgHom h (F.interPoint V i.val))
  rw [F.restrictionAlgHom_interPoint h i.val]
  have hx :
      ∀ k ∉ F.commonRays (F.rep W).cone (F.rep V).cone,
        IsUnit (F.interPoint W k) :=
    (F.inter_piece_data W (F.rep V) (h (F.rep_mem V))).1
  by_cases hi : i.val ∈ F.commonRays (F.rep V).cone (F.rep W).cone
  · rcases F.mem_commonRays.mp hi with ⟨j, hj⟩
    rcases F.transitionPoint_common (F.rep W).cone (F.rep V).cone
      (F.interPoint W) hx j i.val hj.symm with ⟨v, hv⟩
    by_cases hjJ : j ∈ (F.rep W).J
    · exact Or.inr ⟨⟨j, hjJ⟩, v, hv⟩
    · apply Or.inl
      rw [hv]
      exact v.isUnit.mul (F.isUnit_inter_nonboundary W j hjJ)
  · exact Or.inl
      (F.isUnit_transitionPoint (F.rep W).cone (F.rep V).cone
        (F.interPoint W) hx i.val hi)

/-- Restriction as a morphism of chart data. -/
def restriction {V W : NonemptySet F.Piece} (h : V.val ⊆ W.val) :
    LogChartHom (F.chartData V) (F.chartData W) where
  toAlgHom := F.restrictionAlgHom h
  map_t := F.restriction_map_t h
  map_y := F.restriction_map_y h

/-- Restrictions compose: the cocycle identity of the monomial changes of coordinates. -/
theorem restriction_comp {U V W : NonemptySet F.Piece} (h : U.val ⊆ V.val) (h' : V.val ⊆ W.val) :
    (F.restriction (h.trans h')).toAlgHom =
      (F.restriction h').toAlgHom.comp (F.restriction h).toAlgHom := by
  change F.restrictionAlgHom (h.trans h') =
    (F.restrictionAlgHom h').comp (F.restrictionAlgHom h)
  have hVU :
      ∀ j ∉ F.commonRays (F.rep V).cone (F.rep U).cone,
        IsUnit (F.interPoint V j) :=
    (F.inter_piece_data V (F.rep U) (h (F.rep_mem U))).1
  have hWV :
      ∀ j ∉ F.commonRays (F.rep W).cone (F.rep V).cone,
        IsUnit (F.interPoint W j) :=
    (F.inter_piece_data W (F.rep V) (h' (F.rep_mem V))).1
  have hWU :
      ∀ j ∉ F.commonRays (F.rep W).cone (F.rep U).cone,
        IsUnit (F.interPoint W j) :=
    (F.inter_piece_data W (F.rep U) (h' (h (F.rep_mem U)))).1
  apply IsLocalization.algHom_ext (Submonoid.powers (F.interElement U))
  apply MvPolynomial.algHom_ext
  intro i
  change F.restrictionAlgHom (h.trans h') (F.interPoint U i) =
    F.restrictionAlgHom h' (F.restrictionAlgHom h (F.interPoint U i))
  rw [F.restrictionAlgHom_interPoint (h.trans h') i,
    F.restrictionAlgHom_interPoint h i]
  have hmap := F.map_transitionPoint (F.restrictionAlgHom h').toRingHom
    (F.rep V).cone (F.rep U).cone (F.interPoint V) hVU i
  change F.restrictionAlgHom h'
      (F.transitionPoint (F.rep V).cone (F.rep U).cone (F.interPoint V) i) = _ at hmap
  rw [hmap]
  have hpoint :
      (fun j => F.restrictionAlgHom h' (F.interPoint V j)) =
        F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W) := by
    funext j
    exact F.restrictionAlgHom_interPoint h' j
  change F.transitionPoint (F.rep W).cone (F.rep U).cone (F.interPoint W) i =
    F.transitionPoint (F.rep V).cone (F.rep U).cone
      (fun j => F.restrictionAlgHom h' (F.interPoint V j)) i
  rw [hpoint]
  have ht :
      F.transitionPoint (F.rep V).cone (F.rep U).cone
          (F.transitionPoint (F.rep W).cone (F.rep V).cone (F.interPoint W)) =
        F.transitionPoint (F.rep W).cone (F.rep U).cone (F.interPoint W) :=
    F.transitionPoint_trans (F.rep W).cone (F.rep V).cone (F.rep U).cone
      (F.interPoint W) (fun j hj => hj.elim (hWV j) (hWU j))
  exact (congrFun ht i).symm

/-- An intersection containing a piece that inverts the equation misses the divisor. -/
def MissesDivisor (V : NonemptySet F.Piece) : Prop :=
  ∃ a ∈ V.val, a.dir = none

/-- The divisor equation is a unit on an intersection that misses the divisor. -/
theorem isUnit_t_of_missesDivisor (V : NonemptySet F.Piece) (hV : F.MissesDivisor V) :
    IsUnit (F.chartData V).t := by
  rcases hV with ⟨a, ha, hdir⟩
  obtain ⟨hx, hu⟩ := F.inter_piece_data V a ha
  have hm : IsUnit
      (aeval (F.transitionPoint (F.rep V).cone a.cone (F.interPoint V))
          (∏ j ∈ a.Jᶜ, (X j : MvPolynomial σ R)) *
        aeval (F.transitionPoint (F.rep V).cone a.cone (F.interPoint V))
          (F.equation a.cone)) := by
    simpa only [Piece.element, hdir, coverElement, map_mul] using hu
  have he : IsUnit
      (aeval (F.transitionPoint (F.rep V).cone a.cone (F.interPoint V))
        (F.equation a.cone)) :=
    (IsUnit.mul_iff.mp hm).2
  rw [F.aeval_transitionPoint_equation (F.rep V).cone a.cone (F.interPoint V) hx] at he
  have hs : IsUnit (aeval (F.interPoint V) (F.equation (F.rep V).cone)) :=
    (IsUnit.mul_iff.mp he).2
  change IsUnit (algebraMap (MvPolynomial σ R)
    (Localization.Away (F.interElement V)) (F.equation (F.rep V).cone))
  rw [← F.aeval_interPoint V]
  exact hs

variable (K : Type u) [Field K] [Algebra R K] [Module.Flat R K]

/-- An `R`-linear map into a `K`-module, as a semilinear map over `algebraMap R K`. -/
def toSemilinear {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module K N] [IsScalarTower R K N] (g : M →ₗ[R] N) : M →ₛₗ[algebraMap R K] N where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := (g.map_smul r x).trans (IsScalarTower.algebraMap_smul K r (g x)).symm

/-- The toric adapted cover from refinements of the cone charts. Each intersection uses
its chart data for forms, pole bounds, logarithmic forms, and residue. -/
def toricAdaptedCover : AdaptedCover.{u, u, u} R K F.Piece where
  Int V q := (F.chartData V).IntForms q
  pole V q s := (pole R (F.chartData V).P (F.chartData V).A (F.chartData V).y
    (F.chartData V).t q s).restrictScalars R
  Gen V q := EK R K (F.chartData V).P (F.chartData V).A (F.chartData V).y q
  genAddCommGroup _ _ := inferInstance
  genModule _ _ := inferInstance
  toGen V q := toSemilinear K (toK R K (F.chartData V).P (F.chartData V).A (F.chartData V).y q)
  d V q := (F.chartData V).dK K q
  log V q := (F.chartData V).LK K q
  Div V q := (F.chartData V).DivForms q
  DivK V q := H R K (F.chartData V).P (F.chartData V).y (F.chartData V).t q
  divKAddCommGroup _ _ := inferInstance
  divKModule _ _ := inferInstance
  divToK V q := toSemilinear K (divToK R K (F.chartData V).P (F.chartData V).y
    (F.chartData V).t q)
  dDiv V q := (F.chartData V).dDiv q
  dDivK V q := (F.chartData V).dDivK K q
  res V q := (F.chartData V).resK K q
  restrictInt h q := (F.restriction h).intMap q
  restrictGen h q := (F.restriction h).genMap K q
  restrictDiv h q := (F.restriction h).divMap q
  restrictDivK h q := (F.restriction h).divKMap K q
  missesDivisor V := F.MissesDivisor V

/-- The toric cover satisfies the compatibilities of an adapted cover. -/
theorem toricAdaptedCover_isAdapted (hK : Function.Injective (algebraMap R K)) :
    (F.toricAdaptedCover K).IsAdapted where
  restrictGen_comp h h' q :=
    LogChartHom.genMap_comp K _ _ _ (F.restriction_comp h h') q
  restrictDiv_comp h h' q :=
    LogChartHom.divMap_comp _ _ _ (F.restriction_comp h h') q
  restrictDivK_comp h h' q :=
    LogChartHom.divKMap_comp K _ _ _ (F.restriction_comp h h') q
  toGen_restrict h q x := ((F.restriction h).genMap_toK K q x).symm
  restrict_pole h q s x hx := (F.restriction h).intMap_mem_pole q s x hx
  d_restrict h q x := (F.restriction h).dK_genMap K q x
  d_d V q x := (F.chartData V).dK_dK K q x
  restrict_log h q x hx := (F.restriction h).genMap_mem_LK K q x hx
  d_log V q x hx := (F.chartData V).dK_mem_LK K q x hx
  res_restrict h q x := (F.restriction h).resK_genMap K q x
  res_d V q x := (F.chartData V).resK_dK K q x
  res_d_zero V x := (F.chartData V).resK_dK_zero K x
  divToK_injective V q := (F.chartData V).divToK_injective K hK q
  divToK_restrict h q x := ((F.restriction h).divKMap_divToK K q x).symm
  divToK_d V q x := (F.chartData V).divToK_dDiv K q x
  dDivK_restrict h q x := (F.restriction h).dDivK_divKMap K q x
  log_of_missesDivisor V hV q x :=
    (F.chartData V).mem_LK_of_isUnit K (F.isUnit_t_of_missesDivisor V hV) q x
  res_of_missesDivisor V hV q _ :=
    @Subsingleton.elim _
      ((F.chartData V).subsingleton_H_of_isUnit K (F.isUnit_t_of_missesDivisor V hV) q) _ _

/-- Every intersection carries a logarithmic chart model, with identity
identifications: the cover is built from the chart data. -/
def toricLogChartModel (V : NonemptySet F.Piece) : LogChartModel (F.toricAdaptedCover K) V :=
  LogChartModel.ofData (F.chartData V) (fun _ => LinearEquiv.refl R _)
    (fun _ => LinearEquiv.refl K _) (fun _ => LinearEquiv.refl R _)
    (fun _ => LinearEquiv.refl K _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)

-- The statement only uses the interface, so the cover's fields need not unfold.
attribute [local irreducible] toricAdaptedCover in
/-- The common integral residue theorem, `thm:common-residue`, for the toric divisor
with its torus-invariant boundary on the smooth toric scheme of the fan. -/
theorem toric_commonResidue [IsFractionRing R K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : R))
    (n m : ℕ) (hm : 1 ≤ m)
    (omega : Cochains (fun V => (F.toricAdaptedCover K).Int V (n + 1)) 0)
    (homega : ∀ I, omega I ∈ (F.toricAdaptedCover K).pole I.val (n + 1) m)
    (hdelta : (F.toricAdaptedCover K).genDelta 0 (n + 1)
      (fun I => (F.toricAdaptedCover K).toGen I.val (n + 1) (omega I)) = 0)
    (hd : ∀ I, (F.toricAdaptedCover K).d I.val (n + 1)
      ((F.toricAdaptedCover K).toGen I.val (n + 1) (omega I)) = 0) :
    ∃ rho : (F.toricAdaptedCover K).GenTotal 0 (n + 1),
    ∃ tau : (F.toricAdaptedCover K).GenTotal 0 n,
      (F.toricAdaptedCover K).TotalLogarithmic 0 (n + 1) rho ∧
      (F.toricAdaptedCover K).genDifferential 0 (n + 1) rho = 0 ∧
      rho = (F.toricAdaptedCover K).genHead 0 (n + 1)
          (fun I => (F.toricAdaptedCover K).toGen I.val (n + 1) (omega I)) -
        (F.toricAdaptedCover K).genDifferential 0 n tau ∧
      (∃ z : (F.toricAdaptedCover K).DivTotal 0 n,
        (F.toricAdaptedCover K).divTotalToK 0 n z =
          (p : K) ^ poleExponent p (n + 1) m • (F.toricAdaptedCover K).signedResidue 0 n rho ∧
        (F.toricAdaptedCover K).divDifferential 0 n z = 0) ∧
      (∀ w : F.Piece, (F.toricAdaptedCover K).missesDivisor (Index.singleton w).val →
        (F.toricAdaptedCover K).genFirst 0 n tau (Index.singleton w) = 0 ∧
        rho.1 (Index.singleton w) =
          (F.toricAdaptedCover K).toGen (Index.singleton w).val (n + 1)
            (omega (Index.singleton w))) :=
  (F.toricAdaptedCover K).commonResidue_of_logChartModels
    (F.toricAdaptedCover_isAdapted K (IsFractionRing.injective R K))
    (fun V _ => ⟨F.toricLogChartModel K V⟩) p hunit n m hm omega homega hdelta hd

end SmoothFan

end Projective.ToricChart

