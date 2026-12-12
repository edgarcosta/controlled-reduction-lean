import PoleReduction.DifferentialForms.SheafCech.AcyclicOn

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn U K ↔ ∀ (q a : Nat) (J : Projective.FiniteOrderedCech.Index I a)
      (n : Nat), 0 < n → Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
        (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n) := Iff.rfl

example (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K)
    (q a : Nat) (J : Projective.FiniteOrderedCech.Index I a) (n : Nat) (hn : 0 < n) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n) := h q a J n hn

example (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn U K ↔ ∀ (q a : Nat) (J : Projective.FiniteOrderedCech.Index I a)
      (n : Nat), 0 < n → Subsingleton (Sheaf.H.{0}
        ((rSheafToAbelian R (TopCat.of (inter U J))).obj
          (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q))) n) :=
  acyclicOn_iff_ext U K

example {X : Scheme.{0}} (pX : X ⟶ Spec (CommRingCat.of R))
    (U : FinOpenCover (TopCat.of X) I) (K : RSheafComplex R (TopCat.of X))
    (M : Nat → X.Modules) (hK : ∀ q, K.X q = (baseLinear pX).obj (M q))
    (hM : ∀ q, (M q).IsQuasicoherent)
    (hU : ∀ (a : Nat) (J : Projective.FiniteOrderedCech.Index I a),
      IsAffineOpen (inter U J)) : AcyclicOn U K :=
  acyclicOn_of_affine_quasicoherent pX U K M hK hM hU

namespace CechAcyclicOnEndpoint

theorem restrict_forget (V : Opens T) (M : RSheaf R T) :
    (rSheafToAbelian R (TopCat.of V)).obj
        ((V.sheafRestrict (C := ModuleCat R)).obj M) =
      V.sheafRestrict.obj ((rSheafToAbelian R T).obj M) := rfl

theorem baseLinear_forget {X : Scheme.{0}} (pX : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules) :
    (rSheafToAbelian R (TopCat.of X)).obj ((baseLinear pX).obj M) =
      (moduleSheafToAbelian X).obj M := rfl

theorem intrinsic_Ext_vanishing_iff (V : Opens T) (M : RSheaf R T) (n : Nat) :
    Subsingleton (SheafH (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj M) n) ↔
    Subsingleton (Sheaf.H.{0} ((rSheafToAbelian R (TopCat.of V)).obj
      ((V.sheafRestrict (C := ModuleCat R)).obj M)) n) := by
  let e := godementSheafHComparison (R := R) (T := TopCat.of V)
    ((V.sheafRestrict (C := ModuleCat R)).obj M) n
  exact ⟨fun h => by let := h; exact e.symm.injective.subsingleton,
    fun h => by let := h; exact e.injective.subsingleton⟩

theorem intrinsic_affine_vanishing {X : Scheme.{0}}
    (pX : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens) (hV : IsAffineOpen V)
    (M : X.Modules) (hM : M.IsQuasicoherent) (n : Nat) (hn : 0 < n) :
    Subsingleton (SheafH (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pX).obj M)) n) := by
  apply (intrinsic_Ext_vanishing_iff V ((baseLinear pX).obj M) n).2
  change Subsingleton (Sheaf.H.{0}
    (V.sheafRestrict.obj ((moduleSheafToAbelian X).obj M)) n)
  let e : Sheaf.H.{0} (V.sheafRestrict.obj ((moduleSheafToAbelian X).obj M)) n ≃+
      Sheaf.H.{0} ((moduleSheafToAbelian V.toScheme).obj (M.restrict V.ι)) n :=
    sheafHCongr (moduleSheafOpenRestrictIso V M).symm n
  have h := affine_open_quasicoherent_acyclic.{0,0} X V hV M hM n hn
  exact ⟨fun x y => e.injective (h.allEq _ _)⟩

theorem all_intersections_intrinsic {X : Scheme.{0}}
    (pX : X ⟶ Spec (CommRingCat.of R)) (U : FinOpenCover (TopCat.of X) I)
    (K : RSheafComplex R (TopCat.of X)) (M : Nat → X.Modules)
    (hK : ∀ q, K.X q = (baseLinear pX).obj (M q))
    (hM : ∀ q, (M q).IsQuasicoherent)
    (hU : ∀ (a : Nat) (J : Projective.FiniteOrderedCech.Index I a),
      IsAffineOpen (inter U J)) (q a : Nat)
    (J : Projective.FiniteOrderedCech.Index I a) (n : Nat) (hn : 0 < n) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n) :=
  acyclicOn_of_affine_quasicoherent pX U K M hK hM hU q a J n hn

example (U : FinOpenCover T I) (K : RSheafComplex R T) (q a : Nat)
    (J : Projective.FiniteOrderedCech.Index I a) (n : Nat) (c : R)
    (x : SheafH (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n) :
    godementSheafHComparison (R := R) (T := TopCat.of (inter U J)) _ n (c • x) =
      Sheaf.H.map ((rSheafToAbelian R (TopCat.of (inter U J))).map
        (rSheafScalar c _)) n
        (godementSheafHComparison (R := R) (T := TopCat.of (inter U J)) _ n x) :=
  godementSheafHComparison_smul _ c n x

example (U : FinOpenCover T I) (K L : RSheafComplex R T) (e : K ≅ L) :
    AcyclicOn U K ↔ AcyclicOn U L := by
  rw [acyclicOn_iff_ext, acyclicOn_iff_ext]
  have transport (K L : RSheafComplex R T) (e : K ≅ L)
      (h : ∀ (q a : Nat) (J : Projective.FiniteOrderedCech.Index I a) (n : Nat),
        0 < n → Subsingleton (Sheaf.H.{0}
          ((rSheafToAbelian R (TopCat.of (inter U J))).obj
            (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q))) n))
      (q a : Nat) (J : Projective.FiniteOrderedCech.Index I a) (n : Nat) (hn : 0 < n) :
      Subsingleton (Sheaf.H.{0} ((rSheafToAbelian R (TopCat.of (inter U J))).obj
        (((inter U J).sheafRestrict (C := ModuleCat R)).obj (L.X q))) n) := by
    have hq := h q a J n hn
    let eq := (HomologicalComplex.eval _ _ q).mapIso e
    let er := ((inter U J).sheafRestrict (C := ModuleCat R)).mapIso eq
    let eh : Sheaf.H.{0} ((rSheafToAbelian R (TopCat.of (inter U J))).obj
          (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q))) n ≃+
        Sheaf.H.{0} ((rSheafToAbelian R (TopCat.of (inter U J))).obj
          (((inter U J).sheafRestrict (C := ModuleCat R)).obj (L.X q))) n :=
      sheafHCongr ((rSheafToAbelian R (TopCat.of (inter U J))).mapIso er) n
    exact ⟨fun x y => eh.symm.injective (hq.allEq _ _)⟩
  exact ⟨fun h => transport K L e h, fun h => transport L K e.symm h⟩

example {S : TopCat.{0}} (e : T ≅ S) (M : RSheaf R T) (n : Nat) :
    Subsingleton (SheafH M n) ↔ Subsingleton (SheafH (R := R) (T := S)
      ((TopCat.Sheaf.pushforward (ModuleCat R) e.hom).obj M) n) := by
  let h := (godementSheafHComparison M n).trans
    ((sheafHCohomologyIso.{0,0} e ((rSheafToAbelian R T).obj M) n).trans
      (godementSheafHComparison (R := R) (T := S)
        ((TopCat.Sheaf.pushforward (ModuleCat R) e.hom).obj M) n).symm)
  exact ⟨fun hx => by let := hx; exact h.symm.injective.subsingleton,
    fun hx => by let := hx; exact h.injective.subsingleton⟩

example (V : Opens T) {M N : RSheaf R T} (e : M ≅ N) (n : Nat)
    (x : SheafH (R := R) (T := TopCat.of V)
      ((V.sheafRestrict (C := ModuleCat R)).obj M) n) :
    godementSheafHComparison (R := R) (T := TopCat.of V) _ n
      (HomologicalComplex.homologyMap ((RGammaFunctor R (TopCat.of V)).map
        ((CochainComplex.single₀ _).map
          ((V.sheafRestrict (C := ModuleCat R)).map e.hom))) n x) =
    Sheaf.H.map ((rSheafToAbelian R (TopCat.of V)).map
      ((V.sheafRestrict (C := ModuleCat R)).map e.hom)) n
      (godementSheafHComparison (R := R) (T := TopCat.of V) _ n x) :=
  godementSheafHComparison_naturality _ n x

theorem empty_space_cohomology [IsEmpty T] (M : RSheaf R T) (n : Nat) :
    Subsingleton (SheafH M n) := by
  have hz : IsZero (((sectionResolutionFunctor R T).obj M).X n) := by
    change IsZero (sections ((Godement.resolution M).X n) ⊤)
    have ht : (⊤ : Opens T) = ⊥ := by ext x; exact isEmptyElim x
    rw [ht]
    exact sections_bottom_isZero _
  have he : ((sectionResolutionFunctor R T).obj M).ExactAt n :=
    ShortComplex.exact_of_isZero_X₂ _ hz
  exact ModuleCat.subsingleton_of_isZero (IsZero.of_iso
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 he)
    (HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso M) n))

example (U : FinOpenCover T I) (K : RSheafComplex R T) (q a : Nat)
    (J : Projective.FiniteOrderedCech.Index I a) (hJ : inter U J = ⊥) (n : Nat) :
    Subsingleton (SheafH (R := R) (T := TopCat.of (inter U J))
      (((inter U J).sheafRestrict (C := ModuleCat R)).obj (K.X q)) n) := by
  have : IsEmpty (inter U J) := ⟨fun x => by simpa [hJ] using x.property⟩
  exact empty_space_cohomology _ n

example [IsEmpty T] (K : RSheafComplex R T) :
    ∃ U : FinOpenCover T Empty, AcyclicOn U K := by
  let U : FinOpenCover T Empty :=
    { opens := fun i => nomatch i
      covers := by ext x; exact isEmptyElim x }
  refine ⟨U, ?_⟩
  intro q a J n hn
  exact empty_space_cohomology _ n

example [IsEmpty T] (U : FinOpenCover T I) (K : RSheafComplex R T) :
    AcyclicOn U K := by
  intro q a J n hn
  exact empty_space_cohomology _ n

end CechAcyclicOnEndpoint
