import PoleReduction.DifferentialForms.AffineSheafCohomology

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

namespace PaperSheaves.AffineAcyclic

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) (M : X.Modules)

def openRestriction :
    (moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι) ≅
      U.sheafRestrict.obj ((moduleSheafToAbelian X).obj M) :=
  moduleSheafOpenRestrictIso U M

theorem openRestriction_app (V : U.toScheme.Opens) :
    (openRestriction U M).hom.hom.app (op V) = 𝟙 _ := rfl

variable
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})]

def spectrumTransport (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r ≃+
      Sheaf.H.{w} ((moduleSheafToAbelian (Spec Γ(X, U))).obj
        (M.restrict hU.fromSpec)) r :=
  affineOpenSpectrumCohomologyEquiv U hU M r

theorem spectrumTransport_apply (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    spectrumTransport U hU M r x =
      Sheaf.H.map (affineOpenSpectrumSheafIso U hU M).inv r
        (sheafHCohomologyIso (Scheme.forgetToTop.mapIso hU.isoSpec)
          ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r x) := rfl

theorem spectrumTransport_leftInverse (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    (spectrumTransport U hU M r).symm (spectrumTransport U hU M r x) = x :=
  (spectrumTransport U hU M r).symm_apply_apply x

theorem tildeTransport_fromTilde (hM : M.IsQuasicoherent) (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    Sheaf.H.map ((moduleSheafToAbelian (Spec Γ(X, U))).map
      (M.restrict hU.fromSpec).fromTildeΓ) r
        (affineOpenTildeCohomologyEquiv U hU M hM r x) =
      spectrumTransport U hU M r x := by
  let : M.IsQuasicoherent := hM
  change affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r
    ((affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r).symm
      (spectrumTransport U hU M r x)) = _
  exact (affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r).apply_symm_apply _

omit [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})] in
theorem openCohomologyTransport_apply (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    moduleSheafOpenRestrictCohomologyEquiv U M r x =
      Sheaf.H.map (moduleSheafOpenRestrictIso U M).hom r x := by
  exact (Sheaf.H.map_id_apply x).symm

end PaperSheaves.AffineAcyclic

namespace PaperSheaves.AffineVanishing
open Projective.GeometricCohomology.AffineCech
variable (A : CommRingCat.{u}) (V : Type u) [AddCommGroup V] [Module A V]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec A)) AddCommGrpCat.{u})]

example (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} ((moduleSheafToAbelian (Spec A)).obj
      (tilde (ModuleCat.of A V))) r) :=
  affine_tilde_acyclic A V r hr

example {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) (hM : M.IsQuasicoherent)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})]
    (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w}
      ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :=
  affine_open_quasicoherent_acyclic X U hU M hM r hr
end PaperSheaves.AffineVanishing

namespace PaperSheaves.AffineCechComparison
open Projective.GeometricCohomology.AffineCech CategoryTheory.Limits PrimeSpectrum
variable {A : CommRingCat.{u}} (V : ModuleCat.{u} A) {n : Nat} (f : Fin n → A)

example : (((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up Nat)).obj (principalCech V f)) ≅
    (cechComplexFunctor (fun i => basicOpen (f i))).obj
      ((moduleSheafToAbelian (Spec A)).obj (tilde V)).obj :=
  principalCechForgetIso V f

example {W W' : (Spec A).Opens} (i : W ⟶ W') :
    (principalAbPresheaf V).map i.op =
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        ((principalPresheaf V).map i.op) := rfl

example (q : Nat) (t : Fin (q + 1) → Fin n) :
    (principalCechForgetIso V f).hom.f q ≫ Pi.π _ t =
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        (principalCechTupleProjection V f q t) :=
  principalCechForgetDegreeIso_projection V f q t

example (q : Nat) (k : Fin (q + 2)) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map (principalCechCoface V f q k) ≫
      (principalCechForgetIso V f).hom.f (q + 1) =
    (principalCechForgetIso V f).hom.f q ≫ principalAbCechCoface V f q k :=
  principalCechForgetDegreeIso_coface V f q k

example (q : Nat) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map ((principalCech V f).d q (q + 1)) ≫
      (principalCechForgetIso V f).hom.f (q + 1) =
    (principalCechForgetIso V f).hom.f q ≫
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).d q (q + 1) :=
  principalCechForgetDegreeIso_d V f q

example (q : Nat) :
    ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).d q (q + 1) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • principalAbCechCoface V f q k :=
  principalAbCech_d V f q

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
      (principalCechAugmentation V g f hle) ≫ (principalCechForgetIso V f).hom.f 0 =
    principalAbCechAugmentation V g f hle :=
  principalCechForgetIso_augmentation V g f hle

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalAugmentedCech V g f hle)) ≅
    principalAbAugmentedCech V g f hle :=
  principalAugmentedCechForgetIso V g f hle

example (g : A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g)
    (hcover : iSup (fun i => basicOpen (f i)) = basicOpen g) (q : Nat) :
    (principalAbAugmentedCech V g f hle).ExactAt q :=
  principalAbAugmentedCech_exact_on_basicOpen V g f hle hcover q

example : BasisCechExact (Set.range (fun a : A => basicOpen a))
    ((moduleSheafToAbelian (Spec A)).obj (tilde V)) :=
  tilde_basisCechExact V

example (g : A) (hg : IsNilpotent g) (q : Nat) :
    (principalAbAugmentedCech V g (Fin.elim0 : Fin 0 → A)
      (fun i => i.elim0)).ExactAt q :=
  principalAbAugmentedCech_exact_on_basicOpen V g Fin.elim0 (fun i => i.elim0)
    (by simp [(basicOpen_eq_bot_iff g).mpr hg]) q

example (V₀ : ModuleCat.{u} (CommRingCat.of PUnit)) (q : Nat) :
    (principalAbAugmentedCech V₀ 1 (Fin.elim0 : Fin 0 → PUnit)
      (fun i => i.elim0)).ExactAt q :=
  principalAbAugmentedCech_exact_on_basicOpen V₀ 1 Fin.elim0 (fun i => i.elim0)
    (by exact Subsingleton.elim _ _) q

example (g : A)
    [inst : HasExt.{w} (Sheaf (Opens.grothendieckTopology (basicOpen g)) AddCommGrpCat.{u})]
    (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} (J := Opens.grothendieckTopology (basicOpen g))
      (((basicOpen g).sheafRestrict (C := AddCommGrpCat.{u})
        (X := TopCat.of (Spec A))).obj
      ((moduleSheafToAbelian (Spec A)).obj (tilde V))) r) :=
  @basisCech_restrict_acyclic (TopCat.of (Spec A))
    (Set.range (fun a : A => basicOpen a)) isBasis_basic_opens
    ⟨1, basicOpen_one⟩ (by rintro W ⟨a, rfl⟩; exact isCompact_basicOpen a)
    (by rintro W ⟨a, rfl⟩ W' ⟨b, rfl⟩; exact ⟨a * b, basicOpen_mul a b⟩)
    ((moduleSheafToAbelian (Spec A)).obj (tilde V)) (tilde_basisCechExact V)
    (basicOpen g) ⟨g, rfl⟩ inst r hr

end PaperSheaves.AffineCechComparison

namespace PaperSheaves.AffineOriginalTargets
example (A : CommRingCat.{u}) (V : Type u) [AddCommGroup V] [Module A V]
    (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H ((moduleSheafToAbelian (Spec A)).obj
      (tilde (ModuleCat.of A V))) r) :=
  affine_tilde_acyclic A V r hr

example (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) (hM : M.IsQuasicoherent) (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :=
  affine_open_quasicoherent_acyclic X U hU M hM r hr
example (A : CommRingCat.{u}) (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H ((moduleSheafToAbelian (Spec A)).obj
      (tilde (ModuleCat.of A PUnit.{u + 1}))) r) :=
  affine_tilde_acyclic A PUnit.{u + 1} r hr
end PaperSheaves.AffineOriginalTargets
