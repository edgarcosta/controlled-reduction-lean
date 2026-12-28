import PoleReduction.DifferentialForms.AffineCech.BasisCriterion

open CategoryTheory TopologicalSpace Opposite
open Projective.GeometricCohomology.AffineCech

universe u w

variable {T : TopCat.{u}} (B : Set (Opens T)) (hB : Opens.IsBasis B)
  (htop : ⊤ ∈ B)
  (hcompact : ∀ W ∈ B, IsCompact (W : Set T))
  (hinf : ∀ W ∈ B, ∀ V ∈ B, W ⊓ V ∈ B)
  (F : TopCat.Sheaf AddCommGrpCat.{u} T)

example : BasisCechExact B F ↔
    ∀ W ∈ B, ∀ (n : ℕ) (U : Fin n → Opens T),
      (∀ i, U i ∈ B) → (∀ i, U i ≤ W) → iSup U = W →
      ∀ q : ℕ, ((cechComplexFunctor U).obj F.obj).ExactAt (q + 1) := Iff.rfl

example (I : TopCat.Sheaf AddCommGrpCat.{u} T) [Injective I]
    (W : Opens T) (n : ℕ) (U : Fin n → Opens T)
    (hle : ∀ i, U i ≤ W) (hcover : iSup U = W) (q : ℕ) :
    ((cechComplexFunctor U).obj I.obj).ExactAt (q + 1) :=
  injective_finiteCech_exact I W n U hle hcover q

example (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} T))
    (hS : S.ShortExact) (hF : BasisCechExact B S.X₁)
    (W : Opens T) (hW : W ∈ B) :
    Function.Surjective (S.g.hom.app (op W)) :=
  basisCech_section_surjective B hB hcompact hinf S hS hF W hW

example (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} T))
    (hS : S.ShortExact) (hF : BasisCechExact B S.X₁)
    (hG : BasisCechExact B S.X₂) : BasisCechExact B S.X₃ :=
  basisCech_cokernel B hB hcompact hinf S hS hF hG

example [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    (hF : BasisCechExact B F) (r : ℕ) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} F r) :=
  basisCech_acyclic B hB htop hcompact hinf F hF r hr

example (hF : BasisCechExact B F) (W : Opens T) (hW : W ∈ B)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u})]
    (r : ℕ) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w} (W.sheafRestrict.obj F) r) :=
  @basisCech_restrict_acyclic T B hB htop hcompact hinf F hF W hW
    (inferInstance : HasExt.{w} (Sheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u})) r hr
