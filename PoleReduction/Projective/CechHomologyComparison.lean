import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Homology comparison from representatives of cycles and boundaries. -/

noncomputable section
open CategoryTheory

namespace Projective.Hypersurface.AmbientCechHodge

universe u
variable {R : Type u} [CommRing R]
  {S T : ShortComplex (ModuleCat R)}

def shortComplexCycleMap (f : S ⟶ T) : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
  (f.τ₂.hom.comp (LinearMap.ker S.g.hom).subtype).codRestrict _ (fun x => by
    change T.g (f.τ₂ x.val) = 0
    have h := ModuleCat.hom_ext_iff.mp f.comm₂₃
    have he := LinearMap.congr_fun h x.val
    change T.g (f.τ₂ x.val) = f.τ₃ (S.g x.val) at he
    rw [he, x.property, map_zero])

def shortComplexHomologyQuotientMap (f : S ⟶ T) :
    (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) →ₗ[R]
      (LinearMap.ker T.g.hom ⧸ T.moduleCatToCycles.range) :=
  S.moduleCatToCycles.range.mapQ T.moduleCatToCycles.range (shortComplexCycleMap f) (by
    rintro x ⟨y, rfl⟩
    refine ⟨f.τ₁ y, Subtype.ext ?_⟩
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp f.comm₁₂) y)

def shortComplexHomologyEquiv_of_cycle_representatives (f : S ⟶ T)
    (hinj : ∀ x : S.X₂, S.g x = 0 →
      f.τ₂ x ∈ LinearMap.range T.f.hom → x ∈ LinearMap.range S.f.hom)
    (hsurj : ∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂,
      S.g x = 0 ∧ f.τ₂ x - y ∈ LinearMap.range T.f.hom) :
    S.homology ≃ₗ[R] T.homology := by
  have hi : Function.Injective (shortComplexHomologyQuotientMap f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H x =>
        intro hx
        change Submodule.Quotient.mk (shortComplexCycleMap f x) = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
        obtain ⟨y, hy⟩ := hx
        obtain ⟨w, hw⟩ := hinj x.val x.property ⟨y, congrArg Subtype.val hy⟩
        exact ⟨w, Subtype.ext hw⟩
  have hs : Function.Surjective (shortComplexHomologyQuotientMap f) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
        obtain ⟨x, hx, w, hw⟩ := hsurj y.val y.property
        refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
        change Submodule.Quotient.mk (shortComplexCycleMap f ⟨x, hx⟩) = Submodule.Quotient.mk y
        apply (Submodule.Quotient.eq _).mpr
        exact ⟨w, Subtype.ext hw⟩
  exact S.moduleCatHomologyIso.toLinearEquiv.trans
    ((LinearEquiv.ofBijective (shortComplexHomologyQuotientMap f) ⟨hi, hs⟩).trans
      T.moduleCatHomologyIso.toLinearEquiv.symm)

end Projective.Hypersurface.AmbientCechHodge
