import Mathlib.Algebra.Module.Submodule.Range

/-! A closed integral lift is obtained by subtracting a descended ambient primitive. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
namespace Projective.CommonResidue

theorem exists_closed_lift_of_ambient_descent {R : Type*} [CommRing R]
    {M M' L L' G G' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
    (i : M →ₗ[R] L) (i' : M' →ₗ[R] L')
    (dm : M →ₗ[R] M') (dl : L →ₗ[R] L')
    (b : L →ₗ[R] G) (b' : L' →ₗ[R] G') (dg : G →ₗ[R] G')
    (ambient : Submodule R G)
    (hcomm : ∀ x, dl (i x) = i' (dm x))
    (hb : ∀ x, dg (b x) = b' (dl x))
    (ha : ∀ x, b (i x) ∈ ambient)
    (hdesc : ∀ x : M', b' (i' x) ∈ LinearMap.range (dg.domRestrict ambient) ->
      x ∈ LinearMap.range dm)
    (l : L) (rho : G) (hrho : dg rho = 0)
    (hres : b l - rho ∈ ambient)
    (hexact : dl l ∈ LinearMap.range i') :
    ∃ lambda : L, dl lambda = 0 ∧ b lambda - rho ∈ ambient := by
  obtain ⟨x, hx⟩ := hexact
  have hxdesc : b' (i' x) ∈ LinearMap.range (dg.domRestrict ambient) := by
    refine ⟨⟨b l - rho, hres⟩, ?_⟩
    change dg (b l - rho) = b' (i' x)
    rw [map_sub, hrho, sub_zero, hb, hx]
  obtain ⟨y, hy⟩ := hdesc x hxdesc
  refine ⟨l - i y, ?_, ?_⟩
  · rw [map_sub, hcomm, hy, hx, sub_self]
  · have hsub := ambient.sub_mem hres (ha y)
    simpa only [map_sub, sub_right_comm] using hsub

end Projective.CommonResidue
