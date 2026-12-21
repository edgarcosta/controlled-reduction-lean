import PoleReduction.Projective.StandardComplementRestrictionForms
import PoleReduction.Projective.IntegralStandardCechComplex
import PoleReduction.DifferentialForms.FiniteOrderedCech.CoefficientChange

/-!
# Global complement coefficients on the original intersection forms

The actual global complement ring acts on every intersection through its
already constructed restriction map. All cofaces preserve this action.
The resulting Cech differential has the same underlying function as the
original coefficient-linear differential, including every face sign.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
attribute [local instance] integralStandardCechIntersectionFormsModule
  integralStandardCechIntersectionFormsGroups integralStandardCechIntersectionFormsModules

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
local notation "C" => ComplementRing R n f

/-- The actual global complement ring acts through the original global restriction. -/
local instance standardComplementIntersectionGlobalAlgebra (I : StandardIntersectionIndex n) :
    Algebra C (StandardComplementIntersectionRing R n f hf I) :=
  (complementGlobalToStandardIntersection R n f hf I).toAlgebra

/-- Global and original coefficient actions agree on every intersection. -/
local instance standardComplementIntersectionGlobalTower (I : StandardIntersectionIndex n) :
    @IsScalarTower R C (StandardComplementIntersectionRing R n f hf I)
      (complementAlgebra R n f).toSMul
      (standardComplementIntersectionGlobalAlgebra R n f hf I).toSMul _ :=
  IsScalarTower.of_algebraMap_eq (fun r =>
    ((complementGlobalToStandardIntersection R n f hf I).commutes r).symm)

local instance (priority := 2500) standardComplementGlobalFormsModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module C (Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
  formsScalarModule R (StandardComplementIntersectionRing R n f hf I) C q

local instance standardComplementGlobalFormsModules (q : Nat) :
    (I : StandardIntersectionIndex n) →
      Module C (Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
  fun I => standardComplementGlobalFormsModule R n f hf I q

local instance (priority := 3000) standardComplementGlobalCechFormsModule (a q : Nat) :
    Module C (IntegralStandardCechForms R n f hf a q) :=
  Pi.module _ _ C

/-- The original form restriction is linear over the actual global complement ring. -/
def standardComplementRestrictionGlobal (hd : 0 < d) (q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    Forms R (StandardComplementIntersectionRing R n f hf I) q →ₗ[C]
      Forms R (StandardComplementIntersectionRing R n f hf J) q where
  toFun := formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q
  map_add' := (formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q).map_add
  map_smul' c w := by
    change formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q
      (complementGlobalToStandardIntersection R n f hf I c • w) =
        complementGlobalToStandardIntersection R n f hf J c • _
    rw [formMapOfHom_smul]
    exact congrArg (fun z : StandardComplementIntersectionRing R n f hf J => z • _)
      (AlgHom.congr_fun
        (complementGlobalToStandardIntersection_natural R n f hf hd hIJ) c)

/-- The same alternating differential with its full global-complement scalar action. -/
def standardComplementGlobalCechDelta (hd : 0 < d) (a q : Nat) :
    IntegralStandardCechForms R n f hf a q →ₗ[C]
      IntegralStandardCechForms R n f hf (a + 1) q :=
  FiniteOrderedCech.delta C
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun hIJ => standardComplementRestrictionGlobal R n f hf hd q hIJ) a

/-- Changing the coefficient action does not change any alternating restriction or sign. -/
theorem standardComplementGlobalCechDelta_eq (hd : 0 < d) (a q : Nat)
    (x : IntegralStandardCechForms R n f hf a q) :
    standardComplementGlobalCechDelta R n f hf hd a q x =
      integralStandardCechDelta R n f hf a q x := by
  exact (FiniteOrderedCech.coefficientChange_delta R C
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun hIJ => integralStandardCechRestriction R n f hf q hIJ)
    (fun hIJ => standardComplementRestrictionGlobal R n f hf hd q hIJ)
    (fun I => AddMonoidHom.id (Forms R (StandardComplementIntersectionRing R n f hf I) q))
    (fun _ _ => rfl) a x).symm

/-- The intersection of all standard projective charts is nonempty as a chart index. -/
def standardFullIntersectionIndex : StandardIntersectionIndex n :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

/-- Every actual intersection form has one common target on the full intersection. -/
def standardComplementGlobalEmbedding (hd : 0 < d) (q : Nat)
    (I : StandardIntersectionIndex n) :
    Forms R (StandardComplementIntersectionRing R n f hf I) q →ₗ[C]
      Forms R (StandardComplementIntersectionRing R n f hf
        (standardFullIntersectionIndex n)) q :=
  standardComplementRestrictionGlobal R n f hf hd q (Finset.subset_univ I.val)

/-- The common-target maps are faithful on actual exterior forms. -/
theorem standardComplementGlobalEmbedding_injective (hd : 0 < d) (q : Nat)
    (I : StandardIntersectionIndex n) :
    Function.Injective (standardComplementGlobalEmbedding R n f hf hd q I) :=
  standardComplementIntersectionFormMap_injective R n f hf (Finset.subset_univ I.val) q

/-- Every original coface commutes with the common-target embedding. -/
theorem standardComplementGlobalEmbedding_restriction (hd : 0 < d) (q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    standardComplementGlobalEmbedding R n f hf hd q J
        (standardComplementRestrictionGlobal R n f hf hd q hIJ w) =
      standardComplementGlobalEmbedding R n f hf hd q I w :=
  LinearMap.congr_fun (standardComplementIntersectionForm_comp R n f hf hIJ
    (Finset.subset_univ J.val) q) w

end Projective.Hypersurface
