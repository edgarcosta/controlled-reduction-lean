import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import Lean.Meta.Transform

/-!
# Local normalization of identity-function type arguments

This elaboration aid first elaborates its input normally. It then weak-head
reduces only the implicit type argument of applications of the standard `id`
constant. All other arguments and mathematical referents are retained. The
result is returned to Lean's ordinary declaration elaborator and kernel checker.

The normalization is definitional reduction, not a rewrite by an assumed
equation. This module does not change existing declarations, kernel settings,
reducibility attributes, or type-class instances.

`toric_normalize_identity_types in` applies this aid to the right-hand side of
one ordinary `def ... := ...` declaration. The original declaration syntax is
retained as the command's argument; the command adds only the local term
elaborator around that right-hand side. Declaration names, signatures, binders,
attributes, and all named constants in the term are unchanged.
-/

namespace Projective.ToricLogIdentityTypeTc

open Lean Elab Term Meta

/-- Elaborate a term normally, then reduce the type arguments of standard `id`. -/
syntax (name := normalizeIdentityTypesTerm) "toric_normalize_identity_types% " term : term

@[term_elab normalizeIdentityTypesTerm]
def elabNormalizeIdentityTypes : TermElab := fun stx expectedType? => do
  let value ← elabTerm stx[1] expectedType?
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  Meta.transform value (pre := fun e => do
    if e.isAppOf ``id then
      let args := e.getAppArgs
      if args.size > 0 then
        let typeArg ← withTransparency .default <| whnf args[0]!
        return .continue (some (mkAppN e.getAppFn (args.set! 0 typeArg)))
    return .continue)

/-- Locally normalize identity type arguments in one ordinary definition body. -/
macro "toric_normalize_identity_types" " in " decl:command : command => do
  let command := decl.raw
  unless command.isOfKind ``Parser.Command.declaration &&
      command[1].isOfKind ``Parser.Command.definition do
    Macro.throwError "Expected one ordinary `def` declaration"
  let value := command[1][3]
  unless value.isOfKind ``Parser.Command.declValSimple do
    Macro.throwError "Expected a definition with a `:=` right-hand side"
  let rhs : Term := ⟨value[1]⟩
  let normalized ← `(toric_normalize_identity_types% $rhs)
  return ⟨command.modifyArg 1 fun definition =>
    definition.modifyArg 3 fun body =>
      body.modifyArg 1 fun _ => normalized.raw⟩

end Projective.ToricLogIdentityTypeTc

#print axioms Projective.ToricLogIdentityTypeTc.elabNormalizeIdentityTypes
