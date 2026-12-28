import Lean

/-!
# Explicit transport of proof arguments in projective comparison tests

`projective_proof_arguments in example ...` retains the written example and
its supplied proof. If their propositions differ only in one proof argument,
it inserts the ordinary equality transport
`Eq.mp (congrArg C (Subsingleton.elim h k)) originalProof`.

The same proof pair may occur repeatedly. Application heads are compared
structurally before inspecting a differing subtree. Both differing terms must
be proofs; guarded definitional equality is used only for their inferred
propositions, in an isolated state. The command rejects unresolved
metavariables, binder-dependent differences and multiple distinct proof pairs.
It also requires exact structural equality after substituting each proof into
the constructed motive.

Only the example's generated proof expression is wrapped. Its parsed modifiers,
binders and assertion are passed unchanged to Lean's ordinary example
elaborator and kernel. The original supplied proof remains the proof source.
There is no dispatch on declaration names or change to kernel checking.
-/

open Lean Meta Elab Term Command

namespace Projective.GeometricCohomology.ProofArguments

private structure Difference where
  source : Expr
  target : Expr
  proposition : Expr

private structure SearchState where
  visited : Nat := 0
  seen : Std.HashSet (Expr × Expr) := {}
  difference? : Option Difference := none

private abbrev SearchM := StateRefT SearchState MetaM

private def sameHeadShape (a b : Expr) : Bool :=
  match a.consumeMData, b.consumeMData with
  | .const an au, .const bn bu => an == bn && au == bu
  | .fvar ai, .fvar bi => ai == bi
  | .bvar ai, .bvar bi => ai == bi
  | .proj an ai _, .proj bn bi _ => an == bn && ai == bi
  | .lam .., .lam .. | .forallE .., .forallE .. | .letE .., .letE .. => true
  | .sort au, .sort bu => au == bu
  | .lit av, .lit bv => av == bv
  | _, _ => false

/-- This is called only at a structural divergence, never on each large node. -/
private def recordProofDifference (expected actual : Expr) : SearchM Unit := do
  if expected.hasLooseBVars || actual.hasLooseBVars then
    throwError "proof-argument transport does not accept binder-dependent differences"
  if expected.hasMVar || actual.hasMVar then
    throwError "proof-argument transport does not accept unresolved metavariables"
  let actualType ← liftM do instantiateMVars (← inferType actual)
  let expectedType ← liftM do instantiateMVars (← inferType expected)
  if actualType.hasMVar || expectedType.hasMVar then
    throwError "proof-argument transport does not accept unresolved metavariables"
  unless ← liftM <| isProp actualType do
    throwError "proof-argument transport rejects a non-proof difference"
  unless ← liftM <| isProp expectedType do
    throwError "proof-argument transport rejects a non-proof difference"
  unless ← liftM <| withoutModifyingState <| withNewMCtxDepth <|
      isDefEqGuarded actualType expectedType do
    throwError "proof-argument transport requires definitionally equal proof propositions"
  match (← get).difference? with
  | none =>
      modify fun s => { s with difference? := some {
        source := actual, target := expected, proposition := actualType } }
  | some d =>
      unless d.source == actual && d.target == expected do
        throwError "proof-argument transport accepts only one distinct proof pair"

/-- Bounded structural traversal with DAG memoization; proof leaves are checked separately. -/
private def findDifference : Nat → Expr → Expr → SearchM Unit
  | 0, _, _ => throwError "proof-argument transport reached its structural depth bound"
  | depth + 1, expected₀, actual₀ => do
      let expected := expected₀.consumeMData
      let actual := actual₀.consumeMData
      if expected == actual then return
      let s ← get
      if s.seen.contains (expected, actual) then return
      if s.visited >= 20000 then
        throwError "proof-argument transport reached its structural node bound"
      modify fun s => { s with
        visited := s.visited + 1
        seen := s.seen.insert (expected, actual) }
      match expected, actual with
      | .app ef ea, .app af aa =>
          if expected.getAppNumArgs == actual.getAppNumArgs &&
              sameHeadShape expected.getAppFn actual.getAppFn then
            findDifference depth ef af
            findDifference depth ea aa
          else
            recordProofDifference expected actual
      | .proj en ei ev, .proj an ai av =>
          if en == an && ei == ai then
            findDifference depth ev av
          else
            recordProofDifference expected actual
      | .lam _ et eb _, .lam _ actualDomain ab _
      | .forallE _ et eb _, .forallE _ actualDomain ab _ =>
          findDifference depth et actualDomain
          findDifference depth eb ab
      | .letE _ et ev eb _, .letE _ actualDomain av ab _ =>
          findDifference depth et actualDomain
          findDifference depth ev av
          findDifference depth eb ab
      | _, _ => recordProofDifference expected actual

private def transport (expected original : Expr) : MetaM Expr := do
  let expected ← instantiateMVars expected
  let original ← instantiateMVars original
  let actual ← instantiateMVars (← inferType original)
  unless ← isProp expected do
    throwError "proof-argument transport requires a proposition-valued assertion"
  unless ← isProp actual do
    throwError "proof-argument transport requires an original proof of a proposition"
  if expected.consumeMData == actual.consumeMData then return original
  let (_, state) ← (findDifference 512 expected actual).run {}
  let some d := state.difference? |
    throwError "proof-argument transport found a non-structural residual difference"
  withLocalDeclD `proofArgument d.proposition fun proofArgument => do
    let body := actual.consumeMData.replace fun e =>
      if e.consumeMData == d.source then some proofArgument else none
    let motive ← mkLambdaFVars #[proofArgument] body
    -- These are syntactic beta substitution and structural equality, not
    -- reduction/unification of concrete objects within the proposition.
    unless (motive.beta #[d.source]).consumeMData == actual.consumeMData do
      throwError "proof-argument transport failed to preserve the original proposition"
    unless (motive.beta #[d.target]).consumeMData == expected.consumeMData do
      throwError "proof-argument transport rejects a residual non-proof difference"
    let proofEquality ← mkAppM ``Subsingleton.elim #[d.source, d.target]
    let propositionEquality ← mkAppM ``congrArg #[motive, proofEquality]
    mkAppM ``Eq.mp #[propositionEquality, original]

syntax (name := explicitProofArgumentTransport) "projective_proof_arguments% " term : term

@[term_elab explicitProofArgumentTransport]
private def elabExplicitProofArgumentTransport : TermElab := fun stx expectedType? => do
  let some expectedType := expectedType? |
    throwError "proof-argument transport requires an explicit expected proposition"
  let original ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  transport expectedType original

/-- Explicitly transport proof arguments while retaining the original example. -/
syntax (name := normalizeProofArgumentsCommand)
  "projective_proof_arguments " "in " command : command

@[command_elab normalizeProofArgumentsCommand]
private def elabNormalizeProofArguments : CommandElab := fun stx => do
  let originalCommand := stx[2]
  unless originalCommand.getKind == ``Lean.Parser.Command.declaration do
    throwError "proof-argument transport expects an example declaration"
  let originalDeclaration := originalCommand[1]
  unless originalDeclaration.getKind == ``Lean.Parser.Command.example do
    throwError "proof-argument transport expects an example declaration"
  let originalValue := originalDeclaration[2]
  unless originalValue.getKind == ``Lean.Parser.Command.declValSimple do
    throwError "proof-argument transport expects an example with a := proof term"
  let originalTerm : TSyntax `term := ⟨originalValue[1]⟩
  let wrappedTerm ← `(projective_proof_arguments% $originalTerm)
  let wrappedValue := originalValue.setArg 1 wrappedTerm
  let wrappedDeclaration := originalDeclaration.setArg 2 wrappedValue
  -- The header, modifiers, assertion, and original proof subtree are preserved.
  -- Standard example elaboration performs the final kernel check.
  elabCommand (originalCommand.setArg 1 wrappedDeclaration)

end Projective.GeometricCohomology.ProofArguments
