import PoleReduction
import Lean.Util.CollectAxioms

/-! # Every Lean name in the blueprint exists and is trusted

Run from the repository root. Reads the `\lean{...}` arguments of
`blueprint/src/content.tex` and fails if a name is not a declaration of the
library, or if it depends on an axiom other than `propext`, `Classical.choice`,
and `Quot.sound` (in particular `sorryAx`). -/

open Lean Elab Command

run_cmd do
  let tex <- IO.FS.readFile "blueprint/src/content.tex"
  let names := ((tex.splitOn "\\lean{").drop 1).flatMap fun chunk =>
    (((chunk.splitOn "}").headD "").splitOn ",").map fun s => s.trimAscii.toString
  if names.isEmpty then
    throwError "no \\lean names found in blueprint/src/content.tex"
  let env <- getEnv
  let missing := names.filter fun n => !env.contains n.toName
  unless missing.isEmpty do
    throwError "blueprint names that are not declarations:\n{"\n".intercalate missing}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for ax in (<- collectAxioms name.toName) do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"{names.length} blueprint declarations checked"
