import Lean.Replay
import Lean.Util.Path

open Lean

/-- Recheck the project's declarations against a fresh Init + Std environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }, { module := `Std }] {} 0
  let full ← importModules #[{ module := `StripProofs }] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut checkedCount := 0
  for (name, info) in full.constants.toList do
    unless base.contains name do
      project := project.insert name info
      unless info.isUnsafe || info.isPartial do
        if let .axiomInfo _ := info then
          throw <| IO.userError s!"Unexpected axiom in the logical environment: {name}"
        checkedCount := checkedCount + 1
  let checked ← Lean.Environment.replay project base
  for name in [`StripProofs.drawings_spec, `StripProofs.tilings_nodup,
      `StripProofs.conjecture13, `StripProofs.conjecture14,
      `StripProofs.conjecture21, `StripProofs.conjecture22,
      `StripProofs.conjecture13_unique, `StripProofs.conjecture14_unique,
      `StripProofs.conjecture21_unique, `StripProofs.conjecture22_unique] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing declaration after replay: {name}"
    IO.println s!"Kernel replay OK: {name}"
  IO.println s!"Rechecked {checkedCount} safe, total project declarations; zero new logical axioms."
