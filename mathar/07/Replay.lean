import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every logical declaration added by the project over a fresh Init + Std base. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }, { module := `Std }] {} 0
  let full ← importModules #[{ module := `UniformBars }] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for (name, info) in full.constants.toList do
    unless base.contains name do
      project := project.insert name info
      unless info.isUnsafe || info.isPartial do
        if let .axiomInfo _ := info then
          throw <| IO.userError s!"Unexpected new logical axiom: {name}"
        count := count + 1
  let checked ← Lean.Environment.replay project base
  for name in [`UniformBars.drawings_spec, `UniformBars.drawings_nodup,
      `UniformBars.joint_bounds, `UniformBars.joints_nodup,
      `UniformBars.crossings_lay, `UniformBars.uniform_zero, `UniformBars.tiling_impossible,
      `UniformBars.uniform_positive, `UniformBars.uniform_unique, `UniformBars.bivariate_succ,
      `UniformBars.mathar7] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing after kernel replay: {name}"
    IO.println s!"Kernel replay OK: {name}"
  IO.println s!"Rechecked {count} safe, total project declarations; zero new logical axioms."
