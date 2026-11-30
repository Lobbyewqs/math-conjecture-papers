import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay the full new logical environment, including the local geometric
and polynomial certificates, from the standard library and the kernel. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := `StaggeredBars}] {} 0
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
  for name in [`StaggeredBars.shapes_exhaustive, `StaggeredBars.corners_ordered,
      `StaggeredBars.raw_spec, `StaggeredBars.raw_nodup, `StaggeredBars.exact_edges,
      `StaggeredBars.equation40, `StaggeredBars.weighted_spec, `StaggeredBars.weighted_nodup,
      `StaggeredBars.exact_weights, `StaggeredBars.Bi.act_mul, `StaggeredBars.local_witness,
      `StaggeredBars.joint_formula, `StaggeredBars.joint_unique, `StaggeredBars.joint_zero] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing declaration after replay: {name}"
    IO.println s!"Kernel replay OK: {name}"
  IO.println s!"Rechecked {count} safe, total project declarations; zero new logical axioms."
