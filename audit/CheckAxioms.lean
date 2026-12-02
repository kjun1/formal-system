import FormalSystem
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Inspect the imported kernel environment, including private and generated
-- safe declarations, by module of origin rather than spelling or namespace.
-- Compiler-only unsafe roots are excluded; dependencies of safe roots are not.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root : Name := `FormalSystem
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut used : Array Name := #[]
  for (n, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.allImportedModuleNames[idx.toNat]!
      if root.isPrefixOf modName && !info.isUnsafe then
        count := count + 1
        match info with
        | .thmInfo _ => theoremCount := theoremCount + 1
        | _ => pure ()
        let dependencies ← collectAxioms n
        for dependency in dependencies do
          unless allowed.contains dependency do
            throwError m!"Unapproved dependency {dependency} in {n} ({modName})"
          unless used.contains dependency do
            used := used.push dependency
  if count == 0 || theoremCount == 0 then
    throwError "No project declarations or theorems found"
  logInfo m!"Kernel dependency audit: {count} safe declarations; {theoremCount} theorems"
  for dependency in used do
    logInfo m!"Used foundational dependency: {dependency}"
