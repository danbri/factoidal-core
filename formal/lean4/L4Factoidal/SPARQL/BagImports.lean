/-
The reference SPARQL answer and join checks must stand on their own.
The backend agreement proof is built separately. The independent
specification has the stronger boundary checked in SemanticsImports.
-/
import Lean.Elab.Command
import L4Factoidal.SPARQL.BgpSpecTests
import L4Factoidal.SPARQL.BagTests

open Lean in
run_cmd do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if (`L4Factoidal.Storage).isPrefixOf dep then
      throwError "The reference SPARQL bag checks import the storage module {dep}"
