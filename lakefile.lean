import Lake
open Lake DSL

package PolarDeletionProject where
  version := v!"1.0.0"

require erdos_projective_plane_c4 from git
  "https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order.git" @
  "3ceca8bca13276d9f3284bd05bf27c73d6a524ed" / "lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

/- The published Qiao, Lu and Ying dependency uses pre-module Lean.
   Keep that checkout intact. Put the adapted sources in a separate module
   tree so that Lake builds them using this project's Lean and Mathlib. -/
private def portModule (name source : String) : IO String := do
  let lines := (source.replace "\r\n" "\n").splitOn "\n"
  let imports := lines.takeWhile (·.startsWith "import ")
  if imports.isEmpty then
    throw <| IO.userError "expected an ErdosC4 import block"
  let header := imports.map fun line =>
    "public " ++ line.replace "import ErdosC4." "import ProjectiveOrder."
  -- Completion uses the ordered ring instances for integer multiplication.
  let header := if name == "Completion" then
      "public import Mathlib.Algebra.Order.Ring.Int" :: header
    else header
  let body := String.intercalate "\n" (lines.drop imports.length)
  -- The exposed definition of row uses both of these helpers.
  let body := if name == "Construction" then
      (body.replace "private def rowPoint " "def rowPoint ").replace
        "private def rowEmbedding " "def rowEmbedding "
    else body
  -- Update the conditional lemmas used in these twelve pinned sources.
  let body := body.replace "dif_pos " "dite_eq_left "
  let body := (body.replace "if_pos " "ite_eq_left ").replace "if_neg " "ite_eq_right "
  let body := body.replace "Finset.nonempty_iff_ne_empty.mpr" "Finset.ne_empty_iff_nonempty.mp"
  return "module\n\n" ++ String.intercalate "\n" header ++
    "\n\n@[expose] public section\n" ++ body

private def planeModules : Array String :=
  #["AbsolutePoints", "Completion", "Construction", "Contract",
    "Deficit", "FullDegree", "IntegerRows", "Main", "MaxDegree",
    "Partition", "ReindexCompletion", "SingletonNeighbors"]

target portPlaneOrder pkg : Unit := do
  let src := pkg.dir / ".lake" / "packages" / "erdos_projective_plane_c4" / "lean" / "ErdosC4"
  let dest := pkg.buildDir / "generated" / "ProjectiveOrder"
  IO.FS.createDirAll dest
  for name in planeModules do
    let file := name ++ ".lean"
    let text ← portModule name (← IO.FS.readFile (src / file))
    let out := dest / file
    if ← out.pathExists then
      if (← IO.FS.readFile out) == text then continue
    IO.FS.writeFile out text
  return .nil

lean_lib ProjectiveOrder where
  srcDir := ".lake/build/generated"
  roots := planeModules.map fun name => .str `ProjectiveOrder name
  needs := #[portPlaneOrder]

@[default_target]
lean_lib PolarDeletion where
  needs := #[portPlaneOrder]

@[default_target]
lean_lib Challenge

@[default_target]
lean_lib Solution
