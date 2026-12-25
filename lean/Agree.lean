import SqCheck.Tables
import SqWall.Skip
import SqWall.PerCheck
import SqWall.Pattern
/-! Runs the tests of the Lean proof on a certificate file and prints the verdict. It is used to compare the Lean checker with the C checker on damaged
certificates; no theorem depends on it.

    agree finite n file J,J' …          one side K; searches only for the listed pairs of start lines
    agree large L c M tP file J,J' …    a pattern with L rows, table for K = 2L + 3 -/
open SqCover

def pair (s : String) : Nat × Nat := match s.splitOn "," with
  | [a, b] => (a.toNat!, b.toNat!)
  | _ => (0, 0)

/-- the name of the first test that fails -/
def firstBad : List (String × (Unit → Bool)) → IO (Option String)
  | [] => return none
  | (name, t) :: r => do if t () then firstBad r else return some name

def verdict (l : List (String × (Unit → Bool))) : IO UInt32 := do
  match ← firstBad l with
  | none => IO.println "ACCEPTED"; return 0
  | some s => IO.println s!"REJECTED: {s}"; return 0

abbrev Test := String × (Unit → Bool)

def main : List String → IO UInt32
  | "finite" :: n :: file :: cells => do
    let T := ofFinite (← IO.FS.readFile file)
    let a : List Test := [("tables", fun _ => tabOK T), ("lines", fun _ => linOK T), ("total mass", fun _ => massOK T n.toNat!)]
    let b : List Test := cells.map fun p => (s!"search at {p}", fun _ => checkCell T noSkip 200 (pair p).1 (pair p).2)
    verdict (a ++ b)
  | "large" :: L :: c :: M :: tP :: file :: cells => do
    let L := L.toNat!
    let T := ofPattern L (2 * L + 3) (← IO.FS.readFile file)
    let a : List Test := [("tables", fun _ => tabOK T), ("lines", fun _ => linOK T), ("period", fun _ => perOK T L), ("middle", fun _ => midOK T L),
      ("total mass", fun _ => totOK T L c.toNat!)]
    let r : List Test := (List.range L).map fun j => (s!"strip row {j}", fun _ => rowOK T M.toNat! j)
    let b : List Test := cells.map fun p => (s!"search at {p}", fun _ => checkCell T (ruleP L tP.toNat!) 200 (pair p).1 (pair p).2)
    verdict (a ++ r ++ b)
  | _ => do IO.println "usage: see the head of this file"; return 1
