import LexProgram
open Gaps.Deterministic

def showT (x : T) := s!"{x.1.val}{x.2.1.val}{x.2.2.val}"
def showV (v : V) := showT v.1 ++ showT v.2
def main : IO Unit := do
  IO.println "round |I| |I-J| m pick b"
  let mut s := start
  for j in [1:40] do
    IO.println s!"{j} {s.card} {(bad s).card} {pairs s} {((pick s).map showV).getD "------"} {showT (letter s)}"
    s := step s
  IO.println s!"after 39: {s.card} {(bad s).card} {pairs s}"
  IO.println s!"chronological {chronological.map showT}"
  IO.println s!"outer-to-inner {coords.map showT}"
