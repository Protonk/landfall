import Arithmetic.Bookmarks.Receiver

open Landfall.BookmarkReceiver Landfall.MovePassage

private def fraction (q : ℚ) := s!"{q.num}/{q.den}"

/-- OCaml's %S scanner accepts three decimal digits for each escaped byte. -/
private def quoted (name : String) : String :=
  let bytes := name.toUTF8.data.toList.map fun byte =>
    let n := byte.toNat
    s!"\\{n / 100}{n / 10 % 10}{n % 10}"
  "\"" ++ String.join bytes ++ "\""

def main (args : List String) : IO Unit := do
  let [path, first, second] := args | throw (IO.userError "expected FILE FIRST SECOND")
  if first == second then throw (IO.userError "use two distinct occurrence names")
  let w := [Tag.G, .H, .H].foldl Opening.hear start
  let s : Handoff String := ⟨first, second, bookmark w⟩
  unless s.winner.isNone do throw (IO.userError "expected an undecided selection")
  let c := s.calculation.logSpan
  let width := c.hi - c.lo
  let d := width.den
  let k := c.lo * d
  unless width.num == 1 && k.den == 1 && c.hi * d == k + 1 do
    throw (IO.userError "log edges do not form one grid cell")
  IO.FS.writeFile path <| s!"{quoted s.first} {quoted s.second}\n" ++
    s!"{fraction w.a} {fraction w.lo} {fraction w.hi}\n" ++
    s!"{fraction s.calculation.b} {k.num} {d}\n"
  IO.println "Lean G H H | undecided"
