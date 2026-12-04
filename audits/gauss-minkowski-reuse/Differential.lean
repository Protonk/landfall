import Arithmetic.ChangeEvaluation

/-! Prints what the Lean definitions `CarryCells.read`, `SternBrocot.cell` and
`ChangeEvaluation.encode` compute, for comparison with the Python receiver. -/

open Landfall

namespace Landfall.GaussMinkowskiReuse

def tapes : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (tapes n).flatMap fun t => [t ++ [false], t ++ [true]]

def bits (w : List Bool) : String := String.ofList (w.map fun b => if b then '1' else '0')

/-- All lists of positive digits with the given sum, built with fuel. -/
def compositionsAux : ℕ → ℕ → List (List ℕ+)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun k =>
      (compositionsAux fuel (n - k)).map fun rest => (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) :: rest

def compositions (n : ℕ) : List (List ℕ+) := compositionsAux n n

def digits (ds : List ℕ+) : String := ",".intercalate (ds.map fun a => toString (a : ℕ))

end Landfall.GaussMinkowskiReuse

open Landfall.GaussMinkowskiReuse in
#eval show IO Unit from do
  for n in List.range 13 do
    for t in tapes n do
      let w := CarryCells.read (fun i => t.getD i false) n
      let c := SternBrocot.cell w
      IO.println s!"R {n} {bits t} [{bits w}] {c.a} {c.b} {c.c} {c.d}"
  for total in List.range 9 do
    for ds in compositions total do
      for h in List.range 4 do
        let w := ChangeEvaluation.encode ds (List.replicate h false)
        let c := SternBrocot.cell (ChangeEvaluation.encode ds [])
        IO.println s!"E [{digits ds}] {h} [{bits w}] {c.b} {c.d}"
