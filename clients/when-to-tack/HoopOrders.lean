import RepairOrders

namespace HoopOrders

/-- List the lit notches clockwise from zero, forgetting the order in which
the lights were supplied. The bow belongs to the frame. -/
def turn (n k : Nat) (x : List Nat) : List Nat :=
  let moved := x.map (fun j => (j + k) % n)
  (List.range n).filter moved.contains

def registrations (n : Nat) (x y : List Nat) : List Nat :=
  (List.range n).filter fun k => turn n k x == turn n 0 y

/-- Every visible point must be lit. Other notches give no evidence. -/
def sightings (n : Nat) (x visible : List Nat) : List Nat :=
  (List.range n).filter fun k => visible.all (turn n k x).contains

def seven : List Nat := [0, 1, 3]
def later : List Nat := [1, 2, 4]

theorem opening_registration :
    registrations 7 seven later = [1] ∧ registrations 7 seven [2,4] = [] := by decide

theorem any_visible_pair : ∀ k : Fin 7, ∀ a b : Fin 7,
    a.val ∈ turn 7 k seven → b.val ∈ turn 7 k seven → a ≠ b →
      sightings 7 seven [a.val, b.val] = [k.val] := by decide

theorem one_visible : ∀ a : Fin 7, (sightings 7 seven [a.val]).length = 3 := by decide

def evenLights : List Nat := [0, 2, 4, 6]
def oddLights : List Nat := [1, 3, 5, 7]

theorem symmetric_registration : registrations 8 evenLights oddLights = [1, 3, 5, 7] := by decide

-- The dealer promises either one clockwise step or one counterclockwise step.
def step (clockwise : Bool) : Nat := if clockwise then 1 else 7
def view (clockwise : Bool) := turn 8 (step clockwise) evenLights
def restores (clockwise : Bool) (a : Nat) := turn 8 a (view clockwise) = evenLights
def undoes (clockwise : Bool) (a : Nat) := a = (8 - step clockwise) % 8

theorem symmetric_orders :
    (∃ write, RepairOrders.WorksAt view oddLights (fun a => a < 8) restores write) ∧
    ¬ (∃ write, RepairOrders.WorksAt view oddLights (fun a => a < 8) undoes write) := by
  constructor
  · apply (RepairOrders.common_repair_iff _ _ _ _).2
    refine ⟨1, by decide, fun h same => ?_⟩
    unfold restores
    rw [same]
    decide
  · intro writer
    obtain ⟨a, _, works⟩ := (RepairOrders.common_repair_iff _ _ _ _).1 writer
    have cw : a = 7 := works true (by decide)
    have ccw : a = 1 := works false (by decide)
    omega

def wave (y : List Nat) : Int :=
  (y.map fun j => if j % 2 = 0 then (1 : Int) else -1).sum

def haar (y : List Nat) : Int :=
  (y.map fun j => if j < 4 then (0 : Int) else if j < 6 then 1 else -1).sum

def readings (k : Nat) : Int × Int :=
  let y := turn 8 k [0, 2, 4]
  (wave y, haar y)

def tack (stripPair : Int × Int) : Bool := stripPair == (-3, 1)
def cue (k : Nat) : Bool := tack (readings k)
def hole (k : Nat) : Nat := (6 + k) % 8

theorem eight_readings : (List.range 8).map readings =
    [(3,1), (-3,1), (3,0), (-3,0), (3,0), (-3,0), (3,-1), (-3,-1)] := by decide

theorem tack_exact : ∀ k : Fin 8, cue k = decide (hole k = 7) := by decide

theorem first_call : [0,7,3,5,1,1].findIdx cue = 4 := by decide

theorem fourth_light : ∀ k : Fin 8, haar (turn 8 k evenLights) = 0 := by decide

theorem removed_reference :
    registrations 7 seven later = [1] ∧
    registrations 7 [2,3,5] later = [6] ∧ registrations 7 later later = [0] := by decide

end HoopOrders
