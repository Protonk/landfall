import Arithmetic.Bookmarks.Receiver

namespace OpaqueAfterH
open Landfall.BookmarkReceiver

def selected {α : Type} (first second : α) : Handoff α :=
  ⟨first, second, bookmark (start.hear .H)⟩

theorem later_h {α : Type} (first second : α) :
    let next := (selected first second).hear .H
    next.first = first ∧ next.second = second ∧
    next.calculation.opening = ⟨81/64,1,32/27⟩ ∧
    next.calculation.b = 9/8 ∧ next.calculation.logSpan = ⟨87/512,88/512⟩ ∧
    next.winner = some second := by
  have facts :
      let pair := (bookmark (start.hear .H)).hear .H
      pair.opening = ⟨81/64,1,32/27⟩ ∧ pair.b = 9/8 ∧
      pair.logSpan = ⟨87/512,88/512⟩ ∧ pair.verdict = .second := by decide +kernel
  obtain ⟨o, b, l, v⟩ := facts
  exact ⟨rfl, rfl, o, b, l, by simp [Handoff.winner, Handoff.hear, selected, v]⟩

end OpaqueAfterH
