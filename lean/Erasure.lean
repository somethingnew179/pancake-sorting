import Excursion

namespace Pancake

/-- A trace already partitioned into individual retained moves and disjoint erased caps.
The length indices count all physical moves and all deleted physical moves respectively. -/
inductive EraseTrace {α : Type} (keep : α → Bool) :
    List α → List α → Nat → Nat → Prop
  | nil (xs : List α) : EraseTrace keep xs xs 0 0
  | keepFlip {xs zs : List α} {F E : Nat} (k : Nat)
      (tail : EraseTrace keep (flip k xs) zs F E) :
      EraseTrace keep xs zs (F+1) E
  | eraseCap {xs zs : List α} {F E : Nat} (moves : List Nat)
      (stable : (applyFlips xs moves).filter keep = xs.filter keep)
      (tail : EraseTrace keep (applyFlips xs moves) zs F E) :
      EraseTrace keep xs zs (F + moves.length) (E + moves.length)

/-- Erasing the disjoint caps makes a valid reduced path with the exact residual budget.
Projected trivial flips may be left in the history. -/
theorem EraseTrace.project {α : Type} {keep : α → Bool} {xs zs : List α} {F E : Nat}
    (tr : EraseTrace keep xs zs F E) :
    ∃ qs, qs.length + E = F ∧ applyFlips (xs.filter keep) qs = zs.filter keep := by
  induction tr with
  | nil => exact ⟨[], rfl, rfl⟩
  | @keepFlip xs zs F E k tail ih =>
      obtain ⟨qs, hlen, hproj⟩ := ih
      refine ⟨((xs.take k).filter keep).length :: qs, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [applyFlips_cons]
        rw [← filter_flip, hproj]
  | eraseCap moves stable tail ih =>
      obtain ⟨qs, hlen, hproj⟩ := ih
      exact ⟨qs, by omega, stable ▸ hproj⟩

end Pancake
