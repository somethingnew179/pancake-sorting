import Fee
import Witness

namespace Pancake

/-- Adding an unflippable bottom sentinel turns ordinary prefix flips into CutTrace steps.
An empty prefix is skipped. All other lengths, including ones larger than the stack, may be
clamped by List.take without changing the stack; the length bound therefore cannot overcount. -/
theorem applyFlips_cutTrace {α : Type} (xs : List α) (ops : List Nat) (sentinel : α) :
    ∃ tr : List (Cut α), tr.length ≤ ops.length ∧
      CutTrace (xs ++ [sentinel]) (applyFlips xs ops ++ [sentinel]) tr := by
  induction ops generalizing xs with
  | nil => exact ⟨[], Nat.le_refl _, CutTrace.nil _⟩
  | cons k ks ih =>
      obtain ⟨tr, hlen, step⟩ := ih (flip k xs)
      cases hk : xs.take k with
      | nil =>
        have hx := List.take_append_drop k xs
        rw [hk, List.nil_append] at hx
        have hf : flip k xs = xs := by simpa [flip, hk] using hx
        rw [hf] at step
        refine ⟨tr, by simp only [List.length_cons]; omega, ?_⟩
        simpa [hf] using step
      | cons a rest =>
        have hex : ∃ q, (a::rest).getLast? = some q :=
          ⟨rest.getLast?.getD a, List.getLast?_cons⟩
        rcases hex with ⟨q,hq⟩
        have hey : ∃ y, (xs.drop k ++ [sentinel]).head? = some y := by
          cases xs.drop k <;> simp
        rcases hey with ⟨y, hy⟩
        let move : Cut α := ⟨a,q,y⟩
        refine ⟨move::tr, by simpa using hlen, ?_⟩
        have hs : CutTrace (xs.take k ++ (xs.drop k ++ [sentinel]))
            (applyFlips (flip k xs) ks ++ [sentinel]) (move::tr) := by
          refine CutTrace.cons (k:=move) ?_ ?_ hy ?_
          · rw [hk]; rfl
          · rw [hk]; exact hq
          · simpa only [flip, List.append_assoc] using step
        rw [← List.append_assoc, List.take_append_drop] at hs
        exact hs

theorem gapWeight_le_one (a b : Nat) : gapWeight a b ≤ 1 := by
  unfold gapWeight
  split <;> omega
theorem gapWeight_nonneg (a b : Nat) : 0 ≤ gapWeight a b := by
  unfold gapWeight
  split <;> omega

theorem delGaps_le_length (tr : List (Cut Nat)) : delWeight gapWeight tr ≤ tr.length := by
  induction tr with
  | nil => decide
  | cons k ks ih =>
    change gapWeight k.pivot k.below + delWeight gapWeight ks ≤ _
    rw [List.length_cons, Int.natCast_succ]
    have h := gapWeight_le_one k.pivot k.below
    omega

theorem addGaps_nonneg (tr : List (Cut Nat)) : 0 ≤ addWeight gapWeight tr := by
  induction tr with
  | nil => decide
  | cons k ks ih =>
    change 0 ≤ gapWeight k.oldHead k.below + addWeight gapWeight ks
    have h := gapWeight_nonneg k.oldHead k.below
    omega

/-- The gap lower bound on the same global family, without the local certificate lift. -/
theorem witness_baseline (m : Nat) {ks : List Nat}
    (h : applyFlips (witness m) ks = List.range (13*m)) : 13*m ≤ ks.length := by
  obtain ⟨tr, hl, ht⟩ := applyFlips_cutTrace (witness m) ks (13*m)
  rw [h, ← List.range_succ] at ht
  have htelescope := cutTrace_telescope ht gapWeight gapWeight_symm
  rw [witness_gaps, sorted_gaps_zero] at htelescope
  have hD := delGaps_le_length tr
  have hA := addGaps_nonneg tr
  omega

end Pancake
