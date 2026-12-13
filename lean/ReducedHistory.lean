import ReducedGaps
import Erasure
import Baseline

namespace Pancake

theorem map_flip {α β : Type} (f : α → β) (k : Nat) (xs : List α) :
    (flip k xs).map f = flip k (xs.map f) := by
  simp [flip, List.map_append, List.map_reverse, List.map_take, List.map_drop]

theorem map_applyFlips {α β : Type} (f : α → β) (xs : List α) (ops : List Nat) :
    (applyFlips xs ops).map f = applyFlips (xs.map f) ops := by
  induction ops generalizing xs with
  | nil => rfl
  | cons k ks ih =>
      rw [applyFlips_cons, applyFlips_cons, ih, map_flip]

theorem filterMap_is_filter_then_map {α : Type} (f : α → Option Nat) (xs : List α) :
    xs.filterMap f =
      (xs.filter (fun x => (f x).isSome)).map (fun x => (f x).getD 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases h : f a <;> simp [h, ih]

theorem general_gap_bound {xs : List Nat} {n : Nat} {ops : List Nat}
    (h : applyFlips xs ops = List.range n) :
    adjacencySum gapWeight (xs ++ [n]) ≤ (ops.length : Int) := by
  obtain ⟨tr,hL,hT⟩ := applyFlips_cutTrace xs ops n
  rw [h, ← List.range_succ] at hT
  have ht := cutTrace_telescope hT gapWeight gapWeight_symm
  rw [sorted_gaps_zero] at ht
  have hD := delGaps_le_length tr
  have hA := addGaps_nonneg tr
  omega

/-- Drop the last element and reattach it as an unflippable sentinel when a path already
includes that sentinel. This theorem uses a version of the history relation that records
whole stacks *without* the sentinel and accepts a separate finalized target. -/
theorem reduced_gap_from_sorting {fs : List Bool} {ops : List Nat} {xs : List Nat}
    (hs : xs ++ [reducedSize fs] = reducedStack 0 fs)
    (ht : applyFlips xs ops = List.range (reducedSize fs)) :
    reducedGapCount fs ≤ ops.length := by
  have hb := general_gap_bound ht
  rw [hs, reducedStack_gaps] at hb
  omega

end Pancake

namespace Pancake

theorem rankMap_sentinel (a b : Nat) (fs : List Bool) :
    rankMap a b fs (a+13*fs.length) = some (b+reducedSize fs) := by
  induction fs generalizing a b with
  | nil => simp [rankMap, reducedSize]
  | cons e fs ih =>
      have h : a + 13 ≤ a + 13 * (e :: fs).length := by simp; omega
      rw [rankMap_tail h]
      have hN : a + 13 * (e :: fs).length = a+13+13*fs.length := by simp; omega
      rw [hN, ih]
      simp only [reducedSize, Nat.add_assoc]

/-- Once a history has been correctly partitioned into erased capsules, its exact remaining
flip count, ranked endpoints and reduced initial gap relation follow without assumptions
about how a flip sequence was chosen. -/
theorem rank_erase_reduced_history (flags : List Bool) {F E : Nat}
    (tr : EraseTrace (fun x => (rankMap 0 0 flags x).isSome)
      (witness flags.length) (List.range (13*flags.length)) F E) :
    ∃ qs,
      qs.length + E = F ∧ reducedGapCount flags ≤ qs.length ∧
      applyFlips ((witness flags.length).filterMap (rankMap 0 0 flags)) qs =
        List.range (reducedSize flags) := by
  obtain ⟨qs,hL,hP⟩ := tr.project
  have hM := congrArg (List.map (fun x : Nat => (rankMap 0 0 flags x).getD 0)) hP
  rw [map_applyFlips, ← filterMap_is_filter_then_map, ← filterMap_is_filter_then_map] at hM
  have hs : rankMap 0 0 flags (13*flags.length) = some (reducedSize flags) := by
    simpa using rankMap_sentinel 0 0 flags
  have hTarget := actual_reduced_target flags
  rw [List.range_succ (n:=13*flags.length), List.filterMap_append, List.filterMap_cons,
    hs, List.filterMap_nil, List.range_succ (n:=reducedSize flags)] at hTarget
  simp only [List.append_cancel_right_eq] at hTarget
  rw [hTarget] at hM
  have ha := rankMap_original 0 0 flags
  rw [originalMaskStack_eq, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil] at ha
  simp only [Nat.zero_add, List.map_id', hs] at ha
  exact ⟨qs, hL, reduced_gap_from_sorting ha hM, hM⟩

end Pancake
