import WeakFlags
import PlanBottom

namespace Pancake

theorem SizedTrace.bounds {α : Type} {p q : List α} {ks : List (Cut α)} {ops : List Nat}
    (tr : SizedTrace p q ks ops) : ∀ k ∈ ops, k < p.length := by
  induction tr with
  | nil => simp
  | @cons a b q cut ks ops h x y rest ih =>
      have hb : b ≠ [] := by intro he; simp [he] at y
      have hb' : b.length > 0 := by
        cases b <;> simp_all
      intro k hk
      rcases List.mem_cons.mp hk with h1|h1
      · rw [h1, List.length_append]
        omega
      · have hk := ih k h1
        simpa [List.length_append] using hk

end Pancake

namespace Pancake.Weak

/-- All unpaid selected weak blocks really erase from the sorting history, leaving a ranked
ordinary sorting history with exactly the predicted count and gap bounds. -/
theorem witness_reduced_sorting
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    ∃ qs, qs.length + 5 * is.length + (is.map (fun i => detachWitness m i ks)).sum = ops.length ∧
      reducedGapCount fs + 5 * is.length = 13*m ∧
      reducedGapCount fs ≤ qs.length ∧
      applyFlips ((witness m).filterMap f) qs = List.range (reducedSize fs) := by
  dsimp only
  let fs := witnessFlags m is
  let f := rankMap 0 0 fs
  let keep := fun x => (f x).isSome
  have fslen : fs.length = m := flags_length m is
  have hs : f (13*m) = some (reducedSize fs) := by
    have hh := rankMap_sentinel 0 0 fs
    simpa [f,fslen] using hh
  have plan := witness_merged_weak_plan m is nd tr indices zero keep (by
    intro i hi x hx
    have hm := (indices i hi).2
    have hf := weak_label_removed m is i x hi (by omega) hx
    simp [keep,f,fs,hf])
  obtain ⟨qs,hq,hsort⟩ := plan.project_fixed_bottom (witness m) (13*m) rfl
    (by simp [keep,hs]) (by
      intro k hk
      have h := tr.bounds k hk
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h
      omega)
  rw [mask_count_touches, witness_joint_weak_touch_count m is nd tr.forget indices zero]
    at hq
  rw [tr.apply, List.filter_append] at hsort
  rw [show ([13*m] : List Nat).filter keep = [13*m] by simp [keep,hs],
    List.append_cancel_right_eq] at hsort
  have hM := congrArg (List.map (fun x : Nat => (f x).getD 0)) hsort
  rw [map_applyFlips] at hM
  change applyFlips (((witness m).filter (fun x => (f x).isSome)).map (fun x => (f x).getD 0)) qs =
    (((List.range (13*m)).filter (fun x => (f x).isSome)).map (fun x => (f x).getD 0)) at hM
  rw [← filterMap_is_filter_then_map, ← filterMap_is_filter_then_map] at hM
  have hTarget := actual_reduced_target fs
  rw [fslen, List.range_succ (n:=13*m), List.filterMap_append, List.range_succ (n:=reducedSize fs)] at hTarget
  change (List.range (13*m)).filterMap f ++ [13*m].filterMap f =
    List.range (reducedSize fs) ++ [reducedSize fs] at hTarget
  rw [List.filterMap_cons_some hs, List.filterMap_nil, List.append_cancel_right_eq] at hTarget
  rw [hTarget] at hM
  have hG := reducedGapCount_law fs
  rw [flags_count m is nd (fun i hi => by have h := (indices i hi).2; omega), fslen] at hG
  have hStart := rankMap_original 0 0 fs
  rw [originalMaskStack_eq, fslen] at hStart
  simp only [Nat.zero_add, List.map_id', List.filterMap_append] at hStart
  change (witness m).filterMap f ++ [13*m].filterMap f = reducedStack 0 fs at hStart
  rw [List.filterMap_cons_some hs, List.filterMap_nil] at hStart
  exact ⟨qs, by omega, hG, reduced_gap_from_sorting hStart hM, hM⟩

end Pancake.Weak
