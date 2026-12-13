import WeakPlan
import WeakUnion
import Stitches

namespace Pancake.Weak

theorem sizedTrace_lengths {α : Type} {p q : List α} {ks : List (Cut α)} {ops : List Nat}
    (tr : SizedTrace p q ks ops) : ops.length = ks.length := by
  induction tr with
  | nil => rfl
  | cons h x y rest ih => simpa [List.length_cons] using ih

/-- All selected unpaid weak capsules can be removed simultaneously on the actual
physical history, with precisely the cut-union mask. -/
theorem witness_merged_weak_plan
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (keep : Nat → Bool)
    (deleted : ∀ i ∈ is, ∀ x, w (weakLabel i (13*m) x) = true → keep x = false) :
    ErasePlan keep (witness m ++ [13*m]) ops
      (ks.map (fun k => is.any (fun i => touchWitness m i k))) := by
  have valid (i : Nat) (hi : i ∈ is) (k : Cut Nat) (hk : k ∈ ks) :
      validCut (relabelCut (weakLabel i (13*m)) k) := by
    obtain ⟨hl,hr⟩ := indices i hi
    have hz := (witness_weak_fee_agrees i m hl hr ks).symm.trans (zero i hi)
    exact weakRaw_zero_valid _ hz _ (List.mem_map_of_mem hk)
  let ps := is.map (touchWitness m)
  have pd : ps.Pairwise (fun p q => ∀ k ∈ ks, ¬ (p k = true ∧ q k = true)) := by
    rw [show ps = is.map (touchWitness m) by rfl, List.pairwise_map]
    induction is with
    | nil => simp
    | cons i is ih =>
        rw [List.pairwise_cons]
        have hn := List.pairwise_cons.mp nd
        refine ⟨?_, ?_⟩
        · intro j hj k hk
          exact witness_weak_cuts_disjoint (hn.1 j hj) k (valid i (by simp) k hk)
            (valid j (by simp [hj]) k hk)
        · apply ih hn.2
          · intro j hj
            exact indices j (by simp [hj])
          · intro j hj
            exact zero j (by simp [hj])
          · intro j hj
            exact deleted j (by simp [hj])
          · intro j hj
            exact valid j (by simp [hj])
  have allPlans : ∀ f ∈ ps, ErasePlan keep (witness m ++ [13*m]) ops (ks.map f) := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hleft,hright⟩ := indices i hi
    exact single_witness_weak_plan i m hleft hright tr (zero i hi) keep (deleted i hi)
  have hlen := sizedTrace_lengths tr
  simpa only [ps, List.any_map, Function.comp_def] using
    mergeFamily keep (witness m ++ [13*m]) ops ks ps hlen allPlans pd

end Pancake.Weak

namespace Pancake.Weak

theorem mask_count_touches {α : Type} (p : α → Bool) (xs : List α) :
    ((xs.map p).filter id).length = cutCount p xs := by
  simp [List.filter_map, Function.comp_def, cutCount]

/-- Joint all-unpaid-block physical erasure, with exactly 5w+e0 flips removed. It yields
a real sorting history on the retained labels. Stitches and fee transport are separate. -/
theorem witness_joint_erase_trace
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (keep : Nat → Bool)
    (deleted : ∀ i ∈ is, ∀ x, w (weakLabel i (13*m) x) = true → keep x = false) :
    EraseTrace keep (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ops.length
      (5 * is.length + (is.map (fun i => detachWitness m i ks)).sum) := by
  have hh := (witness_merged_weak_plan m is nd tr indices zero keep deleted).toTrace
  rw [tr.apply, mask_count_touches, witness_joint_weak_touch_count m is nd tr.forget indices zero]
    at hh
  exact hh

end Pancake.Weak
