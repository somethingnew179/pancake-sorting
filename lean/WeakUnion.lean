import WeakClassifier
import JointCount

namespace Pancake.Weak

def touchWitness (m i : Nat) (k : Cut Nat) : Bool :=
  touchesBlock (relabelCut (weakLabel i (13*m)) k)

def detachWitness (m i : Nat) (ks : List (Cut Nat)) : Nat :=
  excursionEntries (ks.map (relabelCut (weakLabel i (13*m))))

/-- For any distinct selected interior blocks of zero raw fee, the exact number of
actual flips touching at least one of them is 5 times their number plus detached entries. -/
theorem witness_joint_weak_touch_count
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    cutCount (fun k => is.any (fun i => touchWitness m i k)) ks =
      5 * is.length + (is.map (fun i => detachWitness m i ks)).sum := by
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
            exact valid j (by simp [hj])
  have ht := sum_disjoint_counts ps ks pd
  simp only [ps, List.any_map, List.map_map, Function.comp_def] at ht
  rw [ht, ← sum_5_plus is (fun i => detachWitness m i ks)]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨hl,hr⟩ := indices i hi
  have he := actual_witness_unpaid_weak_exact_count i m hl hr tr (zero i hi)
  simpa only [touchingCuts, List.filter_map, List.length_map, Function.comp_def, cutCount,
    touchWitness, detachWitness] using he

end Pancake.Weak
