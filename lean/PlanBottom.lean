import MergePlans

namespace Pancake

/-- A common fixed sentinel is not accidentally flipped when the union mask is removed:
the projected ordinary path can be stated on stacks with the sentinel removed. -/
theorem ErasePlan.project_fixed_bottom {α : Type} {keep : α → Bool}
    {p : List α} {ops : List Nat} {mask : List Bool}
    (plan : ErasePlan keep p ops mask)
    (xs : List α) (z : α) (hb : p = xs ++ [z]) (hz : keep z = true)
    (legal : ∀ k ∈ ops, k ≤ xs.length) :
    ∃ qs,
      qs.length + (mask.filter id).length = ops.length ∧
      applyFlips (xs.filter keep) qs ++ [z] = (applyFlips p ops).filter keep := by
  induction plan generalizing xs with
  | nil p =>
      exact ⟨[], rfl, by simp [hb, hz, List.filter_append]⟩
  | @keepFlip p ops mask k plan ih =>
      have hk := legal k (by simp)
      have hf : flip k p = flip k xs ++ [z] := by
        rw [hb, flip_append_small _ _ _ hk]
      obtain ⟨qs,hL,hP⟩ := ih (flip k xs) hf (by
        intro j hj
        rw [flip_length]
        exact legal j (by simp [hj]))
      refine ⟨((xs.take k).filter keep).length :: qs, ?_, ?_⟩
      · simp; omega
      · simp only [applyFlips_cons]
        rw [← filter_flip]
        exact hP
  | @eraseCap p more rest mask k stable tail ih =>
      have hcap (j : Nat) (hj : j ∈ k::more) : j ≤ xs.length := by
        exact legal j (by simpa only [List.cons_append] using List.mem_append_left rest hj)
      have hp : applyFlips p (k::more) = applyFlips xs (k::more) ++ [z] := by
        rw [hb, applyFlips_append_small _ _ _ hcap]
      have hmask1 := (applyFlips_perm xs (k::more)).length_eq
      obtain ⟨qs,hL,hP⟩ := ih (applyFlips xs (k::more)) hp (by
        intro j hj
        rw [hmask1]
        exact legal j (by simpa only [List.cons_append] using List.mem_append_right (k::more) hj))
      have hstab : (applyFlips xs (k::more)).filter keep = xs.filter keep := by
        rw [hp, hb, List.filter_append, List.filter_append, List.append_cancel_right_eq] at stable
        exact stable
      refine ⟨qs, ?_, ?_⟩
      · change qs.length + ((List.replicate (k::more).length true ++ mask).filter id).length =
          ((k::more) ++ rest).length
        rw [List.filter_append, List.length_append, List.length_append, List.filter_replicate]
        simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at hL ⊢
        omega
      · change applyFlips (xs.filter keep) qs ++ [z] = (applyFlips p ((k::more) ++ rest)).filter keep
        rw [applyFlips_append_ops, ← hstab]
        exact hP

end Pancake
