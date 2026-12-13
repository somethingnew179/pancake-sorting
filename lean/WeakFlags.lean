import WeakGlobalErasure

namespace Pancake.Weak

def witnessFlags (m : Nat) (is : List Nat) : List Bool :=
  (List.range m).map (fun i => is.contains i)

@[simp] theorem flags_length (m : Nat) (is : List Nat) : (witnessFlags m is).length = m := by
  simp [witnessFlags]

private theorem count_nodup (is : List Nat) (nd : is.Nodup) (i : Nat) :
    is.count i = if i ∈ is then 1 else 0 := by
  induction is with
  | nil => simp
  | cons a is ih =>
      have hn := List.nodup_cons.mp nd
      by_cases h : a = i
      · subst a
        simp [List.count_eq_zero_of_not_mem hn.1]
      · have : i ≠ a := Ne.symm h
        simp [this, h, ih hn.2]

private theorem nodup_members_perm (xs ys : List Nat) (ndx : xs.Nodup) (ndy : ys.Nodup)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  rw [List.perm_iff_count]
  intro i
  simp [count_nodup xs ndx, count_nodup ys ndy, same i]

theorem flags_count (m : Nat) (is : List Nat) (nd : is.Nodup)
    (h : ∀ i ∈ is, i < m) : erasedCount (witnessFlags m is) = is.length := by
  let ps := (List.range m).filter (fun i => is.contains i)
  have hn : ps.Nodup := List.Pairwise.filter _ List.nodup_range
  have he : ps.Perm is := nodup_members_perm ps is hn nd (by
    intro i
    simp [ps, List.mem_range, List.contains_iff_mem]
    exact h i)
  have hf : erasedCount (witnessFlags m is) = ps.length := by
    simp [erasedCount, witnessFlags, ps, List.filter_map, Function.comp_def]
  rw [hf, he.length_eq]

theorem flags_split (m : Nat) (is : List Nat) (i : Nat)
    (hi : i ∈ is) (hm : i < m) :
    let fs := witnessFlags m is
    fs = fs.take i ++ true :: fs.drop (i+1) ∧ (fs.take i).length = i := by
  dsimp only
  have hh : i < (witnessFlags m is).length := by simpa using hm
  have h1 : (witnessFlags m is)[i] = true := by
    simp [witnessFlags, hi]
  constructor
  · have h := List.take_append_drop i (witnessFlags m is)
    rw [List.drop_eq_getElem_cons hh, h1] at h
    exact h.symm
  · simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)]

theorem weak_label_removed (m : Nat) (is : List Nat) (i x : Nat)
    (hi : i ∈ is) (hm : i < m) (hx : w (weakLabel i (13*m) x) = true) :
    rankMap 0 0 (witnessFlags m is) x = none := by
  obtain ⟨hl,hh⟩ := weak_if_body i (13*m) x hx
  obtain ⟨eq,ln⟩ := flags_split m is i hi hm
  let pre := (witnessFlags m is).take i
  let tail := (witnessFlags m is).drop (i+1)
  have he : x = 13*pre.length + (x-13*i) := by
    change pre.length = i at ln
    rw [ln]
    omega
  have hf := (stitch_ranks pre tail).2.2 (x-13*i) (by omega) (by omega)
  have eq' : witnessFlags m is = pre ++ true::tail := eq
  rw [eq', he]
  exact hf

/-- The selected flag map removes every selected weak-body label. Thus simultaneous
capsule excision uses exactly the same rank map as the reduced-gap computation. -/
theorem witness_joint_rank_erase_trace
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    EraseTrace (fun x => (rankMap 0 0 (witnessFlags m is) x).isSome)
      (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ops.length
      (5 * is.length + (is.map (fun i => detachWitness m i ks)).sum) := by
  apply witness_joint_erase_trace m is nd tr indices zero
  intro i hi x hx
  have hm := (indices i hi).2
  rw [weak_label_removed m is i x hi (by omega) hx]
  rfl

end Pancake.Weak
