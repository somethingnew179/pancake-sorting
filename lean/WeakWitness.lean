import WeakDisjoint

namespace Pancake

theorem CutTrace.map {α β : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) (f : α → β) :
    CutTrace (xs.map f) (zs.map f) (ks.map (fun k => ⟨f k.oldHead,f k.pivot,f k.below⟩)) := by
  induction tr with
  | nil => exact CutTrace.nil _
  | @cons a b z k ks hh hx hy tail ih =>
    rw [List.map_append]
    apply CutTrace.cons
    · simp [List.head?_map, hh]
    · simp [List.getLast?_map, hx]
    · simp [List.head?_map, hy]
    · simpa [List.map_append, List.map_reverse] using ih

/-- All rank-ordered periods after the first i use ranks shifted by exactly 13i. -/
theorem witness_split (i j : Nat) :
    witness (i+j) = witness i ++ (witness j).map (13*i + ·) := by
  induction j with
  | zero => simp [witness]
  | succ j ih =>
    rw [Nat.add_succ]
    change witness (i+j) ++ period.map (13*(i+j)+·) =
      witness i ++ (witness j ++ period.map (13*j+·)).map (13*i + ·)
    rw [ih, List.map_append, List.append_assoc, List.map_map]
    congr 3
    funext x
    simp [Function.comp_def]
    omega

end Pancake

namespace Pancake.Weak

private theorem weakLabel_low {i bottom x : Nat} (h : x < 13*i+8) (hb : x ≠ bottom) :
    weakLabel i bottom x = 6 := by
  have hh : ¬13*i+8 ≤ x := by omega
  simp [weakLabel,hb,weakZone,hh]

private theorem weakLabel_high {i bottom x : Nat} (h : 13*i+13 < x) (hb : x ≠ bottom) :
    weakLabel i bottom x = 6 := by
  have hh : ¬ x ≤ 13*i+13 := by omega
  simp [weakLabel,hb,weakZone,hh]

private theorem weakLabel_middle {i bottom x : Nat} (h : 13*i+8 ≤ x) (h2 : x ≤ 13*i+13)
    (hb : x ≠ bottom) :
    weakLabel i bottom x = x-(13*i+8) := by simp [weakLabel,hb,weakZone,h,h2]

private theorem imageExterior (p : List Nat) (f : Nat → Nat)
    (h : ∀ a ∈ p, f a = 6) : canon (p.map f) = if p.isEmpty then [] else [6] := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons, ha, canon_cons]
    cases t with
    | nil => rfl
    | cons b t =>
      have hb := h b (by simp)
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at ht
      rw [ht]
      simp [hb]

private theorem witness_mem_lt {a j : Nat} (h : a ∈ witness j) : a < 13*j :=
  List.mem_range.mp ((witness_perm j).mem_iff.mp h)

/-- The initial witness gives exactly the abstract weak source for every allowable interior
period. All exterior runs collapse, but both guards survive by name. -/
theorem weak_witness_source (i j : Nat)
    (hi : 0 < i) (m : Nat) (hm : m = i+2+j) :
    canon ((witness m ++ [13*m]).map (weakLabel i (13*m))) = start.stack := by
  subst m
  rw [witness_split (i+2) j]
  change canon ((witness (i+1) ++ period.map (13*(i+1)+·) ++
    (witness j).map (13*(i+2)+·) ++ [13*(i+2+j)]).map _) = _
  change canon (((witness i ++ period.map (13*i+·)) ++ period.map (13*(i+1)+·) ++
    (witness j).map (13*(i+2)+·) ++ [13*(i+2+j)]).map _) = _
  simp only [List.map_append, canon_append]
  have early : canon ((witness i).map (weakLabel i (13*(i+2+j)))) = [6] := by
    rw [imageExterior]
    · have hnot : witness i ≠ [] := by
        intro he
        have h := witness_length i
        rw [he] at h
        simp at h
        omega
      cases h : witness i with
      | nil => exact False.elim (hnot h)
      | cons hd tl => rfl
    · intro a ha
      have hh := witness_mem_lt ha
      apply weakLabel_low <;> omega
  have late : canon (((witness j).map (13*(i+2)+·)).map (weakLabel i (13*(i+2+j)))) =
      if j = 0 then [] else [6] := by
    rw [imageExterior]
    · cases j with
      | zero => rfl
      | succ j =>
        have hnl : (witness (j+1)).length = 13*(j+1) := witness_length _
        have hn : (witness (j+1)).map (13*(i+2)+·) ≠ [] := by
          intro h
          have hh := congrArg List.length h
          simp [hnl] at hh
          omega
        cases hh : (witness (j+1)).map (13*(i+2)+·) with
        | nil => exact False.elim (hn hh)
        | cons hd tl => simp
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hh := witness_mem_lt hb
      apply weakLabel_high <;> omega
  have mid1 : ((period.map (13*i+·)).map (weakLabel i (13*(i+2+j)))) =
      [6,6,6,6,6,6,6,6,0,2,4,1,3] := by
    unfold period
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat
      first
      | constructor
      | rw [weakLabel_low (by omega) (by omega)]
      | rw [weakLabel_middle (by omega) (by omega) (by omega)]; omega
  have mid2 : ((period.map (13*(i+1)+·)).map (weakLabel i (13*(i+2+j)))) =
      [5,6,6,6,6,6,6,6,6,6,6,6,6] := by
    unfold period
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat
      first
      | constructor
      | rw [weakLabel_high (by omega) (by omega)]
      | rw [weakLabel_middle (by omega) (by omega) (by omega)]; omega
  have endp : [13*(i+2+j)].map (weakLabel i (13*(i+2+j))) = [7] := by simp [weakLabel]
  rw [early,late,mid1,mid2,endp]
  by_cases hh : j = 0 <;> simp only [hh,if_true,if_false] <;> decide

theorem weak_witness_goal (i m : Nat) (hm : i+2 ≤ m) :
    canon ((List.range (13*m) ++ [13*m]).map (weakLabel i (13*m))) = goal := by
  let lo := 13*i+8
  let hi := lo+6
  let tail := 13*m-hi
  have H : 13*m = lo+6+tail := by dsimp [lo,hi,tail]; omega
  have split : List.range (13*m) =
      List.range lo ++ (List.range 6).map (lo+·) ++ (List.range tail).map (hi+·) := by
    conv => lhs; rw [H, List.range_add, List.range_add]
  rw [split]
  simp only [List.map_append, canon_append]
  have early : canon ((List.range lo).map (weakLabel i (13*m))) = [6] := by
    rw [imageExterior]
    · have hnot : List.range lo ≠ [] := by
        intro he
        have h := congrArg List.length he
        simp at h
        dsimp [lo] at h
        omega
      cases h : List.range lo with
      | nil => exact False.elim (hnot h)
      | cons hd tl => rfl
    · intro a ha
      have hh := List.mem_range.mp ha
      dsimp [lo] at hh
      apply weakLabel_low <;> omega
  have late : canon (((List.range tail).map (hi+·)).map (weakLabel i (13*m))) = [6] := by
    rw [imageExterior]
    · have hnot : (List.range tail).map (hi+·) ≠ [] := by
        intro he
        have h := congrArg List.length he
        simp at h
        dsimp [lo,hi,tail] at h
        omega
      cases h : (List.range tail).map (hi+·) with
      | nil => exact False.elim (hnot h)
      | cons hd tl => rfl
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have hh := List.mem_range.mp hb
      dsimp [lo,hi,tail] at hh ⊢
      apply weakLabel_high <;> omega
  have mid : (((List.range 6).map (lo+·)).map (weakLabel i (13*m))) =
      [0,1,2,3,4,5] := by
    change ([lo+0,lo+1,lo+2,lo+3,lo+4,lo+5].map _) = _
    dsimp [lo]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat
      first
      | constructor
      | rw [weakLabel_middle (by omega) (by omega) (by omega)]; omega
  have endp : [13*m].map (weakLabel i (13*m)) = [7] := by simp [weakLabel]
  rw [early,late,mid,endp]
  decide

/-- The per-region quota for actual witness paths, once all weak edge edits are
classified as allowable. The endpoints and sentinel are now discharged here. -/
theorem witness_weak_exact_count (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (hv : ∀ k ∈ ks, validCut (relabelCut (weakLabel i (13*m)) k)) :
    touchingCuts (ks.map (relabelCut (weakLabel i (13*m)))) =
      5 + excursionEntries (ks.map (relabelCut (weakLabel i (13*m)))) := by
  let f := weakLabel i (13*m)
  have ht := tr.map f
  change CutTrace ((witness m ++ [13*m]).map f) ((List.range (13*m) ++ [13*m]).map f)
    (ks.map (relabelCut f)) at ht
  apply weakCoveredCutsExact ht
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact hv j hj
  · simp [f, List.map_append, weakLabel]
  · have H : m = i+2+(m-(i+2)) := by omega
    exact weak_witness_source i (m-(i+2)) hi m H
  · exact weak_witness_goal i m hm

/-- With the local raw fee zero, the exact quota follows for the actual witness. -/
theorem witness_unpaid_weak_exact_count (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (hz : weakRawTotal (ks.map (relabelCut (weakLabel i (13*m)))) = 0) :
    touchingCuts (ks.map (relabelCut (weakLabel i (13*m)))) =
      5 + excursionEntries (ks.map (relabelCut (weakLabel i (13*m)))) := by
  apply witness_weak_exact_count i m hi hm tr
  intro k hk
  exact weakRaw_zero_valid _ hz _ (List.mem_map.mpr ⟨k,hk,rfl⟩)

end Pancake.Weak
