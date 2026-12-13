import WeakProjection

namespace Pancake.Weak

/-- Semantic shape of a good projected state: all weak ranks are physically
within the indicated arena, or are between the guards outside the arena. -/
def goodShape (s : State) : Bool :=
  if w (getToken s.stack 0) then
    match s.active with
    | none => false
    | some (g, d) =>
      if d then (s.stack.take 4).length == 4 && hasExactly (s.stack.take 4) [1,2,3,4]
      else (g == 0 || g == 5) && (s.stack.take 5).length == 5 &&
        hasExactly (s.stack.take 5) [1,2,3,4,g]
  else s.active.isNone && outsidePacket s.stack

set_option maxHeartbeats 0 in
private theorem atlasShape : checkInvariant (fun s => s.bad || goodShape s) = true := by native_decide

theorem reach_goodShape {s : State} (hr : Reach s) (hb : s.bad = false) :
    goodShape s = true := by
  have H := reach_invariant atlasShape hr
  simpa [hb] using H

theorem detached_top4 {s : State} {g : Nat} (hr : Reach s) (hb : s.bad = false)
    (hd : s.active = some (g,true)) :
    (s.stack.take 4).length = 4 ∧ ∀ x ∈ s.stack.take 4, w x = true := by
  have H := reach_goodShape hr hb
  unfold goodShape at H
  split at H
  · rw [hd] at H
    have H' : ((s.stack.take 4).length == 4 && hasExactly (s.stack.take 4) [1,2,3,4]) = true := H
    obtain ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp H'
    exact ⟨beq_iff_eq.mp hl, fun x hx => by
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hm).2 x hx
      simp only [List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with z|z|z|z <;> subst x <;> decide⟩
  · simp [hd] at H

theorem pure_top5 {s : State} {g : Nat} (hr : Reach s) (hb : s.bad = false)
    (hd : s.active = some (g,false)) :
    (s.stack.take 5).length = 5 ∧
      (g = 0 ∨ g = 5) ∧ ∀ x ∈ s.stack.take 5, w x = true ∨ x = g := by
  have H := reach_goodShape hr hb
  unfold goodShape at H
  split at H
  · rw [hd] at H
    have H' : ((g == 0 || g == 5) && (s.stack.take 5).length == 5 &&
        hasExactly (s.stack.take 5) [1,2,3,4,g]) = true := H
    obtain ⟨H1,H2⟩ := Bool.and_eq_true_iff.mp H'
    obtain ⟨hg,hl⟩ := Bool.and_eq_true_iff.mp H1
    refine ⟨beq_iff_eq.mp hl, (Bool.or_eq_true_iff.mp hg).imp beq_iff_eq.mp beq_iff_eq.mp, ?_⟩
    intro x hx
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp H2).2 x hx
    simp only [List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with z|z|z|z|z <;> subst x
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inr rfl
  · simp [hd] at H

/-- A wildcard-free prefix in the quotient is the exact original labeled prefix.
The quotient only contracts runs of 6, and the first 6 in a run is never removed. -/
theorem canon_wildcard_free_prefix {p pre rest : List Nat}
    (h : canon p = pre ++ rest) (h6 : 6 ∉ pre) :
    ∃ tail, p = pre ++ tail := by
  induction pre generalizing p with
  | nil => exact ⟨p,rfl⟩
  | cons a xs ih =>
    cases p with
    | nil => simp [canon,canonAux] at h
    | cons hd tl =>
      have hh := congrArg List.head? h
      rw [canon_head] at hh
      have z : hd = a := by simpa using hh
      subst hd
      have ha : a ≠ 6 := fun he => h6 (by simp [he])
      have hn : (a == 6 && tl.head? == some 6) ≠ true := by simp [beq_iff_eq,ha]
      rw [canon_cons, if_neg hn, List.cons_append] at h
      have h' : canon tl = xs ++ rest := (List.cons.inj h).2
      have hxs : 6 ∉ xs := fun hmem => h6 (List.mem_cons_of_mem _ hmem)
      obtain ⟨t, ht⟩ := ih h' hxs
      exact ⟨t, by simp [ht]⟩

theorem actual_detached_top4 {p : List Nat} {s : State} {g : Nat}
    (hr : Reach s) (hb : s.bad = false) (hs : s.stack = canon p)
    (hd : s.active = some (g,true)) :
    (p.take 4).length = 4 ∧ ∀ x ∈ p.take 4, w x = true := by
  obtain ⟨hl, hw⟩ := detached_top4 hr hb hd
  have hk : 6 ∉ s.stack.take 4 := fun hx => by have h := hw _ hx; contradiction
  have H := canon_wildcard_free_prefix (hs.symm.trans (List.take_append_drop 4 s.stack).symm) hk
  obtain ⟨t, ht⟩ := H
  have he : p.take 4 = s.stack.take 4 := by
    rw [ht]
    simpa only [hl] using (@List.take_left Nat (s.stack.take 4) t)
  simpa [he] using And.intro hl hw

theorem actual_pure_top5 {p : List Nat} {s : State} {g : Nat}
    (hr : Reach s) (hb : s.bad = false) (hs : s.stack = canon p)
    (hd : s.active = some (g,false)) :
    (p.take 5).length = 5 ∧ (g = 0 ∨ g = 5) ∧ ∀ x ∈ p.take 5, w x = true ∨ x = g := by
  obtain ⟨hl, hg, hw⟩ := pure_top5 hr hb hd
  have hk : 6 ∉ s.stack.take 5 := fun hx => by
    rcases hw 6 hx with h|h
    · contradiction
    · omega
  have H := canon_wildcard_free_prefix (hs.symm.trans (List.take_append_drop 5 s.stack).symm) hk
  obtain ⟨t, ht⟩ := H
  have he : p.take 5 = s.stack.take 5 := by
    rw [ht]
    simpa only [hl] using (@List.take_left Nat (s.stack.take 5) t)
  simpa [he] using And.intro hl (And.intro hg hw)

end Pancake.Weak
