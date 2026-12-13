import WeakPlan

namespace Pancake.Weak

def otherGuard (g : Nat) := if g == 0 then 5 else 0

def pureEntryTop (s t : State) : Bool :=
  if s.active.isNone then
    match t.active with
    | some (g,false) =>
      (s.stack.take 6).length == 6 &&
        getToken s.stack 0 == g &&
        ((s.stack.drop 1).take 4).all w &&
        getToken s.stack 5 == otherGuard g
    | _ => true
  else true

def pureEntryTopRow (s : State) : Bool :=
  (flips s.stack).all fun m =>
    match step s m with
    | none => true
    | some t => t.bad || pureEntryTop s t

set_option maxHeartbeats 0 in
private theorem pureEntryTopCertificate : checkInvariant pureEntryTopRow = true := by native_decide

theorem reached_pureEntryTop {s t : State} {m : Nat × Nat × List Nat}
    (hs : Reach s) (hm : m ∈ flips s.stack) (ht : step s m = some t)
    (hb : t.bad = false) : pureEntryTop s t = true := by
  have H := List.all_eq_true.mp (reach_invariant pureEntryTopCertificate hs) _ hm
  rw [ht] at H
  simpa [hb] using H

end Pancake.Weak

namespace Pancake.Weak

def outsideHeadGuardTop (s : State) : Bool :=
  if s.active.isNone then
    let g := getToken s.stack 0
    if g == 0 || g == 5 then
      (s.stack.take 6).length == 6 &&
        ((s.stack.drop 1).take 4).all w &&
        getToken s.stack 5 == otherGuard g
    else true
  else true

set_option maxHeartbeats 0 in
private theorem outsideHeadGuardCertificate :
    checkInvariant (fun s => s.bad || outsideHeadGuardTop s) = true := by native_decide

theorem reached_outsideHeadGuardTop {s : State} (rs : Reach s) (hbad : s.bad = false)
    (inactive : s.active = none) {g : Nat} (hg : g = 0 ∨ g = 5)
    (head : getToken s.stack 0 = g) :
    (s.stack.take 6).length = 6 ∧
      (∀ a ∈ (s.stack.drop 1).take 4, w a = true) ∧
      getToken s.stack 5 = otherGuard g := by
  have H := reach_invariant outsideHeadGuardCertificate rs
  rw [hbad, Bool.false_or,outsideHeadGuardTop,inactive,head] at H
  have hg' : (g == 0 || g == 5) = true := by rcases hg with rfl|rfl <;> decide
  simp only [Option.isNone_none, if_true,hg',Bool.and_eq_true_iff,beq_iff_eq,
    List.all_eq_true] at H
  exact ⟨H.1.1,H.1.2,H.2⟩

end Pancake.Weak

namespace Pancake.Weak

theorem reached_guard_prefix {s : State} (rs : Reach s) (hbad : s.bad = false)
    (inactive : s.active = none) {g : Nat} (hg : g = 0 ∨ g = 5)
    (head : getToken s.stack 0 = g) {p : List Nat} (hstack : s.stack = canon p) :
    ∃ body tail, p = [g] ++ body ++ (otherGuard g :: tail) ∧ body.length = 4 ∧
        ∀ x ∈ body, w x = true := by
  obtain ⟨hl,hw,hend⟩ := reached_outsideHeadGuardTop rs hbad inactive hg head
  have Hlen : 5 < s.stack.length := by rw [List.length_take] at hl; omega
  have hlast : s.stack[5] = otherGuard g := by
    unfold getToken at hend
    rwa [List.getElem?_eq_getElem Hlen] at hend
  have Hprefix : s.stack.take 6 =
      [g] ++ (s.stack.drop 1).take 4 ++ [otherGuard g] := by
    rw [show 6=5+1 by rfl,List.take_succ_eq_append_getElem Hlen,hlast]
    cases hs : s.stack with
    | nil => simp [hs] at Hlen
    | cons hd t =>
      have he : hd = g := by simpa [getToken,hs] using head
      subst hd
      rfl
  have Hbody : ((s.stack.drop 1).take 4).length = 4 := by
    rw [List.length_take,List.length_drop]
    omega
  have Hn6 : 6 ∉ s.stack.take 6 := by
    rw [Hprefix]
    intro he
    simp only [List.mem_append,List.mem_singleton] at he
    rcases he with (rfl | he) | he
    · omega
    · have h := hw _ he
      simp [w] at h
    · rcases hg with rfl | rfl <;> simp [otherGuard] at he
  have c := canon_wildcard_free_prefix (hstack.symm.trans (List.take_append_drop 6 s.stack).symm) Hn6
  obtain ⟨tail,ht⟩ := c
  rw [Hprefix] at ht
  exact ⟨_,tail,by simpa [List.append_assoc] using ht,Hbody,hw⟩

theorem AuditedCut.old_raw_head {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (cut : AuditedCut p s k n q t) :
    getToken s.stack 0 = k.oldHead := by
  cases cut with
  | mk hh hx hy rs rt bs bt ss st cls =>
    unfold getToken
    rw [← List.head?_eq_getElem?, ss, canon_head, List.head?_append, hh]
    rfl

/-- At every (good) pure entry vertex the actual uncompressed stack has
the guard, the entire four-label weak body, and the other guard at its head.
The equally-ranked guards may appear in either orientation. -/
theorem AuditedCut.pure_entry_physical_shape
    {α : Type} (f : α → Nat) (P : List α)
    {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat} {g : Nat}
    (hmap : P.map f = p) (cut : AuditedCut p s k n q t)
    (hs : s.active = none) (ht : t.active = some (g,false)) :
    ∃ left body right tail, P = [left] ++ body ++ (right :: tail) ∧
      f left = g ∧ f right = otherGuard g ∧ body.length = 4 ∧
      (∀ a ∈ body, w (f a) = true) ∧ (g = 0 ∨ g = 5) := by
  obtain ⟨rs,bs,ss⟩ := cut.sourceCert
  obtain ⟨rt,bt,st⟩ := cut.targetCert
  have hg := reached_guard rt bt ht
  have ph := cut.phase
  rw [cutPhase,hs,ht] at ph
  simp only [Bool.false_eq_true,if_false,Bool.and_eq_true_iff,beq_iff_eq] at ph
  have hh : getToken s.stack 0 = g := cut.old_raw_head.trans ph.2.1
  obtain ⟨body,tail,hp,hbl,hbw⟩ := reached_guard_prefix rs bs hs hg hh ss
  rw [hp,List.append_assoc] at hmap
  obtain ⟨l,P',rfl,hl,hP'⟩ := List.map_eq_cons_iff.mp hmap
  have HH : List.map f P' = body ++ otherGuard g :: tail := hP'
  obtain ⟨B,Q,hQ,hB,hQ'⟩ := List.map_eq_append_iff.mp HH
  obtain ⟨r,R,rfl,hr,hR⟩ := List.map_eq_cons_iff.mp hQ'
  have len : B.length = 4 := by
    have H := congrArg List.length hB
    simpa [hbl] using H
  exact ⟨l,B,r,R,by simpa [List.append_assoc,hQ],hl,hr,len,fun a ha =>
    hbw _ (hB ▸ List.mem_map.mpr ⟨a,ha,rfl⟩),hg⟩

end Pancake.Weak

namespace Pancake.Weak

/-- A nonempty completed weak-touch history with no detached entry has a
pure-entry prefix. Its physical position is preserved in the operation list. -/
theorem CapsuleTrace.pure_visit_if_no_detaches
    {α : Type} (f : α → Nat) (P : List α)
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : CapsuleTrace p s ks ops q t) (hmap : P.map f = p)
    (htouch : 0 < touchingCuts ks) (hnone : excursionEntries ks = 0) :
    ∃ prefixOps n suffixOps g l body r tail,
      ops = prefixOps ++ n :: suffixOps ∧
      applyFlips P prefixOps = [l] ++ body ++ (r :: tail) ∧
      f l = g ∧ f r = otherGuard g ∧ body.length = 4 ∧
      (∀ a ∈ body, w (f a) = true) ∧ (g = 0 ∨ g = 5) := by
  induction tr generalizing P with
  | nil => simp [touchingCuts] at htouch
  | @outside p q r s t u k n ks ops ha hb cut tail ih =>
    have Hmap : (flip n P).map f = q := by rw [flip_map,hmap,cut.apply]
    have hu := cut.inactive_untouched ha hb
    have Htouch : 0 < touchingCuts ks := by simpa [touchingCuts,hu] using htouch
    rw [entries_cons] at hnone
    obtain ⟨prior,o,after,g,l,B,right,endp,hop,hp,hl,hr,len,hweak,hg⟩ :=
      ih (flip n P) Hmap Htouch (by omega)
    exact ⟨n::prior,o,after,g,l,B,right,endp,by simp [hop],
      hp,hl,hr,len,hweak,hg⟩
  | @capsule p q r v dst s t u a b first last n m g d mid tail midops tailops
      hs ent hc ret he rest ih =>
    have hsin := hc.from_active
    have ph := ent.phase
    rw [cutPhase,hs,hsin] at ph
    have hd : d = false := by
      cases d
      · rfl
      · simp only [if_true,Bool.and_eq_true_iff,beq_iff_eq,
          Bool.not_eq_true'] at ph
        have hnone' : bit (detachEntry first.oldHead first.pivot first.below) = 0 := by
          rw [entries_cons] at hnone
          omega
        simp [detachEntry,bit,ph.1.1,ph.1.2,ph.2.2] at hnone'
    rw [hd] at hsin
    obtain ⟨l,B,right,endp,hP,hl,hr,len,hweak,hg⟩ :=
      ent.pure_entry_physical_shape f P hmap hs hsin
    exact ⟨[],n,midops ++ m :: tailops,g,l,B,right,endp,rfl,hP,hl,hr,len,hweak,hg⟩

end Pancake.Weak

namespace Pancake.Weak

theorem weakLabel_named_exact {i bottom a g : Nat} (h : weakLabel i bottom a = g)
    (hg : g ≤ 5) : a = 13*i+8+g := by
  by_cases hb : a = bottom
  · simp [weakLabel,hb] at h
    omega
  · by_cases hz : weakZone i a = true
    · simp [weakLabel,hb,hz] at h
      have hh := Bool.and_eq_true_iff.mp hz
      simp only [decide_eq_true_eq] at hh
      omega
    · simp [weakLabel,hb,hz] at h
      omega

/-- An actually unpaid weak block with no detached cap gives a real prefix
history whose stack begins with the two oriented guards and the weak body. -/
theorem witness_pure_guard_visit (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (hz : rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (nd : excursionEntries (ks.map (relabelCut (weakLabel i (13*m)))) = 0) :
    ∃ prefixOps n suffixOps left body right tail,
      ops = prefixOps ++ n :: suffixOps ∧
      applyFlips (witness m ++ [13*m]) prefixOps = [left] ++ body ++ (right :: tail) ∧
      ((left = 13*i+8 ∧ right = 13*i+13) ∨ (left = 13*i+13 ∧ right = 13*i+8)) ∧
      (∀ a ∈ body, 13*i+9 ≤ a ∧ a ≤ 13*i+12) := by
  let f := weakLabel i (13*m)
  have he : m = i+2+(m-(i+2)) := by omega
  have hstart := weak_witness_source i (m-(i+2)) hi m he
  have hgoal := weak_witness_goal i m hm
  have hsuf : ((List.range (13*m) ++ [13*m]).map f).getLast? = some 7 := by
    simp [f,List.map_append,List.getLast?_append,weakLabel]
  have htotal : weakRawTotal (ks.map (relabelCut f)) = 0 :=
    (witness_weak_fee_agrees i m hi hm ks).symm.trans hz
  have hvalid := weakRaw_zero_valid _ htotal
  have htr := tr.map f
  change SizedTrace _ _ (ks.map (relabelCut f)) ops at htr
  obtain ⟨t,ct,ht⟩ := audit_sized_witness_capsules htr hvalid hsuf hstart hgoal
  have hc := actual_witness_unpaid_weak_exact_count i m hi hm tr.forget hz
  have hpos : 0 < touchingCuts (ks.map (relabelCut f)) := by
    change touchingCuts (ks.map (relabelCut f)) = 5 + excursionEntries (ks.map (relabelCut f)) at hc
    omega
  obtain ⟨pre,n,post,g,l,body,r,tail,hops,hP,hl,hr,hlen,hb,hg⟩ :=
    ct.pure_visit_if_no_detaches f (witness m ++ [13*m]) rfl hpos nd
  refine ⟨pre,n,post,l,body,r,tail,hops,hP,?_,fun a ha => weak_if_body i (13*m) a (hb a ha)⟩
  rcases hg with rfl | rfl
  · have H := weakLabel_named_exact hl (by decide)
    have H' := weakLabel_named_exact hr (by decide)
    change r = 13*i+8+5 at H'
    left
    omega
  · have H := weakLabel_named_exact hl (by decide)
    have H' := weakLabel_named_exact hr (by decide)
    change r = 13*i+8+0 at H'
    right
    omega

end Pancake.Weak
