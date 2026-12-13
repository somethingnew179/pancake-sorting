import WeakShape
import WeakClassifier
import Excursion
import Erasure

namespace Pancake.Weak

/-- If the prefix already contains every arena token, a cut with arena pivot
cannot be made outside that prefix. This uses cardinality, not label uniqueness. -/
theorem arena_cut_length {α : Type} (arena : α → Bool) (n : Nat) (a b : List α) (x : α)
    (hx : a.getLast? = some x) (hax : arena x = true)
    (hcount : ((a ++ b).filter arena).length ≤ n)
    (hall : ∀ z ∈ (a ++ b).take n, arena z = true) :
    a.length ≤ n := by
  by_cases hh : a.length ≤ n
  · exact hh
  · exfalso
    have hn : n < a.length := by omega
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hx
    subst a
    have hpn : n ≤ p.length := by simp at hn; omega
    have hpre : (p ++ [x] ++ b).take n = p.take n := by
      rw [List.append_assoc, List.take_append_of_le_length hpn]
    rw [hpre] at hall
    have he : (p.take n).filter arena = p.take n :=
      List.filter_eq_self.mpr hall
    have hlen : ((p.take n).filter arena).length = n := by
      rw [he, List.length_take, Nat.min_eq_left hpn]
    have hle : n ≤ (p.filter arena).length := by
      have H := congrArg (fun q : List α => (q.filter arena).length) (List.take_append_drop n p)
      simp only [List.filter_append, List.length_append, hlen] at H
      omega
    simp only [List.filter_append, List.length_append] at hcount
    simp [hax] at hcount
    omega

theorem goodPhase_head {s : State} {g : Nat} {d : Bool}
    (hs : Reach s) (hb : s.bad = false) (ha : s.active = some (g,d)) :
    w (getToken s.stack 0) = true := by
  have H := reach_goodShape hs hb
  unfold goodShape at H
  split at H
  · assumption
  · simp [ha] at H

theorem goodPhase_outside {s : State} (hs : Reach s) (hb : s.bad = false)
    (ha : s.active = none) : w (getToken s.stack 0) = false := by
  have H := reach_goodShape hs hb
  unfold goodShape at H
  split at H
  · simp [ha] at H
  · simpa using ‹w (getToken s.stack 0) ≠ true›

theorem token_head_at_cut {s : State} {a b : List Nat} {x : Nat}
    (hs : s.stack = canon (a.reverse ++ b)) (hx : a.getLast? = some x) :
    getToken s.stack 0 = x := by
  unfold getToken
  rw [← List.head?_eq_getElem?, hs, canon_head, List.head?_append,
    List.head?_reverse, hx]
  rfl

/-- A cut whose two endpoints in time are inside the same detached excursion
is restricted to the four physical weak pancakes. -/
theorem detached_middleCut (a b : List Nat) (x : Nat)
    {s t : State} {g : Nat}
    (rs : Reach s) (rt : Reach t) (bs : s.bad = false) (bt : t.bad = false)
    (ss : s.stack = canon (a ++ b)) (st : t.stack = canon (a.reverse ++ b))
    (as : s.active = some (g,true)) (at' : t.active = some (g,true))
    (hx : a.getLast? = some x)
    (cnt : ((a ++ b).filter w).length ≤ 4) :
    a.length ≤ 4 := by
  have H := (actual_detached_top4 rs bs ss as).2
  have hp := goodPhase_head rt bt at'
  rw [token_head_at_cut st hx] at hp
  exact arena_cut_length w 4 a b x hx hp cnt H

def pureArena (g x : Nat) : Bool := w x || (x == g)

/-- A cut whose two endpoints in time are inside the same pure excursion
is restricted to that excursion's five-token physical arena. -/
theorem pure_middleCut (a b : List Nat) (x : Nat)
    {s t : State} {g : Nat}
    (rs : Reach s) (rt : Reach t) (bs : s.bad = false) (bt : t.bad = false)
    (ss : s.stack = canon (a ++ b)) (st : t.stack = canon (a.reverse ++ b))
    (as : s.active = some (g,false)) (at' : t.active = some (g,false))
    (hx : a.getLast? = some x)
    (cnt : ((a ++ b).filter (pureArena g)).length ≤ 5) :
    a.length ≤ 5 := by
  have H := (actual_pure_top5 rs bs ss as).2.2
  have hp := goodPhase_head rt bt at'
  rw [token_head_at_cut st hx] at hp
  apply arena_cut_length (pureArena g) 5 a b x hx (by simp [pureArena,hp]) cnt
  intro z hz
  rcases H z hz with hh | hh
  · simp [pureArena,hh]
  · simp [pureArena,hh]

end Pancake.Weak

namespace Pancake.Weak

/-- Precisely classify the moves of a good finished weak atlas path.
The side guard is a physical named token, not an anonymous run. -/
def phaseCheck (s : State) (move : Nat × Nat × List Nat) (t : State) : Bool :=
  let (x,y,_) := move
  let h := getToken s.stack 0
  match s.active, t.active with
  | none, none => !(w h || w x || w y)
  | none, some (g,d) =>
      !w h && w x && (if d then y == g && !w y else h == g && w y)
  | some (g,d), none =>
      w h && !w x && (if d then y == g && !w y else x == g && w y)
  | some (g,d), some (g',d') => g == g' && d == d' && w h && w x

def phaseRow (s : State) : Bool := (flips s.stack).all fun m =>
  match step s m with
  | none => true
  | some t => t.bad || phaseCheck s m t

set_option maxHeartbeats 0 in
private theorem phaseCertificate : checkInvariant phaseRow = true := by native_decide

theorem reached_phaseCheck {s t : State} {m : Nat × Nat × List Nat}
    (hs : Reach s) (hm : m ∈ flips s.stack) (ht : step s m = some t)
    (hb : t.bad = false) : phaseCheck s m t = true := by
  have H := List.all_eq_true.mp (reach_invariant phaseCertificate hs) _ hm
  rw [ht] at H
  simpa [hb] using H

theorem physical_pureEnter_bounded (a b : List Nat) (h : Nat)
    {t : State} {g : Nat}
    (rt : Reach t) (bt : t.bad = false)
    (st : t.stack = canon (a.reverse ++ b)) (at' : t.active = some (g,false))
    (hh : a.head? = some h) (guard : h = g)
    (cnt : ((a.reverse ++ b).filter (pureArena g)).length ≤ 5) :
    a.length ≤ 5 := by
  have H := (actual_pure_top5 rt bt st at').2.2
  have ha : a.reverse.getLast? = some h := by rw [List.getLast?_reverse, hh]
  have hg : pureArena g h = true := by simp [pureArena,guard]
  have hh := arena_cut_length (pureArena g) 5 a.reverse b h ha hg cnt (by
    intro z hz
    rcases H z hz with hh | hh
    · simp [pureArena,hh]
    · simp [pureArena,hh])
  simpa using hh

theorem physical_pureExit_bounded (a b : List Nat) (x : Nat)
    {s : State} {g : Nat}
    (rs : Reach s) (bs : s.bad = false)
    (ss : s.stack = canon (a ++ b)) (as : s.active = some (g,false))
    (hx : a.getLast? = some x) (guard : x = g)
    (cnt : ((a ++ b).filter (pureArena g)).length ≤ 5) :
    a.length ≤ 5 := by
  have H := (actual_pure_top5 rs bs ss as).2.2
  apply arena_cut_length (pureArena g) 5 a b x hx (by simp [pureArena,guard]) cnt
  intro z hz
  rcases H z hz with hh | hh
  · simp [pureArena,hh]
  · simp [pureArena,hh]

end Pancake.Weak

namespace Pancake.Weak

/-- A detached entry is deep enough to move all four weak pancakes into its
prefix, since the nonweak suffix guard follows the post-entry arena. -/
theorem detachedEntry_depth (a b : List Nat) (g : Nat) (hy : b.head? = some g)
    (hg : w g = false) {t : State} (rt : Reach t) (bt : t.bad = false)
    (st : t.stack = canon (a.reverse ++ b)) (at' : t.active = some (g,true)) :
    4 ≤ a.length := by
  by_cases hn : 4 ≤ a.length
  · exact hn
  · exfalso
    have H := (actual_detached_top4 rt bt st at').2
    have hi : (a.reverse ++ b)[a.length]? = some g := by
      rw [List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self,
        ← List.head?_eq_getElem?,hy]
    have hj : ((a.reverse ++ b).take 4)[a.length]? = some g := by
      rw [List.getElem?_take,if_pos (by omega),hi]
    obtain ⟨hl, hm⟩ := List.getElem?_eq_some_iff.mp hj
    have hz : g ∈ (a.reverse ++ b).take 4 := hm ▸ List.getElem_mem hl
    have hh := H g hz
    rw [hg] at hh
    contradiction

/-- The suffix boundary of a cut is located by its first token when that token
appears only once in the entire stack. -/
theorem cut_index_of_unique {α : Type} [BEq α] [LawfulBEq α]
    (a b : List α) (g : α) (h : b.head? = some g)
    (cnt : (a ++ b).count g ≤ 1) : (a ++ b).idxOf g = a.length := by
  cases b with
  | nil => simp at h
  | cons y ys =>
    have hy : y = g := by simpa using h
    subst y
    have hno : g ∉ a := by
      intro hin
      have hpos := List.count_pos_iff.mpr hin
      have hb : 0 < (g :: ys).count g := List.count_pos_iff.mpr (by simp)
      rw [List.count_append] at cnt
      omega
    rw [List.idxOf_append,if_neg hno,List.idxOf_cons_self,Nat.zero_add]

/-- A detached exit cuts the same length as the entry whenever the middle
operations stay in the top four and the identified exterior suffix guard
occurs only once. This works on raw relabeled tokens, retaining wildcard multiplicity. -/
theorem detachedCut_before_exit_same (a b c d : List Nat) (g : Nat) (mid : List Nat)
    (hdepth : 4 ≤ a.length) (hmid : ∀ i ∈ mid, i ≤ 4)
    (startGuard : b.head? = some g) (endGuard : d.head? = some g)
    (hstate : applyFlips (a.reverse ++ b) mid = c ++ d)
    (cnt : (c ++ d).count g ≤ 1) :
    c.length = a.length := by
  have H := applyFlips_append_small a.reverse b mid (fun i hi => by
    simp only [List.length_reverse]
    have := hmid i hi
    omega)
  rw [hstate] at H
  have hp := cut_index_of_unique c d g endGuard cnt
  have hn := cut_index_of_unique (applyFlips a.reverse mid) b g startGuard (H ▸ cnt)
  rw [← H,hp,applyFlips_length,List.length_reverse] at hn
  exact hn

end Pancake.Weak

namespace Pancake.Weak

/-- An audited physical reversal plus its phase transition. The arena proof
requires the actual pre/suffix word, not just the recorded edge endpoints. -/
inductive AuditedCut : List Nat → State → Cut Nat → Nat → List Nat → State → Prop
  | mk {a b : List Nat} {s t : State} {k : Cut Nat}
      (hh : a.head? = some k.oldHead) (hx : a.getLast? = some k.pivot)
      (hy : b.head? = some k.below)
      (rs : Reach s) (rt : Reach t) (bs : s.bad = false) (bt : t.bad = false)
      (ss : s.stack = canon (a ++ b)) (st : t.stack = canon (a.reverse ++ b))
      (classifies : phaseCheck s (k.pivot,k.below,t.stack) t = true) :
      AuditedCut (a ++ b) s k a.length (a.reverse ++ b) t

inductive AuditedTrace : List Nat → State → List (Cut Nat) → List Nat → List Nat → State → Prop
  | nil (p : List Nat) (s : State) : AuditedTrace p s [] [] p s
  | cons {p q r : List Nat} {s t u : State} {k : Cut Nat} {n : Nat}
      {ks : List (Cut Nat)} {ops : List Nat} :
      AuditedCut p s k n q t → AuditedTrace q t ks ops r u →
      AuditedTrace p s (k :: ks) (n :: ops) r u

theorem CutTrace.last_preserved' {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) : xs.getLast? = zs.getLast? := by
  induction tr with
  | nil => rfl
  | @cons a b z k ks ha hx hb ht ih =>
    rw [← ih, List.getLast?_append, List.getLast?_append]
    cases h : b.getLast? with
    | none => have zz := List.getLast?_eq_none_iff.mp h; simp [zz] at hb
    | some x => rfl

/-- Every weak-admissible physical cut trace admits one audited trace from the
given reachable start state all the way to the sorted projected endpoint. -/
theorem auditTrace {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7) (hg : canon zs = goal)
    {s : State} (hr : Reach s) (hstack : s.stack = canon xs) :
    ∃ ops t, AuditedTrace xs s ks ops zs t ∧ Walk s t ∧ t.stack = goal := by
  induction tr generalizing s with
  | nil => exact ⟨[],s,AuditedTrace.nil _ _,Walk.refl _,hstack.trans hg⟩
  | @cons pre suf zs k ks hh hx hy tail ih =>
    have hz' : (pre.reverse ++ suf).getLast? = some 7 := (CutTrace.last_preserved' tail).trans hz
    have hsuf : suf.getLast? = some 7 := by
      rw [List.getLast?_append] at hz'
      cases e : suf.getLast? with
      | none => have he := List.getLast?_eq_none_iff.mp e; simp [he] at hy
      | some x => simpa [e] using hz'
    obtain ⟨ho, hn⟩ := hv k (by simp)
    obtain ⟨u, hm, hstep, hu⟩ := mappedCut_step pre suf _ _ _ hh hx hy hsuf ho hn s hstack
    have hu' : u ∈ next s := List.mem_filterMap.mpr ⟨_, hm, hstep⟩
    have hru : Reach u := Reach.step hr hu'
    obtain ⟨ops,t,atr,wt,htg⟩ := ih (fun j hj => hv j (by simp [hj])) hz hg hru hu
    have hwalk := Walk.step hu' wt
    have hub := accepting_prefix_no_bad hru wt htg
    have hsb := accepting_prefix_no_bad hr hwalk htg
    have hcut := reached_phaseCheck hr hm hstep hub
    rw [← hu] at hcut
    exact ⟨pre.length::ops,t,AuditedTrace.cons
      (AuditedCut.mk hh hx hy hr hru hsb hub hstack hu hcut) atr,hwalk,htg⟩

theorem AuditedTrace.apply {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : AuditedTrace p s ks ops q t) : applyFlips p ops = q := by
  induction tr with
  | nil => rfl
  | cons hd _ ih =>
    cases hd
    rw [applyFlips_cons, flip_at_append]
    exact ih

theorem AuditedTrace.length_eq {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : AuditedTrace p s ks ops q t) : ops.length = ks.length := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end Pancake.Weak

namespace Pancake.Weak

/-- Abstract phase change, with actual edge endpoints supplied by the cut. -/
def cutPhase (s t : State) (k : Cut Nat) : Bool :=
  let h := k.oldHead
  let x := k.pivot
  let y := k.below
  match s.active, t.active with
  | none, none => !touchesBlock k
  | none, some (g,d) =>
      !w h && w x && (if d then y == g && !w y else h == g && w y)
  | some (g,d), none =>
      w h && !w x && (if d then y == g && !w y else x == g && w y)
  | some (g,d), some (g',d') => g == g' && d == d' && w h && w x

theorem AuditedCut.phase {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (cut : AuditedCut p s k n q t) : cutPhase s t k = true := by
  cases cut with
  | mk hh hx hy rs rt bs bt ss st cls =>
    have hhead : getToken s.stack 0 = k.oldHead := by
      unfold getToken
      rw [← List.head?_eq_getElem?, ss, canon_head, List.head?_append, hh]
      rfl
    unfold phaseCheck at cls
    simp only [hhead] at cls
    exact cls

theorem AuditedCut.inactive_untouched {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (h : AuditedCut p s k n q t) (hs : s.active = none) (ht : t.active = none) :
    touchesBlock k = false := by
  have H := h.phase
  simpa [cutPhase,hs,ht] using H

theorem AuditedCut.active_phase_constant {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g g' : Nat} {d d' : Bool} (h : AuditedCut p s k n q t)
    (hs : s.active = some (g,d)) (ht : t.active = some (g',d')) :
    g = g' ∧ d = d' ∧ touchesBlock k = true := by
  have H := h.phase
  rw [cutPhase,hs,ht] at H
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at H
  exact ⟨H.1.1.1,H.1.1.2,by simp [touchesBlock,H.1.2]⟩

theorem AuditedCut.entry_touch {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} {d : Bool} (h : AuditedCut p s k n q t)
    (hs : s.active = none) (ht : t.active = some (g,d)) : touchesBlock k = true := by
  have H := h.phase
  rw [cutPhase,hs,ht] at H
  have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp H).1).2
  simp [touchesBlock,hx]

theorem AuditedCut.exit_touch {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} {d : Bool} (h : AuditedCut p s k n q t)
    (hs : s.active = some (g,d)) (ht : t.active = none) : touchesBlock k = true := by
  have H := h.phase
  rw [cutPhase,hs,ht] at H
  have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp H).1).1
  simp [touchesBlock,hx]

/-- Tape of middle cuts, preserving the same stamped guard and excursion type. -/
inductive Inside (g : Nat) (d : Bool) :
    List Nat → State → List (Cut Nat) → List Nat → List Nat → State → Prop
  | nil (p : List Nat) (s : State) (ha : s.active = some (g,d)) : Inside g d p s [] [] p s
  | cons {p q r : List Nat} {s t u : State} {k : Cut Nat} {n : Nat}
      {ks : List (Cut Nat)} {ops : List Nat} :
      s.active = some (g,d) → AuditedCut p s k n q t →
      Inside g d q t ks ops r u →
      Inside g d p s (k :: ks) (n :: ops) r u

theorem Inside.from_active {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat} (h : Inside g d p s ks ops q t) :
    s.active = some (g,d) := by cases h <;> assumption

theorem Inside.to_active {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat} (h : Inside g d p s ks ops q t) :
    t.active = some (g,d) := by induction h with
  | nil => assumption
  | cons _ _ _ ih => exact ih

theorem Inside.trace {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat} (h : Inside g d p s ks ops q t) :
    AuditedTrace p s ks ops q t := by induction h with
  | nil => exact AuditedTrace.nil _ _
  | cons _ hc _ ih => exact AuditedTrace.cons hc ih

/-- From any active state in a history ending inactive, take its full middle
run and the matching return, without an assumed segmentation. -/
theorem AuditedTrace.until_exit
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : AuditedTrace p s ks ops q t) (done : t.active = none)
    {g : Nat} {d : Bool} (entry : s.active = some (g,d)) :
    ∃ pt qt st tt mids midops last n tail tailops,
      Inside g d p s mids midops pt st ∧
      AuditedCut pt st last n qt tt ∧ tt.active = none ∧
      AuditedTrace qt tt tail tailops q t ∧
      ks = mids ++ last :: tail ∧ ops = midops ++ n :: tailops := by
  induction tr with
  | nil => rw [entry] at done; contradiction
  | @cons p q r s u t k n ks ops hstep htail ih =>
    cases hu : u.active with
    | none =>
      exact ⟨p,q,s,u,[],[],k,n,ks,ops,Inside.nil _ _ entry,hstep,hu,htail,rfl,rfl⟩
    | some gd =>
      obtain ⟨g',d'⟩ := gd
      obtain ⟨hg,hd,_⟩ := hstep.active_phase_constant entry hu
      subst g'
      subst d'
      obtain ⟨pt,qt,st,tt,mids,midops,last,o,tail,tailops,hi,he,ht,htr,hks,hops⟩ := ih done hu
      exact ⟨pt,qt,st,tt,k::mids,n::midops,last,o,tail,tailops,
        Inside.cons entry hstep hi,he,ht,htr,by simp [hks],by simp [hops]⟩

end Pancake.Weak

namespace Pancake.Weak

/-- An entire good inactive-to-inactive path split into individual exterior
moves and disjoint, matched excursions. -/
inductive CapsuleTrace : List Nat → State → List (Cut Nat) → List Nat → List Nat → State → Prop
  | nil (p : List Nat) (s : State) (hs : s.active = none) : CapsuleTrace p s [] [] p s
  | outside {p q r : List Nat} {s t u : State} {k : Cut Nat} {n : Nat}
      {ks : List (Cut Nat)} {ops : List Nat} :
      s.active = none → t.active = none → AuditedCut p s k n q t →
      CapsuleTrace q t ks ops r u →
      CapsuleTrace p s (k :: ks) (n :: ops) r u
  | capsule {p q r v dst : List Nat} {s t u a b : State}
      {first last : Cut Nat} {n m g : Nat} {d : Bool}
      {mid tail : List (Cut Nat)} {midops tailops : List Nat} :
      s.active = none → AuditedCut p s first n q t →
      Inside g d q t mid midops r u →
      AuditedCut r u last m v a → a.active = none →
      CapsuleTrace v a tail tailops dst b →
      CapsuleTrace p s (first :: (mid ++ last :: tail)) (n :: (midops ++ m :: tailops)) dst b

/-- The factorisation is for every successful history and uses no shortest-path
or no-repetition normalization. -/
theorem AuditedTrace.factor_capsules
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : AuditedTrace p s ks ops q t) (hstart : s.active = none) (hend : t.active = none) :
    CapsuleTrace p s ks ops q t := by
  let L := ks.length
  have H (l : Nat) :
      ∀ {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat},
      ks.length ≤ l → AuditedTrace p s ks ops q t → s.active = none → t.active = none →
      CapsuleTrace p s ks ops q t := by
    induction l with
    | zero =>
      intro p q s t ks ops hl hh hs ht
      cases hh with
      | nil => exact CapsuleTrace.nil _ _ hs
      | cons _ _ => simp at hl
    | succ l ih =>
      intro p q s t ks ops hl hh hs ht
      cases hh with
      | nil => exact CapsuleTrace.nil _ _ hs
      | @cons p q r s t u k n ks ops hstep htail =>
        have hl' : ks.length ≤ l := by simp at hl; omega
        cases hh : t.active with
        | none =>
          exact CapsuleTrace.outside hs hh hstep (ih hl' htail hh ht)
        | some a =>
          obtain ⟨g,d⟩ := a
          obtain ⟨pt,qt,st,tt,mids,midops,last,o,tail,tailops,hi,he,ht',htr,hks,hops⟩ :=
            htail.until_exit ht hh
          have htlen : tail.length ≤ l := by simp [hks] at hl'; omega
          rw [hks,hops]
          exact CapsuleTrace.capsule hs hstep hi he ht' (ih htlen htr ht' ht)
  exact H L (Nat.le_refl _) tr hstart hend

theorem audit_witness_capsules {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7) (hs : canon xs = start.stack) (hg : canon zs = goal) :
    ∃ ops t, CapsuleTrace xs start ks ops zs t ∧ t.stack = goal := by
  obtain ⟨ops,t,htr,hwalk,ht⟩ := auditTrace tr hv hz hg Reach.init hs.symm
  have hgood := accepting_is_good (walk_reach hwalk Reach.init) ht
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hgood).1).1
  have he : t.active = none := by cases h : t.active <;> simp [h] at hn ⊢
  exact ⟨ops,t,htr.factor_capsules rfl he,ht⟩

end Pancake.Weak

namespace Pancake

theorem applyFlips_filter_short {α : Type} (keep : α → Bool) (pre : List α)
    (ops : List Nat) (short : (pre.filter keep).length ≤ 1) :
    (applyFlips pre ops).filter keep = pre.filter keep := by
  have P := (applyFlips_perm pre ops).filter keep
  cases h : pre.filter keep with
  | nil => exact List.perm_nil.mp (h ▸ P)
  | cons a t =>
    rw [h, List.length_cons] at short
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    exact List.perm_singleton.mp (h ▸ P)

theorem pure_arena_erased {α : Type} (keep : α → Bool) (pre suf : List α)
    (ops : List Nat) (small : ∀ i ∈ ops, i ≤ pre.length)
    (short : (pre.filter keep).length ≤ 1) :
    (applyFlips (pre ++ suf) ops).filter keep = (pre ++ suf).filter keep := by
  rw [applyFlips_append_small pre suf ops small, List.filter_append, List.filter_append,
    applyFlips_filter_short keep pre ops short]

/-- Return at the original detached boundary; the only altered relative order
inside the restored prefix concerns the weak arena, all of which is erased. -/
theorem detached_arena_erased {α : Type} (keep : α → Bool) (pre suf : List α)
    (cap : Nat) (depth : cap ≤ pre.length) (ops : List Nat)
    (small : ∀ i ∈ ops, i ≤ cap) (empty : ((pre.reverse.take cap).filter keep).length = 0) :
    (flip pre.length (applyFlips (flip pre.length (pre ++ suf)) ops)).filter keep =
      (pre ++ suf).filter keep := by
  rw [flip_at_append,applyFlips_append_small pre.reverse suf ops (fun i hi => by
    simp only [List.length_reverse]
    have := small i hi
    omega)]
  have len : (applyFlips pre.reverse ops).length = pre.length := by
    rw [applyFlips_length, List.length_reverse]
  rw [← len,flip_at_append]
  have pre_split : pre.reverse = pre.reverse.take cap ++ pre.reverse.drop cap :=
    (List.take_append_drop _ _).symm
  have hlen : (pre.reverse.take cap).length = cap := by
    rw [List.length_take,List.length_reverse,Nat.min_eq_left depth]
  have ofilter : (applyFlips pre.reverse ops).filter keep = pre.reverse.filter keep := by
    have H := pure_arena_erased keep (pre.reverse.take cap) (pre.reverse.drop cap) ops
      (by simpa only [hlen] using small) (by omega)
    simpa only [List.take_append_drop] using H
  simp only [List.filter_append, List.filter_reverse, ofilter, List.reverse_reverse]

end Pancake

namespace Pancake

theorem flip_map {α β : Type} (f : α → β) (n : Nat) (p : List α) :
    (flip n p).map f = flip n (p.map f) := by
  simp [flip,List.map_append,List.map_reverse,List.map_take,List.map_drop]

theorem applyFlips_map {α β : Type} (f : α → β) (p : List α) (ops : List Nat) :
    (applyFlips p ops).map f = applyFlips (p.map f) ops := by
  induction ops generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [applyFlips_cons,ih,flip_map,applyFlips_cons]

theorem applyFlips_append {α : Type} (p : List α) (ops more : List Nat) :
    applyFlips p (ops ++ more) = applyFlips (applyFlips p ops) more := by
  induction ops generalizing p with
  | nil => rfl
  | cons a t ih => simpa only [List.cons_append,applyFlips_cons] using ih (flip a p)

theorem flip_involution {α : Type} (p : List α) (n : Nat) (bound : n ≤ p.length) :
    flip n (flip n p) = p := by
  have hn : (p.take n).length = n := by simp [Nat.min_eq_left bound]
  have hr : (p.take n).reverse.length = n := by simp [hn]
  unfold flip
  have HH := flip_at_append (p.take n).reverse (p.drop n)
  rw [hr] at HH
  rw [List.reverse_reverse,List.take_append_drop] at HH
  exact HH

end Pancake

namespace Pancake.Weak

theorem AuditedCut.apply {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (h : AuditedCut p s k n q t) : flip n p = q := by
  cases h
  exact flip_at_append _ _

theorem AuditedCut.sourceCert {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (h : AuditedCut p s k n q t) : Reach s ∧ s.bad = false ∧ s.stack = canon p := by
  cases h
  exact ⟨by assumption,by assumption,by assumption⟩

theorem AuditedCut.targetCert {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (h : AuditedCut p s k n q t) : Reach t ∧ t.bad = false ∧ t.stack = canon q := by
  cases h
  exact ⟨by assumption,by assumption,by assumption⟩

theorem AuditedCut.uses_arena {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} {d : Bool} (h : AuditedCut p s k n q t)
    (hs : s.active = some (g,d)) (ht : t.active = some (g,d))
    (det : d = true → (p.filter w).length ≤ 4)
    (pure : d = false → (p.filter (pureArena g)).length ≤ 5) :
    n ≤ if d then 4 else 5 := by
  cases h
  cases d
  · exact pure_middleCut _ _ _ (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
      hs ht (by assumption) (pure rfl)
  · exact detached_middleCut _ _ _ (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
      hs ht (by assumption) (det rfl)

theorem Inside.uses_arena {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat} (h : Inside g d p s ks ops q t)
    (det : d = true → (p.filter w).length ≤ 4)
    (pure : d = false → (p.filter (pureArena g)).length ≤ 5) :
    ∀ n ∈ ops, n ≤ if d then 4 else 5 := by
  induction h with
  | nil => simp
  | @cons p q r s t u k n ks ops ha hcut hi ih =>
    intro i hi'
    rcases List.mem_cons.mp hi' with rfl | hm
    · exact hcut.uses_arena ha hi.from_active det pure
    · have hp := flip_perm n p
      rw [hcut.apply] at hp
      exact ih (fun hb => by rw [(hp.filter w).length_eq]; exact det hb)
        (fun hb => by rw [(hp.filter (pureArena g)).length_eq]; exact pure hb) i hm

theorem AuditedCut.enter_detached {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} (c : AuditedCut p s k n q t)
    (hs : s.active = none) (ht : t.active = some (g,true)) :
    4 ≤ n ∧ k.below = g ∧ (p.drop n).head? = some g := by
  have ph := c.phase
  rw [cutPhase,hs,ht] at ph
  simp only [if_true,Bool.and_eq_true_iff,beq_iff_eq] at ph
  have hb : k.below = g := ph.2.1
  cases c with
  | mk hh hx hy rs rt bs bt ss st cls =>
    rw [hb] at hy
    exact ⟨detachedEntry_depth _ _ _ hy (by simpa [hb] using ph.2.2)
      rt bt st ht,hb,by simpa using hy⟩

theorem AuditedCut.exit_detached {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} (c : AuditedCut p s k n q t)
    (hs : s.active = some (g,true)) (ht : t.active = none) :
    (p.drop n).head? = some g := by
  have ph := c.phase
  rw [cutPhase,hs,ht] at ph
  simp only [if_true,Bool.and_eq_true_iff,beq_iff_eq] at ph
  have hb : k.below = g := ph.2.1
  cases c with
  | mk hh hx hy rs rt bs bt ss st cls =>
    rw [hb] at hy
    simpa using hy

theorem AuditedCut.enter_pure {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} (c : AuditedCut p s k n q t)
    (hs : s.active = none) (ht : t.active = some (g,false))
    (count : (q.filter (pureArena g)).length ≤ 5) : n ≤ 5 := by
  have ph := c.phase
  rw [cutPhase,hs,ht] at ph
  simp only [Bool.false_eq_true,if_false,Bool.and_eq_true_iff,beq_iff_eq] at ph
  have hh : k.oldHead = g := ph.2.1
  cases c with
  | mk h hx hy rs rt bs bt ss st cls =>
    exact physical_pureEnter_bounded _ _ _ rt bt st ht h hh count

theorem AuditedCut.exit_pure {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    {g : Nat} (c : AuditedCut p s k n q t)
    (hs : s.active = some (g,false)) (ht : t.active = none)
    (count : (p.filter (pureArena g)).length ≤ 5) : n ≤ 5 := by
  have ph := c.phase
  rw [cutPhase,hs,ht] at ph
  simp only [Bool.false_eq_true,if_false,Bool.and_eq_true_iff,beq_iff_eq] at ph
  have hh : k.pivot = g := ph.2.1
  cases c with
  | mk h hx hy rs rt bs bt ss st cls =>
    exact physical_pureExit_bounded _ _ _ rs bs ss hs hx hh count

end Pancake.Weak

namespace Pancake.Weak

/-- Sufficient local size bounds on raw-token arenas, preserved by permutation
and satisfied by relabeling physical permutations of the witness. -/
def arenaBounds (p : List Nat) (g : Nat) : Prop :=
  (p.filter w).length ≤ 4 ∧ (p.filter (pureArena g)).length ≤ 5 ∧ p.count g ≤ 1

theorem arenaBounds_of_perm {p q : List Nat} (perm : q.Perm p) (g : Nat)
    (bounds : arenaBounds p g) : arenaBounds q g := by
  obtain ⟨a,b,c⟩ := bounds
  exact ⟨(perm.filter w).length_eq.symm ▸ a,
    (perm.filter (pureArena g)).length_eq.symm ▸ b,
    (perm.count_eq g).symm ▸ c⟩

theorem mapped_prefix_arena {α : Type} (f : α → Nat) (p : List α) (cap : Nat)
    (pred : Nat → Bool) (hp : ∀ x ∈ (p.map f).take cap, pred x = true) :
    ∀ x ∈ p.take cap, pred (f x) = true := by
  intro a ha
  apply hp
  rw [← List.map_take]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem mapped_length_filter_guard {α : Type} (f : α → Nat) (p : List α) (g : Nat) :
    (p.filter (fun x => f x == g)).length = (p.map f).count g := by
  induction p with
  | nil => rfl
  | cons a t ih => by_cases h : f a = g <;> simp [h,ih,List.count_cons]

theorem filter_len_le_filter_len {α : Type} (f g : α → Bool) (p : List α)
    (imp : ∀ x ∈ p, f x = true → g x = true) :
    (p.filter f).length ≤ (p.filter g).length := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have H := ih (fun x hx => imp x (by simp [hx]))
    cases hf : f a with
    | false =>
      cases hg : g a <;> simp [hf,hg] <;> omega
    | true =>
      have hg := imp a (by simp) hf
      simp [hf,hg]
      omega

/-- A matched excursion erases to the empty trace on concrete physical labels,
not merely on wildcard-identified tokens. The supplied label map aligns the
concrete stack with the already-audited raw token history. -/
theorem matched_capsule_erases {α : Type} (f : α → Nat) (keep : α → Bool)
    (hw : ∀ a, w (f a) = true → keep a = false)
    (P : List α) {p q r v : List Nat} (identity : P.map f = p)
    {s t u out : State} {entry exit : Cut Nat} {n m g : Nat} {d : Bool}
    {mid : List (Cut Nat)} {ops : List Nat}
    (entryCut : AuditedCut p s entry n q t)
    (midCuts : Inside g d q t mid ops r u)
    (exitCut : AuditedCut r u exit m v out)
    (hs : s.active = none) (ho : out.active = none)
    (bounds : arenaBounds p g) :
    (applyFlips P (n :: (ops ++ [m]))).filter keep = P.filter keep := by
  have pq : q.Perm p := entryCut.apply ▸ flip_perm n p
  have rq : r.Perm q := midCuts.trace.apply ▸ applyFlips_perm q ops
  have bq := arenaBounds_of_perm pq g bounds
  have br := arenaBounds_of_perm rq g bq
  have ha := midCuts.from_active
  have hz := midCuts.to_active
  have bounded := midCuts.uses_arena (fun _ => bq.1) (fun _ => bq.2.1)
  have Aq : (flip n P).map f = q := by rw [flip_map,identity,entryCut.apply]
  have hlen : n ≤ P.length := by
    have H : P.length = p.length := by rw [← identity, List.length_map]
    rw [H]
    cases entryCut
    simp
  obtain ⟨rt,bt,st⟩ := entryCut.targetCert
  cases d
  · have hn := entryCut.enter_pure hs ha bq.2.1
    have hm := exitCut.exit_pure hz ho br.2.1
    obtain ⟨hl,_,hA⟩ := actual_pure_top5 rt bt st ha
    let B := flip n P
    have hb : (B.take 5).length = 5 := by
      have hh := congrArg List.length Aq
      have hh' : B.length = q.length := by simpa [B] using hh
      simpa only [List.length_take,hh'] using hl
    have hx : ∀ x ∈ B.take 5, w (f x) = true ∨ f x = g := by
      intro x hx
      apply hA
      rw [← Aq, ← List.map_take]
      exact List.mem_map.mpr ⟨_,hx,rfl⟩
    have hshort : ((B.take 5).filter keep).length ≤ 1 := by
      have hsubset := filter_len_le_filter_len keep (fun x => f x == g) (B.take 5) (by
        intro a he hk
        rcases hx a he with hh | hh
        · rw [hw _ hh] at hk
          contradiction
        · simp [hh])
      rw [mapped_length_filter_guard, List.map_take] at hsubset
      change ((B.take 5).filter keep).length ≤ ((B.map f).take 5).count g at hsubset
      rw [show B.map f = q from Aq] at hsubset
      have hh := congrArg (List.count g) (List.take_append_drop 5 q)
      rw [List.count_append] at hh
      have hq := bq.2.2
      omega
    have hsuf : B = B.take 5 ++ B.drop 5 := (List.take_append_drop _ _).symm
    have stable (ms : List Nat) (small : ∀ i ∈ ms, i ≤ 5) :
        (applyFlips B ms).filter keep = B.filter keep := by
      have H := pure_arena_erased keep (B.take 5) (B.drop 5) ms (by simpa only [hb] using small) hshort
      simpa only [List.take_append_drop] using H
    have ret := stable (ops ++ [m]) (by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact bounded i hi
      · have : i = m := List.mem_singleton.mp hi
        rwa [this])
    have inv := stable [n] (by
      intro i hi
      have : i = n := List.mem_singleton.mp hi
      rwa [this])
    change (flip n (flip n P)).filter keep = B.filter keep at inv
    rw [flip_involution P n hlen] at inv
    rw [applyFlips_cons,ret,inv]
  · have he := entryCut.enter_detached hs ha
    have hsuf := exitCut.exit_detached hz ho
    have pre : (p.take n).length = n := by
      have hP : P.length = p.length := by rw [← identity, List.length_map]
      simpa [Nat.min_eq_left (hP ▸ hlen)]
    have cut_same := detachedCut_before_exit_same (p.take n) (p.drop n) (r.take m) (r.drop m) g ops
      (by rw [pre]; exact he.1) (by exact bounded) he.2.2 hsuf (by
        rw [List.take_append_drop,← midCuts.trace.apply]
        congr 1
        exact entryCut.apply) (by simpa using br.2.2)
    have hM : (r.take m).length = m := by
      have H : m ≤ r.length := by cases exitCut; simp
      simp [Nat.min_eq_left H]
    rw [hM,pre] at cut_same
    subst m
    obtain ⟨_,hA⟩ := actual_detached_top4 rt bt st ha
    have hn' : (P.take n).length = n := by simp [Nat.min_eq_left hlen]
    have no_keep : (((P.take n).reverse.take 4).filter keep).length = 0 := by
      suffices hh : ((P.take n).reverse.take 4).filter keep = [] by simp [hh]
      apply List.filter_eq_nil_iff.mpr
      intro a ha'
      have hhit : f a ∈ q.take 4 := by
        rw [← Aq, ← List.map_take]
        refine List.mem_map.mpr ⟨a,?_,rfl⟩
        unfold flip
        rwa [List.take_append_of_le_length (by simp [hn',he.1])]
      simp [hw _ (hA _ hhit)]
    have H := detached_arena_erased keep (P.take n) (P.drop n) 4
      (by rw [hn'];exact he.1) ops bounded no_keep
    rw [hn',List.take_append_drop] at H
    rw [applyFlips_cons, applyFlips_append]
    exact H

end Pancake.Weak

namespace Pancake.Weak

/-- Run compression removes only wildcard labels. -/
theorem canon_preserves_selected (p : List Nat) (f : Nat → Bool) (hf : f 6 = false) :
    (canon p).filter f = p.filter f := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    rw [canon_cons]
    by_cases h : (x == 6 && t.head? == some 6) = true
    · have hx : x = 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
      have hh : (canon t).head? = some 6 := by
        rw [canon_head]
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      subst x
      rw [if_pos h]
      cases he : canon t with
      | nil => simp [he] at hh
      | cons a xs =>
        have ha : a = 6 := by simpa [he] using hh
        subst a
        rw [he] at ih
        simpa [hf] using ih
    · rw [if_neg h]
      simp only [List.filter_cons,ih]

theorem initial_arenaBounds {p : List Nat} (h : canon p = start.stack)
    (g : Nat) (guard : g = 0 ∨ g = 5) : arenaBounds p g := by
  rcases guard with rfl | rfl <;>
    unfold arenaBounds <;>
    rw [← canon_preserves_selected p w (by decide),
      ← canon_preserves_selected p (pureArena _) (by decide),
      List.count_eq_countP,List.countP_eq_length_filter,
      ← canon_preserves_selected p (fun x => x == _) (by decide),h] <;> decide

private def validGuard (s : State) : Bool :=
  s.bad || s.active.all (fun ⟨g,_⟩ => g == 0 || g == 5)

set_option maxHeartbeats 0 in
private theorem guardCertificate : checkInvariant validGuard = true := by native_decide

theorem reached_guard {s : State} {g : Nat} {d : Bool} (hr : Reach s) (hb : s.bad = false)
    (h : s.active = some (g,d)) : g = 0 ∨ g = 5 := by
  have H := reach_invariant guardCertificate hr
  simpa [validGuard,hb,h] using H

theorem Inside.allTouches {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat} (h : Inside g d p s ks ops q t) :
    ∀ k ∈ ks, touchesBlock k = true := by
  induction h with
  | nil => simp
  | cons ha hc ht ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | he
    · exact (hc.active_phase_constant ha ht.from_active).2.2
    · exact ih k he

theorem CapsuleTrace.length_eq {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : CapsuleTrace p s ks ops q t) : ops.length = ks.length := by
  induction tr with
  | nil => rfl
  | outside _ _ _ _ ih => simp [ih]
  | capsule _ _ mid _ _ _ ih => simp [mid.trace.length_eq, ih]

/-- Erase every capsule in one weak block, and only its weak-touching cuts.
This is on the physical labeled stack, for an arbitrary retained-label filter. -/
theorem CapsuleTrace.toEraseTrace
    {α : Type} (f : α → Nat) (keep : α → Bool)
    (hw : ∀ a, w (f a) = true → keep a = false)
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : CapsuleTrace p s ks ops q t)
    (bound : ∀ g, g = 0 ∨ g = 5 → arenaBounds p g)
    (P : List α) (hmap : P.map f = p) :
    EraseTrace keep P (applyFlips P ops) ks.length (touchingCuts ks) := by
  induction tr generalizing P with
  | nil => exact EraseTrace.nil _
  | @outside p q r s t u k n ks ops ha hb cut tail ih =>
    have H := flip_perm n p
    rw [cut.apply] at H
    have Hmap : (flip n P).map f = q := by rw [flip_map,hmap,cut.apply]
    have HH := ih (fun g hg => arenaBounds_of_perm H g (bound g hg)) _ Hmap
    have hu := cut.inactive_untouched ha hb
    have Htouch : touchingCuts (k :: ks) = touchingCuts ks := by
      simp [touchingCuts,hu]
    rw [Htouch,applyFlips_cons]
    exact EraseTrace.keepFlip n HH
  | @capsule p q r v dst s t u a b first last n m g d mid tail midops tailops
      hs ent hc ret he rest ih =>
    have hsin := hc.from_active
    have hsout := hc.to_active
    obtain ⟨re,bb,st⟩ := ent.targetCert
    have hguard := reached_guard re bb hsin
    let eraseOps := n :: (midops ++ [m])
    have erased := matched_capsule_erases f keep hw P hmap ent hc ret hs he (bound g hguard)
    have hstep : applyFlips p eraseOps = v := by
      dsimp [eraseOps]
      rw [ent.apply,applyFlips_append,hc.trace.apply]
      exact ret.apply
    have hp := applyFlips_perm p eraseOps
    rw [hstep] at hp
    have hpmap : (applyFlips P eraseOps).map f = v := by
      rw [applyFlips_map,hmap,hstep]
    have ih' := ih (fun j hj => arenaBounds_of_perm hp j (bound j hj)) _ hpmap
    have goalLen : (first :: (mid ++ last :: tail)).length = tail.length + eraseOps.length := by
      simp [eraseOps,hc.trace.length_eq]
      omega
    have truth : mid.filter touchesBlock = mid := List.filter_eq_self.mpr hc.allTouches
    have touchlen : touchingCuts (first :: (mid ++ last :: tail)) =
        touchingCuts tail + eraseOps.length := by
      simp [touchingCuts,truth,ent.entry_touch hs hsin,ret.exit_touch hsout he,
        eraseOps,hc.trace.length_eq]
      omega
    rw [goalLen,touchlen]
    have heq : (n :: (midops ++ m :: tailops)) = eraseOps ++ tailops := by simp [eraseOps,List.append_assoc]
    rw [heq, applyFlips_append]
    exact EraseTrace.eraseCap eraseOps erased ih'

end Pancake.Weak
