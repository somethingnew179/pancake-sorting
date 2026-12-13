import WeakVisitHistory

namespace Pancake.Weak

/-- Extends wildcard-free lifting from a prefix to an arbitrary contiguous
subword, without requiring the unreduced exterior prefix to be wildcard-free. -/
theorem canonAux_wildcard_free_subword {p front middle back : List Nat} (prev : Bool)
    (h : canonAux prev p = front ++ middle ++ back) (h6 : 6 ∉ middle) :
    ∃ a b, p = a ++ middle ++ b := by
  induction p generalizing prev front with
  | nil =>
      have hh : front = [] ∧ middle = [] ∧ back = [] := by simpa [canonAux,List.append_eq_nil_iff] using h
      have hm := hh.2.1
      subst middle
      exact ⟨[],[],rfl⟩
  | cons x xs ih =>
      by_cases hx : x = 6
      · subst x
        cases prev
        · change 6 :: canonAux true xs = front ++ middle ++ back at h
          cases front with
          | nil =>
              cases middle with
              | nil => exact ⟨6::xs,[],by simp⟩
              | cons y ys =>
                  have he : 6 = y := by simpa only [List.nil_append,List.cons_append] using (List.cons.inj h).1
                  subst y
                  exact False.elim (h6 (by simp))
          | cons y ys =>
              have ht : canonAux true xs = ys ++ middle ++ back := (List.cons.inj h).2
              obtain ⟨a,b,he⟩ := ih true ht
              exact ⟨6::a,b,by simp [he]⟩
        · change canonAux true xs = front ++ middle ++ back at h
          obtain ⟨a,b,he⟩ := ih true h
          exact ⟨6::a,b,by simp [he]⟩
      · have hb : (x == 6) = false := Bool.eq_false_iff.mpr (fun k => hx (beq_iff_eq.mp k))
        simp only [canonAux,hb,Bool.false_eq_true,if_false] at h
        cases front with
        | nil =>
          have he : canon (x::xs) = middle ++ back := by simpa [canon,canonAux,hb] using h
          obtain ⟨tail,ht⟩ := canon_wildcard_free_prefix he h6
          exact ⟨[],tail,ht⟩
        | cons a as =>
          have he := (List.cons.inj h).2
          obtain ⟨u,v,hh⟩ := ih false he
          exact ⟨x::u,v,by simp [hh]⟩

def stitchWindow (p : List Nat) (j : Nat) : Bool :=
  let sub := p.drop j
  let g := getToken sub 0
  ((g == 0) || (g == 5)) && (getToken sub 5 == otherGuard g) &&
    ((sub.drop 1).take 4).all w

def outsideStitch (s : State) : Bool :=
  !s.active.isNone || (List.range s.stack.length).any (stitchWindow s.stack)

set_option maxHeartbeats 0 in
private theorem outsideStitchCertificate :
    checkInvariant (fun s => s.bad || outsideStitch s) = true := by native_decide

theorem reached_outsideStitch {s : State} (rs : Reach s) (hgood : s.bad = false)
    (inactive : s.active = none) : (List.range s.stack.length).any (stitchWindow s.stack) = true := by
  simpa [hgood,outsideStitch,inactive] using reach_invariant outsideStitchCertificate rs

end Pancake.Weak

namespace Pancake.Weak

/-- At every inactive physical state the two guards still flank the complete
four-pancake block, in one of the two orientations. -/
theorem inactive_physical_stitch {s : State} (rs : Reach s) (hgood : s.bad = false)
    (inactive : s.active = none) {p : List Nat} (hstack : s.stack = canon p) :
    ∃ a b body g, p = a ++ ([g] ++ body ++ [otherGuard g]) ++ b ∧
      (g = 0 ∨ g = 5) ∧ body.length = 4 ∧ ∀ x ∈ body, w x = true := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (reached_outsideStitch rs hgood inactive)
  let sub := s.stack.drop j
  let g := getToken sub 0
  let body := (sub.drop 1).take 4
  have H : (((g == 0) || (g == 5)) && (getToken sub 5 == otherGuard g) &&
      body.all w) = true := hj
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at H
  obtain ⟨⟨hg,hend⟩,hbody⟩ := H
  have hlen : 5 < sub.length := by
    apply Nat.lt_of_not_ge
    intro hn
    have Hnone : sub[5]? = none := List.getElem?_eq_none (by omega)
    rw [getToken,Hnone] at hend
    rcases hg with he|he <;> simp [he,otherGuard] at hend
  have hpref : sub.take 6 = [g] ++ body ++ [otherGuard g] := by
    have last : sub[5] = otherGuard g := by simpa [getToken,List.getElem?_eq_getElem hlen] using hend
    rw [show 6=5+1 by rfl,List.take_succ_eq_append_getElem hlen,last]
    unfold g body
    cases hp : sub with
    | nil => simp [hp] at hlen
    | cons hd tl => simp [hp,getToken]
  have hbl : body.length = 4 := by
    dsimp [body]
    rw [List.length_take,List.length_drop]
    omega
  have hno : 6 ∉ [g] ++ body ++ [otherGuard g] := by
    intro h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with (h | h) | h
    · rcases hg with z|z <;> omega
    · have h' := hbody 6 h
      contradiction
    · rcases hg with z|z <;> simp [z,otherGuard] at h
  have hw : canon p = s.stack.take j ++ ([g] ++ body ++ [otherGuard g]) ++ sub.drop 6 := by
    rw [← hstack, ← hpref, List.append_assoc, List.take_append_drop]
    exact (List.take_append_drop j s.stack).symm
  obtain ⟨a,b,he⟩ := canonAux_wildcard_free_subword false hw hno
  exact ⟨a,b,body,g,he,hg,hbl,hbody⟩

theorem AuditedCut.untouched_inactive {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (cut : AuditedCut p s k n q t) (h : touchesBlock k = false) :
    s.active = none ∧ t.active = none := by
  have ph := cut.phase
  cases hs : s.active <;> cases ht : t.active
  · exact ⟨rfl,rfl⟩
  · rename_i gd
    obtain ⟨g,d⟩ := gd
    have hh := cut.entry_touch hs ht
    simp [h] at hh
  · rename_i gd
    obtain ⟨g,d⟩ := gd
    have hh := cut.exit_touch hs ht
    simp [h] at hh
  · rename_i gd ge
    obtain ⟨g,d⟩ := gd
    obtain ⟨g',d'⟩ := ge
    obtain ⟨_,_,hh⟩ := cut.active_phase_constant hs ht
    simp [h] at hh

/-- Every retained (untouched) physical cut has both endpoints outside the
selected block's capsules, with contiguous guard-body-guard windows. -/
theorem AuditedCut.untouched_stitch {p q : List Nat} {s t : State} {k : Cut Nat} {n : Nat}
    (cut : AuditedCut p s k n q t) (h : touchesBlock k = false) :
    (∃ a b body g, p = a ++ ([g] ++ body ++ [otherGuard g]) ++ b ∧
      (g = 0 ∨ g = 5) ∧ body.length = 4 ∧ ∀ x ∈ body, w x = true) ∧
    (∃ a b body g, q = a ++ ([g] ++ body ++ [otherGuard g]) ++ b ∧
      (g = 0 ∨ g = 5) ∧ body.length = 4 ∧ ∀ x ∈ body, w x = true) := by
  obtain ⟨hs,ht⟩ := cut.untouched_inactive h
  obtain ⟨rs,bs,ss⟩ := cut.sourceCert
  obtain ⟨rt,bt,st⟩ := cut.targetCert
  exact ⟨inactive_physical_stitch rs bs hs ss,inactive_physical_stitch rt bt ht st⟩

end Pancake.Weak

namespace Pancake

/-- Each projected reversal is a genuine retained physical flip with both
endpoint states projected in sync. Deleted capsules do not create an
unmatched intermediate reduced vertex. -/
theorem ErasePlan.scan_cut_at {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {mask : List Bool} (plan : ErasePlan keep p ops mask)
    (j : Nat) (hj : j < (scanErase keep p ops mask).length) :
    ∃ k, mask[k]? = some false ∧ k < ops.length ∧
      applyFlips (p.filter keep) ((scanErase keep p ops mask).take j) =
        (applyFlips p (ops.take k)).filter keep ∧
      applyFlips (p.filter keep) ((scanErase keep p ops mask).take (j+1)) =
        (applyFlips p (ops.take (k+1))).filter keep := by
  induction plan generalizing j with
  | nil => simp [scanErase] at hj
  | @keepFlip p ops mask n rest ih =>
      let a := ((p.take n).filter keep).length
      let S := scanErase keep (flip n p) ops mask
      change j < (a::S).length at hj
      change ∃ k, (false::mask)[k]? = some false ∧ k < (n::ops).length ∧
        applyFlips (p.filter keep) ((a::S).take j) = (applyFlips p ((n::ops).take k)).filter keep ∧
        applyFlips (p.filter keep) ((a::S).take (j+1)) = (applyFlips p ((n::ops).take (k+1))).filter keep
      have hh : flip a (p.filter keep) = (flip n p).filter keep := by
        exact (filter_flip keep n p).symm
      cases j with
      | zero => exact ⟨0,rfl,by simp,rfl,hh⟩
      | succ j =>
        obtain ⟨k,hk,hkn,hpre,hpost⟩ := ih j (by simp at hj; exact hj)
        refine ⟨k+1,?_,by simp; omega,?_,?_⟩
        · simpa only [List.getElem?_cons_succ] using hk
        · simp only [List.take_succ_cons,applyFlips_cons,hh]
          exact hpre
        · simp only [List.take_succ_cons,applyFlips_cons,hh]
          exact hpost
  | @eraseCap p more rest mask n stable tail ih =>
      let cap := n::more
      let p' := applyFlips p cap
      let S := scanErase keep p' rest mask
      have hScan : scanErase keep p (cap++rest) (List.replicate cap.length true++mask) = S :=
        scanErase_suppress keep p cap rest mask
      change j < (scanErase keep p (cap++rest) (List.replicate cap.length true++mask)).length at hj
      rw [hScan] at hj
      change ∃ k, (List.replicate cap.length true++mask)[k]? = some false ∧
        k < (cap++rest).length ∧
        applyFlips (p.filter keep)
          ((scanErase keep p (cap++rest) (List.replicate cap.length true++mask)).take j) =
            (applyFlips p ((cap++rest).take k)).filter keep ∧
        applyFlips (p.filter keep)
          ((scanErase keep p (cap++rest) (List.replicate cap.length true++mask)).take (j+1)) =
            (applyFlips p ((cap++rest).take (k+1))).filter keep
      rw [hScan]
      obtain ⟨k,hk,hkn,hpre,hpost⟩ := ih j hj
      have stable' : p'.filter keep = p.filter keep := stable
      refine ⟨cap.length+k,?_,by simp; omega,?_,?_⟩
      · rw [List.getElem?_append_right (by simp)]
        simp only [List.length_replicate]
        rw [show cap.length+k-cap.length = k by omega]
        exact hk
      · rw [List.take_append,applyFlips_append_ops,← stable']
        exact hpre
      · rw [Nat.add_assoc,List.take_append,applyFlips_append_ops,← stable']
        exact hpost

end Pancake

namespace Pancake.Weak

/-- Locate a physical operation in an audited trace, retaining the actual
pre/post lists, cut size and cut classification at that index. -/
theorem AuditedTrace.cut_at {p q : List Nat} {s t : State} {ks : List (Cut Nat)}
    {ops : List Nat} (tr : AuditedTrace p s ks ops q t) (j : Nat) (hj : j < ops.length) :
    ∃ u v k n, ks[j]? = some k ∧ ops[j]? = some n ∧
      AuditedCut (applyFlips p (ops.take j)) u k n (applyFlips p (ops.take (j+1))) v := by
  induction tr generalizing j with
  | nil => simp at hj
  | @cons p q r s u t k n ks ops h tail ih =>
    cases j with
    | zero =>
      refine ⟨s,u,k,n,rfl,rfl,?_⟩
      simpa only [List.take_zero,List.take_succ_cons,applyFlips_cons,h.apply] using h
    | succ j =>
      have hlen : j < ops.length := by simpa using hj
      obtain ⟨a,b,c,o,hk,ho,hstep⟩ := ih j hlen
      exact ⟨a,b,c,o,hk,ho,by simpa only [List.take_succ_cons,applyFlips_cons,h.apply] using hstep⟩

end Pancake.Weak

namespace Pancake.Weak

/-- Adjacency of the two consecutive sewn ranks, in either orientation, at
an arbitrary height in the reduced stack. -/
def HasSewnStitch (b : Nat) (p : List Nat) : Prop :=
  ∃ l r, p = l ++ [b+8,b+9] ++ r ∨ p = l ++ [b+9,b+8] ++ r

theorem stitch_after_rankMap (m : Nat) (is : List Nat) (i : Nat)
    (hi : i ∈ is) (hm : i < m) (P : List Nat)
    (h : ∃ a b body g, P.map (weakLabel i (13*m)) = a ++ ([g] ++ body ++ [otherGuard g]) ++ b ∧
      (g = 0 ∨ g = 5) ∧ body.length = 4 ∧ ∀ x ∈ body, w x = true) :
    HasSewnStitch (reducedSize ((witnessFlags m is).take i))
      (P.filterMap (rankMap 0 0 (witnessFlags m is))) := by
  let f := weakLabel i (13*m)
  obtain ⟨a,b,body,g,hp,hg,hlen,hw⟩ := h
  change P.map f = _ at hp
  rw [List.append_assoc] at hp
  obtain ⟨A,R,hP,_,hR⟩ := List.map_eq_append_iff.mp hp
  have hR' : R.map f = g :: (body ++ (otherGuard g :: b)) := by simpa [List.append_assoc] using hR
  obtain ⟨left,S,rfl,hleft,hS⟩ := List.map_eq_cons_iff.mp hR'
  obtain ⟨B,T,hS',hB,hT⟩ := List.map_eq_append_iff.mp hS
  obtain ⟨right,U,rfl,hright,_⟩ := List.map_eq_cons_iff.mp hT
  let fs := witnessFlags m is
  let front := fs.take i
  let back := fs.drop (i+1)
  let rank := rankMap 0 0 fs
  obtain ⟨hfs,hfront⟩ := flags_split m is i hi hm
  change fs = front ++ true::back at hfs
  change front.length = i at hfront
  have br : ∀ a ∈ B, 13 * front.length + 9 ≤ a ∧ a ≤ 13 * front.length + 12 := by
    intro x hx
    have H := weak_if_body i (13*m) x (hw _ (hB ▸ List.mem_map.mpr ⟨x,hx,rfl⟩))
    simpa [hfront] using H
  have hrank : rank = rankMap 0 0 (front ++ true::back) := congrArg (rankMap 0 0) hfs
  refine ⟨A.filterMap rank,U.filterMap rank,?_⟩
  rw [hP,hS',List.filterMap_append]
  rcases hg with he|he
  · have hl := weakLabel_named_exact (hleft.trans he) (by decide)
    have hr := weakLabel_named_exact (hright.trans (by simp [he,otherGuard])) (g:=5) (by decide)
    left
    change List.filterMap rank A ++ List.filterMap rank (left :: (B ++ right :: U)) = _
    rw [hl,hr,hrank]
    have h8 : 13*i+8+0 = 13*front.length+8 := by omega
    have h13 : 13*front.length+8+5 = 13*front.length+13 := by omega
    rw [h8,h13]
    have H := stitch_positive_head front back U B br
    simpa only [hrank,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (List.append (A.filterMap (rankMap 0 0 (front ++ true::back)))) H
  · have hl := weakLabel_named_exact (hleft.trans he) (by decide)
    have hr := weakLabel_named_exact (hright.trans (by simp [he,otherGuard])) (g:=0) (by decide)
    right
    change List.filterMap rank A ++ List.filterMap rank (left :: (B ++ right :: U)) = _
    rw [hl,hr,hrank]
    have h8 : 13*i+8+0 = 13*front.length+8 := by omega
    have h13 : 13*front.length+8+5 = 13*front.length+13 := by omega
    rw [h8,h13]
    have H := stitch_negative_head front back U B br
    simpa only [hrank,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (List.append (A.filterMap (rankMap 0 0 (front ++ true::back)))) H

end Pancake.Weak

namespace Pancake.Weak

/-- The selected stitches are physically present on both sides of every
reduced flip. In particular this is a single common ranked path for *all*
stitches, not a separately chosen projection for each block. -/
theorem witness_canonical_cut_stitches
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (i : Nat) (hi : i ∈ is) (j : Nat) (hj : j < (witnessCanonicalOps m is ks ops).length) :
    let fs := witnessFlags m is
    let stack := (witness m ++ [13*m]).filterMap (rankMap 0 0 fs)
    let qs := witnessCanonicalOps m is ks ops
    let b := reducedSize (fs.take i)
    HasSewnStitch b (applyFlips stack (qs.take j)) ∧
    HasSewnStitch b (applyFlips stack (qs.take (j+1))) := by
  dsimp only
  let f := rankMap 0 0 (witnessFlags m is)
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  obtain ⟨index,hmask,hilen,hpre,hpost⟩ := plan.scan_cut_at j hj
  let label := weakLabel i (13*m)
  obtain ⟨hl,hm⟩ := indices i hi
  have he : m = i+2+(m-(i+2)) := by omega
  have hstart := weak_witness_source i (m-(i+2)) hl m he
  have hgoal := weak_witness_goal i m hm
  have hsuf : ((List.range (13*m) ++ [13*m]).map label).getLast? = some 7 := by
    simp [label,List.map_append,List.getLast?_append,weakLabel]
  have htotal : weakRawTotal (ks.map (relabelCut label)) = 0 :=
    (witness_weak_fee_agrees i m hl hm ks).symm.trans (zero i hi)
  have hvalid := weakRaw_zero_valid _ htotal
  have htr := tr.map label
  change SizedTrace _ _ (ks.map (relabelCut label)) ops at htr
  obtain ⟨t,audit,_,_⟩ := auditSizedTrace htr hvalid hsuf hgoal Reach.init hstart.symm
  obtain ⟨u,v,k,n,hk,_,hc⟩ := audit.cut_at index hilen
  rw [List.getElem?_map] at hk hmask
  have wtouch : touchesBlock k = false := by
    cases ex : ks[index]? with
    | none => simp [ex] at hk
    | some seen =>
      have he : relabelCut label seen = k := by simpa [ex] using hk
      have hh : is.any (fun i => touchWitness m i seen) = false := by simpa [ex] using hmask
      have hx := (List.any_eq_false.mp hh) i hi
      simpa only [← he,touchWitness,label] using Bool.eq_false_iff.mpr hx
  obtain ⟨L,R⟩ := hc.untouched_stitch wtouch
  rw [← applyFlips_map] at L R
  unfold witnessCanonicalOps
  rw [applyFlips_commute_rank f keep _ _ _ hpre rfl,applyFlips_commute_rank f keep _ _ _ hpost rfl]
  exact ⟨stitch_after_rankMap m is i hi (by omega) _ L,
    stitch_after_rankMap m is i hi (by omega) _ R⟩

end Pancake.Weak
