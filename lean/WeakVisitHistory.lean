import WeakMarkerShape
import WeakReduced
import ScanErase

namespace Pancake.Weak

/-- At every physical vertex strictly inside a capsule the head is a deleted
weak label, not a guard or an exterior label. -/
theorem Inside.prefix_weak_head {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : Inside g d p s ks ops q t) (ht : Reach t) (hb : t.bad = false)
    (hs : t.stack = canon q) (pre post : List Nat) (hop : ops = pre ++ post) :
    w (getToken (canon (applyFlips p pre)) 0) = true := by
  induction tr generalizing pre post with
  | nil p s ha =>
      have he : pre = [] := by simpa using (List.append_eq_nil_iff.mp hop.symm).1
      subst pre
      rw [show applyFlips p [] = p by rfl, ← hs]
      exact goodPhase_head ht hb ha
  | @cons p q r s u t k n ks ops ha hc tail ih =>
      cases pre with
      | nil =>
          obtain ⟨hr, hg, hstack⟩ := hc.sourceCert
          rw [show applyFlips p [] = p by rfl, ← hstack]
          exact goodPhase_head hr hg ha
      | cons a pre =>
          obtain ⟨rfl, hp⟩ := List.cons.inj hop
          rw [applyFlips_cons,hc.apply]
          exact ih ht hb hs pre post hp

theorem getToken_canon_map_of_head {α : Type} (f : α → Nat) (P : List α) (a : α)
    (h : P.head? = some a) : getToken (canon (P.map f)) 0 = f a := by
  unfold getToken
  rw [← List.head?_eq_getElem?, canon_head, List.head?_map,h]
  rfl

/-- A retained physical head cannot be strictly inside any deleted capsule.
Consequently the canonical mask restricted to that prefix is already a sound
erasure plan; no operations from after the vertex have been borrowed. -/
theorem CapsuleTrace.plan_prefix_at_retained_head
    {α : Type} (f : α → Nat) (keep : α → Bool)
    (hw : ∀ a, w (f a) = true → keep a = false)
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : CapsuleTrace p s ks ops q t)
    (bound : ∀ g, g = 0 ∨ g = 5 → arenaBounds p g)
    (P : List α) (hmap : P.map f = p) (j : Nat) (hj : j ≤ ops.length)
    (a : α) (ha : (applyFlips P (ops.take j)).head? = some a) (hkeep : keep a = true) :
    ErasePlan keep P (ops.take j) ((ks.take j).map touchesBlock) := by
  induction tr generalizing P j with
  | nil => simp only [List.take_nil, List.map_nil]; exact ErasePlan.nil _
  | @outside p q r s t u k n ks ops hsi hti cut tail ih =>
      cases j with
      | zero => exact ErasePlan.nil _
      | succ j =>
          have perm : q.Perm p := cut.apply ▸ flip_perm n p
          have hmap' : (flip n P).map f = q := by rw [flip_map,hmap,cut.apply]
          have hu := cut.inactive_untouched hsi hti
          simp only [List.take_succ_cons,applyFlips_cons] at ha
          have sub := ih (fun g hg => arenaBounds_of_perm perm g (bound g hg))
            (flip n P) hmap' j (by simpa using hj) ha
          simpa only [List.take_succ_cons,List.map_cons,hu] using ErasePlan.keepFlip n sub
  | @capsule p q r v dst s t u b c first last n m g d mid tail midops tailops
      hs ent hc ret he rest ih =>
      cases j with
      | zero => exact ErasePlan.nil _
      | succ j =>
          by_cases hmid : j ≤ midops.length
          · exfalso
            obtain ⟨hr, hgood, hstack⟩ := ret.sourceCert
            have hh := hc.prefix_weak_head hr hgood hstack (midops.take j) (midops.drop j)
              (List.take_append_drop j midops).symm
            have Pe : (flip n P).map f = q := by rw [flip_map,hmap,ent.apply]
            rw [List.take_succ_cons,List.take_append_of_le_length hmid,applyFlips_cons] at ha
            rw [← Pe, ← applyFlips_map, getToken_canon_map_of_head f _ a ha] at hh
            exact Bool.noConfusion (hkeep.symm.trans (hw a hh))
          · let erased := n :: (midops ++ [m])
            let cuts := first :: (mid ++ [last])
            let l := j - (midops.length + 1)
            have hoop : n :: (midops ++ m :: tailops) = erased ++ tailops := by simp [erased]
            have hcut : first :: (mid ++ last :: tail) = cuts ++ tail := by simp [cuts]
            have hml := hc.trace.length_eq
            have jl : j+1 = erased.length + l := by simp [erased,l]; omega
            have jc : j+1 = cuts.length + l := by simpa [erased,cuts,hml] using jl
            have hl : l ≤ tailops.length := by
              simp only [hoop, List.length_append] at hj
              omega
            have A := hc.from_active
            obtain ⟨rt,goodt,_⟩ := ent.targetCert
            have boundg := bound g (reached_guard rt goodt A)
            have stable := matched_capsule_erases f keep hw P hmap ent hc ret hs he boundg
            have hstep : applyFlips p erased = v := by
              dsimp [erased]
              rw [ent.apply,applyFlips_append,hc.trace.apply]
              exact ret.apply
            have perm : v.Perm p := hstep ▸ applyFlips_perm p erased
            have hmap' : (applyFlips P erased).map f = v := by
              rw [applyFlips_map,hmap,hstep]
            have ha' : (applyFlips (applyFlips P erased) (tailops.take l)).head? = some a := by
              rw [hoop,jl,List.take_append,applyFlips_append_ops] at ha
              exact ha
            have sub := ih (fun g hg => arenaBounds_of_perm perm g (bound g hg))
              (applyFlips P erased) hmap' l hl ha'
            have allTouched : (cuts.map touchesBlock) = List.replicate erased.length true := by
              rw [show erased.length = (cuts.map touchesBlock).length by simp [cuts,erased,hml]]
              apply List.eq_replicate_of_mem
              intro x hx
              obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
              simp only [cuts,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hy
              rcases hy with rfl | hy | rfl
              · exact ent.entry_touch hs A
              · exact hc.allTouches _ hy
              · exact ret.exit_touch hc.to_active he
            rw [hoop,hcut]
            have H1 : (erased ++ tailops).take (j+1) = erased ++ tailops.take l := by
              rw [jl,List.take_append]
            have H2 : (cuts ++ tail).take (j+1) = cuts ++ tail.take l := by
              rw [jc,List.take_append]
            rw [H1,H2,List.map_append,allTouched]
            exact ErasePlan.eraseCap n stable sub

end Pancake.Weak

namespace Pancake.Weak

theorem single_witness_weak_plan_prefix (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (hz : rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (keep : Nat → Bool)
    (hw : ∀ x, w (weakLabel i (13*m) x) = true → keep x = false)
    (j : Nat) (hj : j ≤ ops.length) (a : Nat)
    (ha : (applyFlips (witness m ++ [13*m]) (ops.take j)).head? = some a)
    (hkeep : keep a = true) :
    ErasePlan keep (witness m ++ [13*m]) (ops.take j)
      ((ks.take j).map (fun k => touchesBlock (relabelCut (weakLabel i (13*m)) k))) := by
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
  have out := ct.plan_prefix_at_retained_head f keep hw
    (fun g hg => initial_arenaBounds hstart g hg) _ rfl j hj a ha hkeep
  simpa only [← List.map_take,List.map_map,Function.comp_def] using out

theorem witness_merged_weak_plan_prefix
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (keep : Nat → Bool)
    (deleted : ∀ i ∈ is, ∀ x, w (weakLabel i (13*m) x) = true → keep x = false)
    (step : Nat) (hstep : step ≤ ops.length) (a : Nat)
    (ha : (applyFlips (witness m ++ [13*m]) (ops.take step)).head? = some a)
    (hkeep : keep a = true) :
    ErasePlan keep (witness m ++ [13*m]) (ops.take step)
      ((ks.take step).map (fun k => is.any (fun i => touchWitness m i k))) := by
  have valid (i : Nat) (hi : i ∈ is) (k : Cut Nat) (hk : k ∈ ks) :
      validCut (relabelCut (weakLabel i (13*m)) k) := by
    obtain ⟨hl,hr⟩ := indices i hi
    have hz := (witness_weak_fee_agrees i m hl hr ks).symm.trans (zero i hi)
    exact weakRaw_zero_valid _ hz _ (List.mem_map_of_mem hk)
  let ps := is.map (touchWitness m)
  have pd : ps.Pairwise (fun p q => ∀ k ∈ ks.take step, ¬ (p k = true ∧ q k = true)) := by
    rw [show ps = is.map (touchWitness m) by rfl, List.pairwise_map]
    induction is with
    | nil => simp
    | cons i is ih =>
        rw [List.pairwise_cons]
        have hn := List.pairwise_cons.mp nd
        refine ⟨?_, ?_⟩
        · intro j hj k hk
          exact witness_weak_cuts_disjoint (hn.1 j hj) k (valid i (by simp) k (List.mem_of_mem_take hk))
            (valid j (by simp [hj]) k (List.mem_of_mem_take hk))
        · apply ih hn.2
          · intro j hj
            exact indices j (by simp [hj])
          · intro j hj
            exact zero j (by simp [hj])
          · intro j hj
            exact deleted j (by simp [hj])
          · intro j hj
            exact valid j (by simp [hj])
  have allPlans : ∀ f ∈ ps, ErasePlan keep (witness m ++ [13*m]) (ops.take step) ((ks.take step).map f) := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hleft,hright⟩ := indices i hi
    exact single_witness_weak_plan_prefix i m hleft hright tr (zero i hi) keep (deleted i hi) step hstep a ha hkeep
  have hlen : (ops.take step).length = (ks.take step).length := by
    simp [List.length_take,sizedTrace_lengths tr]
  simpa only [ps, List.any_map, Function.comp_def] using
    mergeFamily keep (witness m ++ [13*m]) (ops.take step) (ks.take step) ps hlen allPlans pd

end Pancake.Weak

namespace Pancake

theorem ErasePlan.scan_length {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {mask : List Bool} (h : ErasePlan keep p ops mask) :
    (scanErase keep p ops mask).length + (mask.filter id).length = ops.length := by
  induction h with
  | nil => rfl
  | keepFlip k plan ih =>
      simp only [scanErase,Bool.false_eq_true,if_false,List.length_cons,List.filter_cons,id_eq] at ⊢
      omega
  | @eraseCap p more rest mask k stable tail ih =>
      change (scanErase keep p ((k::more)++rest)
        (List.replicate (k::more).length true ++ mask)).length +
        ((List.replicate (k::more).length true ++ mask).filter id).length =
          ((k::more)++rest).length
      rw [scanErase_suppress,List.filter_append,List.length_append,List.length_append,
        List.filter_replicate]
      simp only [id_eq,if_true,List.length_replicate]
      omega

theorem applyFlips_commute_rank {α : Type} (f : α → Option Nat)
    (keep : α → Bool) (qs : List Nat) (p q : List α)
    (h : applyFlips (p.filter keep) qs = q.filter keep)
    (hf : keep = fun x => (f x).isSome) :
    applyFlips (p.filterMap f) qs = q.filterMap f := by
  subst keep
  have H := congrArg (List.map (fun x : α => (f x).getD 0)) h
  rw [map_applyFlips,← filterMap_is_filter_then_map,← filterMap_is_filter_then_map] at H
  exact H

end Pancake

namespace Pancake.Weak

/-- All reduced projections below refer to this operation list, defined independently
of which boundary of which unpaid block is under consideration. -/
def witnessCanonicalOps (m : Nat) (is : List Nat) (ks : List (Cut Nat)) (ops : List Nat) :=
  scanErase (fun x => (rankMap 0 0 (witnessFlags m is) x).isSome)
    (witness m ++ [13*m]) ops (ks.map (fun k => is.any (fun i => touchWitness m i k)))

theorem witness_canonical_rank_history
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    let qs := witnessCanonicalOps m is ks ops
    qs.length + 5 * is.length + (is.map (fun i => detachWitness m i ks)).sum = ops.length ∧
      applyFlips ((witness m ++ [13*m]).filterMap f) qs = List.range (reducedSize fs+1) := by
  dsimp only
  let f := rankMap 0 0 (witnessFlags m is)
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  have H := plan.scan_length
  rw [mask_count_touches,witness_joint_weak_touch_count m is nd tr.forget indices zero] at H
  have S := plan.scan_sound
  rw [tr.apply] at S
  have T := applyFlips_commute_rank f keep _ _ _ S rfl
  rw [← List.range_succ] at T
  have hTarget := actual_reduced_target (witnessFlags m is)
  rw [flags_length] at hTarget
  rw [hTarget] at T
  exact ⟨by change (scanErase keep _ ops _).length + _ + _ = _; omega, T⟩

/-- A retained-head prefix in the original history projects to a real prefix
of the very same canonical reduced history. This does not rechoose the reduced
history for each guard visit. -/
theorem witness_canonical_retained_prefix
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (j : Nat) (hj : j ≤ ops.length) (a : Nat)
    (ha : (applyFlips (witness m ++ [13*m]) (ops.take j)).head? = some a)
    (hkeep : (rankMap 0 0 (witnessFlags m is) a).isSome = true) :
    ∃ qs ss, witnessCanonicalOps m is ks ops = qs ++ ss ∧
      applyFlips ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is))) qs =
        (applyFlips (witness m ++ [13*m]) (ops.take j)).filterMap
          (rankMap 0 0 (witnessFlags m is)) := by
  let f := rankMap 0 0 (witnessFlags m is)
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,weak_label_removed m is i x hi (by omega) hx]
  let g := fun k => is.any (fun i => touchWitness m i k)
  have pl := witness_merged_weak_plan_prefix m is nd tr indices zero keep del j hj a ha hkeep
  obtain ⟨qs,ss,hops,he⟩ := scan_keeps_boundary pl (ops.drop j) ((ks.drop j).map g)
  change scanErase keep _ (ops.take j ++ ops.drop j)
    ((ks.take j).map g ++ (ks.drop j).map g) = qs ++ ss at hops
  rw [← List.map_append,List.take_append_drop,List.take_append_drop] at hops
  exact ⟨qs,ss,hops,applyFlips_commute_rank f keep _ _ _ he rfl⟩

end Pancake.Weak

namespace Pancake.Weak

/-- A pure-only selected block creates a signed top-stitch visit in the common
reduced path. The orientation is the actual orientation at the physical visit,
not inferred from a search on the reduced stack. -/
theorem witness_canonical_pure_stitch_visit
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (i : Nat) (hi : i ∈ is) (ndet : detachWitness m i ks = 0) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    let b := reducedSize (fs.take i)
    ∃ qs ss out,
      witnessCanonicalOps m is ks ops = qs ++ ss ∧
        (applyFlips ((witness m ++ [13*m]).filterMap f) qs = (b+8)::(b+9)::out ∨
         applyFlips ((witness m ++ [13*m]).filterMap f) qs = (b+9)::(b+8)::out) := by
  dsimp only
  obtain ⟨hl,hm⟩ := indices i hi
  obtain ⟨pre,n,post,left,body,right,tail,hops,hvisit,hsigns,hbody⟩ :=
    witness_pure_guard_visit i m hl hm tr (zero i hi) ndet
  let fs := witnessFlags m is
  let front := fs.take i
  let back := fs.drop (i+1)
  let f := rankMap 0 0 fs
  obtain ⟨hfs,hfront⟩ := flags_split m is i hi (by omega)
  change fs = front ++ true::back at hfs
  change front.length = i at hfront
  have H := stitch_ranks front back
  dsimp only at H
  have Hleft : f (13*i+8) = some (reducedSize front+8) := by
    simpa [f,hfs,hfront] using H.1
  have Hright : f (13*i+13) = some (reducedSize front+9) := by
    simpa [f,hfs,hfront] using H.2.1
  have hj : pre.length ≤ ops.length := by simp [hops]
  have htake : ops.take pre.length = pre := by rw [hops]; simp
  have Ha : (applyFlips (witness m ++ [13*m]) (ops.take pre.length)).head? = some left := by
    rw [htake,hvisit]
    rfl
  have Hkeep : (f left).isSome = true := by
    rcases hsigns with ⟨he,_⟩ | ⟨he,_⟩
    · simp [he,Hleft]
    · simp [he,Hright]
  obtain ⟨qs,ss,hqs,Hvisit⟩ :=
    witness_canonical_retained_prefix m is nd tr indices zero pre.length hj left Ha Hkeep
  rw [htake,hvisit] at Hvisit
  refine ⟨qs,ss,tail.filterMap f,hqs,?_⟩
  have Hw : ∀ x ∈ body, 13*front.length+9 ≤ x ∧ x ≤ 13*front.length+12 := by
    simpa [hfront] using hbody
  rcases hsigns with ⟨hleft,hright⟩ | ⟨hleft,hright⟩
  · left
    rw [Hvisit,hleft,hright]
    change ((13*i+8)::(body ++ (13*i+13)::tail)).filterMap f = _
    have he : f = rankMap 0 0 (front ++ true::back) := congrArg (rankMap 0 0) hfs
    rw [he]
    simpa only [hfront] using stitch_positive_head front back tail body Hw
  · right
    rw [Hvisit,hleft,hright]
    change ((13*i+13)::(body ++ (13*i+8)::tail)).filterMap f = _
    have he : f = rankMap 0 0 (front ++ true::back) := congrArg (rankMap 0 0) hfs
    rw [he]
    simpa only [hfront] using stitch_negative_head front back tail body Hw

end Pancake.Weak
