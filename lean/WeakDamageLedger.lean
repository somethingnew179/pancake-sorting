import WeakFeeTransport
import FeePartition

namespace Pancake

theorem SizedTrace.split_ops {α : Type} {p q : List α} {ks : List (Cut α)}
    {ops : List Nat} (tr : SizedTrace p q ks ops) (a b : List Nat) (he : ops = a++b) :
    ∃ r ka kb, ks = ka++kb ∧ ka.length = a.length ∧
      SizedTrace p r ka a ∧ SizedTrace r q kb b := by
  induction tr generalizing a b with
  | nil p =>
      obtain ⟨ha,hb⟩ := List.append_eq_nil_iff.mp he.symm
      subst a
      subst b
      exact ⟨p,[],[],rfl,rfl,SizedTrace.nil _,SizedTrace.nil _⟩
  | @cons pre tail q k ks ns hh hx hy rest ih =>
      cases a with
      | nil =>
        simp only [List.nil_append] at he
        subst b
        exact ⟨_,[],k::ks,rfl,rfl,SizedTrace.nil _,SizedTrace.cons hh hx hy rest⟩
      | cons o a =>
        change pre.length :: ns = o :: (a ++ b) at he
        obtain ⟨rfl,ht⟩ := List.cons.inj he
        obtain ⟨r,ka,kb,hk,hl,L,R⟩ := ih a b ht
        exact ⟨r,k::ka,kb,by simp [hk],by simp [hl],SizedTrace.cons hh hx hy L,R⟩

theorem SizedTrace.split_head {α : Type} {p q : List α} {ks : List (Cut α)}
    {n : Nat} {ops : List Nat} (tr : SizedTrace p q ks (n::ops)) :
    ∃ (k : Cut α) (tail : List (Cut α)),
    ks = k::tail ∧ SizedTrace (flip n p) q tail ops ∧ p.head? = some k.oldHead ∧
      (p.take n).getLast? = some k.pivot ∧ (p.drop n).head? = some k.below := by
  cases tr with
  | cons hh hx hy trail =>
    refine ⟨_,_,rfl,?_,?_,?_,?_⟩
    · simpa only [flip_at_append] using trail
    · simp [List.head?_append,hh]
    · simpa only [List.take_left] using hx
    · simpa only [List.drop_left] using hy

end Pancake

namespace Pancake.Weak

theorem Inside.nondetached_middle {g : Nat} {d : Bool} {p q : List Nat} {s t : State}
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : Inside g d p s ks ops q t) :
    ∀ k ∈ ks, w k.oldHead = true ∧ w k.pivot = true := by
  induction tr with
  | nil => simp
  | @cons p q r s u t k n ks ops ha hc tail ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hw
    · have h := hc.phase
      rw [cutPhase,ha,tail.from_active] at h
      simp only [beq_self_eq_true,Bool.true_and,Bool.and_eq_true_iff] at h
      exact h
    · exact ih j hw

theorem AuditedCut.entry_phase_marks {p q : List Nat} {s t : State} {k : Cut Nat}
    {n g : Nat} {d : Bool} (cut : AuditedCut p s k n q t)
    (hs : s.active = none) (ht : t.active = some (g,d)) :
    w k.oldHead = false ∧ w k.pivot = true ∧
      (if d then k.below = g ∧ w k.below = false else w k.below = true) := by
  have H := cut.phase
  rw [cutPhase,hs,ht] at H
  cases d <;> simp [Bool.and_eq_true_iff] at H ⊢
  · exact ⟨H.1.1,H.1.2,H.2.2⟩
  · exact ⟨H.1.1,H.1.2,H.2⟩

theorem AuditedCut.exit_phase_marks {p q : List Nat} {s t : State} {k : Cut Nat}
    {n g : Nat} {d : Bool} (cut : AuditedCut p s k n q t)
    (hs : s.active = some (g,d)) (ht : t.active = none) :
    w k.oldHead = true ∧ w k.pivot = false ∧
      (if d then k.below = g ∧ w k.below = false else w k.below = true) := by
  have H := cut.phase
  rw [cutPhase,hs,ht] at H
  cases d <;> simp [Bool.and_eq_true_iff] at H ⊢
  · exact ⟨H.1.1,H.1.2,H.2.2⟩
  · exact ⟨H.1.1,H.1.2,H.2⟩

end Pancake.Weak

namespace Pancake.Weak

/-- A potential loss is named at a physical detached entry, by its actual
exterior head label. Giving a harmless connector a name only enlarges the
exception set; each detached entry contributes one name. -/
def witnessDetachedEntry (m i : Nat) (k : Cut Nat) : Bool :=
  let f := weakLabel i (13*m)
  detachEntry (f k.oldHead) (f k.pivot) (f k.below)

def witnessDamage (m i : Nat) (ks : List (Cut Nat)) : List Nat :=
  (ks.filter (witnessDetachedEntry m i)).map (fun k => k.oldHead/13)

theorem witnessDamage_length (m i : Nat) (ks : List (Cut Nat)) :
    (witnessDamage m i ks).length = detachWitness m i ks := by
  simp [witnessDamage,detachWitness,excursionEntries,List.filter_map,Function.comp_def,
    relabelCut,witnessDetachedEntry]
  rfl

theorem witnessDamage_append (m i : Nat) (a b : List (Cut Nat)) :
    witnessDamage m i (a++b) = witnessDamage m i a ++ witnessDamage m i b := by
  simp [witnessDamage]

theorem weak_label_body_index {m j x : Nat} (h : w (weakLabel j (13*m) x) = true) :
    x/13 = j := by
  have H := weak_if_body j (13*m) x h
  omega

theorem weak_zone_of_is_body {i m x : Nat} (h : w (weakLabel i (13*m) x) = true) :
    weakZone i x = true := by
  have H := weak_if_body i (13*m) x h
  simp [weakZone]
  omega

theorem detached_entry_foreign {m i j : Nat} (ne : i ≠ j) (k : Cut Nat)
    (hx : w (weakLabel i (13*m) k.pivot) = true)
    (hy : weakLabel i (13*m) k.below ≤ 5) (touch : touchWitness m j k = true) :
    k.oldHead/13 = j := by
  have a := foreign_weak_outside_zone ne (bottom:=13*m) (weak_zone_of_is_body hx)
  have b := foreign_weak_outside_zone ne (bottom:=13*m) (weak_label_local hy)
  have H : w (weakLabel j (13*m) k.oldHead) = true := by
    simpa [touchWitness,relabelCut,touchesBlock,a,b] using touch
  exact weak_label_body_index H

theorem detached_exit_foreign {m i j : Nat} (ne : i ≠ j) (k : Cut Nat)
    (hh : w (weakLabel i (13*m) k.oldHead) = true)
    (hy : weakLabel i (13*m) k.below ≤ 5) (touch : touchWitness m j k = true) :
    k.pivot/13 = j := by
  have a := foreign_weak_outside_zone ne (bottom:=13*m) (weak_zone_of_is_body hh)
  have b := foreign_weak_outside_zone ne (bottom:=13*m) (weak_label_local hy)
  have H : w (weakLabel j (13*m) k.pivot) = true := by
    simpa [touchWitness,relabelCut,touchesBlock,a,b] using touch
  exact weak_label_body_index H

theorem detached_marks_false_both {k : Cut Nat}
    (h : w k.oldHead = true) (x : w k.pivot = true) :
    detachEntry k.oldHead k.pivot k.below = false ∧
      detachExit k.oldHead k.pivot k.below = false := by
  simp [detachEntry,detachExit,h,x]

end Pancake.Weak

namespace Pancake.Weak

/-- Audit one excursion. A foreign weak seam edit in its entry, middle or exit
can be charged to the single physical exterior head at a detached entry. -/
theorem damaged_in_capsule {m i j : Nat} (ne : i ≠ j)
    {p q r v : List Nat} {s t u out : State} {n o g : Nat} {d : Bool}
    {K R : Cut Nat} {mid : List (Cut Nat)} {ops : List Nat}
    (enter : AuditedCut p s (relabelCut (weakLabel i (13*m)) K) n q t)
    (middle : Inside g d q t (mid.map (relabelCut (weakLabel i (13*m)))) ops r u)
    (leave : AuditedCut r u (relabelCut (weakLabel i (13*m)) R) o v out)
    (hs : s.active = none) (ho : out.active = none)
    (valid : ∀ k ∈ K :: (mid ++ [R]), validCut (relabelCut (weakLabel i (13*m)) k))
    (connector : d = true → R.pivot = K.oldHead)
    (k : Cut Nat) (hk : k ∈ K :: (mid ++ [R]))
    (htouch : touchWitness m i k = true) (hforeign : touchWitness m j k = true) :
    witnessDetachedEntry m i K = true ∧ K.oldHead/13 = j := by
  let f := weakLabel i (13*m)
  have he := enter.entry_phase_marks hs middle.from_active
  have hr := leave.exit_phase_marks middle.to_active ho
  have hz : g ≤ 5 := by
    obtain ⟨Rt,goodt,_⟩ := enter.targetCert
    rcases reached_guard Rt goodt middle.from_active with h|h <;> omega
  rcases List.mem_cons.mp hk with rk|hk
  · subst k
    cases d with
    | false =>
      have hy : w (f K.below) = true := he.2.2
      have ha : w (f K.oldHead) = false := he.1
      have hb : w (f K.pivot) = true := he.2.1
      have detE : witnessDetachedEntry m i K = false := by
        change detachEntry (f K.oldHead) (f K.pivot) (f K.below) = false
        simp [detachEntry,ha,hb,hy]
      have detR : detachExit (f K.oldHead) (f K.pivot) (f K.below) = false := by simp [detachExit,ha,hb,hy]
      have No := nondetached_erasure_no_foreign_weak ne K (valid K (by simp)) htouch detE detR
      rw [No] at hforeign
      contradiction
    | true =>
      have Val : f K.below = g ∧ w (f K.below) = false := he.2.2
      have ha : w (f K.oldHead) = false := he.1
      have hb : w (f K.pivot) = true := he.2.1
      have hy : f K.below ≤ 5 := by rw [Val.1]; exact hz
      have detE : witnessDetachedEntry m i K = true := by
        change detachEntry (f K.oldHead) (f K.pivot) (f K.below) = true
        simp [detachEntry,ha,hb,Val.2]
      exact ⟨detE,detached_entry_foreign ne K hb hy hforeign⟩
  · rcases List.mem_append.mp hk with hm'|hr'
    · obtain ⟨hh,hx⟩ := middle.nondetached_middle _ (List.mem_map_of_mem hm')
      obtain ⟨ent,ret⟩ := detached_marks_false_both hh hx
      have no := nondetached_erasure_no_foreign_weak ne k (valid k (by simp [hm'])) htouch ent ret
      rw [no] at hforeign
      contradiction
    · have hEq : k = R := List.mem_singleton.mp hr'
      subst k
      cases d with
      | false =>
        have hh : w (f R.oldHead) = true := hr.1
        have hx : w (f R.pivot) = false := hr.2.1
        have hy : w (f R.below) = true := hr.2.2
        have A : detachEntry (f R.oldHead) (f R.pivot) (f R.below) = false := by simp [detachEntry,hh,hx,hy]
        have B : detachExit (f R.oldHead) (f R.pivot) (f R.below) = false := by simp [detachExit,hh,hx,hy]
        have No := nondetached_erasure_no_foreign_weak ne R (valid R (by simp)) htouch A B
        rw [No] at hforeign
        contradiction
      | true =>
        have E : f K.below = g ∧ w (f K.below) = false := he.2.2
        have L : f R.below = g ∧ w (f R.below) = false := hr.2.2
        have hb : w (f K.pivot) = true := he.2.1
        have ha : w (f K.oldHead) = false := he.1
        have hh : w (f R.oldHead) = true := hr.1
        have hy : f R.below ≤ 5 := by rw [L.1]; exact hz
        have detE : witnessDetachedEntry m i K = true := by
          change detachEntry (f K.oldHead) (f K.pivot) (f K.below) = true
          simp [detachEntry,ha,hb,E.2]
        refine ⟨detE,?_⟩
        rw [← connector rfl]
        exact detached_exit_foreign ne R hh hy hforeign

end Pancake.Weak

namespace Pancake.Weak

/-- All foreign weak regions touched by erased cuts of a selected block
are named on that block's physical detached-entry list. The detachment
accounting is exact even when the wildcard atlas merges exterior labels. -/
theorem CapsuleTrace.damaged_regions {m i j : Nat} (ne : i ≠ j)
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (ct : CapsuleTrace p s ks ops q t)
    (bound : ∀ g, g = 0 ∨ g = 5 → arenaBounds p g)
    {P Q : List Nat} {orig : List (Cut Nat)}
    (origTr : SizedTrace P Q orig ops) (hP : P.map (weakLabel i (13*m)) = p)
    (hc : orig.map (relabelCut (weakLabel i (13*m))) = ks)
    (valid : ∀ k ∈ orig, validCut (relabelCut (weakLabel i (13*m)) k))
    (k : Cut Nat) (hk : k ∈ orig)
    (htouch : touchWitness m i k = true) (hforeign : touchWitness m j k = true) :
    j ∈ witnessDamage m i orig := by
  let f := weakLabel i (13*m)
  induction ct generalizing P Q orig with
  | nil p s hs =>
    cases origTr
    exact False.elim (List.not_mem_nil hk)
  | @outside p q r s t u k0 n ks ops ha hb cut tail ih =>
    obtain ⟨K,rest,hRest,trTail,_,_,_⟩ := origTr.split_head
    rw [hRest,List.map_cons] at hc
    obtain ⟨hf,hr⟩ := List.cons.inj hc
    rw [hRest] at hk ⊢
    rcases List.mem_cons.mp hk with rk|hk
    · subst k
      have hh := cut.inactive_untouched ha hb
      change touchesBlock (relabelCut f K) = true at htouch
      rw [hf,hh] at htouch
      contradiction
    · have perm : q.Perm p := cut.apply ▸ flip_perm n p
      have hmap : (flip n P).map f = q := by rw [flip_map,hP,cut.apply]
      have hh := ih (fun g hg => arenaBounds_of_perm perm g (bound g hg))
        trTail hmap hr (fun k hk => valid k (by simp [hRest,hk])) hk
      have H : K::rest = [K]++rest := rfl
      rw [H,witnessDamage_append]
      exact List.mem_append_right _ hh
  | @capsule p q r v dst s t u a b first last n o g d mid tail midops tailops
      hs ent middle ret he rest ih =>
    obtain ⟨K,rem,Hrem,origMidTail,hHead,hPivot,hBelow⟩ := origTr.split_head
    obtain ⟨Rstate,Kmid,Rrem,hrsplit,hlen,origMid,origExitTail⟩ :=
      origMidTail.split_ops midops (o::tailops) rfl
    obtain ⟨R,Ktail,hrtail,origTail,hRH,hRP,hRY⟩ := origExitTail.split_head
    have H : orig = K :: (Kmid ++ R :: Ktail) := by rw [Hrem,hrsplit,hrtail]
    rw [H,List.map_cons,List.map_append,List.map_cons] at hc
    obtain ⟨hF,H'⟩ := List.cons.inj hc
    obtain ⟨hM,H''⟩ := List.append_inj H' (by simp [hlen,middle.trace.length_eq])
    obtain ⟨hL,hT⟩ := List.cons.inj H''
    have Hn : (flip n P).map f = q := by rw [flip_map,hP,ent.apply]
    have Hp : q.Perm p := ent.apply ▸ flip_perm n p
    have Hm : r.Perm q := middle.trace.apply ▸ applyFlips_perm q midops
    have Hv : v.Perm r := ret.apply ▸ flip_perm o r
    have Rmap : Rstate.map f = r := by
      rw [← origMid.apply,applyFlips_map,Hn,middle.trace.apply]
    have Vmap : (flip o Rstate).map f = v := by rw [flip_map,Rmap,ret.apply]
    have HG : g = 0 ∨ g = 5 := by
      obtain ⟨Rt,goodt,_⟩ := ent.targetCert
      exact reached_guard Rt goodt middle.from_active
    have conn : d = true → R.pivot = K.oldHead := by
      intro hd
      have mm : Inside g true q t mid midops r u := hd ▸ middle
      have X := audited_detached_connector f P hP ent mm ret hs he (bound g HG)
      dsimp only at X
      rw [origMid.apply,hRP,hHead] at X
      exact Option.some.inj X.2.1
    have Loc : ∀ z ∈ K::(Kmid++[R]), validCut (relabelCut f z) := by
      intro z hz
      apply valid
      rw [H]
      simpa only [List.append_assoc,List.cons_append] using List.mem_append_left Ktail hz
    rw [H] at hk ⊢
    have split : K :: (Kmid ++ R :: Ktail) = (K :: (Kmid ++ [R])) ++ Ktail := by simp
    have hkA : k ∈ (K :: (Kmid ++ [R])) ++ Ktail := split ▸ hk
    rw [split,witnessDamage_append]
    rcases List.mem_append.mp hkA with hlocal|htail
    · have L := damaged_in_capsule ne (hF ▸ ent) (hM ▸ middle) (hL ▸ ret)
        hs he Loc conn k hlocal htouch hforeign
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨K,List.mem_filter.mpr ⟨by simp,L.1⟩,L.2⟩
    · have hh := ih (fun g hg => arenaBounds_of_perm (Hv.trans (Hm.trans Hp)) g (bound g hg))
        origTail Vmap hT (fun z hz => valid z (by rw [H,split]; exact List.mem_append_right _ hz)) htail
      exact List.mem_append_right _ hh

end Pancake.Weak

namespace Pancake.Weak

theorem witness_foreign_damage (m i j : Nat) (ne : i ≠ j) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (hz : rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (k : Cut Nat) (hk : k ∈ ks) (htouch : touchWitness m i k = true)
    (hforeign : touchWitness m j k = true) :
    j ∈ witnessDamage m i ks := by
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
  obtain ⟨t,ct,_⟩ := audit_sized_witness_capsules htr hvalid hsuf hstart hgoal
  exact ct.damaged_regions ne (fun g hg => initial_arenaBounds hstart g hg) tr rfl rfl
    (fun z hz => hvalid _ (List.mem_map_of_mem hz)) k hk htouch hforeign

def allWitnessDamage (m : Nat) (is : List Nat) (ks : List (Cut Nat)) : List Nat :=
  is.flatMap (fun i => witnessDamage m i ks)

theorem allWitnessDamage_length (m : Nat) (is : List Nat) (ks : List (Cut Nat)) :
    (allWitnessDamage m is ks).length = (is.map (fun i => detachWitness m i ks)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [allWitnessDamage,List.flatMap_cons,witnessDamage_length] at ih ⊢

theorem erased_cut_no_intact_fee (m : Nat) (is : List Nat) {ks : List (Cut Nat)}
    {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (j : Nat) (notSelected : j ∉ is) (notDamaged : j ∉ allWitnessDamage m is ks)
    (k : Cut Nat) (hk : k ∈ ks) (he : is.any (fun i => touchWitness m i k) = true) :
    touchWitness m j k = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨i,hi,ht⟩ := List.any_eq_true.mp he
  have ne : i ≠ j := by intro h; exact notSelected (h ▸ hi)
  obtain ⟨hleft,hright⟩ := indices i hi
  have hh := witness_foreign_damage m i j ne hleft hright tr (zero i hi) k hk ht hit
  exact notDamaged (List.mem_flatMap.mpr ⟨i,hi,hh⟩)

theorem rawStep_witness_untouched (m j : Nat) (k : Cut Nat) (h : touchWitness m j k = false) :
    rawStep (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) k = 0 := by
  have H : w (weakLabel j (13*m) k.oldHead) = false ∧
      w (weakLabel j (13*m) k.pivot) = false ∧ w (weakLabel j (13*m) k.below) = false := by
    simpa [touchWitness,relabelCut,touchesBlock,and_assoc] using h
  simp [rawStep,witnessWeakIncidence,incidence,H.1,H.2.1,H.2.2]

theorem rawTotal_filter_zero_loss (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (ks : List (Cut Nat)) (keep : Cut Nat → Bool)
    (h : ∀ k ∈ ks, keep k = false → rawStep f I T k = 0) :
    rawTotal f I T (ks.filter keep) = rawTotal f I T ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have H := ih (fun z hz => h z (by simp [hz]))
    cases e : keep k
    · have h0 := h k (by simp) e
      simp [List.filter_cons,e,rawTotal_cons,H,h0]
    · simp [List.filter_cons,e,rawTotal_cons,H]

theorem witness_intact_rawTotal_in_retained_tape (m : Nat) (is : List Nat) {ks : List (Cut Nat)}
    {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (j : Nat) (notSelected : j ∉ is) (notDamaged : j ∉ allWitnessDamage m is ks) :
    rawTotal (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m)
        (ks.filter fun k => !(is.any (fun i => touchWitness m i k))) =
      rawTotal (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) ks := by
  apply rawTotal_filter_zero_loss
  intro k hk he
  apply rawStep_witness_untouched
  exact erased_cut_no_intact_fee m is tr indices zero j notSelected notDamaged k hk (by simpa using he)

end Pancake.Weak
