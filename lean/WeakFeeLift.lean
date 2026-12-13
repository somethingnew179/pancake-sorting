import WeakDamageLedger
import WeakSourceEdges

namespace Pancake

/-- The scan's physical cut history is exactly the original cut tape filtered
by the erase mask then relabelled; every retained cut has its original three
seam vertices still present. Unedited stutters are kept if present. -/
theorem ErasePlan.cutTrace_filterMap
    (f : Nat → Option Nat) (dropCut : Cut Nat → Bool)
    {p : List Nat} {ops : List Nat} {mask : List Bool}
    (plan : ErasePlan (fun x => (f x).isSome) p ops mask)
    {q : List Nat} {ks : List (Cut Nat)}
    (tr : SizedTrace p q ks ops) (hmask : ks.map dropCut = mask)
    (keep : ∀ k ∈ ks, dropCut k = false →
      (f k.oldHead).isSome = true ∧ (f k.pivot).isSome = true ∧ (f k.below).isSome = true) :
    CutTrace (p.filterMap f) (q.filterMap f)
      ((ks.filter (fun k => !dropCut k)).map (fun k => ⟨(f k.oldHead).getD 0,
        (f k.pivot).getD 0,(f k.below).getD 0⟩)) := by
  induction plan generalizing q ks with
  | nil p =>
    cases tr
    exact CutTrace.nil _
  | @keepFlip p ops mask n rest ih =>
    obtain ⟨K,tail,hKs,hTail,hH,hX,hY⟩ := tr.split_head
    rw [hKs,List.map_cons] at hmask
    obtain ⟨hd,hM⟩ := List.cons.inj hmask
    obtain ⟨hr,xr,yr⟩ := keep K (by simp [hKs]) hd
    have Hhead : (p.take n).head? = some K.oldHead := by
      cases p with
      | nil => simp at hH
      | cons a rest =>
        have hn : n ≠ 0 := by intro e; simp [e] at hX
        cases n with
        | zero => contradiction
        | succ n => exact hH
    have sub := ih hTail hM (fun k hk hz => keep k (by simp [hKs,hk]) hz)
    let L := (p.take n).filterMap f
    let R := (p.drop n).filterMap f
    have hL : p.filterMap f = L++R := by
      dsimp [L,R]
      rw [← List.filterMap_append,List.take_append_drop]
    have hFlip : (flip n p).filterMap f = L.reverse++R := by
      simp only [flip,List.filterMap_append,List.filterMap_reverse,L,R]
    rw [hFlip] at sub
    have getD (x : Nat) (h : (f x).isSome = true) : f x = some ((f x).getD 0) := by
      cases h' : f x <;> simp [h'] at h ⊢
    let k : Cut Nat := ⟨(f K.oldHead).getD 0,(f K.pivot).getD 0,(f K.below).getD 0⟩
    have HH : L.head? = some k.oldHead := rankMap_kept_head f Hhead (getD _ hr)
    have HX : L.getLast? = some k.pivot := rankMap_kept_pivot f hX (getD _ xr)
    have HY : R.head? = some k.below := rankMap_kept_head f hY (getD _ yr)
    rw [hL,hKs]
    simpa [List.filter_cons,hd,k] using CutTrace.cons HH HX HY sub
  | @eraseCap p more rest mask n stable tail ih =>
    let caps := n::more
    obtain ⟨mid,A,B,hKs,hLen,hA,hB⟩ := tr.split_ops caps rest rfl
    have Hmap : A.map dropCut ++ B.map dropCut = List.replicate caps.length true ++ mask := by
      rw [← List.map_append,← hKs]
      exact hmask
    obtain ⟨hMA,hMB⟩ := List.append_inj Hmap (by simp [hLen])
    have hNA : A.filter (fun k => !dropCut k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      have vv : dropCut k ∈ A.map dropCut := List.mem_map_of_mem hk
      rw [hMA] at vv
      simp [(List.mem_replicate.mp vv).2]
    have hmid : mid = applyFlips p caps := hA.apply.symm
    rw [← hmid] at stable
    have hEdge : mid.filterMap f = p.filterMap f := by
      rw [filterMap_is_filter_then_map,filterMap_is_filter_then_map,stable]
    have sub := ih (hmid ▸ hB) hMB (by
      intro k hk hz
      exact keep k (hKs ▸ List.mem_append_right A hk) hz)
    rw [← hmid,hEdge] at sub
    simpa [hKs,List.filter_append,hNA] using sub

end Pancake

namespace Pancake.Weak

/-- The exact reduced sorting cut tape, not just its untracked existence. -/
theorem witness_reduced_cutTape
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    CutTrace (reducedStack 0 fs) (List.range (reducedSize fs+1))
      ((ks.filter (fun k => !(is.any (fun i => touchWitness m i k)))).map
        (relabelCut (fun x => (f x).getD 0))) := by
  dsimp only
  let fs := witnessFlags m is
  let f := rankMap 0 0 fs
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,fs,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  have F := plan.cutTrace_filterMap f (fun k => is.any (fun i => touchWitness m i k)) tr rfl (by
    intro k hk hz
    obtain ⟨h,x,y,a,b,c⟩ := witness_kept_cut_names m is k hz
    change (f k.oldHead).isSome = true ∧ (f k.pivot).isSome = true ∧ (f k.below).isSome = true
    simp [f,fs,a,b,c])
  have H := rankMap_original 0 0 (witnessFlags m is)
  rw [originalMaskStack_eq,flags_length] at H
  simp only [Nat.zero_add,List.map_id'] at H
  change (witness m ++ [13*m]).filterMap f = reducedStack 0 fs at H
  have target := actual_reduced_target (witnessFlags m is)
  rw [flags_length,List.range_succ (n:=13*m)] at target
  rw [H,target] at F
  exact F

end Pancake.Weak

namespace Pancake.Weak

def reducedWeakOwn (m : Nat) (is : List Nat) (j r : Nat) : Bool :=
  let b := reducedSize ((witnessFlags m is).take j)
  b+9 ≤ r && r ≤ b+12

def reducedWeakIncidence (m : Nat) (is : List Nat) (j a b : Nat) : Int :=
  (if reducedWeakOwn m is j a then 1 else 0) + (if reducedWeakOwn m is j b then 1 else 0)

def reducedI (m : Nat) (is : List Nat) (a b : Nat) : Bool :=
  decide (appears (reducedStack 0 (witnessFlags m is)) a b)

def reducedT (m : Nat) (is : List Nat) (a b : Nat) : Bool :=
  decide (appears (List.range (reducedSize (witnessFlags m is)+1)) a b)

theorem unselected_flag_rank (m : Nat) (is : List Nat) (j a : Nat)
    (hj : j < m) (hno : j ∉ is) (ha : a < 13) :
    rankMap 0 0 (witnessFlags m is) (13*j+a) =
      some (reducedSize ((witnessFlags m is).take j)+a) := by
  let fs := witnessFlags m is
  let front := fs.take j
  let back := fs.drop (j+1)
  have hlen : front.length = j := by simp [front,fs,List.length_take, Nat.min_eq_left (by omega : j ≤ m)]
  have hj' : j < fs.length := by simpa [fs] using hj
  have H0 : fs[j] = false := by simp [fs,witnessFlags,hno]
  have HE : fs = front ++ false :: back := by
    have H := (List.take_append_drop j fs).symm
    rw [List.drop_eq_getElem_cons hj',H0] at H
    exact H
  change rankMap 0 0 fs (13*j+a) = some (reducedSize front+a)
  rw [HE,rankMap_skip front (false::back) (by omega),hlen]
  simpa [keptSize,ha] using (rankMap_front (a:=13*j) (b:=reducedSize front) (i:=a) (e:=false) (fs:=back) ha)

theorem weak_reducedOwn_agrees (m : Nat) (is : List Nat) (j x rx : Nat)
    (hj : j < m) (hno : j ∉ is)
    (hx : rankMap 0 0 (witnessFlags m is) x = some rx) :
    reducedWeakOwn m is j rx = w (weakLabel j (13*m) x) := by
  let b := reducedSize ((witnessFlags m is).take j)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    change (decide (b+9 ≤ rx) && decide (rx ≤ b+12)) = true at h
    obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
    simp only [decide_eq_true_eq] at hl hu
    have new := unselected_flag_rank m is j (rx-b) hj hno (by omega)
    have H : x = 13*j + (rx-b) := rankMap_zero_injective hx new (by change rx = b+(rx-b); omega)
    exact weak_of_body _ _ _ (by omega) (by omega) (by omega)
  · intro h
    obtain ⟨l,u⟩ := weak_if_body j (13*m) x h
    have H : x = 13*j + (x-13*j) := by omega
    have new := unselected_flag_rank m is j (x-13*j) hj hno (by omega)
    rw [← H,hx] at new
    have hr := Option.some.inj new
    change (decide (b+9 ≤ rx) && decide (rx ≤ b+12)) = true
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
    change rx = b+(x-13*j) at hr
    omega

/-- An edge carrying a fee in a weak region cannot be any selected stitch:
both physical stitch endpoints are strong guards, for every weak region. -/
theorem weak_edge_not_stitch {m j u v : Nat}
    (hit : (w (weakLabel j (13*m) u) || w (weakLabel j (13*m) v)) = true) :
    ∀ i, ¬ ((u=13*i+8 ∧ v=13*i+13) ∨ (v=13*i+8 ∧ u=13*i+13)) := by
  intro i hi
  obtain ⟨a,b⟩ := guard_outside_every_weak_body i j (13*m)
  rcases hi with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,a,b] at hit

theorem weak_cut_fee_transport (m : Nat) (is : List Nat) (j : Nat) (k : Cut Nat)
    (hj : j < m) (hno : j ∉ is)
    (hH : k.oldHead ≤ 13*m) (hX : k.pivot ≤ 13*m) (hY : k.below ≤ 13*m)
    (keep : is.any (fun i => touchWitness m i k) = false) :
    let f := rankMap 0 0 (witnessFlags m is)
    rawStep (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is)
      (relabelCut (fun x => (f x).getD 0) k) =
        rawStep (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) k := by
  dsimp only
  obtain ⟨h,x,y,a,b,c⟩ := witness_kept_cut_names m is k keep
  have Hm (u v ru rv : Nat) (hu : rankMap 0 0 (witnessFlags m is) u = some ru)
      (hv : rankMap 0 0 (witnessFlags m is) v = some rv) :
      reducedWeakIncidence m is j ru rv = witnessWeakIncidence j m u v := by
    simp [reducedWeakIncidence,witnessWeakIncidence,incidence,
      weak_reducedOwn_agrees m is j u ru hj hno hu,weak_reducedOwn_agrees m is j v rv hj hno hv]
  have both (u v ru rv : Nat) (hu : rankMap 0 0 (witnessFlags m is) u = some ru)
      (hv : rankMap 0 0 (witnessFlags m is) v = some rv) (Bu : u ≤ 13*m) (Bv : v ≤ 13*m)
      (g : Bool → Bool → Int) :
      (reducedWeakIncidence m is j ru rv) * g (reducedI m is ru rv) (reducedT m is ru rv) =
        (witnessWeakIncidence j m u v) * g (witnessInit m u v) (witnessTarget m u v) := by
    rw [Hm u v ru rv hu hv]
    by_cases h : (w (weakLabel j (13*m) u) || w (weakLabel j (13*m) v)) = true
    · have no : ∀ i ∈ is, i < m → ¬ ((u=13*i+8 ∧ v=13*i+13) ∨ (v=13*i+8 ∧ u=13*i+13)) :=
        fun i _ _ => weak_edge_not_stitch h i
      unfold reducedI reducedT
      rw [reduced_source_bit_eq_of_not_stitch m is hu hv no,
        reduced_target_bit_eq_of_not_stitch m is hu hv Bu Bv no]
    · have N : w (weakLabel j (13*m) u) = false ∧ w (weakLabel j (13*m) v) = false := by
        simpa using h
      simp [witnessWeakIncidence,incidence,N.1,N.2]
  have DL := both _ _ _ _ b c hX hY rawDelete
  have AL := both _ _ _ _ a c hH hY rawInsert
  simp only [rawStep,relabelCut,a,b,c,Option.getD_some]
  rw [DL,AL]

end Pancake.Weak

namespace Pancake.Weak

def retainedOriginalCuts (m : Nat) (is : List Nat) (ks : List (Cut Nat)) : List (Cut Nat) :=
  ks.filter (fun k => !(is.any (fun i => touchWitness m i k)))

def rankedRetainedCuts (m : Nat) (is : List Nat) (ks : List (Cut Nat)) : List (Cut Nat) :=
  (retainedOriginalCuts m is ks).map
    (relabelCut (fun x => (rankMap 0 0 (witnessFlags m is) x).getD 0))

theorem witnessRank_member_bound {x m : Nat} (h : x ∈ witness m ++ [13*m]) : x ≤ 13*m := by
  rcases List.mem_append.mp h with h|h
  · have H := List.mem_range.mp ((witness_perm m).mem_iff.mp h)
    omega
  · simpa only [List.mem_singleton.mp h] using (Nat.le_refl (13*m))

theorem ranked_rawTotal_retainedWeak (m : Nat) (is : List Nat) {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (j : Nat) (hj : j < m) (hno : j ∉ is) :
    rawTotal (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is) (rankedRetainedCuts m is ks) =
      rawTotal (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) (retainedOriginalCuts m is ks) := by
  rw [rawTotal_asSum,rawTotal_asSum,rankedRetainedCuts,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  obtain ⟨H,V⟩ := List.mem_filter.mp hk
  obtain ⟨h,x,y⟩ := tr.cut_labels_mem H
  exact weak_cut_fee_transport m is j k hj hno (witnessRank_member_bound h)
    (witnessRank_member_bound x) (witnessRank_member_bound y) (by simpa using V)

theorem intact_ranked_weak_rawTotal (m : Nat) (is : List Nat) {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (j : Nat) (hj : j < m) (notSelected : j ∉ is)
    (notDamaged : j ∉ allWitnessDamage m is ks) :
    rawTotal (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is) (rankedRetainedCuts m is ks) =
      rawTotal (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) ks := by
  rw [ranked_rawTotal_retainedWeak m is tr.forget j hj notSelected]
  exact witness_intact_rawTotal_in_retained_tape m is tr indices zero j notSelected notDamaged

def weakInterior (m : Nat) : List Nat := (List.range (m-2)).map (·+1)

theorem weakInterior_mem {i m : Nat} : i ∈ weakInterior m ↔ 0<i ∧ i+2≤m := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    have H := List.mem_range.mp ha
    omega
  · intro h
    refine List.mem_map.mpr ⟨i-1,List.mem_range.mpr ?_,?_⟩ <;> omega

theorem weakInterior_nodup (m : Nat) : (weakInterior m).Nodup := by
  unfold weakInterior
  change List.Pairwise (fun a b => a ≠ b) _
  rw [List.pairwise_map]
  exact List.nodup_range.imp (by intro a b h e; apply h; omega)

def selectedWeak (m : Nat) (ks : List (Cut Nat)) : List Nat :=
  (weakInterior m).filter fun i =>
    rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks == 0

def intactWeak (m : Nat) (is : List Nat) (ks : List (Cut Nat)) : List Nat :=
  (weakInterior m).filter fun i => !(is ++ allWitnessDamage m is ks).contains i

theorem selectedWeak_nodup (m : Nat) (ks : List (Cut Nat)) : (selectedWeak m ks).Nodup :=
  List.Pairwise.filter _ (weakInterior_nodup m)

theorem selectedWeak_mem {i m : Nat} {ks : List (Cut Nat)} :
    i ∈ selectedWeak m ks ↔ (0<i ∧ i+2≤m) ∧
        rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0 := by
  simp [selectedWeak,weakInterior_mem]

theorem intactWeak_mem {i m : Nat} {is : List Nat} {ks : List (Cut Nat)} :
    i ∈ intactWeak m is ks ↔ (0<i ∧ i+2≤m) ∧ i ∉ is ∧ i ∉ allWitnessDamage m is ks := by
  simp [intactWeak,weakInterior_mem,not_or]

private theorem filter_partition_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h] <;> omega

private theorem nodup_subset_len (a b : List Nat) (h : a.Nodup) (hs : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain ⟨hxa,ha⟩ := List.nodup_cons.mp h
    have hx : x ∈ b := hs (by simp)
    have hh := ih (b.erase x) ha (by
      intro y hy
      exact (List.mem_erase_of_ne (by intro e; exact hxa (e ▸ hy))).mpr (hs (by simp [hy])))
    rw [List.length_erase_of_mem hx] at hh
    have hpos := List.length_pos_of_mem hx
    simp
    omega

theorem intactWeak_count (m : Nat) (is : List Nat) (ks : List (Cut Nat)) :
    m ≤ 2 + (intactWeak m is ks).length + is.length + (is.map (fun i => detachWitness m i ks)).sum := by
  let bad := is ++ allWitnessDamage m is ks
  let S := (weakInterior m).filter bad.contains
  have H := nodup_subset_len S bad (List.Pairwise.filter _ (weakInterior_nodup m)) (by
    intro x h
    exact List.contains_iff_mem.mp ((List.mem_filter.mp h).2))
  have C := filter_partition_length bad.contains (weakInterior m)
  change S.length + (intactWeak m is ks).length = (weakInterior m).length at C
  have D : (weakInterior m).length = m-2 := by simp [weakInterior]
  dsimp [bad] at H
  rw [List.length_append,allWitnessDamage_length] at H
  omega

end Pancake.Weak
