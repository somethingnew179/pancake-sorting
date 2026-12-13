import WeakFeeLift
import ReducedLedger

namespace Pancake

/-- Clamp every requested prefix to the actual pancake stack, strip the
empty/singleton identities, and add an unflippable bottom sentinel. Every
resulting move is recorded with its length and genuine two distinct seam
vertices. -/
theorem applyFlips_sizedTrace_nontrivial {α : Type} (xs : List α) (nd : xs.Nodup)
    (ops : List Nat) (sentinel : α) :
    ∃ (ks : List (Cut α)) (ns : List Nat),
      ns.length ≤ ops.length ∧
      SizedTrace (xs++[sentinel]) (applyFlips xs ops++[sentinel]) ks ns ∧
      (∀ k ∈ ks, k.oldHead ≠ k.pivot) ∧ (∀ n ∈ ns, 2 ≤ n ∧ n ≤ xs.length) := by
  induction ops generalizing xs with
  | nil => exact ⟨[],[],by simp,SizedTrace.nil _,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨tr,ns,hN,H,hne,hr⟩ := ih (flip k xs) (flip_nodup nd k)
    cases e : xs.take k with
    | nil =>
      have F : flip k xs = xs := by
        have h := List.take_append_drop k xs
        rw [e,List.nil_append] at h
        simpa [flip,e] using h
      rw [F] at H hr
      exact ⟨tr,ns,by simp at *; omega,by simpa [F] using H,hne,hr⟩
    | cons a rest =>
      cases rest with
      | nil =>
        have F : flip k xs = xs := by
          have h := List.take_append_drop k xs
          rw [e] at h
          simpa [flip,e] using h
        rw [F] at H hr
        exact ⟨tr,ns,by simp at *; omega,by simpa [F] using H,hne,hr⟩
      | cons b tail =>
        let q := (b::tail).getLast?.getD a
        have hq : (a::b::tail).getLast? = some q := List.getLast?_cons
        have nq : a ≠ q := by
          have N : (a::b::tail).Nodup := e ▸ nd.sublist (List.take_sublist k xs)
          have HH : (b::tail).getLast? = some q := List.getLast?_cons_cons ▸ hq
          exact fun eq => (List.nodup_cons.mp N).1 (eq ▸ List.mem_of_getLast? HH)
        have hex : ∃ y, (xs.drop k ++ [sentinel]).head? = some y := by
          cases xs.drop k <;> simp
        obtain ⟨y,hy⟩ := hex
        let move : Cut α := ⟨a,q,y⟩
        let n := (xs.take k).length
        have hs : SizedTrace (xs.take k ++ (xs.drop k ++ [sentinel]))
            (applyFlips (flip k xs) ks ++ [sentinel]) (move::tr) (n::ns) :=
          SizedTrace.cons (k:=move) (by rw [e]; rfl) (by rw [e]; exact hq) hy
            (by simpa only [flip,List.append_assoc] using H)
        rw [← List.append_assoc,List.take_append_drop] at hs
        refine ⟨move::tr,n::ns,by simp [hN],hs,?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact nq
          · exact hne _ hz
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact ⟨by dsimp [n]; rw [e]; simp,by simp only [n,List.length_take]; omega⟩
          · simpa only [flip_length] using hr _ hz

theorem witness_sizedTrace_nontrivial (m : Nat) (ops : List Nat)
    (h : applyFlips (witness m) ops = List.range (13*m)) :
    ∃ (ks : List (Cut Nat)) (ns : List Nat), ns.length ≤ ops.length ∧
      SizedTrace (witness m++[13*m]) (List.range (13*m)++[13*m]) ks ns ∧
      ∀ k ∈ ks, k.oldHead ≠ k.pivot := by
  have nd := (witness_perm m).nodup_iff.mpr List.nodup_range
  obtain ⟨ks,ns,hle,H,hN,_⟩ := applyFlips_sizedTrace_nontrivial (witness m) nd ops (13*m)
  rw [h] at H
  exact ⟨ks,ns,hle,H,hN⟩

end Pancake

namespace Pancake

theorem ErasePlan.sizedTrace_filterMap
    (f : Nat → Option Nat) (dropCut : Cut Nat → Bool)
    {p : List Nat} {ops : List Nat} {mask : List Bool}
    (plan : ErasePlan (fun x => (f x).isSome) p ops mask)
    {q : List Nat} {ks : List (Cut Nat)}
    (tr : SizedTrace p q ks ops) (hmask : ks.map dropCut = mask)
    (keep : ∀ k ∈ ks, dropCut k = false →
      (f k.oldHead).isSome = true ∧ (f k.pivot).isSome = true ∧ (f k.below).isSome = true) :
    SizedTrace (p.filterMap f) (q.filterMap f)
      ((ks.filter (fun k => !dropCut k)).map (fun k => ⟨(f k.oldHead).getD 0,
        (f k.pivot).getD 0,(f k.below).getD 0⟩))
      (scanErase (fun x => (f x).isSome) p ops mask) := by
  induction plan generalizing q ks with
  | nil p =>
    cases tr
    exact SizedTrace.nil _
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
    have Hlen : L.length = ((p.take n).filter (fun x => (f x).isSome)).length := by
      dsimp [L]
      rw [filterMap_is_filter_then_map,List.length_map]
    have H := SizedTrace.cons HH HX HY sub
    rw [Hlen] at H
    simpa [List.filter_cons,hd,k,scanErase] using H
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
    change SizedTrace _ _ _ (scanErase (fun x => (f x).isSome) p (caps++rest) (List.replicate caps.length true ++ mask))
    rw [scanErase_suppress,← hmid]
    simpa [hKs,List.filter_append,hNA] using sub

end Pancake

namespace Pancake.Weak

theorem witness_reduced_sizedTape
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    SizedTrace (reducedStack 0 fs) (List.range (reducedSize fs+1))
      ((ks.filter (fun k => !(is.any (fun i => touchWitness m i k)))).map
        (relabelCut (fun x => (f x).getD 0))) (witnessCanonicalOps m is ks ops) := by
  dsimp only
  let fs := witnessFlags m is
  let f := rankMap 0 0 fs
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,fs,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  have F := plan.sizedTrace_filterMap f (fun k => is.any (fun i => touchWitness m i k)) tr rfl (by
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

namespace Pancake

theorem SizedTrace.nontrivial_sizes {α : Type} {p q : List α} {ks : List (Cut α)}
    {ops : List Nat} (tr : SizedTrace p q ks ops)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot) :
    ∀ n ∈ ops, 2 ≤ n ∧ n < p.length := by
  induction tr with
  | nil => simp
  | @cons a b q cut ks ops h x y rest ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · have hL := StrongProjection.length_two_of_head_ne_last a cut.oldHead cut.pivot h x
        (nontrivial cut (by simp))
      have hR : 0 < b.length := by
        cases b <;> simp_all
      exact ⟨hL,by simp; omega⟩
    · simpa only [List.length_append,List.length_reverse] using ih
        (fun k hk => nontrivial k (by simp [hk])) n hn

end Pancake

namespace Pancake.Weak

/-- The outgoing operation tape is exactly the canonical scan, and the rank
projection of each retained original cut has distinct head and pivot. Hence each
operation acts on at least two labels without touching the fixed sentinel. -/
theorem witness_reduced_sizedTape_nontrivial
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot) :
    let fs := witnessFlags m is
    let tape := rankedRetainedCuts m is ks
    let ns := witnessCanonicalOps m is ks ops
    SizedTrace (reducedStack 0 fs) (List.range (reducedSize fs+1)) tape ns ∧
      (∀ k ∈ tape, k.oldHead ≠ k.pivot) ∧
      (∀ n ∈ ns, 2 ≤ n ∧ n < (reducedStack 0 fs).length) ∧ ns.length = tape.length := by
  dsimp only
  have H := witness_reduced_sizedTape m is nd tr indices zero
  have Htr : SizedTrace (reducedStack 0 (witnessFlags m is))
      (List.range (reducedSize (witnessFlags m is)+1)) (rankedRetainedCuts m is ks)
      (witnessCanonicalOps m is ks ops) := H
  have hn : ∀ k ∈ rankedRetainedCuts m is ks, k.oldHead ≠ k.pivot := by
    intro k hk he
    unfold rankedRetainedCuts at hk
    obtain ⟨raw,hRaw,rfl⟩ := List.mem_map.mp hk
    have Hkeep := List.mem_filter.mp hRaw
    obtain ⟨h,x,y,a,b,c⟩ := witness_kept_cut_names m is raw (by simpa using Hkeep.2)
    apply nontrivial raw Hkeep.1
    apply rankMap_zero_injective a b
    simpa [relabelCut,a,b] using he
  exact ⟨Htr,hn,Htr.nontrivial_sizes hn,sizedTrace_lengths Htr⟩

/-- The signed visit as an actual vertex number on the very same tape,
ready to use in a strong-marker proof. -/
theorem witness_reduced_indexed_pure_stitch_visit
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (i : Nat) (hi : i ∈ is) (ndet : detachWitness m i ks = 0) :
    let fs := witnessFlags m is
    let b := reducedSize (fs.take i)
    let ns := witnessCanonicalOps m is ks ops
    ∃ (j : Nat) (out : List Nat), j ≤ ns.length ∧
      (applyFlips (reducedStack 0 fs) (ns.take j) = (b+8)::(b+9)::out ∨
       applyFlips (reducedStack 0 fs) (ns.take j) = (b+9)::(b+8)::out) := by
  dsimp only
  obtain ⟨qs,ss,out,hops,V⟩ := witness_canonical_pure_stitch_visit m is nd tr indices zero i hi ndet
  have H := rankMap_original 0 0 (witnessFlags m is)
  rw [originalMaskStack_eq,flags_length] at H
  simp only [Nat.zero_add,List.map_id'] at H
  rw [H] at V
  exact ⟨qs.length,out,by simp [hops],by simpa [hops,List.take_left] using V⟩

end Pancake.Weak
