import FullAssembly
import TraceNormalization
import StrongMarkerPart
import StrongPhysicalCompleteness

namespace Pancake.Weak

/-- Each deletion seam in the actual ranked retained tape avoids all
sewn pairs, not just the seams of a conveniently chosen projection. -/
theorem witness_retainedTape_no_stitch
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot)
    (i : Nat) (hi : i ∈ is) (k : Cut Nat) (hk : k ∈ rankedRetainedCuts m is ks) :
    let b := reducedBase m is i
    Strong.edge k.pivot k.below ≠ Strong.edge (b+8) (b+9) := by
  dsimp only
  obtain ⟨R,Hne,_,Hlen⟩ := witness_reduced_sizedTape_nontrivial m is nd tr indices zero nontrivial
  obtain ⟨j,hj,hk'⟩ := List.getElem_of_mem hk
  have HJ : j < (witnessCanonicalOps m is ks ops).length := by simpa [Hlen] using hj
  have P : (rankedRetainedCuts m is ks)[j]? = some k := by
    rw [List.getElem?_eq_getElem hj,hk']
  obtain ⟨q,pre,tail,hq,_,_,hp,hh,hx,hy⟩ := R.cut_at j HJ
  rw [P] at hq
  have e := Option.some.inj hq
  subst q
  have H := rankMap_original 0 0 (witnessFlags m is)
  rw [originalMaskStack_eq,flags_length] at H
  simp only [Nat.zero_add,List.map_id'] at H
  rw [← H] at hp
  have avoid := witness_canonical_cut_does_not_delete_stitch m is nd tr indices zero i hi
    j HJ pre tail k.oldHead k.pivot k.below hh hx hy (Hne k hk) hp
  intro eq
  have HE := StrongPackets.normEdge_eq_iff.mp eq
  exact avoid HE

def flagAt (fs : List Bool) (i : Nat) : Bool := fs[i]?.getD false

theorem flagAt_selected (m : Nat) (is : List Nat) (i : Nat) (h : i < m) :
    flagAt (witnessFlags m is) i = true ↔ i ∈ is := by
  have hi : i < (witnessFlags m is).length := by simpa using h
  simp only [flagAt,List.getElem?_eq_getElem hi,Option.getD_some]
  simp [witnessFlags]


theorem witness_budget (m : Nat) {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot) :
    Nonempty (ErasureBudget m ops.length) := by
  let is := selectedWeak m ks
  let fs := witnessFlags m is
  let ps := pureOnly m ks is
  let tape := rankedRetainedCuts m is ks
  have indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m := fun i hi => (selectedWeak_mem.mp hi).1
  have zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0 :=
    fun i hi => (selectedWeak_mem.mp hi).2
  have nd := selectedWeak_nodup m ks
  have psNd : ps.Nodup := List.Pairwise.filter _ nd
  have psRange (i : Nat) (hi : i ∈ ps) : 0 < i ∧ i+2 ≤ m := indices i (List.mem_filter.mp hi).1
  have psSub (i : Nat) (hi : i ∈ ps) : i ∈ is ∧ i < m :=
    ⟨(List.mem_filter.mp hi).1,by have H := (psRange i hi).2; omega⟩
  obtain ⟨sg,visit⟩ := witness_choose_stitch_signs m is nd tr indices zero
  let marks := fun i => (markerNeed ps sg i).length
  have hm := sum_interior_markerNeed m ps sg psNd psRange
  have marked : ps.length ≤ ((weakInterior m).map marks).sum + 1 := hm.2
  have enough := pureOnly_count m ks is
  apply witness_budget_from_strong m tr marks ps.length marked enough
  intro i hi
  have hr := weakInterior_mem.mp hi
  let c := markerBlockConfig fs ps sg i
  have hc : c ∈ Strong.cases := markerBlockConfig_in_cases m is ps sg psSub psNd i hr.1
  have flaglen : fs.length = m := flags_length m is
  have HSplit := markerBlockConfig_split fs ps sg i (by rw [flaglen]; exact hr)
  obtain ⟨pre,tail,hfs,hbase,hb,Hn⟩ := HSplit
  let base := reducedBase m is i
  change fs = pre ++ c.left :: c.right :: tail at hfs
  change base = reducedSize pre + keptSize c.left at hbase
  change 1 ≤ base at hb
  change base+9 < reducedSize fs+1 at Hn
  obtain ⟨Tr,Ntr,_,_⟩ := witness_reduced_sizedTape_nontrivial m is nd tr indices zero nontrivial
  have T : CutTrace (reducedStack 0 (pre ++ c.left :: c.right :: tail)) (List.range (reducedSize fs+1)) tape := by
    rw [← hfs]
    exact Tr.forget
  have Hvis := witness_markerNeed_pivots m is nd tr indices zero sg visit i hr
  have hvis : ∀ a ∈ c.need, ∃ k ∈ tape, StrongPhysicalEnds.fixedName base k.pivot = a :=
    fun a ha => (Hvis a ha).2
  have locks (k : Cut Nat) (hk : k ∈ tape) :
    ¬ ((c.left = true ∧ Strong.edge k.pivot k.below = Strong.edge (base-1) base) ∨
      (c.right = true ∧ Strong.edge k.pivot k.below = Strong.edge (base+8) (base+9))) := by
    intro yes
    rcases yes with ⟨hl,he⟩ | ⟨ht,he⟩
    · have hsmall : i-1 < m := by omega
      have hSel := (flagAt_selected m is (i-1) hsmall).mp hl
      have hF := (witnessFlags_true_index m is (i-1)).2 ⟨hsmall,hSel⟩
      have H := marker_successor_base fs (i-1) hF
      have E : i-1+1=i := by omega
      rw [E] at H
      change base = reducedBase m is (i-1)+9 at H
      have h8 : base-1 = reducedBase m is (i-1)+8 := by omega
      rw [h8,H] at he
      exact witness_retainedTape_no_stitch m is nd tr indices zero nontrivial (i-1) hSel k hk he
    · have hsmall : i < m := by omega
      have hSel := (flagAt_selected m is i hsmall).mp ht
      exact witness_retainedTape_no_stitch m is nd tr indices zero nontrivial i hSel k hk he
  have HH := StrongPhysicalCompleteness.rank_trace_strong_lower c pre tail (reducedSize fs+1) tape
    hc (by rw [← hbase]; exact Hn) T Ntr (by simpa only [← hbase] using locks)
    (by simpa only [← hbase] using hvis)
  have weight : StrongRankClassification.rankIncidence base = reducedStrongIncidence m is i := by
    funext a b
    simp [StrongRankClassification.rankIncidence,reducedStrongIncidence,reducedStrongOwn,base,
      Bool.and_eq_true]
  rw [StrongPhysicalCompleteness.rankRaw_eq_appearsBit,← hbase,weight,← hfs] at HH
  change 2 * (1 + (marks i : Int)) ≤ _ at HH
  simpa only [Int.natCast_add] using HH

end Pancake.Weak

namespace Pancake

/-- An explicit witness on exactly n ranks requires at least
14 floor(n/13)−2 unsigned prefix reversals. The path is arbitrary. -/
theorem pancake_sorting_lower_14_13 (n : Nat) (hn : 39 ≤ n) {ops : List Nat}
    (sorted : applyFlips (paddedWitness n) ops = List.range n) :
    14*(n/13)-2 ≤ ops.length := by
  have hard (m : Nat) (hm : 3 ≤ m) (qs : List Nat)
      (hs : applyFlips (witness m) qs = List.range (13*m)) : 14*m ≤ qs.length+2 := by
    obtain ⟨ks,ns,hlen,tr,nontrivial⟩ := witness_sizedTrace_nontrivial m qs hs
    obtain ⟨budget⟩ := Weak.witness_budget m tr nontrivial
    have H := budget.cost
    omega
  have h13 : 13*(n/13) ≤ n := by omega
  have hm : 3 ≤ n/13 := by omega
  have hmem : ∀ a ∈ witness (n/13), a < 13*(n/13) :=
    fun a ha => List.mem_range.mp ((witness_perm (n/13)).mem_iff.mp ha)
  have hh (qs : List Nat) (hqs : applyFlips (witness (n/13)) qs = List.range (13*(n/13))) :
      14*(n/13)-2 ≤ qs.length := by
    have H := hard (n/13) hm qs hqs
    omega
  exact padding_bound h13 hmem hh ops sorted

/-- Diameter version, phrased as a worst-case permutation on n labels. -/
theorem pancake_diameter_lower_14_13 (n : Nat) (hn : 39 ≤ n) :
    ∃ p : List Nat, p.Perm (List.range n) ∧
      ∀ ops : List Nat, applyFlips p ops = List.range n → 14*(n/13)-2 ≤ ops.length :=
  ⟨paddedWitness n,paddedWitness_perm n,fun _ sorted => pancake_sorting_lower_14_13 n hn sorted⟩

end Pancake
