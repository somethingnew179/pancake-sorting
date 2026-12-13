import WeakStrongPartition
import ReducedLedger
import Assembly

namespace Pancake.Weak

theorem reducedWeakIncidence_symm (m : Nat) (is : List Nat) (j a b : Nat) :
    reducedWeakIncidence m is j a b = reducedWeakIncidence m is j b a := by
  simp [reducedWeakIncidence,Int.add_comm]

theorem reducedStrongIncidence_symm (m : Nat) (is : List Nat) (j a b : Nat) :
    reducedStrongIncidence m is j a b = reducedStrongIncidence m is j b a := by
  simp [reducedStrongIncidence,Int.add_comm]

theorem reducedWeakIncidence_nonneg (m : Nat) (is : List Nat) (j a b : Nat) :
    0 ≤ reducedWeakIncidence m is j a b := by
  unfold reducedWeakIncidence
  split <;> split <;> decide

theorem reducedStrongIncidence_nonneg (m : Nat) (is : List Nat) (j a b : Nat) :
    0 ≤ reducedStrongIncidence m is j a b := by
  unfold reducedStrongIncidence
  split <;> split <;> decide

theorem addRegions_symm_of (l : List (Nat → Nat → Int))
    (h : ∀ f ∈ l, ∀ a b, f a b = f b a) (a b : Nat) :
    addRegions l a b = addRegions l b a := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have H := h f (by simp) a b
    have H' := ih (fun f hf => h f (by simp [hf]))
    change f a b + addRegions l a b = f b a + addRegions l b a
    rw [H,H']

theorem addRegions_nonneg_of (l : List (Nat → Nat → Int))
    (h : ∀ f ∈ l, ∀ a b, 0 ≤ f a b) (a b : Nat) :
    0 ≤ addRegions l a b := by
  induction l with
  | nil => simp [addRegions]
  | cons f l ih =>
    change 0 ≤ f a b + addRegions l a b
    exact Int.add_nonneg (h f (by simp) a b) (ih (fun f hf => h f (by simp [hf])))

theorem lower_sum_of_local (indices : List Nat) (f : Nat → Int) (g : Nat → Nat)
    (bounds : ∀ i ∈ indices, 2 * (g i : Int) ≤ f i) :
    2 * ((indices.map g).sum : Int) ≤ (indices.map f).sum := by
  induction indices with
  | nil => simp
  | cons a xs ih =>
    have A := bounds a (by simp)
    have H := ih (fun i hi => bounds i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    omega

theorem unit_map_sum (js : List Nat) : (js.map (fun _ => 1)).sum = js.length := by
  induction js with
  | nil => rfl
  | cons a xs ih => simp [ih,Nat.add_comm]

theorem one_plus_map_sum (js : List Nat) (f : Nat → Nat) :
    (js.map (fun i => 1+f i)).sum = js.length + (js.map f).sum := by
  induction js with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega

theorem retainedCuts_length (m : Nat) (is : List Nat) (ks : List (Cut Nat)) :
    (rankedRetainedCuts m is ks).length + cutCount (fun k => is.any (fun i => touchWitness m i k)) ks
      = ks.length := by
  unfold rankedRetainedCuts retainedOriginalCuts cutCount
  rw [List.length_map]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases h : is.any (fun i => touchWitness m i k) <;> simp [h] <;> omega

theorem intact_ranked_region_raw_at_least_two (m : Nat) {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (j : Nat) (hj : j ∈ intactWeak m (selectedWeak m ks) ks) :
    let is := selectedWeak m ks
    2 ≤ rawTotal (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is) (rankedRetainedCuts m is ks) := by
  dsimp only
  let is := selectedWeak m ks
  obtain ⟨hm,hno,hint⟩ := intactWeak_mem.mp hj
  have indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m := fun i hi => (selectedWeak_mem.mp hi).1
  have zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0 :=
    fun i hi => (selectedWeak_mem.mp hi).2
  have T := witness_reduced_cutTape m is (selectedWeak_nodup m ks) tr indices zero
  have H := intact_ranked_weak_rawTotal m is tr indices zero j (by omega) hno hint
  have hNZ : rawTotal (witnessWeakIncidence j m) (witnessInit m) (witnessTarget m) ks ≠ 0 := by
    intro e
    exact hno (selectedWeak_mem.mpr ⟨hm,e⟩)
  obtain ⟨f,hf⟩ := normalized_fee_of_actual T List.nodup_range (reducedWeakIncidence m is j)
    (reducedWeakIncidence_symm m is j) (reducedWeakIncidence_nonneg m is j)
  change rawTotal (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is)
    (rankedRetainedCuts m is ks) = 2 * (f:Int) at hf
  rw [hf] at H ⊢
  omega

/-- All arithmetic and both budgets on the exact shared reduced cut tape.
The remaining input is the strong local lower bound and its actual markers. -/
theorem witness_budget_from_strong (m : Nat) {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (marks : Nat → Nat) (visits : Nat)
    (marked : visits ≤ ((weakInterior m).map marks).sum + 1)
    (enough : (selectedWeak m ks).length ≤ visits + ((selectedWeak m ks).map (fun i => detachWitness m i ks)).sum)
    (strongLocal : ∀ i ∈ weakInterior m,
      let is := selectedWeak m ks
      2 * ((1+marks i : Nat) : Int) ≤
        rawTotal (reducedStrongIncidence m is i) (reducedI m is) (reducedT m is)
          (rankedRetainedCuts m is ks)) :
    Nonempty (ErasureBudget m ops.length) := by
  let is := selectedWeak m ks
  let weak := intactWeak m is ks
  let strong := weakInterior m
  let fs := witnessFlags m is
  let cuts := rankedRetainedCuts m is ks
  let det := (is.map (fun i => detachWitness m i ks)).sum
  change visits ≤ (strong.map marks).sum + 1 at marked
  change is.length ≤ visits + det at enough
  let WF := addRegions (weak.map (reducedWeakIncidence m is))
  let SF := addRegions (strong.map (reducedStrongIncidence m is))
  have indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m := fun i hi => (selectedWeak_mem.mp hi).1
  have zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0 :=
    fun i hi => (selectedWeak_mem.mp hi).2
  have nd := selectedWeak_nodup m ks
  have T : CutTrace (reducedStack 0 fs) (List.range (reducedSize fs+1)) cuts :=
    witness_reduced_cutTape m is nd tr indices zero
  have nw : weak.Nodup := List.Pairwise.filter _ (weakInterior_nodup m)
  have ws (i : Nat) (hi : i ∈ weak) : i < m ∧ i ∉ is := by
    obtain ⟨h,hh,_⟩ := intactWeak_mem.mp hi
    exact ⟨by omega,hh⟩
  have st (i : Nat) (hi : i ∈ strong) : i < m := by
    obtain ⟨_,h⟩ := weakInterior_mem.mp hi
    omega
  have HW (a b : Nat) : WF a b = WF b a :=
    addRegions_symm_of _ (by
      intro f hf; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact reducedWeakIncidence_symm m is i) a b
  have HS (a b : Nat) : SF a b = SF b a :=
    addRegions_symm_of _ (by
      intro f hf; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact reducedStrongIncidence_symm m is i) a b
  have NW (a b : Nat) : 0 ≤ WF a b :=
    addRegions_nonneg_of _ (by
      intro f hf; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact reducedWeakIncidence_nonneg m is i) a b
  have NS (a b : Nat) : 0 ≤ SF a b :=
    addRegions_nonneg_of _ (by
      intro f hf; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact reducedStrongIncidence_nonneg m is i) a b
  obtain ⟨gapLe,wFee,sFee,wRaw,sRaw,tot⟩ := normalized_actual_reduced_budget fs T WF SF HW HS NW NS
    (mixedRegion_pointwise m is weak strong nw (weakInterior_nodup m) ws st)
  change rawTotal WF (reducedI m is) (reducedT m is) cuts = 2*(wFee:Int) at wRaw
  change rawTotal SF (reducedI m is) (reducedT m is) cuts = 2*(sFee:Int) at sRaw
  unfold WF at wRaw
  unfold SF at sRaw
  rw [rawTotal_addRegions,List.map_map] at wRaw sRaw
  have wLower := lower_sum_of_local weak
    (fun j => rawTotal (reducedWeakIncidence m is j) (reducedI m is) (reducedT m is) cuts)
    (fun _ => 1) (fun j hj => intact_ranked_region_raw_at_least_two m tr j hj)
  have sLower := lower_sum_of_local strong
    (fun j => rawTotal (reducedStrongIncidence m is j) (reducedI m is) (reducedT m is) cuts)
    (fun j => 1+marks j) strongLocal
  simp only [Function.comp_def] at wRaw sRaw
  rw [unit_map_sum,wRaw] at wLower
  rw [one_plus_map_sum,sRaw] at sLower
  have lengthS : strong.length = m-2 := by simp [strong,weakInterior]
  have countW := intactWeak_count m is ks
  change m ≤ 2 + weak.length + is.length + det at countW
  have countG := reducedGapCount_law fs
  have isBound (i : Nat) (hi : i ∈ is) : i < m := by have H := (indices i hi).2; omega
  rw [flags_count m is nd isBound,flags_length] at countG
  have countCuts := retainedCuts_length m is ks
  rw [witness_joint_weak_touch_count m is nd tr.forget indices zero, ← sizedTrace_lengths tr] at countCuts
  change cuts.length + (5*is.length + det) = ops.length at countCuts
  exact ⟨{
    reducedLength := cuts.length
    erasedWeak := is.length
    detached := det
    visits := visits
    reducedGaps := reducedGapCount fs
    weakFee := wFee
    strongFee := sFee
    initialReduced := countG
    deleted := by change cuts.length + 5*is.length + det ≤ ops.length; omega
    gapLower := gapLe
    bothRegions := tot
    weakLower := by change m ≤ wFee + 2 + is.length + det; omega
    strongLower := by change m + visits ≤ _; omega
    visitsLower := enough }⟩

end Pancake.Weak
