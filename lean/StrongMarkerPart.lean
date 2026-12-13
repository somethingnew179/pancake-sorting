import WeakMarkerOwnership
import StrongPhysicalEnds
import WeakDamageLedger

import TraceNormalization
namespace Pancake.Weak

/-- Scheduled sign and physical top-two witness, in one canonical reduced history. -/
def SignedStitchVisit (stack ops : List Nat) (fs : List Bool) (i : Nat)
    (positive : Bool) : Prop :=
  let b := reducedSize (fs.take i)
  ∃ pre post out, ops = pre ++ post ∧
    applyFlips stack pre = (if positive then b+8 else b+9) ::
      (if positive then b+9 else b+8) :: out

def markerLabel (positive : Bool) : Nat := if positive then 9 else 1

/-- The selected flag contributes exactly the nine-rank strong core. -/
theorem marker_successor_base (fs : List Bool) (i : Nat) (h : fs[i]? = some true) :
    reducedSize (fs.take (i+1)) = reducedSize (fs.take i) + 9 := by
  rw [List.take_add,reducedSize_append]
  have drop : fs.drop i = true :: fs.drop (i+1) := by
    obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.drop_eq_getElem_cons hl,hv]
  rw [drop]
  simp [reducedSize,keptSize]

theorem witness_choose_stitch_signs
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    ∃ sign : Nat → Bool, ∀ i ∈ pureOnly m ks is,
      SignedStitchVisit (reducedStack 0 (witnessFlags m is))
        (witnessCanonicalOps m is ks ops) (witnessFlags m is) i (sign i) := by
  classical
  let fs := witnessFlags m is
  let R := reducedStack 0 fs
  let cs := witnessCanonicalOps m is ks ops
  let sign := fun i => decide (SignedStitchVisit R cs fs i true)
  refine ⟨sign,?_⟩
  intro i hi
  obtain ⟨hm,hz⟩ := List.mem_filter.mp hi
  change i ∈ is at hm
  have H := witness_canonical_pure_stitch_visit m is nd tr indices zero i hm (beq_iff_eq.mp hz)
  dsimp only at H
  have hs := rankMap_original 0 0 fs
  rw [originalMaskStack_eq,flags_length] at hs
  simp only [Nat.zero_add,List.map_id'] at hs
  change (witness m ++ [13*m]).filterMap (rankMap 0 0 fs) = R at hs
  rw [hs] at H
  have prop : SignedStitchVisit R cs fs i true ∨ SignedStitchVisit R cs fs i false := by
    obtain ⟨pre,post,out,hops,hvisit⟩ := H
    rcases hvisit with h|h
    · exact .inl ⟨pre,post,out,hops,h⟩
    · exact .inr ⟨pre,post,out,hops,h⟩
  by_cases h : SignedStitchVisit R cs fs i true
  · change SignedStitchVisit R cs fs i (decide (SignedStitchVisit R cs fs i true))
    rw [decide_eq_true h]
    exact h
  · have hh := prop.resolve_left h
    simpa only [sign,h,decide_false] using hh

def markerOwners (ps : List Nat) (sign : Nat → Bool) (b : Nat) : List Nat :=
  ps.filter (fun i => markerOwner i (sign i) == b)

def markerNeed (ps : List Nat) (sign : Nat → Bool) (b : Nat) : List Nat :=
  ((markerOwners ps sign b).map (fun i => markerLabel (sign i))).mergeSort

theorem markerNeed_length (ps : List Nat) (sign : Nat → Bool) (b : Nat) :
    (markerNeed ps sign b).length = (markerOwners ps sign b).length := by
  simp [markerNeed]

theorem markerNeed_mem {ps : List Nat} {sign : Nat → Bool} {b r : Nat} :
    r ∈ markerNeed ps sign b ↔
      ∃ i ∈ ps, markerOwner i (sign i) = b ∧ markerLabel (sign i) = r := by
  unfold markerNeed markerOwners
  simp [List.mem_mergeSort, and_assoc]

private theorem label_injective_at_owner (sign : Nat → Bool) {i j b : Nat}
    (hi : markerOwner i (sign i) = b) (hj : markerOwner j (sign j) = b)
    (hlabel : markerLabel (sign i) = markerLabel (sign j)) : i = j := by
  cases e : sign i <;> cases f : sign j <;> simp [e,f,markerLabel,markerOwner] at hi hj hlabel
  all_goals omega

theorem markerNeed_nodup (ps : List Nat) (sign : Nat → Bool) (b : Nat) (nd : ps.Nodup) :
    (markerNeed ps sign b).Nodup := by
  unfold markerNeed
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  -- pairwise chain with scoped injectivity on each side of the list.
  apply List.pairwise_map.mpr
  have H := List.Pairwise.filter (fun i => markerOwner i (sign i) == b) nd
  exact List.Pairwise.imp_of_mem (by
    intro i j hi hj hij hv
    apply hij
    exact label_injective_at_owner sign (beq_iff_eq.mp (List.mem_filter.mp hi).2)
      (beq_iff_eq.mp (List.mem_filter.mp hj).2) hv) H

theorem markerNeed_mem_one_or_nine {ps : List Nat} {sign : Nat → Bool} {b r : Nat}
    (h : r ∈ markerNeed ps sign b) : r = 1 ∨ r = 9 := by
  obtain ⟨i,_,_,hr⟩ := markerNeed_mem.mp h
  cases e : sign i <;> simp [markerLabel,e] at hr <;> simp [← hr]

theorem markerNeed_sorted (ps : List Nat) (sign : Nat → Bool) (b : Nat) :
    (markerNeed ps sign b).Pairwise (· ≤ ·) := by
  have hh := List.sorted_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
    (fun _ _ _ a b => decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b => Bool.or_eq_true_iff.mpr ((Nat.le_total a b).imp decide_eq_true decide_eq_true))
    ((markerOwners ps sign b).map (fun i => markerLabel (sign i)))
  exact hh.imp (fun h => of_decide_eq_true h)

theorem markerNeed_cases (ps : List Nat) (sign : Nat → Bool) (b : Nat) (nd : ps.Nodup) :
    markerNeed ps sign b = [] ∨ markerNeed ps sign b = [1] ∨
      markerNeed ps sign b = [9] ∨ markerNeed ps sign b = [1,9] := by
  have H : ∀ {r}, r ∈ markerNeed ps sign b → r = 1 ∨ r = 9 := fun h => markerNeed_mem_one_or_nine h
  have N := markerNeed_nodup ps sign b nd
  have W := markerNeed_sorted ps sign b
  generalize he : markerNeed ps sign b = l at H N W ⊢
  cases l with
  | nil => simp
  | cons a xs =>
    have ha := H (by simp : a ∈ a::xs)
    have hN := List.nodup_cons.mp N
    have hW := List.pairwise_cons.mp W
    cases xs with
    | nil => rcases ha with rfl|rfl <;> simp
    | cons b ys =>
      have hb := H (by simp : b ∈ a::b::ys)
      have hd : a ≠ b := by intro e; exact hN.1 (by simp [e])
      have hle : a ≤ b := hW.1 b (by simp)
      have ha' : a = 1 := by omega
      have hb' : b = 9 := by omega
      subst a
      subst b
      cases ys with
      | nil => simp
      | cons c zs =>
        have hc := H (by simp : c ∈ 1::9::c::zs)
        rcases hc with rfl|rfl
        · exact False.elim (hN.1 (by simp))
        · exact False.elim ((List.nodup_cons.mp hN.2).1 (by simp))

end Pancake.Weak

namespace Pancake

/-- After a nonempty prefix the top rank is the pivot of its last cut. -/
theorem SizedTrace.head_hit_nonempty {p q : List Nat} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace p q ks ops) (he : ops ≠ []) (r : Nat) (hr : q.head? = some r) :
    ∃ k ∈ ks, k.pivot = r := by
  induction tr with
  | nil => exact False.elim (he rfl)
  | @cons a b q k ks ns hh hx hy tail ih =>
    cases ns with
    | nil =>
      rw [← tail.apply] at hr
      change (a.reverse ++ b).head? = some r at hr
      have HP : (a.reverse ++ b).head? = some k.pivot := by
        simp [List.head?_append,List.head?_reverse,hx]
      exact ⟨k,by simp,Option.some.inj (HP.symm.trans hr)⟩
    | cons o ns =>
      obtain ⟨j,hj,hp⟩ := ih (by simp) hr
      exact ⟨j,by simp [hj],hp⟩

theorem SizedTrace.pivot_hit_of_prefix {p q : List Nat} {ks : List (Cut Nat)}
    {ops : List Nat} (tr : SizedTrace p q ks ops) {pref suff : List Nat}
    (hop : ops = pref ++ suff) {r : Nat}
    (hr : (applyFlips p pref).head? = some r) (first : p.head? ≠ some r) :
    ∃ k ∈ ks, k.pivot = r := by
  have hnon : pref ≠ [] := by rintro rfl; exact first hr
  obtain ⟨mid,L,R,hks,_,A,_⟩ := tr.split_ops pref suff hop
  rw [A.apply] at hr
  obtain ⟨k,hk,h⟩ := A.head_hit_nonempty hnon r hr
  exact ⟨k,hks ▸ List.mem_append_left _ hk,h⟩

end Pancake

namespace Pancake.Weak

/-- Every label in the selected exact need list is a real visit to the
corresponding owned rank of this strong block. The list stores names 1 and
9, not the physical rank after the weak excision. -/
theorem markerNeed_head_visit
    (m : Nat) (is ps : List Nat) (sign : Nat → Bool)
    (stack ops : List Nat)
    (sub : ∀ i ∈ ps, i ∈ is ∧ i < m)
    (visit : ∀ i ∈ ps, SignedStitchVisit stack ops (witnessFlags m is) i (sign i))
    (b r : Nat) (hr : r ∈ markerNeed ps sign b) :
    let base := reducedSize ((witnessFlags m is).take b)
    r ∈ Strong.Q ∧ ∃ pre post, ops = pre ++ post ∧
      (applyFlips stack pre).head? = some (base+(r-1)) ∧
      StrongPhysicalEnds.fixedName base (base+(r-1)) = r := by
  dsimp only
  obtain ⟨i,hi,hb,hl⟩ := markerNeed_mem.mp hr
  obtain ⟨pre,post,out,hops,hvisit⟩ := visit i hi
  have hIs := sub i hi
  let fs := witnessFlags m is
  let a := reducedSize (fs.take i)
  change applyFlips stack pre = (if sign i then a+8 else a+9) ::
    (if sign i then a+9 else a+8) :: out at hvisit
  rw [← hb,← hl]
  cases hsign : sign i
  · simp only [hsign,markerOwner,markerLabel,Bool.false_eq_true,if_false,Nat.reduceSub,Nat.add_zero]
    have hlen : i < fs.length := by simpa [fs] using hIs.2
    have hg : fs[i]? = some true := by
      rw [List.getElem?_eq_getElem hlen]
      simp [fs,witnessFlags,hIs.1]
    have eq := marker_successor_base fs i hg
    change 1 ∈ Strong.Q ∧ ∃ pre post, ops = pre ++ post ∧
      (applyFlips stack pre).head? = some (reducedSize (fs.take (i+1))) ∧ _
    refine ⟨by decide,pre,post,hops,?_,?_⟩
    · simp [eq,hvisit,hsign,a]
    · simpa only [Nat.add_zero] using
        StrongPhysicalEnds.fixedName_local (reducedSize (fs.take (i+1))) 0 (by decide)
  · simp only [hsign,markerOwner,markerLabel,if_true,Nat.reduceSub]
    refine ⟨by decide,pre,post,hops,?_,?_⟩
    · simp [hvisit,hsign,a,fs]
    · exact StrongPhysicalEnds.fixedName_local (reducedSize (fs.take i)) 8 (by decide)

def markerInteriorBlocks (m : Nat) : List Nat := (List.range (m-2)).map (·+1)

theorem markerInterior_mem {i m : Nat} :
    i ∈ markerInteriorBlocks m ↔ 0<i ∧ i+2≤m := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    have H := List.mem_range.mp ha
    omega
  · intro h
    refine List.mem_map.mpr ⟨i-1,List.mem_range.mpr ?_,?_⟩ <;> omega

theorem markerInterior_nodup (m : Nat) : (markerInteriorBlocks m).Nodup := by
  unfold markerInteriorBlocks
  change List.Pairwise (fun a b => a ≠ b) _
  rw [List.pairwise_map]
  exact List.nodup_range.imp (by intro a b h e; apply h; omega)

private theorem sum_count_add_owner (bs : List Nat) (nd : bs.Nodup) (a : Nat) (f : Nat → Nat) :
    (bs.map (fun b => (if a=b then 1 else 0)+f b)).sum =
      (bs.map f).sum + (if a ∈ bs then 1 else 0) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨notmem,hn⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih hn,List.mem_cons]
    by_cases h : a=b
    · subst a
      simp [notmem]
      omega
    · simp [h,Nat.add_assoc]

private theorem sum_length_markerOwners (ps bs : List Nat) (sign : Nat → Bool) (nd : bs.Nodup) :
    (bs.map (fun b => (markerOwners ps sign b).length)).sum =
      (ps.filter (fun i => bs.contains (markerOwner i (sign i)))).length := by
  induction ps with
  | nil =>
    induction bs with
    | nil => rfl
    | cons a bs ih => simpa [markerOwners,List.nodup_cons.mp nd |>.2] using ih (List.nodup_cons.mp nd).2
  | cons j ps ih =>
    have H (b : Nat) : (markerOwners (j::ps) sign b).length =
        (if markerOwner j (sign j)=b then 1 else 0)+(markerOwners ps sign b).length := by
      by_cases he : markerOwner j (sign j)=b
      · simp [markerOwners,he,Nat.add_comm]
      · simp [markerOwners,he]
    simp only [H,sum_count_add_owner bs nd,ih,List.filter_cons]
    by_cases h : markerOwner j (sign j) ∈ bs
    · simp [h,Nat.add_comm]
    · simp [h]

private theorem count_filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h] <;> omega

private theorem length_le_one_of_unique_members {α : Type} (xs : List α) (nd : xs.Nodup)
    (H : ∀ x ∈ xs, ∀ y ∈ xs, x=y) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have he := H x (by simp) y (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [he]))

/-- Interior owner counts account for every chosen pure mark except at most
one terminal negative mark (the last legal weak index). No initial block
can be charged. -/
theorem sum_interior_markerNeed (m : Nat) (ps : List Nat) (sign : Nat → Bool)
    (nd : ps.Nodup) (range : ∀ i ∈ ps, 0<i ∧ i+2≤m) :
    let total := ((markerInteriorBlocks m).map (fun b => (markerNeed ps sign b).length)).sum
    total ≤ ps.length ∧ ps.length ≤ total+1 := by
  dsimp only
  simp only [markerNeed_length]
  let bs := markerInteriorBlocks m
  rw [sum_length_markerOwners ps bs sign (markerInterior_nodup m)]
  let p := fun i => bs.contains (markerOwner i (sign i))
  have C := count_filter_partition p ps
  have B : (ps.filter (fun x => !p x)).length ≤ 1 := by
    apply length_le_one_of_unique_members _ (List.Pairwise.filter _ nd)
    have term (i : Nat) (hi : i ∈ ps.filter (fun x => !p x)) : i+2=m := by
      obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
      obtain ⟨hl,hu⟩ := range i hm
      obtain ⟨hr,hh⟩ := markerOwner_interior_or_terminal (sign i) hl hu
      rcases hh with h|h
      · have hb : markerOwner i (sign i) ∈ bs := markerInterior_mem.mpr ⟨hr,h⟩
        have hh : p i = true := List.contains_iff_mem.mpr hb
        simp [hh] at hf
      · exact h.2
    intro x hx y hy
    have H := term x hx
    have K := term y hy
    omega
  change (ps.filter p).length ≤ ps.length ∧ ps.length ≤ (ps.filter p).length + 1
  omega

end Pancake.Weak

namespace Pancake.Weak

/-- This is the finite NO-check at the maximum even raw budget that would
contradict the desired local bound. -/
def markerBlockConfig (fs : List Bool) (ps : List Nat) (sign : Nat → Bool) (b : Nat) :
    Strong.Config :=
  let need := markerNeed ps sign b
  ⟨(fs[b-1]?).getD false,(fs[b]?).getD false,need,2*need.length⟩

theorem markerBlockConfig_neighbors (m : Nat) (is ps : List Nat) (sign : Nat → Bool)
    (sub : ∀ i ∈ ps, i ∈ is ∧ i<m) (b : Nat) (hb : 0 < b) :
    let c := markerBlockConfig (witnessFlags m is) ps sign b
    (1 ∈ c.need → c.left = true) ∧ (9 ∈ c.need → c.right = true) := by
  dsimp only [markerBlockConfig]
  constructor
  · intro hm
    obtain ⟨i,hi,hb',hlabel⟩ := markerNeed_mem.mp hm
    have H : sign i = false := by cases e : sign i <;> simp [e,markerLabel] at hlabel ⊢
    have hI : i=b-1 := by simp [markerOwner,H] at hb'; omega
    obtain ⟨hIs,hLt⟩ := sub i hi
    have F := (witnessFlags_true_index m is i).2 ⟨hLt,hIs⟩
    rw [← hI,F]
    rfl
  · intro hm
    obtain ⟨i,hi,hb',hlabel⟩ := markerNeed_mem.mp hm
    have H : sign i = true := by cases e : sign i <;> simp [e,markerLabel] at hlabel ⊢
    have hI : i=b := by simpa [markerOwner,H] using hb'
    obtain ⟨hIs,hLt⟩ := sub i hi
    have F := (witnessFlags_true_index m is i).2 ⟨hLt,hIs⟩
    rw [← hI,F]
    rfl

theorem markerBlockConfig_in_cases (m : Nat) (is ps : List Nat) (sign : Nat → Bool)
    (sub : ∀ i ∈ ps, i ∈ is ∧ i<m) (nd : ps.Nodup) (b : Nat) (hb : 0 < b) :
    markerBlockConfig (witnessFlags m is) ps sign b ∈ Strong.cases := by
  let c := markerBlockConfig (witnessFlags m is) ps sign b
  have hn := markerBlockConfig_neighbors m is ps sign sub b hb
  change (1 ∈ c.need → c.left = true) ∧ (9 ∈ c.need → c.right = true) at hn
  have hc : c.budget = 2*c.need.length := rfl
  have hcases := markerNeed_cases ps sign b nd
  change c.need = [] ∨ c.need = [1] ∨ c.need = [9] ∨ c.need = [1,9] at hcases
  change c ∈ Strong.cases
  obtain ⟨l,r,need,budget⟩ := c
  simp only [Strong.Config.need, Strong.Config.left, Strong.Config.right, Strong.Config.budget] at hn hc hcases
  rcases hcases with h|h|h|h <;> subst need <;> subst budget <;>
    cases l <;> cases r <;> simp [Strong.cases] at hn ⊢

theorem markerBlockConfig_split (fs : List Bool) (ps : List Nat) (sign : Nat → Bool)
    (b : Nat) (hr : 0 < b ∧ b+2 ≤ fs.length) :
    let c := markerBlockConfig fs ps sign b
    let base := reducedSize (fs.take b)
    ∃ pre tail, fs = pre ++ c.left :: c.right :: tail ∧
      base = reducedSize pre + keptSize c.left ∧ 1 ≤ base ∧ base+9 < reducedSize fs+1 := by
  dsimp only
  let c := markerBlockConfig fs ps sign b
  let pre := fs.take (b-1)
  let tail := fs.drop (b+1)
  have hl : b-1 < fs.length := by omega
  have hr' : b < fs.length := by omega
  have l : c.left = fs[b-1] := by simp [c,markerBlockConfig,List.getElem?_eq_getElem hl]
  have r : c.right = fs[b] := by simp [c,markerBlockConfig,List.getElem?_eq_getElem hr']
  have hbs : b-1+1=b := by omega
  have mid : fs.drop (b-1) = c.left :: c.right :: tail := by
    rw [List.drop_eq_getElem_cons hl,hbs,List.drop_eq_getElem_cons hr',l,r]
  have hf : fs = pre ++ c.left :: c.right :: tail := by
    rw [← mid]
    exact (List.take_append_drop _ _).symm
  have hp : fs.take b = pre ++ [c.left] := by
    conv => lhs; rw [← hbs,List.take_add,mid]
    rfl
  have hbase : reducedSize (fs.take b) = reducedSize pre + keptSize c.left := by
    rw [hp,reducedSize_append]
    simp [reducedSize]
  have L : 9 ≤ keptSize c.left := by cases c.left <;> decide
  have R : 9 ≤ keptSize c.right := by cases c.right <;> decide
  refine ⟨pre,tail,hf,hbase,by omega,?_⟩
  have HH : reducedSize fs = reducedSize pre + keptSize c.left + keptSize c.right + reducedSize tail := by
    conv => lhs; rw [hf,reducedSize_append]
    simp [reducedSize,Nat.add_assoc]
  omega

theorem witness_markerNeed_pivots
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (sign : Nat → Bool)
    (visit : ∀ i ∈ pureOnly m ks is,
      SignedStitchVisit (reducedStack 0 (witnessFlags m is))
        (witnessCanonicalOps m is ks ops) (witnessFlags m is) i (sign i))
    (b : Nat) (hb : 0 < b ∧ b+2≤m) :
    let c := markerBlockConfig (witnessFlags m is) (pureOnly m ks is) sign b
    let base := reducedSize ((witnessFlags m is).take b)
    ∀ q ∈ c.need, q ∈ Strong.Q ∧
      ∃ k ∈ rankedRetainedCuts m is ks, StrongPhysicalEnds.fixedName base k.pivot = q := by
  dsimp only
  intro r hr
  have sub (i : Nat) (hi : i ∈ pureOnly m ks is) : i ∈ is ∧ i<m := by
    have h := (List.mem_filter.mp hi).1
    have H := (indices i h).2
    exact ⟨h,by omega⟩
  obtain ⟨hQ,pre,post,hops,hhead,hname⟩ := markerNeed_head_visit m is (pureOnly m ks is) sign
    (reducedStack 0 (witnessFlags m is)) (witnessCanonicalOps m is ks ops)
    sub visit b r hr
  have B := markerBlockConfig_split (witnessFlags m is) (pureOnly m ks is) sign b (by simpa using hb)
  obtain ⟨_,_,_,_,hBase,_⟩ := B
  have hfirst : (reducedStack 0 (witnessFlags m is)).head? ≠
      some (reducedSize ((witnessFlags m is).take b)+(r-1)) := by
    rw [reducedStack_head]
    simp
    omega
  have tape := witness_reduced_sizedTape m is nd tr indices zero
  have tape' : SizedTrace (reducedStack 0 (witnessFlags m is))
      (List.range (reducedSize (witnessFlags m is)+1))
      (rankedRetainedCuts m is ks) (witnessCanonicalOps m is ks ops) := tape
  obtain ⟨k,hk,hp⟩ := tape'.pivot_hit_of_prefix hops hhead hfirst
  exact ⟨hQ,k,hk,hp.symm ▸ hname⟩

end Pancake.Weak
