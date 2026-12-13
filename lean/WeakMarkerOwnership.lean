import WeakStitchGeometry

namespace Pancake.Weak

theorem reducedSize_append (a b : List Bool) :
    reducedSize (a++b) = reducedSize a + reducedSize b := by
  induction a with
  | nil => simp [reducedSize]
  | cons x xs ih => simp [reducedSize,ih,Nat.add_assoc]

theorem reducedSize_min (fs : List Bool) : 9*fs.length ≤ reducedSize fs := by
  induction fs with
  | nil => simp [reducedSize]
  | cons x xs ih => cases x <;> simp [reducedSize,keptSize,Nat.mul_succ] <;> omega

/-- Two selected stitches have disjoint pairs of guard ranks. This implies
that their top visits cannot refer to the same reduced path vertex. -/
theorem stitch_bases_separated (fs : List Bool) {i j : Nat}
    (hi : i < j) (hj : j ≤ fs.length) :
    reducedSize (fs.take i) + 9 ≤ reducedSize (fs.take j) := by
  have he : j = i + (j-i) := by omega
  rw [he,List.take_add,reducedSize_append]
  have hl : ((fs.drop i).take (j-i)).length = j-i := by
    rw [List.length_take,List.length_drop]
    omega
  have hr := reducedSize_min ((fs.drop i).take (j-i))
  rw [hl] at hr
  omega

def pureOnly (m : Nat) (ks : List (Cut Nat)) (is : List Nat) : List Nat :=
  is.filter (fun i => detachWitness m i ks == 0)

/-- At most one prospective visit is lost per detached cap. -/
theorem pureOnly_count (m : Nat) (ks : List (Cut Nat)) (is : List Nat) :
    is.length ≤ (pureOnly m ks is).length + (is.map (fun i => detachWitness m i ks)).sum := by
  induction is with
  | nil => simp [pureOnly]
  | cons i is ih =>
    by_cases h : detachWitness m i ks = 0
    · simp [pureOnly,h] at ih ⊢
      omega
    · simp [pureOnly,h] at ih ⊢
      omega

def markerOwner (i : Nat) (positive : Bool) : Nat := if positive then i else i+1

theorem markerOwner_one_of_two {i b : Nat} {positive : Bool} (h : markerOwner i positive = b) :
    i = b ∨ i+1 = b := by
  cases positive <;> simp [markerOwner] at h <;> simp [h]

theorem markerOwner_terminal_unique {i m : Nat} {positive : Bool}
    (h : i+2 ≤ m) (howner : markerOwner i positive + 1 = m) :
    i+2=m ∧ positive=false := by
  cases positive <;> simp [markerOwner] at howner ⊢ <;> omega

theorem markerOwner_interior_or_terminal {i m : Nat} (positive : Bool)
    (hi : 0 < i) (hm : i+2 ≤ m) :
    0 < markerOwner i positive ∧
      (markerOwner i positive + 2 ≤ m ∨ (markerOwner i positive + 1 = m ∧ i+2 = m)) := by
  cases positive <;> simp [markerOwner] <;> omega

end Pancake.Weak

namespace Pancake

theorem ErasePlan.scan_legal_fixed_bottom {α : Type} {keep : α → Bool}
    {p : List α} {ops : List Nat} {mask : List Bool}
    (plan : ErasePlan keep p ops mask)
    (xs : List α) (z : α) (hb : p = xs ++ [z]) (hz : keep z = true)
    (legal : ∀ k ∈ ops, k ≤ xs.length) :
    ∀ q ∈ scanErase keep p ops mask, q < (p.filter keep).length := by
  induction plan generalizing xs with
  | nil p => simp [scanErase]
  | @keepFlip p ops mask k plan ih =>
    have hk := legal k (by simp)
    have hflip : flip k p = flip k xs ++ [z] := by rw [hb,flip_append_small _ _ _ hk]
    have Hl : ∀ a ∈ ops, a ≤ (flip k xs).length := by
      intro a ha
      rw [flip_length]
      exact legal a (by simp [ha])
    have hsub := ih (flip k xs) hflip Hl
    intro q hq
    change q ∈ ((p.take k).filter keep).length :: scanErase keep (flip k p) ops mask at hq
    rcases List.mem_cons.mp hq with rfl|hq
    · have hp : (xs.take k).filter keep <+: xs.filter keep := (List.take_prefix k xs).filter keep
      have hh := hp.length_le
      rw [hb,List.take_append_of_le_length hk,List.filter_append]
      simp [hz]
      omega
    · have hL : ((flip k p).filter keep).length = (p.filter keep).length := by
        rw [filter_flip,flip_length]
      simpa only [hL] using hsub q hq
  | @eraseCap p more rest mask k stable tail ih =>
    let caps := k::more
    have Hcap : ∀ j ∈ caps, j ≤ xs.length := by
      intro j hj
      exact legal j (by simpa only [List.cons_append] using List.mem_append_left rest hj)
    have hp : applyFlips p caps = applyFlips xs caps ++ [z] := by
      rw [hb,applyFlips_append_small _ _ _ Hcap]
    have Htail : ∀ q ∈ rest, q ≤ (applyFlips xs caps).length := by
      rw [applyFlips_length]
      intro q hq
      exact legal q (by simpa only [List.cons_append] using List.mem_append_right caps hq)
    change ∀ q ∈ scanErase keep p (caps++rest) (List.replicate caps.length true++mask), _
    rw [scanErase_suppress]
    simpa only [stable] using ih (applyFlips xs caps) hp Htail

end Pancake

namespace Pancake.Weak

/-- The actual canonical projected flips never touch the bottom sentinel.
Sizes zero and one are allowed identities, which are kept in the ledger. -/
theorem witness_canonical_rank_legal
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    let fs := witnessFlags m is
    let stack := (witness m ++ [13*m]).filterMap (rankMap 0 0 fs)
    ∀ q ∈ witnessCanonicalOps m is ks ops, q < stack.length := by
  dsimp only
  let f := rankMap 0 0 (witnessFlags m is)
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  have hf : f (13*m) = some (reducedSize (witnessFlags m is)) := by
    simpa [f,flags_length] using rankMap_sentinel 0 0 (witnessFlags m is)
  have hkeep : keep (13*m) = true := by simp [keep,hf]
  have b (k) (hk : k ∈ ops) : k ≤ (witness m).length := by
    have hh := tr.bounds k hk
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hh
    omega
  have P := plan.scan_legal_fixed_bottom (witness m) (13*m) rfl hkeep b
  rw [filterMap_is_filter_then_map,List.length_map]
  exact P

end Pancake.Weak
