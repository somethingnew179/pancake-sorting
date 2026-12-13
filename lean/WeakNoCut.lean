import WeakMarkerOwnership
import StrongPackets

namespace Pancake.Weak

open StrongPackets

theorem HasSewnStitch.mem_adjacent {b : Nat} {p : List Nat} (hs : HasSewnStitch b p) :
    (b+8,b+9) ∈ adjacent p ∨ (b+9,b+8) ∈ adjacent p := by
  obtain ⟨l,r,h|h⟩ := hs
  · left
    rw [h,List.append_assoc,adjacent_append,adjacent_append]
    simp [adjacent]
  · right
    rw [h,List.append_assoc,adjacent_append,adjacent_append]
    simp [adjacent]

/-- If the physical post-state of a nonidentity, non-bottom prefix reversal
contains the stitch, the deleted seam cannot have been that stitch. This
uses distinct physical labels, so persistence cannot be faked by reusing a
second copy of either endpoint. -/
theorem sewn_not_deleted {p tail : List Nat} {b h x y : Nat}
    (nd : (p++tail).Nodup) (hh : p.head? = some h) (hx : p.getLast? = some x)
    (hy : tail.head? = some y) (hne : h ≠ x) (hs : HasSewnStitch b (p.reverse++tail)) :
    ¬ ((x = b+8 ∧ y = b+9) ∨ (x=b+9 ∧ y=b+8)) := by
  have hxmem := List.mem_of_getLast? hx
  have hymem : y ∈ tail := by cases tail <;> simp_all
  have dis := (List.pairwise_append.mp nd).2.2
  have nxy : x ≠ y := dis _ hxmem _ hymem
  have H := hs.mem_adjacent
  rw [adjacent_append,List.getLast?_reverse,hh,hy] at H
  have ban (u v : Nat) (he : (u=x ∧ v=y) ∨ (u=y ∧ v=x))
      (hm : (u,v) ∈ adjacent p.reverse ++ seam (some h) (some y) ++ adjacent tail) : False := by
    obtain (hm|hm)|hm := List.mem_append.mp hm |>.imp_left List.mem_append.mp
    · obtain ⟨hu,hv⟩ := mem_adjacent_left hm
      simp only [List.mem_reverse] at hu hv
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact dis _ hv _ hymem rfl
      · exact dis _ hu _ hymem rfl
    · simp [seam] at hm
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    · obtain ⟨hu,hv⟩ := mem_adjacent_left hm
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact dis _ hxmem _ hu rfl
      · exact dis _ hxmem _ hv rfl
  intro he
  rcases H with H|H <;> apply ban _ _ _ H <;> omega

/-- Instantiation on the one common reduced sorting path. A nonidentity
cut may neither delete nor silently replace an already sewn edge. -/
theorem witness_canonical_cut_does_not_delete_stitch
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (i : Nat) (hi : i ∈ is) (j : Nat) (hj : j < (witnessCanonicalOps m is ks ops).length)
    (pre tail : List Nat) (h x y : Nat)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) (hne : h ≠ x)
    (hpost : applyFlips
        ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is)))
        ((witnessCanonicalOps m is ks ops).take (j+1)) = pre.reverse++tail) :
    let b := reducedSize ((witnessFlags m is).take i)
    ¬ ((x = b+8 ∧ y = b+9) ∨ (x=b+9 ∧ y=b+8)) := by
  have init := (witness_canonical_rank_history m is nd tr indices zero).2
  have P := applyFlips_perm
    ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is)))
    (witnessCanonicalOps m is ks ops)
  rw [init] at P
  have N0 := P.nodup_iff.mp List.nodup_range
  have N := (applyFlips_perm _ ((witnessCanonicalOps m is ks ops).take (j+1))).nodup_iff.mpr N0
  rw [hpost] at N
  have N' : (pre++tail).Nodup := ((List.reverse_perm pre).append_right tail).nodup_iff.mp N
  have hs := (witness_canonical_cut_stitches m is nd tr indices zero i hi j hj).2
  rw [hpost] at hs
  exact sewn_not_deleted N' hh hx hy hne hs

end Pancake.Weak

namespace Pancake.Weak

/-- Neither seam of a nonidentity reduced flip can equal the permanent stitch. -/
theorem witness_canonical_cut_stitch_avoids_both_seams
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (i : Nat) (hi : i ∈ is) (j : Nat) (hj : j < (witnessCanonicalOps m is ks ops).length)
    (pre tail : List Nat) (h x y : Nat)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) (hne : h ≠ x)
    (hpre : applyFlips
        ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is)))
        ((witnessCanonicalOps m is ks ops).take j) = pre++tail)
    (hpost : applyFlips
        ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is)))
        ((witnessCanonicalOps m is ks ops).take (j+1)) = pre.reverse++tail) :
    let b := reducedSize ((witnessFlags m is).take i)
    (¬ ((x = b+8 ∧ y = b+9) ∨ (x=b+9 ∧ y=b+8))) ∧
    (¬ ((h = b+8 ∧ y = b+9) ∨ (h=b+9 ∧ y=b+8))) := by
  refine ⟨witness_canonical_cut_does_not_delete_stitch m is nd tr indices zero i hi
    j hj pre tail h x y hh hx hy hne hpost, ?_⟩
  have init := (witness_canonical_rank_history m is nd tr indices zero).2
  have P := applyFlips_perm
    ((witness m ++ [13*m]).filterMap (rankMap 0 0 (witnessFlags m is)))
    (witnessCanonicalOps m is ks ops)
  rw [init] at P
  have N0 := P.nodup_iff.mp List.nodup_range
  have N := (applyFlips_perm _ ((witnessCanonicalOps m is ks ops).take (j+1))).nodup_iff.mpr N0
  rw [hpost] at N
  have hs := (witness_canonical_cut_stitches m is nd tr indices zero i hi j hj).1
  rw [hpre,← List.reverse_reverse pre] at hs
  have RH := (List.head?_reverse (l:=pre)).trans hx
  have RX := (List.getLast?_reverse (l:=pre)).trans hh
  exact sewn_not_deleted N RH RX hy hne.symm hs

end Pancake.Weak
