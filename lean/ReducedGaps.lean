import Witness

namespace Pancake

/-- False retains all thirteen ranks; true erases the top interval of four ranks. -/
def keptSize (erased : Bool) : Nat := if erased then 9 else 13
def keptPeriod (erased : Bool) : List Nat :=
  if erased then [0,2,5,1,4,7,3,6,8] else period
def reducedSize : List Bool → Nat
  | [] => 0
  | erased :: flags => keptSize erased + reducedSize flags

/-- Rank-order relabeled stack, with the bottom sentinel included. -/
def reducedStack (base : Nat) : List Bool → List Nat
  | [] => [base]
  | e :: fs => (keptPeriod e).map (base+·) ++ reducedStack (base + keptSize e) fs

/-- All cuts internal to one block are bad; only a seam after an erased block is good. -/
def reducedGapCount : List Bool → Nat
  | [] => 0
  | e :: fs => (if e then 8 else 13) + reducedGapCount fs

def erasedCount (fs : List Bool) : Nat := (fs.filter id).length

theorem reducedStack_head (base : Nat) (fs : List Bool) :
    (reducedStack base fs).head? = some base := by
  cases fs with
  | nil => rfl
  | cons e fs =>
      cases e <;> change (some (base+0) : Option Nat) = some base <;> simp

theorem keptPeriod_gap (e : Bool) : adjacencySum gapWeight (keptPeriod e) =
    (if e then 8 else 12) := by cases e <;> decide

theorem keptPeriod_last (e : Bool) (base : Nat) :
    ((keptPeriod e).map (base+·)).getLast? = some (base + (if e then 8 else 11)) := by
  cases e <;> rfl

theorem boundary_gap (e : Bool) (base : Nat) :
    gapWeight (base + (if e then 8 else 11)) (base + keptSize e) =
      (if e then 0 else 1) := by
  rw [gapWeight_shift]
  cases e <;> decide

theorem reducedStack_gaps (base : Nat) (fs : List Bool) :
    adjacencySum gapWeight (reducedStack base fs) = reducedGapCount fs := by
  induction fs generalizing base with
  | nil => rfl
  | cons e fs ih =>
      unfold reducedStack reducedGapCount
      rw [adjacencySum_append, adjacencySum_gap_map, keptPeriod_gap, ih, keptPeriod_last,
        reducedStack_head]
      simp only [border, boundary_gap]
      cases e <;> simp <;> omega

theorem reducedGapCount_law (fs : List Bool) :
    reducedGapCount fs + 5 * erasedCount fs = 13 * fs.length := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
      cases e <;> simp [reducedGapCount, erasedCount] at ih ⊢ <;> omega

theorem reducedSize_law (fs : List Bool) :
    reducedSize fs + 4 * erasedCount fs = 13 * fs.length := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
      cases e <;> simp [reducedSize, keptSize, erasedCount] at ih ⊢ <;> omega

theorem reducedStack_gap_law (base : Nat) (fs : List Bool) :
    adjacencySum gapWeight (reducedStack base fs) + 5 * erasedCount fs =
      13 * fs.length := by
  rw [reducedStack_gaps]
  exact_mod_cast reducedGapCount_law fs

/-- Blanks out whole blocks' weak ranks and shifts later ranks by the number deleted before
them. The final default clause sends the original sentinel to the reduced sentinel. -/
def rankMap (a b : Nat) : List Bool → Nat → Option Nat
  | [], x => some (b + (x-a))
  | e :: fs, x =>
      if x < a+13 then
        if x < a + keptSize e then some (b + (x-a)) else none
      else rankMap (a+13) (b+keptSize e) fs x

def originalMaskStack (a : Nat) : List Bool → List Nat
  | [] => [a]
  | _ :: fs => period.map (a+·) ++ originalMaskStack (a+13) fs

theorem originalMaskStack_lower (a : Nat) (fs : List Bool) :
    ∀ x ∈ originalMaskStack a fs, a ≤ x := by
  induction fs generalizing a with
  | nil => simp [originalMaskStack]
  | cons e fs ih =>
      intro x hx
      simp only [originalMaskStack, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        omega
      · have := ih (a+13) x hx
        omega

theorem rankMap_tail {a b x : Nat} {e : Bool} {fs : List Bool}
    (h : a+13 ≤ x) :
    rankMap a b (e::fs) x = rankMap (a+13) (b+keptSize e) fs x := by
  have hn : ¬ x < a+13 := by omega
  simp [rankMap, hn]

theorem rankMap_front {a b i : Nat} {e : Bool} {fs : List Bool} (hi : i < 13) :
    rankMap a b (e::fs) (a+i) = if i < keptSize e then some (b+i) else none := by
  have hn : a+i < a+13 := by omega
  have hk : (a+i < a+keptSize e) ↔ i < keptSize e := by omega
  have hs : a+i-a=i := by omega
  simp [rankMap, hn, hk, hs]

private theorem keptPeriod_by_filter (e : Bool) :
    period.filter (· < keptSize e) = keptPeriod e := by cases e <;> decide

private theorem filterMap_same_on {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hfirst : f a = g a := h a (by simp)
      have hrest := ih (fun x hx => h x (by simp [hx]))
      simp only [List.filterMap_cons, hfirst, hrest]
   
/-- The gap computation is for the actual filtered-and-ranked input, not just for an
abstract related family: the exact sequence and sentinel agree. -/
theorem rankMap_original (a b : Nat) (fs : List Bool) :
    (originalMaskStack a fs).filterMap (rankMap a b fs) = reducedStack b fs := by
  induction fs generalizing a b with
  | nil => simp [originalMaskStack, rankMap, reducedStack]
  | cons e fs ih =>
      simp only [originalMaskStack, reducedStack, List.filterMap_append]
      have htail :
          (originalMaskStack (a+13) fs).filterMap (rankMap a b (e::fs)) =
            (originalMaskStack (a+13) fs).filterMap (rankMap (a+13) (b+keptSize e) fs) := by
        apply filterMap_same_on
        intro x hx
        exact rankMap_tail (originalMaskStack_lower _ _ _ hx)
      have hpre :
          (period.map (a+·)).filterMap (rankMap a b (e::fs)) =
            (keptPeriod e).map (b+·) := by
        rw [List.filterMap_map, ← keptPeriod_by_filter]
        have hswap (xs : List Nat) : (xs.filter (· < keptSize e)).map (b+·) =
            xs.filterMap (fun i => if i < keptSize e then some (b+i) else none) := by
          induction xs with
          | nil => rfl
          | cons i xs ih =>
            by_cases h : i < keptSize e <;> simp [h, ih]
        rw [hswap]
        apply filterMap_same_on
        intro i hi
        have hlt : i < 13 := List.mem_range.mp (period_perm.mem_iff.mp hi)
        exact rankMap_front hlt
      rw [hpre, htail, ih]

end Pancake

namespace Pancake

theorem witness_append (m n : Nat) :
    witness (m+n) = witness m ++ (witness n).map (13*m+·) := by
  induction n with
  | zero => simp [witness]
  | succ n ih =>
      change witness (m+n) ++ period.map (13*(m+n)+·) =
        witness m ++ (witness n ++ period.map (13*n+·)).map (13*m+·)
      rw [ih, List.map_append, List.map_map, List.append_assoc]
      simp only [Function.comp_def, Nat.mul_add, Nat.add_assoc]

/-- Boolean flags only choose the erasure; before erasure they do not change the witness. -/
theorem originalMaskStack_eq (a : Nat) (fs : List Bool) :
    originalMaskStack a fs =
      (witness fs.length).map (a+·) ++ [a+13*fs.length] := by
  induction fs generalizing a with
  | nil => simp [originalMaskStack, witness]
  | cons e fs ih =>
      rw [originalMaskStack, ih]
      have hlen : (e :: fs).length = 1 + fs.length := by simp; omega
      rw [hlen, witness_append, List.map_append, List.map_map, ← List.append_assoc]
      simp only [witness, Nat.mul_zero, List.nil_append, Nat.zero_add, List.map_id',
        Nat.mul_one, Function.comp_def, List.map_map, Nat.mul_add, Nat.add_assoc]

/-- Exact reduced gap law for the real witness with any prescribed whole weak deletions. -/
theorem actual_reduced_gap_law (fs : List Bool) :
    adjacencySum gapWeight
      ((witness fs.length ++ [13*fs.length]).filterMap (rankMap 0 0 fs))
      + 5 * erasedCount fs = 13 * fs.length := by
  have hh := originalMaskStack_eq 0 fs
  simp only [Nat.zero_add, List.map_id'] at hh
  rw [← hh, rankMap_original]
  exact reducedStack_gap_law _ _

end Pancake

namespace Pancake

private theorem rangeFrom_append (a m n : Nat) :
    (List.range (m+n)).map (a+·) =
      (List.range m).map (a+·) ++ (List.range n).map (a+m+·) := by
  rw [List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem rankMap_target (a b : Nat) (fs : List Bool) :
    ((List.range (13*fs.length+1)).map (a+·)).filterMap (rankMap a b fs) =
      (List.range (reducedSize fs+1)).map (b+·) := by
  induction fs generalizing a b with
  | nil => simp [rankMap, reducedSize, List.range_succ, Nat.sub_self]
  | cons e fs ih =>
      have hn : 13 * (e :: fs).length + 1 = 13 + (13*fs.length+1) := by simp; omega
      change ((List.range (13*(e::fs).length+1)).map (a+·)).filterMap (rankMap a b (e::fs)) =
        (List.range (keptSize e+(reducedSize fs+1))).map (b+·)
      rw [hn, rangeFrom_append a 13 (13*fs.length+1), List.filterMap_append,
        rangeFrom_append b (keptSize e) (reducedSize fs+1)]
      have htail :
          ((List.range (13*fs.length+1)).map (a+13+·)).filterMap (rankMap a b (e::fs)) =
            ((List.range (13*fs.length+1)).map (a+13+·)).filterMap
              (rankMap (a+13) (b+keptSize e) fs) := by
        apply filterMap_same_on
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact rankMap_tail (by omega)
      have hpre :
          ((List.range 13).map (a+·)).filterMap (rankMap a b (e::fs)) =
            (List.range (keptSize e)).map (b+·) := by
        rw [List.filterMap_map, ← filter_range_left (keptSize e) 13 (by cases e <;> decide)]
        have hswap (xs : List Nat) : (xs.filter (· < keptSize e)).map (b+·) =
            xs.filterMap (fun i => if i < keptSize e then some (b+i) else none) := by
          induction xs with
          | nil => rfl
          | cons i xs ih =>
            by_cases h : i < keptSize e <;> simp [h, ih]
        rw [hswap]
        apply filterMap_same_on
        intro i hi
        exact rankMap_front (List.mem_range.mp hi)
      rw [hpre, htail, ih]

theorem actual_reduced_target (fs : List Bool) :
    (List.range (13*fs.length+1)).filterMap (rankMap 0 0 fs) =
      List.range (reducedSize fs+1) := by
  simpa only [Nat.zero_add, List.map_id'] using rankMap_target 0 0 fs

end Pancake
