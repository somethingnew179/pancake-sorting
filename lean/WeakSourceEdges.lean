import WeakFeeTransport

namespace Pancake

open StrongPackets

/-- Ordered retained labels before rank compression. -/
def keptOriginalStack (a : Nat) : List Bool → List Nat
  | [] => [a]
  | e :: fs => (keptPeriod e).map (a+·) ++ keptOriginalStack (a+13) fs

/-- New oriented edges of the retained source in original rank coordinates. -/
def oldRankStitches (a : Nat) : List Bool → List (Nat × Nat)
  | [] => []
  | e :: fs => (if e then [(a+8,a+13)] else []) ++ oldRankStitches (a+13) fs

theorem keptOriginalStack_lower (a : Nat) (fs : List Bool) :
    ∀ x ∈ keptOriginalStack a fs, a ≤ x := by
  induction fs generalizing a with
  | nil => simp [keptOriginalStack]
  | cons e fs ih =>
    intro x h
    simp only [keptOriginalStack,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      omega
    · have h' := ih (a+13) x h
      omega

private theorem keptOriginal_head (a : Nat) (fs : List Bool) :
    (keptOriginalStack a fs).head? = some a := by
  cases fs with
  | nil => rfl
  | cons e fs => cases e <;> simp [keptOriginalStack,keptPeriod,period]

private theorem original_head (a : Nat) (fs : List Bool) :
    (originalMaskStack a fs).head? = some a := by
  cases fs <;> simp [originalMaskStack,period]

private theorem adjacent_map_label {α β : Type} (f : α → β) (xs : List α) :
    adjacent (xs.map f) = (adjacent xs).map (fun q => (f q.1,f q.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (f x,f y) :: adjacent ((y::ys).map f) =
        (f x,f y) :: ((adjacent (y::ys)).map fun q => (f q.1,f q.2))
      rw [ih]

private theorem in_original_front {a x : Nat} (h : x ∈ period.map (a+·)) :
    ∃ i < 13, x = a+i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp (period_perm.mem_iff.mp hi),rfl⟩

private theorem in_kept_front (e : Bool) {a x : Nat} (h : x ∈ (keptPeriod e).map (a+·)) :
    ∃ i < keptSize e, x = a+i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  refine ⟨i,?_,rfl⟩
  cases e
  · exact List.mem_range.mp (period_perm.mem_iff.mp hi)
  · simp [keptPeriod,keptSize] at hi ⊢
    omega

private theorem keptSize_le13 (e : Bool) : keptSize e ≤ 13 := by cases e <;> decide

private theorem rankMap_front_kept (e : Bool) (fs : List Bool) (a b : Nat)
    {i : Nat} (hi : i < keptSize e) :
    rankMap a b (e::fs) (a+i) = some (b+i) := by
  have H := keptSize_le13 e
  simp [rankMap_front (by omega : i < 13),hi]

theorem keptOriginal_filter (a b : Nat) (fs : List Bool) :
    (originalMaskStack a fs).filter (fun x => (rankMap a b fs x).isSome) = keptOriginalStack a fs := by
  induction fs generalizing a b with
  | nil => simp [originalMaskStack,keptOriginalStack,rankMap]
  | cons e fs ih =>
    simp only [originalMaskStack,keptOriginalStack,List.filter_append]
    congr 1
    · rw [List.filter_map]
      have h : period.filter (fun i => (rankMap a b (e::fs) (a+i)).isSome) =
          period.filter (fun i => i < keptSize e) := by
        apply List.filter_congr
        intro i hi
        have hlt : i < 13 := List.mem_range.mp (period_perm.mem_iff.mp hi)
        rw [rankMap_front hlt]
        by_cases h : i < keptSize e <;> simp [h]
      change (period.filter (fun i => (rankMap a b (e::fs) (a+i)).isSome)).map _ = _
      rw [h]
      have H : period.filter (fun i => i < keptSize e) = keptPeriod e := by cases e <;> decide
      rw [H]
    · rw [← ih (a+13) (b+keptSize e)]
      apply List.filter_congr
      intro x hx
      rw [rankMap_tail (originalMaskStack_lower _ _ _ hx)]

private theorem kept_front_adj (e : Bool) (a x y : Nat) :
    (x,y) ∈ adjacent ((keptPeriod e).map (a+·)) ↔
      (x,y) ∈ adjacent (period.map (a+·)) ∧ x < a+keptSize e ∧ y < a+keptSize e := by
  cases e
  · simp only [keptPeriod,if_false, Bool.false_eq_true,keptSize]
    constructor
    · intro h
      obtain ⟨jx,jy⟩ := mem_adjacent_left h
      obtain ⟨i,hi,he⟩ := in_original_front jx
      obtain ⟨j,hj,hf⟩ := in_original_front jy
      exact ⟨h,by omega,by omega⟩
    · exact And.left
  · let f := fun q : Nat × Nat => (a+q.1,a+q.2)
    have H : adjacent (keptPeriod true) =
        (adjacent period).filter (fun q => q.1 < 9 && q.2 < 9) := by decide
    simp only [adjacent_map_label,H,keptSize,if_true]
    change (x,y) ∈ List.map f ((adjacent period).filter _) ↔
      (x,y) ∈ List.map f (adjacent period) ∧ x < a+9 ∧ y < a+9
    constructor
    · intro h
      obtain ⟨q,hq,he⟩ := List.mem_map.mp h
      obtain ⟨hq,h1⟩ := List.mem_filter.mp hq
      have hh := Bool.and_eq_true_iff.mp h1
      simp only [decide_eq_true_eq] at hh
      have H1 : a+q.1=x := congrArg Prod.fst he
      have H2 : a+q.2=y := congrArg Prod.snd he
      exact ⟨List.mem_map.mpr ⟨q,hq,he⟩,by omega,by omega⟩
    · rintro ⟨h,hx,hy⟩
      obtain ⟨q,hq,he⟩ := List.mem_map.mp h
      have H1 : a+q.1=x := congrArg Prod.fst he
      have H2 : a+q.2=y := congrArg Prod.snd he
      refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,he⟩
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

/-- The oriented source edges with both endpoints retained survive unchanged,
and the only other source edges are the new stitches. All labels in this
statement are the original ranks, not their compressed names. -/
theorem keptOriginal_source_adj (a b : Nat) (fs : List Bool) (x y : Nat) :
    (x,y) ∈ adjacent (keptOriginalStack a fs) ↔
    ((x,y) ∈ adjacent (originalMaskStack a fs) ∧ (rankMap a b fs x).isSome = true ∧
       (rankMap a b fs y).isSome = true) ∨ (x,y) ∈ oldRankStitches a fs := by
  induction fs generalizing a b with
  | nil => simp [keptOriginalStack,originalMaskStack,oldRankStitches,adjacent]
  | cons e fs ih =>
    have hlast : (period.map (a+·)).getLast? = some (a+11) := rfl
    simp only [keptOriginalStack,originalMaskStack,adjacent_append,keptPeriod_last,hlast,
      keptOriginal_head,original_head,seam,List.mem_append,List.mem_singleton,Prod.mk.injEq,oldRankStitches]
    rw [kept_front_adj,ih (a+13) (b+keptSize e)]
    have hf : (x,y) ∈ adjacent (period.map (a+·)) →
      ((x < a+keptSize e ∧ y < a+keptSize e) ↔
        (rankMap a b (e::fs) x).isSome = true ∧ (rankMap a b (e::fs) y).isSome = true) := by
      intro h
      obtain ⟨hx,hy⟩ := mem_adjacent_left h
      obtain ⟨i, hi, rfl⟩ := in_original_front hx
      obtain ⟨j, hj, rfl⟩ := in_original_front hy
      rw [rankMap_front hi,rankMap_front hj]
      by_cases hi' : i < keptSize e <;> by_cases hj' : j < keptSize e <;> simp [hi',hj'] <;> omega
    have ht : (x,y) ∈ adjacent (originalMaskStack (a+13) fs) →
      (rankMap (a+13) (b+keptSize e) fs x = rankMap a b (e::fs) x ∧
       rankMap (a+13) (b+keptSize e) fs y = rankMap a b (e::fs) y) := by
      intro h
      obtain ⟨hx,hy⟩ := mem_adjacent_left h
      exact ⟨(rankMap_tail (originalMaskStack_lower _ _ _ hx)).symm,
        (rankMap_tail (originalMaskStack_lower _ _ _ hy)).symm⟩
    have right : (rankMap a b (e::fs) (a+13)).isSome = true := by
      rw [rankMap_tail (Nat.le_refl _),rankMap_here_start]
      rfl
    have left : (rankMap a b (e::fs) (a+11)).isSome = !e := by
      rw [rankMap_front (by decide : 11 < 13)]
      cases e <;> rfl
    have fe :
        ((x,y) ∈ adjacent (period.map (a+·)) ∧ x < a+keptSize e ∧ y < a+keptSize e) ↔
        ((x,y) ∈ adjacent (period.map (a+·)) ∧ (rankMap a b (e::fs) x).isSome = true ∧
          (rankMap a b (e::fs) y).isSome = true) :=
      ⟨fun ⟨h,l,r⟩ => ⟨h,(hf h).mp ⟨l,r⟩⟩,fun ⟨h,l,r⟩ => ⟨h,(hf h).mpr ⟨l,r⟩⟩⟩
    have te :
        ((x,y) ∈ adjacent (originalMaskStack (a+13) fs) ∧
          (rankMap (a+13) (b+keptSize e) fs x).isSome = true ∧
          (rankMap (a+13) (b+keptSize e) fs y).isSome = true) ↔
        ((x,y) ∈ adjacent (originalMaskStack (a+13) fs) ∧
          (rankMap a b (e::fs) x).isSome = true ∧ (rankMap a b (e::fs) y).isSome = true) := by
      by_cases h : (x,y) ∈ adjacent (originalMaskStack (a+13) fs)
      · rw [(ht h).1,(ht h).2]
      · simp [h]
    rw [fe,te]
    cases e
    · simp only [Bool.false_eq_true,if_false,List.not_mem_nil,false_or,Bool.not_false] at left ⊢
      grind
    · simp only [if_true,List.mem_singleton,Prod.mk.injEq,Bool.not_true] at left ⊢
      grind

theorem oldRankStitches_iff (a : Nat) (fs : List Bool) (x y : Nat) :
    (x,y) ∈ oldRankStitches a fs ↔
      ∃ i : Nat, fs[i]? = some true ∧ x = a+13*i+8 ∧ y = a+13*i+13 := by
  induction fs generalizing a with
  | nil => simp [oldRankStitches]
  | cons e fs ih =>
    rw [oldRankStitches,List.mem_append,ih]
    constructor
    · rintro (h | ⟨i,hi,hx,hy⟩)
      · cases e
        · simp at h
        · simp only [if_true,List.mem_singleton,Prod.mk.injEq] at h
          exact ⟨0,rfl,by omega,by omega⟩
      · exact ⟨i+1,hi,by omega,by omega⟩
    · rintro ⟨i,hi,hx,hy⟩
      cases i with
      | zero =>
        change some e = some true at hi
        have h : e = true := Option.some.inj hi
        subst e
        left
        simpa [List.mem_singleton] using And.intro (by omega : x=a+8) (by omega : y=a+13)
      | succ i => exact Or.inr ⟨i,hi,by omega,by omega⟩

private theorem keptOriginal_some (b : Nat) {a x : Nat} {fs : List Bool}
    (h : x ∈ keptOriginalStack a fs) : ∃ v, rankMap a b fs x = some v := by
  rw [← keptOriginal_filter a b fs] at h
  have H := (List.mem_filter.mp h).2
  cases e : rankMap a b fs x with
  | none => simp [e] at H
  | some v => exact ⟨v,rfl⟩

theorem reduced_source_adj_iff (b : Nat) (fs : List Bool)
    {x y rx ry : Nat} (hx : rankMap 0 b fs x = some rx) (hy : rankMap 0 b fs y = some ry) :
    (rx,ry) ∈ adjacent (reducedStack b fs) ↔
      (x,y) ∈ adjacent (originalMaskStack 0 fs) ∨ (x,y) ∈ oldRankStitches 0 fs := by
  let f := fun z => (rankMap 0 b fs z).getD 0
  have stack_eq : reducedStack b fs = (keptOriginalStack 0 fs).map f := by
    rw [← rankMap_original 0 b fs,filterMap_is_filter_then_map,keptOriginal_filter]
  rw [stack_eq,adjacent_map_label]
  have hkept : (x,y) ∈ adjacent (keptOriginalStack 0 fs) ↔
      (x,y) ∈ adjacent (originalMaskStack 0 fs) ∨ (x,y) ∈ oldRankStitches 0 fs := by
    rw [keptOriginal_source_adj 0 b fs x y]
    simp [hx,hy]
  rw [← hkept]
  constructor
  · intro h
    obtain ⟨⟨a,c⟩, hmem, hp⟩ := List.mem_map.mp h
    obtain ⟨ha,hc⟩ := mem_adjacent_left hmem
    obtain ⟨ra,hra⟩ := keptOriginal_some b ha
    obtain ⟨rc,hrc⟩ := keptOriginal_some b hc
    have H : (ra,rc) = (rx,ry) := by simpa [f,hra,hrc] using hp
    obtain ⟨H1,H2⟩ := Prod.mk.inj H
    have HA := rankMap_zero_injective hra hx H1
    have HC := rankMap_zero_injective hrc hy H2
    simpa [HA,HC] using hmem
  · intro h
    exact List.mem_map.mpr ⟨(x,y),h,by simp [f,hx,hy]⟩

end Pancake

namespace Pancake.Weak

open StrongPackets

theorem appears_iff_oriented_adj (p : List Nat) (x y : Nat) :
    appears p x y ↔ (x,y) ∈ adjacent p ∨ (y,x) ∈ adjacent p := by
  have nonneg : ∀ p : List Nat, 0 ≤ adjacencySum (hitEdge x y) p := by
    intro p
    induction p with
    | nil => simp [adjacencySum]
    | cons a xs ih =>
      cases xs with
      | nil => simp [adjacencySum,border]
      | cons b ys =>
        change 0 ≤ hitEdge x y a b + adjacencySum (hitEdge x y) (b::ys)
        have H : 0 ≤ hitEdge x y a b := by unfold hitEdge; split <;> decide
        exact Int.add_nonneg H ih
  unfold appears
  induction p with
  | nil => simp [adjacencySum,adjacent]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacencySum,border,adjacent]
    | cons b ys =>
      change 0 < hitEdge x y a b + adjacencySum (hitEdge x y) (b::ys) ↔
        (x,y) ∈ (a,b) :: adjacent (b::ys) ∨ (y,x) ∈ (a,b) :: adjacent (b::ys)
      by_cases h : edge a b = edge x y
      · have hb := nonneg (b::ys)
        obtain (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) := (edge_eq_iff a b x y).mp h
        · simp [hitEdge]; omega
        · simp [hitEdge,h]; omega
      · have H : (x,y) ≠ (a,b) ∧ (y,x) ≠ (a,b) := by
          constructor <;> intro he
          · obtain ⟨ha,hb⟩ := Prod.mk.inj he
            exact h ((edge_eq_iff _ _ _ _).mpr (Or.inl ⟨ha.symm,hb.symm⟩))
          · obtain ⟨ha,hb⟩ := Prod.mk.inj he
            exact h ((edge_eq_iff _ _ _ _).mpr (Or.inr ⟨ha.symm,hb.symm⟩))
        simpa [hitEdge,h,H] using ih

theorem witnessFlags_true_index (m : Nat) (is : List Nat) (i : Nat) :
    (witnessFlags m is)[i]? = some true ↔ i < m ∧ i ∈ is := by
  by_cases hi : i < m
  · have hh : i < (witnessFlags m is).length := by simpa using hi
    rw [List.getElem?_eq_getElem hh]
    simp [witnessFlags,hi]
  · have hh : (witnessFlags m is).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp [List.getElem?_eq_none hh,hi]

theorem reduced_source_appears_iff (m : Nat) (is : List Nat)
    {x y rx ry : Nat}
    (hx : rankMap 0 0 (witnessFlags m is) x = some rx)
    (hy : rankMap 0 0 (witnessFlags m is) y = some ry) :
    appears (reducedStack 0 (witnessFlags m is)) rx ry ↔
      witnessInit m x y = true ∨
        ∃ i ∈ is, i < m ∧
          ((x = 13*i+8 ∧ y = 13*i+13) ∨ (y = 13*i+8 ∧ x = 13*i+13)) := by
  have H := originalMaskStack_eq 0 (witnessFlags m is)
  simp only [Nat.zero_add,List.map_id',flags_length] at H
  rw [appears_iff_oriented_adj,reduced_source_adj_iff _ _ hx hy,reduced_source_adj_iff _ _ hy hx,H,
    oldRankStitches_iff,oldRankStitches_iff]
  simp only [Nat.zero_add,witnessFlags_true_index,witnessInit,decide_eq_true_eq,
    appears_iff_oriented_adj]
  constructor
  · rintro ((h | ⟨i,⟨hm,hi⟩,hx,hy⟩) | (h | ⟨i,⟨hm,hi⟩,hy,hx⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨i,hi,hm,Or.inl ⟨hx,hy⟩⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨i,hi,hm,Or.inr ⟨hy,hx⟩⟩
  · rintro ((h | h) | ⟨i,hi,hm,(h | h)⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨i,⟨hm,hi⟩,h⟩)
    · exact Or.inr (Or.inr ⟨i,⟨hm,hi⟩,h⟩)

theorem reduced_source_bit_eq_of_not_stitch (m : Nat) (is : List Nat) {x y rx ry : Nat}
    (hx : rankMap 0 0 (witnessFlags m is) x = some rx)
    (hy : rankMap 0 0 (witnessFlags m is) y = some ry)
    (h : ∀ i ∈ is, i < m →
      ¬ ((x = 13*i+8 ∧ y = 13*i+13) ∨ (y = 13*i+8 ∧ x = 13*i+13))) :
    decide (appears (reducedStack 0 (witnessFlags m is)) rx ry) = witnessInit m x y := by
  have H := reduced_source_appears_iff m is hx hy
  have hn : ¬ ∃ i ∈ is, i < m ∧
      ((x = 13*i+8 ∧ y = 13*i+13) ∨ (y = 13*i+8 ∧ x = 13*i+13)) := by
    rintro ⟨i,hi,hm,he⟩
    exact h i hi hm he
  rw [or_iff_left hn] at H
  cases hw : witnessInit m x y <;> simp_all

end Pancake.Weak

namespace Pancake

open StrongPackets

theorem adjacent_range_iff (n x y : Nat) :
    (x,y) ∈ adjacent (List.range n) ↔ y=x+1 ∧ y<n := by
  induction n with
  | zero => simp [adjacent]
  | succ n ih =>
    rw [List.range_succ,adjacent_append,List.getLast?_range]
    cases n with
    | zero => simp [adjacent,seam]; omega
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel, List.head?_cons,
        seam,adjacent,List.append_nil,List.mem_append,List.mem_singleton,Prod.mk.injEq,ih]
      omega

theorem rankMap_witness_upper (fs : List Bool) {x rx : Nat}
    (h : x ≤ 13*fs.length) (hx : rankMap 0 0 fs x = some rx) : rx ≤ reducedSize fs := by
  have H := rankMap_sentinel 0 0 fs
  simp at H
  by_cases he : x = 13*fs.length
  · rw [he,H] at hx
    injection hx with h'
    omega
  · have Hlt := rankMap_strict_of_retained (Nat.zero_le x) (by omega) hx H
    omega

end Pancake

namespace Pancake.Weak

open StrongPackets

theorem reduced_target_bit_eq_of_not_stitch (m : Nat) (is : List Nat) {x y rx ry : Nat}
    (hx : rankMap 0 0 (witnessFlags m is) x = some rx)
    (hy : rankMap 0 0 (witnessFlags m is) y = some ry)
    (hxB : x ≤ 13*m) (hyB : y ≤ 13*m)
    (no : ∀ i ∈ is, i < m →
      ¬ ((x = 13*i+8 ∧ y = 13*i+13) ∨ (y = 13*i+8 ∧ x = 13*i+13))) :
    decide (appears (List.range (reducedSize (witnessFlags m is)+1)) rx ry) = witnessTarget m x y := by
  let fs := witnessFlags m is
  have hxup := rankMap_witness_upper fs (by simpa [fs] using hxB) hx
  have hyup := rankMap_witness_upper fs (by simpa [fs] using hyB) hy
  have H : (ry=rx+1 ∨ rx=ry+1) ↔ (y=x+1 ∨ x=y+1) := by
    constructor
    · intro he
      rcases he with r|r
      · have order : x < y := by
          rcases Nat.lt_trichotomy x y with h|h|h
          · exact h
          · subst y
            rw [hx] at hy
            simp at hy
            omega
          · have := rankMap_strict_of_retained (Nat.zero_le y) h hy hx
            omega
        rcases rankMap_consecutive_comes_from (Nat.zero_le x) order hx hy r.symm with h|h
        · exact Or.inl h
        · obtain ⟨i,hi,ha,hb⟩ := h
          have HH := (witnessFlags_true_index m is i).mp hi
          exact False.elim (no i HH.2 HH.1 (Or.inl ⟨by omega,by omega⟩))
      · have order : y < x := by
          rcases Nat.lt_trichotomy y x with h|h|h
          · exact h
          · subst x
            rw [hy] at hx
            simp at hx
            omega
          · have := rankMap_strict_of_retained (Nat.zero_le x) h hx hy
            omega
        rcases rankMap_consecutive_comes_from (Nat.zero_le y) order hy hx r.symm with h|h
        · exact Or.inr h
        · obtain ⟨i,hi,ha,hb⟩ := h
          have HH := (witnessFlags_true_index m is i).mp hi
          exact False.elim (no i HH.2 HH.1 (Or.inr ⟨by omega,by omega⟩))
    · intro h
      rcases h with r|r
      · have HH := rankMap_consecutive_preserved (Nat.zero_le x) hx (r ▸ hy)
        exact Or.inl HH.symm
      · have HH := rankMap_consecutive_preserved (Nat.zero_le y) hy (r ▸ hx)
        exact Or.inr HH.symm
  have Heq : appears (List.range (reducedSize fs+1)) rx ry ↔
      appears (List.range (13*m) ++ [13*m]) x y := by
    rw [← List.range_succ,appears_iff_oriented_adj,appears_iff_oriented_adj]
    simp only [adjacent_range_iff]
    have K1 : ry < reducedSize fs + 1 := by omega
    have K2 : rx < reducedSize fs + 1 := by omega
    have K3 : y < (13*m).succ := by omega
    have K4 : x < (13*m).succ := by omega
    simpa [K1,K2,K3,K4] using H
  unfold witnessTarget
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using Heq

theorem selected_stitch_rank_pair (m : Nat) (is : List Nat) (i : Nat)
    (hi : i ∈ is) (hm : i < m) :
    let fs := witnessFlags m is
    let B := reducedSize (fs.take i)
    rankMap 0 0 fs (13*i+8) = some (B+8) ∧
    rankMap 0 0 fs (13*i+13) = some (B+9) := by
  dsimp only
  obtain ⟨he,hL⟩ := flags_split m is i hi hm
  let fs := witnessFlags m is
  let pre := fs.take i
  let tail := fs.drop (i+1)
  have he' : fs = pre ++ true::tail := he
  have hL' : pre.length = i := hL
  have HH := stitch_ranks pre tail
  dsimp only at HH
  rw [← he',hL'] at HH
  exact ⟨HH.1,HH.2.1⟩

end Pancake.Weak

namespace Pancake

theorem CutTrace.cut_labels_mem {p q : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace p q ks) {k : Cut Nat} (hk : k ∈ ks) :
    k.oldHead ∈ p ∧ k.pivot ∈ p ∧ k.below ∈ p := by
  induction tr with
  | nil => simp at hk
  | @cons a b q cut ks h x y rest ih =>
    rw [List.mem_cons] at hk
    rcases hk with rfl | hk
    · constructor
      · exact List.mem_append_left _ (List.head?_eq_some_iff.mp h |>.elim (fun tl hu => by simp [hu]))
      · constructor
        · exact List.mem_append_left _ (List.mem_of_getLast? x)
        · exact List.mem_append_right _ (List.head?_eq_some_iff.mp y |>.elim (fun tl hu => by simp [hu]))
    · obtain ⟨hb,hx,hy⟩ := ih hk
      have HP (v : Nat) : v ∈ a.reverse ++ b ↔ v ∈ a ++ b := ((List.reverse_perm a).append_right b).mem_iff
      exact ⟨(HP _).mp hb,(HP _).mp hx,(HP _).mp hy⟩

end Pancake

namespace Pancake.Weak

/-- At every canonical reduced nonidentity flip, both seam edge classifiers are
identical to the original retained cut's I/T bits. Thus no fee can be lost by a
change in endpoint classification on the surviving flips. -/
theorem witness_canonical_cut_classifiers
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot)
    (j : Nat) (hj : j < (witnessCanonicalOps m is ks ops).length) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    let stack := (witness m ++ [13*m]).filterMap f
    let qs := witnessCanonicalOps m is ks ops
    let I := fun a b => decide (appears (reducedStack 0 fs) a b)
    let T := fun a b => decide (appears (List.range (reducedSize fs+1)) a b)
    ∃ (index : Nat) (k : Cut Nat) (pre tail : List Nat) (h x y : Nat),
      ks[index]? = some k ∧ is.any (fun i => touchWitness m i k) = false ∧
      f k.oldHead = some h ∧ f k.pivot = some x ∧ f k.below = some y ∧
      applyFlips stack (qs.take j) = pre++tail ∧
      applyFlips stack (qs.take (j+1)) = pre.reverse++tail ∧
      pre.head? = some h ∧ pre.getLast? = some x ∧ tail.head? = some y ∧
      I x y = witnessInit m k.pivot k.below ∧ T x y = witnessTarget m k.pivot k.below ∧
      I h y = witnessInit m k.oldHead k.below ∧ T h y = witnessTarget m k.oldHead k.below := by
  dsimp only
  obtain ⟨index,k,pre,tail,h,x,y,hk,hkeep,Hh,Hx,Hy,hpre,hpost,hh,hx,hy⟩ :=
    witness_canonical_cut_transport m is nd tr indices zero j hj
  have K : k ∈ ks := List.mem_of_getElem? hk
  have hn : h ≠ x := fun e => nontrivial k K (rankMap_zero_injective Hh Hx e)
  have HB (a : Nat) (ha : a ∈ witness m ++ [13*m]) : a ≤ 13*m := by
    rcases List.mem_append.mp ha with hm| hm
    · exact Nat.le_of_lt (List.mem_range.mp ((witness_perm m).mem_iff.mp hm))
    · simpa only [List.mem_singleton.mp hm] using (Nat.le_refl (13*m))
  obtain ⟨hHB,hXB,hYB⟩ := tr.forget.cut_labels_mem K
  have avoid (i : Nat) (hi : i ∈ is) := witness_canonical_cut_stitch_avoids_both_seams m is nd
    tr indices zero i hi j hj pre tail h x y hh hx hy hn hpre hpost
  have bridge {u v ru rv : Nat}
      (Hu : rankMap 0 0 (witnessFlags m is) u = some ru)
      (Hv : rankMap 0 0 (witnessFlags m is) v = some rv)
      (n : ∀ i ∈ is, let B := reducedSize ((witnessFlags m is).take i);
        ¬ ((ru = B+8 ∧ rv = B+9) ∨ (ru = B+9 ∧ rv = B+8))) :
      ∀ i ∈ is, i < m → ¬ ((u = 13*i+8 ∧ v = 13*i+13) ∨ (v = 13*i+8 ∧ u = 13*i+13)) := by
    intro i hi hm hs
    have H := selected_stitch_rank_pair m is i hi hm
    rcases hs with ⟨hu,hv⟩|⟨hv,hu⟩
    · rw [hu,H.1] at Hu
      rw [hv,H.2] at Hv
      exact n i hi (Or.inl ⟨(Option.some.inj Hu).symm,(Option.some.inj Hv).symm⟩)
    · rw [hu,H.2] at Hu
      rw [hv,H.1] at Hv
      exact n i hi (Or.inr ⟨(Option.some.inj Hu).symm,(Option.some.inj Hv).symm⟩)
  have nx := bridge Hx Hy (fun i hi => (avoid i hi).1)
  have nh := bridge Hh Hy (fun i hi => (avoid i hi).2)
  exact ⟨index,k,pre,tail,h,x,y,hk,hkeep,Hh,Hx,Hy,hpre,hpost,hh,hx,hy,
    reduced_source_bit_eq_of_not_stitch m is Hx Hy nx,
    reduced_target_bit_eq_of_not_stitch m is Hx Hy (HB _ hXB) (HB _ hYB) nx,
    reduced_source_bit_eq_of_not_stitch m is Hh Hy nh,
    reduced_target_bit_eq_of_not_stitch m is Hh Hy (HB _ hHB) (HB _ hYB) nh⟩

end Pancake.Weak
