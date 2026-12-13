import WeakFeeLift

namespace Pancake.Weak

def reducedBase (m : Nat) (is : List Nat) (i : Nat) :=
  reducedSize ((witnessFlags m is).take i)

def reducedStrongOwn (m : Nat) (is : List Nat) (i a : Nat) : Bool :=
  let b := reducedBase m is i
  b ≤ a && a < b+9

def reducedStrongIncidence (m : Nat) (is : List Nat) (i a b : Nat) : Int :=
  (if reducedStrongOwn m is i a then 1 else 0) + (if reducedStrongOwn m is i b then 1 else 0)

theorem reducedBase_separated (m : Nat) (is : List Nat) {i j : Nat}
    (hi : i < j) (hj : j ≤ m) :
    reducedBase m is i + 9 ≤ reducedBase m is j :=
  stitch_bases_separated (witnessFlags m is) hi (by simpa using hj)

theorem reducedBase_unselected_separated (m : Nat) (is : List Nat) {i j : Nat}
    (hi : i < j) (hj : j ≤ m) (unselected : i ∉ is) :
    reducedBase m is i + 13 ≤ reducedBase m is j := by
  let fs := witnessFlags m is
  have H : fs.length = m := flags_length m is
  have hIdx : i < fs.length := by omega
  have f : fs[i] = false := by simp [fs,witnessFlags,unselected]
  have e : j = i+(j-i) := by omega
  unfold reducedBase
  change reducedSize (fs.take i) + 13 ≤ reducedSize (fs.take j)
  rw [e,List.take_add,reducedSize_append]
  have HH : fs.drop i = false :: fs.drop (i+1) := by
    rw [List.drop_eq_getElem_cons hIdx,f]
  rw [HH,show j-i=(j-i-1)+1 by omega,List.take_succ_cons]
  simp [reducedSize,keptSize]

theorem reducedStrongOwn_unique (m : Nat) (is : List Nat) (i j a : Nat)
    (hi : i < m) (hj : j < m)
    (h : reducedStrongOwn m is i a = true) (h' : reducedStrongOwn m is j a = true) : i = j := by
  simp [reducedStrongOwn] at h h'
  rcases Nat.lt_trichotomy i j with ht|ht|ht
  · have := reducedBase_separated m is ht (by omega)
    omega
  · exact ht
  · have := reducedBase_separated m is ht (by omega)
    omega

theorem reducedWeakOwn_unique (m : Nat) (is : List Nat) (i j a : Nat)
    (hi : i < m) (hj : j < m)
    (h : reducedWeakOwn m is i a = true) (h' : reducedWeakOwn m is j a = true) : i = j := by
  change (decide (reducedBase m is i+9 ≤ a) && decide (a ≤ reducedBase m is i+12)) = true at h
  change (decide (reducedBase m is j+9 ≤ a) && decide (a ≤ reducedBase m is j+12)) = true at h'
  simp at h h'
  rcases Nat.lt_trichotomy i j with ht|ht|ht
  · have := reducedBase_separated m is ht (by omega)
    omega
  · exact ht
  · have := reducedBase_separated m is ht (by omega)
    omega

theorem mixedOwn_disjoint (m : Nat) (is : List Nat) (i j a : Nat)
    (hi : i < m) (hj : j < m) (hno : j ∉ is)
    (h : reducedStrongOwn m is i a = true) (hw : reducedWeakOwn m is j a = true) : False := by
  change (decide (reducedBase m is j+9 ≤ a) && decide (a ≤ reducedBase m is j+12)) = true at hw
  simp [reducedStrongOwn] at h hw
  rcases Nat.lt_trichotomy i j with ht|ht|ht
  · have := reducedBase_separated m is ht (by omega)
    omega
  · subst j
    omega
  · have := reducedBase_unselected_separated m is ht (by omega) hno
    omega

def ownCount (own : Nat → Nat → Bool) (is : List Nat) (r : Nat) : Int :=
  (is.map (fun i => if own i r then (1:Int) else 0)).sum

theorem ownCount_zero (own : Nat → Nat → Bool) (is : List Nat) (r : Nat)
    (h : ∀ i ∈ is, own i r = false) : ownCount own is r = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have H := ih (fun j hj => h j (by simp [hj]))
    simpa [ownCount,h i (by simp)] using H

theorem ownCount_le_one (own : Nat → Nat → Bool) (is : List Nat) (r : Nat)
    (nd : is.Nodup)
    (unique : ∀ i ∈ is, ∀ j ∈ is, own i r = true → own j r = true → i=j) :
    ownCount own is r ≤ 1 := by
  induction is with
  | nil => simp [ownCount]
  | cons i is ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    cases e : own i r
    · have h := ih nd' (fun a ha b hb ea eb => unique a (by simp [ha]) b (by simp [hb]) ea eb)
      simpa [ownCount,e] using h
    · have H : ∀ j ∈ is, own j r = false := by
        intro j hj
        apply Bool.eq_false_iff.mpr
        intro hf
        have E := unique i (by simp) j (by simp [hj]) e hf
        exact no (E.symm ▸ hj)
      have F := ownCount_zero own is r H
      simp [ownCount,e] at F ⊢
      omega

theorem mixedOwn_count_le_one (m : Nat) (is weak strong : List Nat) (r : Nat)
    (nw : weak.Nodup) (ns : strong.Nodup)
    (wi : ∀ i ∈ weak, i < m ∧ i ∉ is) (si : ∀ i ∈ strong, i < m) :
    ownCount (reducedWeakOwn m is) weak r + ownCount (reducedStrongOwn m is) strong r ≤ 1 := by
  by_cases H : ∃ i ∈ weak, reducedWeakOwn m is i r = true
  · obtain ⟨i,hi,hh⟩ := H
    have Hs := ownCount_zero (reducedStrongOwn m is) strong r (by
      intro j hj
      exact Bool.eq_false_iff.mpr (fun h => mixedOwn_disjoint m is j i r (si j hj) (wi i hi).1 (wi i hi).2 h hh))
    rw [Hs,Int.add_zero]
    exact ownCount_le_one _ _ _ nw (fun a ha b hb => reducedWeakOwn_unique m is a b r (wi a ha).1 (wi b hb).1)
  · have Hw := ownCount_zero (reducedWeakOwn m is) weak r (by
      intro j hj
      exact Bool.eq_false_iff.mpr (fun h => H ⟨j,hj,h⟩))
    rw [Hw,Int.zero_add]
    exact ownCount_le_one _ _ _ ns (fun a ha b hb => reducedStrongOwn_unique m is a b r (si a ha) (si b hb))

private theorem sumIncidence_eq (own : Nat → Nat → Bool) (is : List Nat) (a b : Nat) :
    addRegions (is.map (fun i x y =>
        (if own i x then (1:Int) else 0) + (if own i y then 1 else 0))) a b =
      ownCount own is a + ownCount own is b := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      unfold addRegions at *
      simp only [List.map_cons,List.sum_cons,ownCount] at *
      rw [ih]
      omega

theorem mixedRegion_pointwise (m : Nat) (is weak strong : List Nat)
    (nw : weak.Nodup) (ns : strong.Nodup)
    (wi : ∀ i ∈ weak, i < m ∧ i ∉ is) (si : ∀ i ∈ strong, i < m)
    (a b : Nat) :
    addRegions (weak.map (reducedWeakIncidence m is)) a b +
      addRegions (strong.map (reducedStrongIncidence m is)) a b ≤ 2 := by
  have A := mixedOwn_count_le_one m is weak strong a nw ns wi si
  have B := mixedOwn_count_le_one m is weak strong b nw ns wi si
  unfold reducedWeakIncidence reducedStrongIncidence
  rw [sumIncidence_eq,sumIncidence_eq]
  omega

end Pancake.Weak
