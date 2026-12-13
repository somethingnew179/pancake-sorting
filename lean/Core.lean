import Std

/-! Unsigned prefix reversals, deletion projection, and fee accounting. -/
namespace Pancake

def flip {α : Type} (k : Nat) (xs : List α) : List α :=
  (xs.take k).reverse ++ xs.drop k

@[simp] theorem flip_length {α : Type} (k : Nat) (xs : List α) :
    (flip k xs).length = xs.length := by
  simpa only [flip, List.length_append, List.length_reverse] using
    congrArg List.length (List.take_append_drop k xs)

theorem flip_perm {α : Type} (k : Nat) (xs : List α) :
    (flip k xs).Perm xs := by
  unfold flip
  simpa only [List.take_append_drop] using
    (List.reverse_perm (xs.take k)).append_right (xs.drop k)

def applyFlips {α : Type} (xs : List α) (ops : List Nat) : List α :=
  ops.foldl (fun ys k => flip k ys) xs

@[simp] theorem applyFlips_nil {α : Type} (xs : List α) :
    applyFlips xs [] = xs := rfl
@[simp] theorem applyFlips_cons {α : Type} (xs : List α) (k : Nat) (ks : List Nat) :
    applyFlips xs (k :: ks) = applyFlips (flip k xs) ks := rfl

theorem flip_nodup {α : Type} {xs : List α} (h : xs.Nodup) (k : Nat) :
    (flip k xs).Nodup := (flip_perm k xs).nodup_iff.mpr h

/-- A flip projects to a flip whose length counts the surviving pancakes in the old prefix. -/
theorem filter_flip {α : Type} (p : α → Bool) (k : Nat) (xs : List α) :
    (flip k xs).filter p = flip ((xs.take k).filter p).length (xs.filter p) := by
  unfold flip
  rw [List.filter_append, List.filter_reverse]
  have h : xs.filter p = (xs.take k).filter p ++ (xs.drop k).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [h, List.take_left, List.drop_left]

/-- Every length-L reversal history on a larger stack induces one of length L on any subsequence
of retained labels. Lengths 0 and 1 are harmless identity moves. -/
theorem filter_applyFlips {α : Type} (p : α → Bool) (xs : List α) (ks : List Nat) :
    ∃ qs : List Nat, qs.length = ks.length ∧
      applyFlips (xs.filter p) qs = (applyFlips xs ks).filter p := by
  induction ks generalizing xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons k ks ih =>
      obtain ⟨qs, hlen, heq⟩ := ih (flip k xs)
      refine ⟨((xs.take k).filter p).length :: qs, by simp [hlen], ?_⟩
      simp only [applyFlips_cons]
      rw [← filter_flip, heq]

/-- Zero-based witness for one rank interval. -/
def period : List Nat := [0,2,5,1,4,7,3,6,8,10,12,9,11]

def witness : Nat → List Nat
  | 0 => []
  | m + 1 => witness m ++ period.map (13 * m + ·)

theorem period_perm : period.Perm (List.range 13) := by decide

theorem witness_perm (m : Nat) : (witness m).Perm (List.range (13 * m)) := by
  induction m with
  | zero => exact List.Perm.nil
  | succ m ih =>
      show (witness m ++ period.map (13 * m + ·)).Perm (List.range (13 * (m + 1)))
      rw [show 13 * (m + 1) = 13 * m + 13 by omega, List.range_add]
      exact (ih.append_right _).trans ((period_perm.map (13 * m + ·)).append_left _)

theorem witness_length (m : Nat) : (witness m).length = 13 * m := by
  simpa using (witness_perm m).length_eq

/-- The non-normalized endpoint fee for one edge deletion/insertion on membership bits. -/
def rawDelete (init target : Bool) : Int :=
  1 - (if init then 1 else 0) + (if target then 1 else 0)
def rawInsert (init target : Bool) : Int :=
  1 - (if target then 1 else 0) + (if init then 1 else 0)

theorem rawDelete_nonneg (i t : Bool) : 0 ≤ rawDelete i t := by
  cases i <;> cases t <;> decide
theorem rawInsert_nonneg (i t : Bool) : 0 ≤ rawInsert i t := by
  cases i <;> cases t <;> decide

/-- Arithmetic endpoint telescope, with the three supplied equalities obtained by summing
the changes of degree, initial-edge incidence, and target-edge incidence, respectively. -/
theorem endpointFee
    (add del iadd idel tadd tdel di dt common : Int)
    (degree : add - del = dt - di)
    (initEdges : iadd - idel = common - di)
    (targetEdges : tadd - tdel = dt - common) :
    del + add - idel + tdel - tadd + iadd = 2 * (del - di + common) := by
  omega

/-- Arithmetic summation after the weak-excision and strong-marker arguments.
The assumptions separate what the geometric lemmas must establish from the arithmetic. -/
theorem markerAccounting
    (m F F' w detached visits gap weak strong : Nat)
    (hg : gap + 5*w = 13*m)
    (hErase : F' + 5*w + detached ≤ F)
    (hReach : gap ≤ F')
    (hBudget : weak + strong ≤ 2*(F' - gap))
    (hWeak : m ≤ weak + 2 + w + detached)
    (hStrong : m + visits ≤ strong + 3)
    (hVisit : w ≤ visits + detached) :
    14*m ≤ F + 2 := by omega

theorem filter_range_left (m n : Nat) (hm : m ≤ n) :
    (List.range n).filter (· < m) = List.range m := by
  induction n with
  | zero =>
      have : m = 0 := by omega
      simp [this]
  | succ n ih =>
      rw [List.range_succ, List.filter_append]
      by_cases h : m ≤ n
      · rw [ih h]
        have hn : ¬ n < m := by omega
        simp [hn]
      · have hm' : m = n+1 := by omega
        subst m
        have hself : (List.range n).filter (· < n+1) = List.range n :=
          List.filter_eq_self.mpr fun a ha =>
            decide_eq_true (Nat.lt_trans (List.mem_range.mp ha) (Nat.lt_succ_self n))
        rw [hself]
        simp only [List.filter_cons, List.filter_nil, Nat.lt_succ_self, decide_true, if_true]
        exact List.range_succ.symm

/-- Padding adds larger labels in sorted order. A bound for the unpadded witness is inherited
by the padded witness with no loss in the number of moves. -/
theorem padding_bound {m n b : Nat} (hm : m ≤ n) {xs : List Nat}
    (hxs : ∀ a ∈ xs, a < m)
    (hsmall : ∀ ks, applyFlips xs ks = List.range m → b ≤ ks.length) :
    ∀ ks, applyFlips (xs ++ (List.range (n-m)).map (m+·)) ks = List.range n →
      b ≤ ks.length := by
  intro ks hh
  obtain ⟨qs, hlen, hp⟩ := filter_applyFlips (· < m) (xs ++ (List.range (n-m)).map (m+·)) ks
  have ha : xs.filter (· < m) = xs := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true (hxs a ha)
  have he : ((List.range (n-m)).map (m+·)).filter (· < m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    have hh : ¬ m+i < m := by omega
    simp [hh]
  rw [hh, filter_range_left m n hm, List.filter_append, ha, he, List.append_nil] at hp
  exact hlen ▸ hsmall qs hp

end Pancake
