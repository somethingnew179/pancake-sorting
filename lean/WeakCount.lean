import WeakProjection
import Fee

namespace Pancake.Weak

def touch (a b : Nat) : Int := if w a || w b then 1 else 0
def sourceWt (a b : Nat) : Int := if sourceEdges.contains (edge a b) then 1 else 0
def targetWt (a b : Nat) : Int := if targetEdges.contains (edge a b) then 1 else 0

def validCut (k : Cut Nat) : Prop :=
  allowedOld k.pivot k.below = true ∧ allowedNew k.oldHead k.below = true

private theorem edge_symm (a b : Nat) : edge a b = edge b a := by
  simp [edge, Nat.min_comm, Nat.max_comm]

private theorem source_symm (a b : Nat) : sourceWt a b = sourceWt b a := by
  simp only [sourceWt, edge_symm a b]

private theorem target_symm (a b : Nat) : targetWt a b = targetWt b a := by
  simp only [targetWt, edge_symm a b]

private theorem members_touch {e : Nat × Nat} (h : e ∈ sourceEdges ++ targetEdges) :
    (w e.1 || w e.2) = true := by
  simp [sourceEdges,targetEdges] at h
  rcases h with z|z|z|z|z|z|z|z|z|z <;> subst e <;> decide

private theorem touch_edge (a b : Nat) :
    (w (edge a b).1 || w (edge a b).2) = (w a || w b) := by
  by_cases h : a ≤ b
  · simp [edge, Nat.min_eq_left h, Nat.max_eq_right h]
  · have hb : b ≤ a := by omega
    simp [edge, Nat.min_eq_right hb, Nat.max_eq_left hb, Bool.or_comm]

private theorem source_touch {a b : Nat} (h : sourceEdges.contains (edge a b) = true) :
    (w a || w b) = true := by
  rw [← touch_edge]
  exact members_touch (List.mem_append_left _ (List.contains_iff_mem.mp h))

private theorem target_touch {a b : Nat} (h : targetEdges.contains (edge a b) = true) :
    (w a || w b) = true := by
  rw [← touch_edge]
  exact members_touch (List.mem_append_right _ (List.contains_iff_mem.mp h))

private theorem old_weights (k : Cut Nat) (hv : validCut k) :
    sourceWt k.pivot k.below = touch k.pivot k.below ∧ targetWt k.pivot k.below = 0 := by
  obtain ⟨ho, hn⟩ := hv
  unfold allowedOld at ho
  by_cases hw : (w k.pivot || w k.below) = true
  · simp only [hw, Bool.true_and, Bool.not_not] at ho
    obtain ⟨hi, ht⟩ := Bool.and_eq_true_iff.mp ho
    have ht' : targetEdges.contains (edge k.pivot k.below) = false := by simpa using ht
    simp only [sourceWt,targetWt,touch,hw,hi,ht', if_true, Bool.false_eq_true, if_false, and_self]
  · have hi : sourceEdges.contains (edge k.pivot k.below) = false :=
      Bool.eq_false_iff.mpr fun hi => hw (source_touch hi)
    have ht : targetEdges.contains (edge k.pivot k.below) = false :=
      Bool.eq_false_iff.mpr fun ht => hw (target_touch ht)
    simp only [sourceWt,targetWt,touch,hw,hi,ht, Bool.false_eq_true, if_false, and_self]

private theorem new_weights (k : Cut Nat) (hv : validCut k) :
    targetWt k.oldHead k.below = touch k.oldHead k.below ∧ sourceWt k.oldHead k.below = 0 := by
  obtain ⟨ho, hn⟩ := hv
  unfold allowedNew at hn
  by_cases hw : (w k.oldHead || w k.below) = true
  · simp only [hw, Bool.true_and, Bool.not_not] at hn
    obtain ⟨ht, hi⟩ := Bool.and_eq_true_iff.mp hn
    have hi' : sourceEdges.contains (edge k.oldHead k.below) = false := by simpa using hi
    simp only [sourceWt,targetWt,touch,hw,ht,hi', if_true, Bool.false_eq_true, if_false, and_self]
  · have hi : sourceEdges.contains (edge k.oldHead k.below) = false :=
      Bool.eq_false_iff.mpr fun hi => hw (source_touch hi)
    have ht : targetEdges.contains (edge k.oldHead k.below) = false :=
      Bool.eq_false_iff.mpr fun ht => hw (target_touch ht)
    simp only [sourceWt,targetWt,touch,hw,hi,ht, Bool.false_eq_true, if_false, and_self]

theorem canon_adjacency (f : Nat → Nat → Int) (hf : f 6 6 = 0) (p : List Nat) :
    adjacencySum f (canon p) = adjacencySum f p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [canon_cons]
    by_cases h : (x == 6 && xs.head? == some 6) = true
    · have hx : x = 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
      have hy : xs.head? = some 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      have hc : (canon xs).head? = some 6 := (canon_head _).trans hy
      have he : x :: (canon xs).drop 1 = canon xs := by
        cases hh : canon xs with
        | nil => simp [hh] at hc
        | cons a as => simp [hh] at hc; simp [hc,hx]
      rw [if_pos h, he, ih]
      simp [adjacencySum, border, hx, hy, hf]
    · rw [if_neg h]
      simp [adjacencySum, canon_head, ih]

theorem localWeakEdits {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hi : canon xs = start.stack) (ht : canon zs = goal) :
    delWeight touch ks = 5 ∧ addWeight touch ks = 5 := by
  have allWeights (moves : List (Cut Nat)) (ok : ∀ k ∈ moves, validCut k) :
      delWeight sourceWt moves = delWeight touch moves ∧ delWeight targetWt moves = 0 ∧
      addWeight targetWt moves = addWeight touch moves ∧ addWeight sourceWt moves = 0 := by
    induction moves with
    | nil => simp [addWeight,delWeight]
    | cons k ks ih =>
      have ho := old_weights k (ok k (by simp))
      have hn := new_weights k (ok k (by simp))
      have htl := ih (fun u hu => ok u (by simp [hu]))
      obtain ⟨hI,hT,hT',hI'⟩ := htl
      simp only [delWeight, addWeight, List.map_cons, List.sum_cons]
      rw [ho.1, ho.2, hn.1, hn.2]
      exact ⟨congrArg (touch k.pivot k.below + ·) hI, by simpa [delWeight] using hT,
        congrArg (touch k.oldHead k.below + ·) hT', by simpa [addWeight] using hI'⟩
  have H := allWeights ks hv
  have I := cutTrace_telescope tr sourceWt source_symm
  have T := cutTrace_telescope tr targetWt target_symm
  have cs : sourceWt 6 6 = 0 := by decide
  have ct : targetWt 6 6 = 0 := by decide
  rw [← canon_adjacency sourceWt cs xs, hi, ← canon_adjacency sourceWt cs zs, ht] at I
  rw [← canon_adjacency targetWt ct xs, hi, ← canon_adjacency targetWt ct zs, ht] at T
  have IS : adjacencySum sourceWt start.stack = 5 := by decide
  have IT : adjacencySum sourceWt goal = 0 := by decide
  have TS : adjacencySum targetWt start.stack = 0 := by decide
  have TT : adjacencySum targetWt goal = 5 := by decide
  rw [H.1, H.2.2.2, IS, IT] at I
  rw [H.2.1, H.2.2.1, TS, TT] at T
  omega

def touchesBlock (k : Cut Nat) : Bool := w k.oldHead || w k.pivot || w k.below

def excursionEntries (ks : List (Cut Nat)) : Nat :=
  (ks.filter fun k => detachEntry k.oldHead k.pivot k.below).length
def excursionReturns (ks : List (Cut Nat)) : Nat :=
  (ks.filter fun k => detachExit k.oldHead k.pivot k.below).length
def touchingCuts (ks : List (Cut Nat)) : Nat := (ks.filter touchesBlock).length

theorem touching_accounting (ks : List (Cut Nat)) :
    2 * (touchingCuts ks : Int) =
      delWeight touch ks + addWeight touch ks + excursionEntries ks + excursionReturns ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change 2 * (touchingCuts (k :: ks) : Int) =
      (touch k.pivot k.below + delWeight touch ks) +
      (touch k.oldHead k.below + addWeight touch ks) +
      excursionEntries (k :: ks) + excursionReturns (k :: ks)
    unfold touchingCuts excursionEntries excursionReturns detachEntry detachExit at ih
    have H (b : Bool) : b = false ∨ b = true := by cases b <;> simp
    rcases H (w k.oldHead) with hh|hh <;>
      rcases H (w k.pivot) with hx|hx <;>
      rcases H (w k.below) with hy|hy <;>
      simp only [touchingCuts, excursionEntries, excursionReturns, List.filter_cons, touchesBlock,
        detachEntry, detachExit, touch, hh,hx,hy,Bool.or_false,Bool.false_or,Bool.true_or,Bool.or_true,
        Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
        Bool.false_eq_true,if_false,if_true,List.length_cons,Int.natCast_succ] <;> omega

/-- After pairing the actual detached starts/returns, this gives the exact
5+d count of physical cuts touching one wholly unpaid weak block. -/
theorem weakCoveredCuts {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hi : canon xs = start.stack) (ht : canon zs = goal)
    (pairing : excursionEntries ks = excursionReturns ks) :
    touchingCuts ks = 5 + excursionEntries ks := by
  obtain ⟨hl, hr⟩ := localWeakEdits tr hv hi ht
  have hc := touching_accounting ks
  omega

theorem entries_cons (k : Cut Nat) (ks : List (Cut Nat)) :
    excursionEntries (k :: ks) = bit (detachEntry k.oldHead k.pivot k.below) + excursionEntries ks := by
  unfold excursionEntries bit
  rw [List.filter_cons]
  split <;> simp_all [Nat.add_comm]

theorem returns_cons (k : Cut Nat) (ks : List (Cut Nat)) :
    excursionReturns (k :: ks) = bit (detachExit k.oldHead k.pivot k.below) + excursionReturns ks := by
  unfold excursionReturns bit
  rw [List.filter_cons]
  split <;> simp_all [Nat.add_comm]

/-- Validity is maintained on each physical cut. Abstract closure supplies
a conserved detached-excursion ledger, hence pairs all starts and returns. -/
theorem liftDetachedLedger {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7) (hg : canon zs = goal)
    {s : State} (hr : Reach s) (hstack : s.stack = canon xs) :
    ∃ t, Walk s t ∧ t.stack = goal ∧
      detached s + excursionEntries ks = detached t + excursionReturns ks := by
  induction tr generalizing s with
  | nil => exact ⟨s, Walk.refl _, hstack.trans hg, rfl⟩
  | @cons pre suf zs k ks hh hx hy tail ih =>
    have last_preserved (xs zs : List Nat) (ks : List (Cut Nat))
        (ht : CutTrace xs zs ks) : xs.getLast? = zs.getLast? := by
      induction ht with
      | nil => rfl
      | @cons a b z k ks ha hx hb ht ih =>
        rw [← ih, List.getLast?_append, List.getLast?_append]
        cases b with
        | nil => simp at hb
        | cons h t =>
          cases e : (h :: t).getLast? with
          | none => have hh := List.getLast?_eq_none_iff.mp e; contradiction
          | some x => rfl
    have hz' : (pre.reverse ++ suf).getLast? = some 7 := (last_preserved _ _ _ tail).trans hz
    have hsuf : suf.getLast? = some 7 := by
      rw [List.getLast?_append] at hz'
      cases e : suf.getLast? with
      | none =>
        have he := List.getLast?_eq_none_iff.mp e
        simp [he] at hy
      | some x => simpa [e] using hz'
    obtain ⟨ho, hn⟩ := hv k (by simp)
    obtain ⟨u, hm, hstep, hu⟩ := mappedCut_step pre suf _ _ _ hh hx hy hsuf ho hn s hstack
    have hu' : u ∈ next s := List.mem_filterMap.mpr ⟨_, hm, hstep⟩
    have hru : Reach u := Reach.step hr hu'
    obtain ⟨t, wt, htg, hbalance⟩ := ih (fun j hj => hv j (by simp [hj])) hz hg hru hu
    have hub := accepting_prefix_no_bad hru wt htg
    have hcut := step_detached_balance hr hm hstep hub
    have hhead : getToken s.stack 0 = k.oldHead := by
      unfold getToken
      rw [← List.head?_eq_getElem?, hstack, canon_head]
      cases pre with
      | nil => simp at hh
      | cons hd tl => simpa using hh
    simp [hhead] at hcut
    refine ⟨t, Walk.step hu' wt, htg, ?_⟩
    rw [entries_cons, returns_cons]
    omega

/-- In a completed unpaid weak block, the exact number of cuts touching it is
five plus the number of detached excursions. No pairing hypothesis is needed. -/
theorem weakCoveredCutsExact {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7)
    (hi : canon xs = start.stack) (ht : canon zs = goal) :
    touchingCuts ks = 5 + excursionEntries ks := by
  obtain ⟨t, wt, htg, hbalance⟩ := liftDetachedLedger tr hv hz ht Reach.init hi.symm
  have hgood := accepting_is_good (walk_reach wt Reach.init) htg
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hgood).1).1
  have he : t.active = none := by cases h : t.active <;> simp [h] at hn ⊢
  have hz : detached t = 0 := by simp [detached,he]
  apply weakCoveredCuts tr hv hi ht
  have hi' : detached start = 0 := by decide
  omega

/-- Per-cut raw fee restricted to incidences of this weak block; positive
weights count one or both weak endpoints of the changed adjacency. -/
def incidence (a b : Nat) : Int := (if w a then 1 else 0) + (if w b then 1 else 0)
def weakRawStep (k : Cut Nat) : Int :=
  incidence k.pivot k.below *
    rawDelete (sourceEdges.contains (edge k.pivot k.below)) (targetEdges.contains (edge k.pivot k.below)) +
  incidence k.oldHead k.below *
    rawInsert (sourceEdges.contains (edge k.oldHead k.below)) (targetEdges.contains (edge k.oldHead k.below))

def weakRawTotal (ks : List (Cut Nat)) : Int := (ks.map weakRawStep).sum

private theorem incidence_nonneg (a b : Nat) : 0 ≤ incidence a b := by
  unfold incidence
  split <;> split <;> decide

private theorem incidence_pos {a b : Nat} (h : (w a || w b) = true) : 0 < incidence a b := by
  rcases Bool.or_eq_true_iff.mp h with h | h <;> unfold incidence <;>
    rw [if_pos h] <;> split <;> decide

theorem weakStep_nonneg (k : Cut Nat) : 0 ≤ weakRawStep k :=
  Int.add_nonneg (Int.mul_nonneg (incidence_nonneg _ _) (rawDelete_nonneg _ _))
    (Int.mul_nonneg (incidence_nonneg _ _) (rawInsert_nonneg _ _))

theorem weakStep_zero_valid (k : Cut Nat) (h : weakRawStep k = 0) : validCut k := by
  let I a b := sourceEdges.contains (edge a b)
  let T a b := targetEdges.contains (edge a b)
  have ho : 0 ≤ incidence k.pivot k.below * rawDelete (I k.pivot k.below) (T k.pivot k.below) :=
    Int.mul_nonneg (incidence_nonneg _ _) (rawDelete_nonneg _ _)
  have hn : 0 ≤ incidence k.oldHead k.below * rawInsert (I k.oldHead k.below) (T k.oldHead k.below) :=
    Int.mul_nonneg (incidence_nonneg _ _) (rawInsert_nonneg _ _)
  change incidence k.pivot k.below * rawDelete (I k.pivot k.below) (T k.pivot k.below) +
    incidence k.oldHead k.below * rawInsert (I k.oldHead k.below) (T k.oldHead k.below) = 0 at h
  have hold : incidence k.pivot k.below * rawDelete (I k.pivot k.below) (T k.pivot k.below) = 0 := by omega
  have hnew : incidence k.oldHead k.below * rawInsert (I k.oldHead k.below) (T k.oldHead k.below) = 0 := by omega
  constructor
  · change (!((w k.pivot || w k.below) && !(I k.pivot k.below && !T k.pivot k.below))) = true
    by_cases hw : (w k.pivot || w k.below) = true
    · have hpos := incidence_pos hw
      have hd : rawDelete (I k.pivot k.below) (T k.pivot k.below) = 0 :=
        (Int.mul_eq_zero.mp hold).resolve_left (by omega)
      have hd' (a b : Bool) : rawDelete a b = 0 → (a && !b) = true := by
        cases a <;> cases b <;> decide
      simp only [hw, Bool.true_and, Bool.not_not]
      exact hd' _ _ hd
    · rw [Bool.eq_false_iff.mpr hw]
      rfl
  · change (!((w k.oldHead || w k.below) && !(T k.oldHead k.below && !I k.oldHead k.below))) = true
    by_cases hw : (w k.oldHead || w k.below) = true
    · have hpos := incidence_pos hw
      have hd : rawInsert (I k.oldHead k.below) (T k.oldHead k.below) = 0 :=
        (Int.mul_eq_zero.mp hnew).resolve_left (by omega)
      have hd' (a b : Bool) : rawInsert a b = 0 → (b && !a) = true := by
        cases a <;> cases b <;> decide
      simp only [hw, Bool.true_and, Bool.not_not]
      exact hd' _ _ hd
    · rw [Bool.eq_false_iff.mpr hw]
      rfl

theorem weakRaw_nonneg (ks : List (Cut Nat)) : 0 ≤ weakRawTotal ks := by
  induction ks with
  | nil => decide
  | cons k ks ih => exact Int.add_nonneg (weakStep_nonneg k) ih

theorem weakRaw_zero_valid (ks : List (Cut Nat)) (h : weakRawTotal ks = 0) :
    ∀ k ∈ ks, validCut k := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    have h1 := weakStep_nonneg a
    have h2 := weakRaw_nonneg ks
    change weakRawStep a + weakRawTotal ks = 0 at h
    intro k hk
    rcases List.mem_cons.mp hk with (rfl | hk)
    · exact weakStep_zero_valid _ (by omega)
    · exact ih (by omega) _ hk

end Pancake.Weak
