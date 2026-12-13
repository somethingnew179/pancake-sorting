import Weak
import Core

/-! Initial bridge from physical prefix reversals to the wildcard quotient. -/
namespace Pancake.Weak

/-- Two variants of a compressed tail differ only at its first token. -/
theorem canonAux_prev (p : List Nat) :
    canonAux true p = if p.head? == some 6 then (canon p).drop 1 else canon p := by
  cases p with
  | nil => rfl
  | cons x xs =>
    by_cases h : x = 6
    · subst x
      simp [canon, canonAux]
    · simp [canon, canonAux, h]

theorem canon_head (p : List Nat) : (canon p).head? = p.head? := by
  cases p with
  | nil => rfl
  | cons x xs =>
    by_cases h : x = 6
    · subst x
      simp [canon, canonAux]
    · simp [canon, canonAux, h]

theorem canon_cons (x : Nat) (xs : List Nat) :
    canon (x::xs) = x :: (if x == 6 && xs.head? == some 6 then (canon xs).drop 1 else canon xs) := by
  by_cases h : x = 6
  · subst x
    simp only [canon, canonAux, beq_self_eq_true, if_true, Bool.true_and]
    exact congrArg (List.cons 6) (canonAux_prev xs)
  · simp [canon, canonAux, h]

def merge (a b : List Nat) : List Nat :=
  a ++ if a.getLast? == some 6 && b.head? == some 6 then b.drop 1 else b

theorem canonAux_append (prev : Bool) (a b : List Nat) :
    canonAux prev (a ++ b) = canonAux prev a ++
      canonAux ((a.getLast?.map (· == 6)).getD prev) b := by
  induction a generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases prev <;> by_cases h : x = 6 <;> simp [canonAux, h, beq_iff_eq]
      all_goals rw [Bool.eq_false_iff.mpr (fun k => h (beq_iff_eq.mp k))]
    | cons y ys =>
      have he : (x :: y :: ys).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
      simp only [List.cons_append, he]
      cases prev <;> by_cases h : x = 6
      all_goals
        first
        | simpa [canonAux, h, beq_iff_eq] using ih true
        | simpa [canonAux, h, beq_iff_eq] using congrArg (List.cons x) (ih true)
        | simpa [canonAux, h, beq_iff_eq] using congrArg (List.cons x) (ih false)

theorem canon_nonempty (a : List Nat) : canon a = [] ↔ a = [] := by
  cases a <;> simp [canon_cons, show canon [] = [] by rfl]

theorem canon_last (a : List Nat) : (canon a).getLast? = a.getLast? := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [canon_cons, canon, canonAux]
    | cons y ys =>
      have hne : canon (y :: ys) ≠ [] := by simp [canon_nonempty]
      have hhead := canon_head (y :: ys)
      rw [canon_cons]
      by_cases h : x == 6 && (y :: ys).head? == some 6
      · have hx : x = 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
        have hy : y = 6 := by simpa using (Bool.and_eq_true_iff.mp h).2
        rw [if_pos h, List.getLast?_cons_cons, ← ih]
        cases e : canon (y :: ys) with
        | nil => contradiction
        | cons z zs =>
          have hz : z = y := by simpa [e] using hhead
          subst x
          subst y
          subst z
          rfl
      · rw [if_neg h, List.getLast?_cons_cons, ← ih]
        cases e : canon (y :: ys) with
        | nil => contradiction
        | cons z zs => simp

theorem canon_append (a b : List Nat) : canon (a ++ b) = merge (canon a) (canon b) := by
  unfold merge
  rw [canon_last, canon_head]
  change canonAux false (a ++ b) = canon a ++ _
  rw [canonAux_append]
  change canon a ++ canonAux ((a.getLast?.map (· == 6)).getD false) b = _
  cases h : a.getLast? with
  | none => simp [canon]
  | some x =>
    by_cases hx : x = 6
    · subst x
      simp [canonAux_prev]
    · simp [hx, canon, beq_iff_eq]
      rw [Bool.eq_false_iff.mpr (fun k => hx (beq_iff_eq.mp k))]

theorem reverse_merge (a b : List Nat) : (merge a b).reverse = merge b.reverse a.reverse := by
  by_cases h : a.getLast? == some 6 && b.head? == some 6
  · have ha : a.getLast? = some 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have hb : b.head? = some 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    have hra : a.reverse.head? = some 6 := by simpa [List.head?_reverse]
    obtain ⟨ta, ea⟩ : ∃ t, a.reverse = 6 :: t := by
      cases he : a.reverse with
      | nil => simp [he] at hra
      | cons x xs =>
        simp [he] at hra
        exact ⟨xs, by simp [hra]⟩
    obtain ⟨tb, eb⟩ : ∃ t, b = 6 :: t := by
      cases b with
      | nil => simp at hb
      | cons x xs =>
        simp at hb
        exact ⟨xs, by simp [hb]⟩
    simp [merge, h, eb, ea, List.reverse_cons, List.append_assoc, ha]
  · have nh : ¬ (b.reverse.getLast? == some 6 && a.reverse.head? == some 6) = true := by
      simp only [List.getLast?_reverse, List.head?_reverse, Bool.and_comm] 
      exact h
    simp only [merge, if_neg h, if_neg nh, List.reverse_append]

theorem canon_reverse (a : List Nat) : canon a.reverse = (canon a).reverse := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, canon_append, ih]
    have hc : canon [x] = [x] := by simp [canon_cons, canon, canonAux]
    rw [hc]
    have he : x :: xs = [x] ++ xs := rfl
    rw [he, canon_append, hc, reverse_merge]
    rfl

theorem canon_idempotent (a : List Nat) : canon (canon a) = canon a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [canon_cons]
    by_cases h : x == 6 && xs.head? == some 6
    · rw [if_pos h]
      have hx : x = 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
      have hh : (canon xs).head? = some 6 := by
        rw [canon_head]
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      have he : x :: (canon xs).drop 1 = canon xs := by
        cases e : canon xs with
        | nil => simp [e] at hh
        | cons a as => simp [e] at hh; simp [hh, hx]
      rw [he, ih]
    · rw [if_neg h, canon_cons, canon_head, if_neg h, ih]

theorem canon_append_compressed (a b : List Nat) :
    canon ((canon a) ++ canon b) = canon (a ++ b) := by
  rw [canon_append, canon_idempotent, canon_idempotent, ← canon_append]

/-- At every marked physical cut, the two quotient halves determine its exact result. -/
theorem canon_reversal_across_cut (a b : List Nat) :
    canon (a.reverse ++ b) = canon ((canon a).reverse ++ canon b) := by
  rw [← canon_reverse, canon_append_compressed]

/-- Every physical cut appears in the quotient's flip list, including a cut in a
run of exterior tokens. The bottom sentinel must lie on the nonempty suffix. -/
theorem mappedCut_in_flips (a b : List Nat) (x y : Nat)
    (hx : a.getLast? = some x) (hy : b.head? = some y)
    (hz : b.getLast? = some 7) :
    (x, y, canon (a.reverse ++ b)) ∈ flips (canon (a ++ b)) := by
  let A := canon a
  let B := canon b
  have ha : A.getLast? = some x := by simpa [A, canon_last] using hx
  have hb : B.head? = some y := by simpa [B, canon_head] using hy
  have hBz : B.getLast? = some 7 := by simpa [B, canon_last] using hz
  have na : 0 < A.length := by
    cases h : A with
    | nil => simp [h] at ha
    | cons hd tl => simp
  have nb : 0 < B.length := by
    cases h : B with
    | nil => simp [h] at hb
    | cons hd tl => simp
  rw [canon_append, canon_reversal_across_cut]
  change (x,y,canon (A.reverse ++ B)) ∈ flips (merge A B)
  have ja : A.length - 1 + 1 = A.length := by omega
  have hX : A[A.length - 1]? = some x := by
    simpa [List.getLast?_eq_getElem?] using ha
  have hY : B[0]? = some y := by
    simpa [List.head?_eq_getElem?] using hb
  by_cases h : A.getLast? == some 6 && B.head? == some 6
  · have hx6 : x = 6 := by simpa [ha] using (Bool.and_eq_true_iff.mp h).1
    have hy6 : y = 6 := by simpa [hb] using (Bool.and_eq_true_iff.mp h).2
    have nt : 1 < B.length := by
      cases hB : B with
      | nil => simp [hB] at hb
      | cons hd tl =>
        cases tl with
        | nil =>
          have hd6 : hd = 6 := by simpa [hB, hy6] using hb
          simp [hB, hd6] at hBz
        | cons hdt tlt => simp
    rw [merge, if_pos h, flips]
    apply List.mem_append.mpr
    right
    apply List.mem_filterMap.mpr
    refine ⟨A.length-1, List.mem_range.mpr ?_, ?_⟩
    · simp only [List.length_append, List.length_drop]
      omega
    · have htoken : getToken (A ++ B.drop 1) (A.length - 1) = 6 := by
        unfold getToken
        rw [List.getElem?_append_left (by omega), hX, hx6]
        rfl
      have ht : (A ++ B.drop 1).take (A.length - 1 + 1) = A := by rw [ja, List.take_left]
      have hd : (A ++ B.drop 1).drop (A.length - 1) = B := by
        rw [List.drop_sub_one na, List.drop_left, List.getElem?_append_left (by omega), hX, hx6]
        cases hB : B with
        | nil => simp [hB] at hb
        | cons hd tl =>
          have he : hd = 6 := by simpa [hB, hy6] using hb
          simp [he]
      rw [htoken, if_pos (by decide : (6 == 6) = true), ht, hd, hx6, hy6]
  · rw [merge, if_neg h, flips]
    apply List.mem_append.mpr
    left
    apply List.mem_map.mpr
    refine ⟨A.length-1, List.mem_range.mpr ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · have ht : (A ++ B).take (A.length - 1 + 1) = A := by rw [ja, List.take_left]
      have hd : (A ++ B).drop (A.length - 1 + 1) = B := by rw [ja, List.drop_left]
      simp only [ht, hd]
      unfold getToken
      rw [List.getElem?_append_left (by omega), ja, List.getElem?_append_right (by omega), Nat.sub_self, hX, hY]
      rfl

def allowedOld (x y : Nat) : Bool :=
  !((w x || w y) && !(sourceEdges.contains (edge x y) && !targetEdges.contains (edge x y)))
def allowedNew (h y : Nat) : Bool :=
  !((w h || w y) && !(targetEdges.contains (edge h y) && !sourceEdges.contains (edge h y)))

/-- Every weak-fee-free raw cut induces an actual transition in the weak atlas.
The raw stack already maps exterior labels to 6, without contracting any runs. -/
theorem mappedCut_step (a b : List Nat) (h x y : Nat)
    (hh : a.head? = some h) (hx : a.getLast? = some x) (hy : b.head? = some y)
    (hz : b.getLast? = some 7)
    (hod : allowedOld x y = true) (hnw : allowedNew h y = true)
    (s : State) (hs : s.stack = canon (a ++ b)) :
    ∃ t, (x, y, canon (a.reverse ++ b)) ∈ flips s.stack ∧
      step s (x, y, canon (a.reverse ++ b)) = some t ∧
      t.stack = canon (a.reverse ++ b) := by
  let m := (x, y, canon (a.reverse ++ b))
  have hm : m ∈ flips s.stack := hs ▸ mappedCut_in_flips a b x y hx hy hz
  have hh' : getToken s.stack 0 = h := by
    unfold getToken
    rw [← List.head?_eq_getElem?, hs, canon_head]
    cases a with
    | nil => simp at hh
    | cons hd tl => simpa [List.head?_cons] using hh
  have hd : ((w x || w y) && !(sourceEdges.contains (edge x y) && !targetEdges.contains (edge x y))) = false :=
    Bool.eq_false_iff.mpr fun k => by
      unfold allowedOld at hod
      rw [k] at hod
      contradiction
  have hn : ((w h || w y) && !(targetEdges.contains (edge h y) && !sourceEdges.contains (edge h y))) = false :=
    Bool.eq_false_iff.mpr fun k => by
      unfold allowedNew at hnw
      rw [k] at hnw
      contradiction
  have H : ∃ t, step s m = some t ∧ t.stack = m.2.2 := by
    unfold step
    simp only [m, hh', hd, hn]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨t, hstep, hstack⟩ := H
  exact ⟨t, hm, hstep, hstack⟩

theorem mappedCut_transition (a b : List Nat) (h x y : Nat)
    (hh : a.head? = some h) (hx : a.getLast? = some x) (hy : b.head? = some y)
    (hz : b.getLast? = some 7)
    (hod : allowedOld x y = true) (hnw : allowedNew h y = true)
    (s : State) (hs : s.stack = canon (a ++ b)) :
    ∃ t, t ∈ next s ∧ t.stack = canon (a.reverse ++ b) := by
  obtain ⟨t, hm, hstep, hstack⟩ := mappedCut_step a b h x y hh hx hy hz hod hnw s hs
  exact ⟨t, List.mem_filterMap.mpr ⟨_, hm, hstep⟩, hstack⟩

/-- Raw weak-label computations prior to run compression, with bottom preserved. -/
inductive RawReach : List Nat → Prop
  | init (p : List Nat) : canon p = start.stack → RawReach p
  | cut {a b : List Nat} {h x y : Nat} :
      RawReach (a ++ b) →
      a.head? = some h → a.getLast? = some x → b.head? = some y → b.getLast? = some 7 →
      allowedOld x y = true → allowedNew h y = true → RawReach (a.reverse ++ b)

/-- Compressing an entire admissible physical history gives a successful graph path
with exactly the same projected endpoint. -/
theorem rawProjects {p : List Nat} (hr : RawReach p) :
    ∃ s, Reach s ∧ s.stack = canon p := by
  induction hr with
  | init p hp => exact ⟨start, Reach.init, hp.symm⟩
  | cut hr hh hx hy hz ho hn ih =>
      obtain ⟨s, hs, hp⟩ := ih
      obtain ⟨t, ht, hstack⟩ := mappedCut_transition _ _ _ _ _ hh hx hy hz ho hn s hp
      exact ⟨t, Reach.step hs ht, hstack⟩

theorem rawAcceptingIsGood {p : List Nat} (hr : RawReach p) (hp : canon p = goal) :
    ∃ s, Reach s ∧ s.stack = canon p ∧ good s = true := by
  obtain ⟨s, hs, hstack⟩ := rawProjects hr
  exact ⟨s, hs, hstack, accepting_is_good hs (hstack.trans hp)⟩

end Pancake.Weak

#print axioms Pancake.Weak.rawAcceptingIsGood
