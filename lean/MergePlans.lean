import Erasure

namespace Pancake

theorem applyFlips_append_ops {α : Type} (p : List α) (a b : List Nat) :
    applyFlips p (a++b) = applyFlips (applyFlips p a) b := by
  simp [applyFlips, List.foldl_append]

/-- A plan erases a disjoint family of stable contiguous segments of one physical history.
The mask records exactly the positions of erased physical flips. -/
inductive ErasePlan {α : Type} (keep : α → Bool) : List α → List Nat → List Bool → Prop
  | nil (p : List α) : ErasePlan keep p [] []
  | keepFlip {p : List α} {ops : List Nat} {mask : List Bool} (k : Nat)
      (rest : ErasePlan keep (flip k p) ops mask) :
      ErasePlan keep p (k::ops) (false::mask)
  | eraseCap {p : List α} {more rest : List Nat} {mask : List Bool} (k : Nat)
      (stable : (applyFlips p (k::more)).filter keep = p.filter keep)
      (tail : ErasePlan keep (applyFlips p (k::more)) rest mask) :
      ErasePlan keep p (k::(more++rest)) (true::(List.replicate more.length true ++ mask))

theorem ErasePlan.length_eq {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {mask : List Bool} (h : ErasePlan keep p ops mask) :
    mask.length = ops.length := by
  induction h with
  | nil => rfl
  | keepFlip _ _ ih => simp [ih]
  | eraseCap _ _ _ ih => simp [ih]

theorem ErasePlan.keep_prefix {α : Type} {keep : α → Bool}
    (ops rest : List Nat) (p : List α) (m : List Bool)
    (h : ErasePlan keep p (ops++rest) (List.replicate ops.length false ++ m)) :
      ErasePlan keep (applyFlips p ops) rest m := by
  induction ops generalizing p with
  | nil => exact h
  | cons k ks ih =>
      have first {p : List α} {steps : List Nat} {mask : List Bool} {k : Nat}
          (h : ErasePlan keep p (k::steps) (false::mask)) :
          ErasePlan keep (flip k p) steps mask := by
        cases h with
        | keepFlip _ rest => exact rest
      have hh : ErasePlan keep p (k::(ks++rest))
          (false::(List.replicate ks.length false ++ m)) := h
      exact ih (flip k p) (first hh)

/-- Disjointness and union expressed pointwise for two equal-length masks. -/
inductive MaskMerge : List Bool → List Bool → List Bool → Prop
  | nil : MaskMerge [] [] []
  | neither {a b c} : MaskMerge a b c → MaskMerge (false::a) (false::b) (false::c)
  | left {a b c} : MaskMerge a b c → MaskMerge (true::a) (false::b) (true::c)
  | right {a b c} : MaskMerge a b c → MaskMerge (false::a) (true::b) (true::c)

theorem MaskMerge.strip_left (n : Nat) (a b c : List Bool)
    (h : MaskMerge (List.replicate n true ++ a) b c) :
    ∃ b' c', b = List.replicate n false ++ b' ∧
      c = List.replicate n true ++ c' ∧ MaskMerge a b' c' := by
  induction n generalizing b c with
  | zero => exact ⟨b,c,rfl,rfl,h⟩
  | succ n ih =>
      change MaskMerge (true :: (List.replicate n true ++ a)) b c at h
      cases h with
      | left ht =>
          obtain ⟨b',c',hb,hc,h⟩ := ih _ _ ht
          exact ⟨b',c',by simp [hb, List.replicate_succ],by simp [hc,List.replicate_succ],h⟩

theorem MaskMerge.symm {a b c : List Bool} (h : MaskMerge a b c) : MaskMerge b a c := by
  induction h with
  | nil => exact MaskMerge.nil
  | neither _ ih => exact MaskMerge.neither ih
  | left _ ih => exact MaskMerge.right ih
  | right _ ih => exact MaskMerge.left ih

theorem ErasePlan.toTrace {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {mask : List Bool} (h : ErasePlan keep p ops mask) :
    EraseTrace keep p (applyFlips p ops) ops.length (mask.filter id).length := by
  induction h with
  | nil => exact EraseTrace.nil _
  | keepFlip k rest ih =>
      simpa using EraseTrace.keepFlip k ih
  | @eraseCap p more rest mask k stable tail ih =>
      have ht := EraseTrace.eraseCap (k::more) stable ih
      change EraseTrace keep p (applyFlips p ((k::more)++rest)) ((k::more)++rest).length
        ((List.replicate (k::more).length true ++ mask).filter id).length
      rw [applyFlips_append_ops]
      have hmask : ((List.replicate (k::more).length true ++ mask).filter id).length =
          (mask.filter id).length + (k::more).length := by
        rw [List.filter_append, List.length_append, List.filter_replicate]
        simp [Nat.add_comm]
      rw [hmask,List.length_append, Nat.add_comm (k::more).length rest.length]
      exact ht

end Pancake

namespace Pancake

/-- Stable erasure schedules over one physical history can be joined whenever their erased
positions are disjoint. A capsule in either plan must be a stretch of retained flips in
the other plan, so its physical endpoint equality is unchanged. -/
private theorem mergeFuel {α : Type} {keep : α → Bool} (fuel : Nat)
    {p : List α} {ops : List Nat} {a b c : List Bool}
    (ha : ErasePlan keep p ops a) (hb : ErasePlan keep p ops b) (hm : MaskMerge a b c)
    (len : ops.length ≤ fuel) : ErasePlan keep p ops c := by
  induction fuel generalizing p ops a b c with
  | zero =>
      have he : ops = [] := List.length_eq_zero_iff.mp (by omega)
      subst ops
      cases ha
      cases hb
      cases hm
      exact ErasePlan.nil _
  | succ fuel ih =>
      cases ha with
      | nil p =>
          cases hb with
          | nil =>
              cases hm
              exact ErasePlan.nil p
      | @keepFlip p tail a k hA =>
          cases hb with
          | @keepFlip _ _ b _ hB =>
              cases hm with
              | neither h =>
                  exact ErasePlan.keepFlip k (ih hA hB h (by simpa using len))
          | @eraseCap _ more rest mask _ stable hB =>
              have h : MaskMerge (List.replicate (k::more).length true ++ mask) (false::a) c := hm.symm
              obtain ⟨b',c',hb',hc',h'⟩ := MaskMerge.strip_left (k::more).length mask (false::a) c h
              have hfull : ErasePlan keep p ((k::more)++rest)
                  (List.replicate (k::more).length false ++ b') := by
                rw [← hb']
                exact ErasePlan.keepFlip k hA
              have htail := ErasePlan.keep_prefix (k::more) rest p b' hfull
              have hL : rest.length ≤ fuel := by simp only [List.length_cons, List.length_append] at len; omega
              rw [hc']
              exact ErasePlan.eraseCap k stable (ih htail hB h'.symm hL)
      | @eraseCap p more rest mask k stable hA =>
          have h : MaskMerge (List.replicate (k::more).length true ++ mask) b c := hm
          obtain ⟨b',c',hb',hc',h'⟩ := MaskMerge.strip_left (k::more).length mask b c h
          rw [hb'] at hb
          have htail := ErasePlan.keep_prefix (k::more) rest p b' hb
          have hL : rest.length ≤ fuel := by simp only [List.length_cons, List.length_append] at len; omega
          rw [hc']
          exact ErasePlan.eraseCap k stable (ih hA htail h' hL)

theorem ErasePlan.merge {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {a b c : List Bool}
    (ha : ErasePlan keep p ops a) (hb : ErasePlan keep p ops b) (hm : MaskMerge a b c) :
    ErasePlan keep p ops c :=
  mergeFuel ops.length ha hb hm (Nat.le_refl _)

end Pancake

namespace Pancake

theorem MaskMerge.ofPredicates {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ a ∈ xs, ¬ (p a = true ∧ q a = true)) :
    MaskMerge (xs.map p) (xs.map q) (xs.map (fun a => p a || q a)) := by
  induction xs with
  | nil => exact MaskMerge.nil
  | cons a xs ih =>
      have hd := h a (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      cases hp : p a <;> cases hq : q a
      · simpa [hp,hq] using MaskMerge.neither hr
      · simpa [hp,hq] using MaskMerge.right hr
      · simpa [hp,hq] using MaskMerge.left hr
      · exact False.elim (hd ⟨hp,hq⟩)

theorem ErasePlan.keep_all {α : Type} (keep : α → Bool) (p : List α) (ops : List Nat) :
    ErasePlan keep p ops (List.replicate ops.length false) := by
  induction ops generalizing p with
  | nil => exact ErasePlan.nil p
  | cons k ks ih =>
      exact ErasePlan.keepFlip k (ih (flip k p))

/-- The mask union of any family of pairwise-disjoint capsule plans on the same physical
sequence is itself a valid erasure plan, all with respect to the same retained-label filter. -/
theorem mergeFamily {α β : Type} (keep : α → Bool) (p : List α) (ops : List Nat)
    (xs : List β) (ps : List (β → Bool)) (hlen : ops.length = xs.length)
    (plans : ∀ f ∈ ps, ErasePlan keep p ops (xs.map f))
    (disjoint : ps.Pairwise (fun f g => ∀ x ∈ xs, ¬ (f x = true ∧ g x = true))) :
    ErasePlan keep p ops (xs.map (fun x => ps.any (fun f => f x))) := by
  induction ps with
  | nil =>
      simp only [List.any_nil, List.map_const']
      rw [← hlen]
      exact ErasePlan.keep_all keep p ops
  | cons f fs ih =>
      obtain ⟨hd,hds⟩ := List.pairwise_cons.mp disjoint
      have ha := plans f (by simp)
      have hb := ih (fun g hg => plans g (by simp [hg])) hds
      have hm := MaskMerge.ofPredicates f (fun x => fs.any (fun g => g x)) xs (by
        intro x hx ⟨hfx,hany⟩
        obtain ⟨g,hg,hgx⟩ := List.any_eq_true.mp hany
        exact hd g hg x hx ⟨hfx,hgx⟩)
      simpa only [List.any_cons] using ErasePlan.merge ha hb hm

end Pancake
