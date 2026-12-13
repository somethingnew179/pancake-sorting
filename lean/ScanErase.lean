import PlanBottom

namespace Pancake

/-- Canonical projected operation list. It depends only on the physical operations and
Boolean deletion mask, not on how the deleted stretches were grouped into capsules. -/
def scanErase {α : Type} (keep : α → Bool) (p : List α) :
    List Nat → List Bool → List Nat
  | k::ks, mark::marks =>
    let tail := scanErase keep (flip k p) ks marks
    if mark then tail else ((p.take k).filter keep).length :: tail
  | _, _ => []

theorem scanErase_suppress {α : Type} (keep : α → Bool) (p : List α)
    (erased tail : List Nat) (mask : List Bool) :
    scanErase keep p (erased++tail) (List.replicate erased.length true++mask) =
      scanErase keep (applyFlips p erased) tail mask := by
  induction erased generalizing p with
  | nil => rfl
  | cons k ks ih =>
      change scanErase keep (flip k p) (ks++tail) (List.replicate ks.length true++mask) =
        scanErase keep (applyFlips (flip k p) ks) tail mask
      exact ih (flip k p)

theorem scanErase_split {α : Type} (keep : α → Bool) (p : List α)
    (pre post : List Nat) (a b : List Bool) (h : pre.length = a.length) :
    scanErase keep p (pre++post) (a++b) =
      scanErase keep p pre a ++ scanErase keep (applyFlips p pre) post b := by
  induction pre generalizing p a with
  | nil =>
      have ha : a = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
      subst a
      rfl
  | cons k ks ih =>
      cases a with
      | nil => simp at h
      | cons v vs =>
          have hl : ks.length = vs.length := by simpa using h
          cases v <;> simp only [List.cons_append, scanErase, applyFlips_cons, Bool.false_eq_true,
            if_false, if_true] <;> rw [ih _ _ hl] <;> rfl

theorem ErasePlan.scan_sound {α : Type} {keep : α → Bool} {p : List α}
    {ops : List Nat} {mask : List Bool} (plan : ErasePlan keep p ops mask) :
    applyFlips (p.filter keep) (scanErase keep p ops mask) = (applyFlips p ops).filter keep := by
  induction plan with
  | nil => rfl
  | @keepFlip p ops mask k rest ih =>
      change applyFlips (flip ((p.take k).filter keep).length (p.filter keep)) _ = _
      rw [← filter_flip]
      exact ih
  | @eraseCap p more rest mask k stable tail ih =>
      change applyFlips (p.filter keep)
        (scanErase keep p ((k::more)++rest) (List.replicate (k::more).length true ++ mask)) = _
      rw [scanErase_suppress, ← stable, ih]
      exact congrArg (List.filter keep) (applyFlips_append_ops p (k::more) rest).symm

end Pancake

namespace Pancake

/-- Every independently certified boundary of one physical mask is a real visit in the
same canonical reduced path; the projected path is not chosen anew for each visit. -/
theorem scan_keeps_boundary {α : Type} {keep : α → Bool} {p : List α}
    {pre : List Nat} {a : List Bool}
    (plan : ErasePlan keep p pre a) (post : List Nat) (b : List Bool) :
    ∃ qs ss,
      scanErase keep p (pre++post) (a++b) = qs ++ ss ∧
      applyFlips (p.filter keep) qs = (applyFlips p pre).filter keep := by
  refine ⟨scanErase keep p pre a, scanErase keep (applyFlips p pre) post b, ?_, plan.scan_sound⟩
  exact scanErase_split keep p pre post a b plan.length_eq.symm

end Pancake
