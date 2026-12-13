import Core

namespace Pancake

theorem flip_at_append {α : Type} (pre suf : List α) :
    flip pre.length (pre ++ suf) = pre.reverse ++ suf := by
  simp [flip, List.take_left, List.drop_left]

theorem flip_append_small {α : Type} (pre suf : List α) (k : Nat) (hk : k ≤ pre.length) :
    flip k (pre ++ suf) = flip k pre ++ suf := by
  simp [flip, List.take_append_of_le_length hk, List.drop_append_of_le_length hk, List.append_assoc]

theorem applyFlips_length {α : Type} (xs : List α) (ks : List Nat) :
    (applyFlips xs ks).length = xs.length := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [applyFlips_cons, ih, flip_length]

theorem applyFlips_perm {α : Type} (xs : List α) (ks : List Nat) :
    (applyFlips xs ks).Perm xs := by
  induction ks generalizing xs with
  | nil => exact List.Perm.refl _
  | cons k ks ih => exact (ih (flip k xs)).trans (flip_perm k xs)

/-- If every middle reversal is confined to the capsule, the exterior suffix is rigid. -/
theorem applyFlips_append_small {α : Type} (pre suf : List α) (ks : List Nat)
    (hk : ∀ k ∈ ks, k ≤ pre.length) :
    applyFlips (pre ++ suf) ks = applyFlips pre ks ++ suf := by
  induction ks generalizing pre with
  | nil => rfl
  | cons k ks ih =>
      simp only [applyFlips_cons]
      rw [flip_append_small _ _ _ (hk k (List.mem_cons_self ..))]
      apply ih
      intro i hi
      rw [flip_length]
      exact hk i (List.mem_cons_of_mem k hi)

/-- Enter the detached cap by reversing the exterior prefix and the complete weak block, use
only weak-prefix flips in the middle, then cut the same exterior connector on exit. -/
def detachedRun {α : Type} (out : List α) (guard : α) (weak suf : List α) (middle : List Nat) :
    List α :=
  let n := (out ++ [guard] ++ weak).length
  flip n (applyFlips (flip n (out ++ [guard] ++ weak ++ suf)) middle)

theorem detachedRun_shape {α : Type} (out : List α) (guard : α) (weak suf : List α)
    (middle : List Nat) (hm : ∀ k ∈ middle, k ≤ weak.length) :
    detachedRun out guard weak suf middle =
      out ++ [guard] ++ (applyFlips weak.reverse middle).reverse ++ suf := by
  dsimp only [detachedRun]
  rw [flip_at_append]
  have hg : [guard].reverse = [guard] := rfl
  simp only [List.reverse_append, hg, List.append_assoc]
  have hm' : ∀ k ∈ middle, k ≤ weak.reverse.length := by simpa using hm
  rw [applyFlips_append_small _ _ _ hm']
  let pre := applyFlips weak.reverse middle ++ [guard] ++ out.reverse
  have hp : pre.length = (out ++ [guard] ++ weak).length := by
    simp [pre, applyFlips_length, List.length_append]
    omega
  have ha :
      applyFlips weak.reverse middle ++ [guard] ++ (out.reverse ++ suf) = pre ++ suf := by
    simp [pre, List.append_assoc]
  have hi : applyFlips weak.reverse middle ++ ([guard] ++ (out.reverse ++ suf)) = pre ++ suf := by
    simpa [List.append_assoc] using ha
  have hp' : pre.length = (out ++ ([guard] ++ weak)).length := by simpa [List.append_assoc] using hp
  rw [hi, ← hp', flip_at_append]
  simp [pre, List.reverse_append, List.append_assoc]

/-- Every weak label is discarded. A detached run leaves the full sequence of retained
labels unchanged, not merely the same pair of endpoints. -/
theorem detachedRun_erased {α : Type} (keep : α → Bool) (out : List α) (guard : α)
    (weak suf : List α) (middle : List Nat)
    (hm : ∀ k ∈ middle, k ≤ weak.length)
    (hw : weak.filter keep = []) :
    (detachedRun out guard weak suf middle).filter keep =
      (out ++ [guard] ++ weak ++ suf).filter keep := by
  rw [detachedRun_shape _ _ _ _ _ hm]
  have hmid : (applyFlips weak.reverse middle).reverse.Perm weak :=
    (List.reverse_perm _).trans ((applyFlips_perm _ _).trans (List.reverse_perm _))
  have hr : ((applyFlips weak.reverse middle).reverse).filter keep = [] := by
    exact List.perm_nil.mp (hw ▸ hmid.filter keep)
  simp only [List.filter_append, hw, hr, List.nil_append]

end Pancake

namespace Pancake

/-- A pure cap keeps the guard in its prefix; removing the weak labels makes its entire
middle run invisible on retained labels. The guard may itself be kept or erased. -/
theorem pureRun_erased {α : Type} (keep : α → Bool) (guard : α) (weak suf : List α)
    (ks : List Nat) (hk : ∀ k ∈ ks, k ≤ (guard :: weak).length)
    (hw : weak.filter keep = []) :
    (applyFlips ((guard :: weak) ++ suf) ks).filter keep =
      ((guard :: weak) ++ suf).filter keep := by
  rw [applyFlips_append_small _ _ _ hk, List.filter_append, List.filter_append]
  congr 1
  have hp := (applyFlips_perm (guard :: weak) ks).filter keep
  cases h : keep guard
  · have hh : (guard :: weak).filter keep = [] := by simp [h, hw]
    rw [hh] at hp ⊢
    exact List.perm_nil.mp hp
  · have hh : (guard :: weak).filter keep = [guard] := by simp [h, hw]
    rw [hh] at hp ⊢
    exact List.perm_singleton.mp hp

end Pancake
