import Std

namespace Pancake

def cutCount {α : Type} (p : α → Bool) (xs : List α) : Nat := (xs.filter p).length

theorem cutCount_union {α : Type} (p q : α → Bool) (xs : List α)
    (disjoint : ∀ a ∈ xs, ¬ (p a = true ∧ q a = true)) :
    cutCount (fun a => p a || q a) xs = cutCount p xs + cutCount q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hd := disjoint a (by simp)
      have hr := ih (fun x hx => disjoint x (by simp [hx]))
      cases hp : p a <;> cases hq : q a
      · simpa [cutCount, hp, hq] using hr
      · simp [cutCount, hp, hq] at hr ⊢
        omega
      · simp [cutCount, hp, hq] at hr ⊢
        omega
      · exact False.elim (hd ⟨hp,hq⟩)

/-- Each assigned cut is counted exactly once when distinct region predicates are disjoint
on the actual history. The pairwise premise also rules out duplicate selected regions
that touch a cut. -/
theorem sum_disjoint_counts {α : Type} (ps : List (α → Bool)) (xs : List α)
    (disjoint : ps.Pairwise (fun p q => ∀ a ∈ xs, ¬ (p a = true ∧ q a = true))) :
    cutCount (fun a => ps.any (fun p => p a)) xs = (ps.map (fun p => cutCount p xs)).sum := by
  induction ps with
  | nil => simp [cutCount]
  | cons p ps ih =>
      obtain ⟨hp, ht⟩ := List.pairwise_cons.mp disjoint
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      rw [cutCount_union p (fun a => ps.any (fun q => q a)) xs, ih ht]
      intro a ha ⟨hpa,hany⟩
      obtain ⟨q,hq,hqa⟩ := List.any_eq_true.mp hany
      exact hp q hq a ha ⟨hpa,hqa⟩

theorem sum_5_plus {α : Type} (es : List α) (d : α → Nat) :
    (es.map (fun e => 5 + d e)).sum = 5 * es.length + (es.map d).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, ih]
      omega

/-- Once selected weak blocks have individual counts 5+d_i and disjoint touch sets,
the union has exactly 5w+e0 cuts. No interval non-interleaving hypothesis is used here. -/
theorem joint_weak_touch_count {α : Type} (ps : List (α → Bool)) (xs : List α)
    (d : (α → Bool) → Nat)
    (disjoint : ps.Pairwise (fun p q => ∀ a ∈ xs, ¬ (p a = true ∧ q a = true)))
    (counts : ∀ p ∈ ps, cutCount p xs = 5 + d p) :
    cutCount (fun a => ps.any (fun p => p a)) xs = 5 * ps.length + (ps.map d).sum := by
  rw [sum_disjoint_counts ps xs disjoint, ← sum_5_plus ps d]
  congr 1
  apply List.map_congr_left
  exact counts

end Pancake
