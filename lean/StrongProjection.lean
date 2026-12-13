import Core

/-! Local order lemmas for the protected-packet projection. These do not assert
that the finite atlas covers all physical histories. -/
namespace Pancake.StrongProjection

variable {α : Type}

theorem kept_head (p : α → Bool) (a : List α) (h : α)
    (hh : a.head? = some h) (hp : p h = true) :
    (a.filter p).head? = some h := by
  obtain ⟨b, rfl⟩ := List.head?_eq_some_iff.mp hh
  simp [hp]

theorem kept_pivot (p : α → Bool) (a : List α) (x : α)
    (hx : a.getLast? = some x) (hp : p x = true) :
    (a.filter p).getLast? = some x := by
  obtain ⟨b, rfl⟩ := List.getLast?_eq_some_iff.mp hx
  simp [List.getLast?_append, hp]

theorem length_two_of_head_ne_last (a : List α) (h x : α)
    (hh : a.head? = some h) (hx : a.getLast? = some x) (hne : h ≠ x) :
    2 ≤ a.length := by
  cases a with
  | nil => simp at hh
  | cons r rs =>
    cases rs with
    | nil => simp at hh hx; subst h; subst x; exact (hne rfl).elim
    | cons s ss => simp

/-- Keeping the old head, pivot and new boundary endpoint preserves the
represented cut, and a distinct old head/pivot guarantees this is not the first
edge in the represented order. -/
theorem protected_cut_order (p : α → Bool) (a b : List α) (h x y : α)
    (hh : a.head? = some h) (hx : a.getLast? = some x) (hy : b.head? = some y)
    (hne : h ≠ x) (ph : p h = true) (px : p x = true) (py : p y = true) :
    let pre := a.filter p
    let tail := b.filter p
    2 ≤ pre.length ∧ pre.head? = some h ∧ pre.getLast? = some x ∧ tail.head? = some y ∧
    (a.reverse ++ b).filter p = flip pre.length ((a ++ b).filter p) := by
  dsimp only
  have H := kept_head p a h hh ph
  have X := kept_pivot p a x hx px
  have Y := kept_head p b y hy py
  refine ⟨length_two_of_head_ne_last _ _ _ H X hne,H,X,Y,?_⟩
  simp only [flip, List.filter_append, List.filter_reverse, List.take_left, List.drop_left]

/-- Every surviving new protected vertex was already in the pre-move
projection, provided that projection kept the old head and pivot-neighbor. -/
theorem endpoints_of_new_graph {E E' : List (α × α)} {p : α → Prop}
    (h y : α) (hp : p h) (yp : p y)
    (old : ∀ a b, (a,b) ∈ E → p a ∧ p b)
    (update : ∀ e ∈ E', e ∈ E ∨ e = (h,y) ∨ e = (y,h)) :
    ∀ a b, (a,b) ∈ E' → p a ∧ p b := by
  intro a b hab
  rcases update _ hab with he | he | he
  · exact old a b he
  · cases he; exact ⟨hp, yp⟩
  · cases he; exact ⟨yp, hp⟩

end Pancake.StrongProjection
