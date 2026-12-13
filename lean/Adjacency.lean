import Core

/-! Adjacent-edge weights provide a common telescope for gaps, incidences and membership fees. -/
namespace Pancake

def border {α : Type} (f : α → α → Int) : Option α → Option α → Int
  | some a, some b => f a b
  | _, _ => 0

def adjacencySum {α : Type} (f : α → α → Int) : List α → Int
  | [] => 0
  | a :: xs => border f (some a) xs.head? + adjacencySum f xs

theorem adjacencySum_append {α : Type} (f : α → α → Int) (xs ys : List α) :
    adjacencySum f (xs ++ ys) =
      adjacencySum f xs + adjacencySum f ys + border f xs.getLast? ys.head? := by
  induction xs with
  | nil => simp [adjacencySum, border]
  | cons a xs ih =>
      cases xs with
      | nil => simp [adjacencySum, border, List.getLast?_cons, List.head?_cons, Int.add_comm]
      | cons b xs =>
          simp only [List.cons_append, adjacencySum, List.head?_cons, List.getLast?_cons_cons,
            List.getLast?_cons, Option.getD_some] at *
          rw [ih]
          omega

theorem adjacencySum_reverse {α : Type} (f : α → α → Int)
    (hs : ∀ a b, f a b = f b a) (xs : List α) :
    adjacencySum f xs.reverse = adjacencySum f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.reverse_cons, adjacencySum_append, ih, List.getLast?_reverse]
      cases xs with
      | nil => simp [adjacencySum, border]
      | cons b xs =>
          simp only [adjacencySum, List.head?_cons, List.head?_nil, border, Int.add_zero]
          rw [hs b a]
          omega

/-- An actual nontrivial flip deletes the pivot-to-suffix edge and adds the old-head-to-suffix
edge. This identity holds for any symmetric weight, including indicator multiplicities. -/
theorem oneCut {α : Type} (f : α → α → Int) (hs : ∀ a b, f a b = f b a)
    (pre suffix : List α) (h x y : α)
    (head : pre.head? = some h)
    (pivot : pre.getLast? = some x)
    (tail : suffix.head? = some y) :
    adjacencySum f (pre.reverse ++ suffix) - adjacencySum f (pre ++ suffix) =
      f h y - f x y := by
  rw [adjacencySum_append, adjacencySum_append, List.getLast?_reverse, adjacencySum_reverse f hs,
    head, pivot, tail]
  simp only [border]
  omega

end Pancake
