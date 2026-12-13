import Strong

/-! Completeness of the library-free permutation/orientation enumeration used
by the strong atlas, assuming the physical path admits a packet decomposition. -/
namespace Pancake.Strong

private theorem insert_complete {α : Type} (x : α) (a b : List α) :
    a ++ x :: b ∈ insertEverywhere x (a ++ b) := by
  induction a with
  | nil => cases b <;> simp [insertEverywhere]
  | cons h t ih =>
    simp only [List.cons_append, insertEverywhere, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem permutations_complete {α : Type} (a b : List α) (h : a.Perm b) :
    b ∈ permutations a := by
  induction a generalizing b with
  | nil =>
    rw [← h.nil_eq]
    simp [permutations]
  | cons x a ih =>
    have hx : x ∈ b := h.mem_iff.mp List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
    have hh : a.Perm (l ++ r) := (h.trans List.perm_middle).cons_inv
    exact List.mem_flatMap.mpr ⟨l ++ r, ih _ hh, insert_complete x l r⟩

/-- Concatenations with each packet retained or reversed. -/
inductive Orientation : List (List Label) → List Label → Prop
  | nil : Orientation [] []
  | cons {p ps r} : Orientation ps r → Orientation (p :: ps) (p ++ r)
  | reverse {p ps r} : Orientation ps r → Orientation (p :: ps) (p.reverse ++ r)

theorem oriented_complete {p r} (h : Orientation p r) : r ∈ oriented p := by
  induction h with
  | nil => simp [oriented]
  | cons hp ih =>
    exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩
  | reverse hp ih =>
    exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩

theorem packet_orders_complete {p p' : List (List Label)} {a : List Label}
    (hp : p.Perm p') (ho : Orientation p' a) :
    a ∈ (permutations p).flatMap oriented := by
  exact List.mem_flatMap.mpr ⟨p', permutations_complete _ _ hp, oriented_complete ho⟩

end Pancake.Strong
