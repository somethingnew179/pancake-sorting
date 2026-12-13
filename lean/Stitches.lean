import ReducedHistory

namespace Pancake

theorem rankMap_skip {a b x : Nat} (pre tail : List Bool)
    (hx : a+13*pre.length ≤ x) :
    rankMap a b (pre ++ tail) x =
      rankMap (a+13*pre.length) (b+reducedSize pre) tail x := by
  induction pre generalizing a b with
  | nil => simp [reducedSize]
  | cons e pre ih =>
      have h : a+13 ≤ x := by simp at hx; omega
      rw [List.cons_append, rankMap_tail h, ih]
      · simp only [List.length_cons, reducedSize, Nat.mul_succ, Nat.add_assoc]
        rw [Nat.add_comm 13 (13*pre.length)]
      · simp at hx
        omega

theorem rankMap_here_start (a b : Nat) (fs : List Bool) :
    rankMap a b fs a = some b := by
  cases fs with
  | nil => simp [rankMap]
  | cons e fs =>
      have hh : 0 < keptSize e := by cases e <;> decide
      simpa [hh] using (rankMap_front (a:=a) (b:=b) (i:=0) (e:=e) (fs:=fs) (by decide))

/-- The two guard ranks survive and become consecutive after their intervening weak
interval is deleted. This holds whatever other whole weak blocks are deleted. -/
theorem stitch_ranks (pre tail : List Bool) :
    let fs := pre ++ true :: tail
    let a := 13*pre.length
    let b := reducedSize pre
    rankMap 0 0 fs (a+8) = some (b+8) ∧
    rankMap 0 0 fs (a+13) = some (b+9) ∧
    (∀ i, 9 ≤ i → i ≤ 12 → rankMap 0 0 fs (a+i) = none) := by
  dsimp only
  constructor
  · rw [rankMap_skip pre (true::tail) (by omega)]
    simpa [keptSize] using (rankMap_front (a:=13*pre.length) (b:=reducedSize pre)
      (i:=8) (e:=true) (fs:=tail) (by decide))
  constructor
  · rw [rankMap_skip pre (true::tail) (by omega)]
    simp only [Nat.zero_add]
    rw [rankMap_tail (by omega), rankMap_here_start]
    rfl
  · intro i hlo hhi
    rw [rankMap_skip pre (true::tail) (by omega)]
    simp only [Nat.zero_add]
    rw [rankMap_front (a:=13*pre.length) (b:=reducedSize pre) (i:=i)
      (e:=true) (fs:=tail) (by omega)]
    have h : ¬ i < keptSize true := by simp [keptSize]; omega
    simp [h]

theorem filterMap_all_none {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ a ∈ xs, f a = none) : xs.filterMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.filterMap_cons_none (h x (by simp))]
      exact ih (fun a ha => h a (by simp [ha]))

/-- Any oriented top-five weak-and-guard entry that already has the opposite guard below
the weak body projects to a signed stitch-head visit. This works with arbitrary exterior
suffix and with other weak deletions performed at the same time. -/
theorem stitch_positive_head (pre tail : List Bool) (out body : List Nat)
    (hbody : ∀ x ∈ body, 13*pre.length+9 ≤ x ∧ x ≤ 13*pre.length+12) :
    let f := rankMap 0 0 (pre ++ true::tail)
    ((13*pre.length+8) :: (body ++ (13*pre.length+13)::out)).filterMap f =
      (reducedSize pre+8) :: (reducedSize pre+9) :: out.filterMap f := by
  dsimp only
  obtain ⟨hl,hr,hW⟩ := stitch_ranks pre tail
  have he : body.filterMap (rankMap 0 0 (pre ++ true::tail)) = [] := by
    apply filterMap_all_none
    intro x hx
    obtain ⟨h1,h2⟩ := hbody x hx
    have hh : x = 13*pre.length + (x-13*pre.length) := by omega
    rw [hh]
    exact hW _ (by omega) (by omega)
  rw [List.filterMap_cons_some hl, List.filterMap_append, he, List.nil_append,
    List.filterMap_cons_some hr]

theorem stitch_negative_head (pre tail : List Bool) (out body : List Nat)
    (hbody : ∀ x ∈ body, 13*pre.length+9 ≤ x ∧ x ≤ 13*pre.length+12) :
    let f := rankMap 0 0 (pre ++ true::tail)
    ((13*pre.length+13) :: (body ++ (13*pre.length+8)::out)).filterMap f =
      (reducedSize pre+9) :: (reducedSize pre+8) :: out.filterMap f := by
  dsimp only
  obtain ⟨hl,hr,hW⟩ := stitch_ranks pre tail
  have he : body.filterMap (rankMap 0 0 (pre ++ true::tail)) = [] := by
    apply filterMap_all_none
    intro x hx
    obtain ⟨h1,h2⟩ := hbody x hx
    have hh : x = 13*pre.length + (x-13*pre.length) := by omega
    rw [hh]
    exact hW _ (by omega) (by omega)
  rw [List.filterMap_cons_some hr, List.filterMap_append, he, List.nil_append,
    List.filterMap_cons_some hl]

end Pancake
