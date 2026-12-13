import WeakCount

namespace Pancake

/-- A weak region's capsule labels comprise its own ranks and both guards.
For an admissible cut, whenever the changed edge touches the weak region,
the suffix endpoint is necessarily one of those six labels. -/
theorem touched_below_is_local {α : Type} (own zone : α → Bool) (k : Cut α)
    (old : own k.pivot = true ∨ own k.below = true → zone k.below = true)
    (new : own k.oldHead = true ∨ own k.below = true → zone k.below = true)
    (hit : (own k.oldHead || own k.pivot || own k.below) = true) :
    zone k.below = true := by
  rcases Bool.or_eq_true_iff.mp hit with hl | hr
  · rcases Bool.or_eq_true_iff.mp hl with ha | hb
    · exact new (.inl ha)
    · exact old (.inl hb)
  · exact old (.inr hr)

/-- Disjoint guard-and-body zone sets certify that no flip can be erased twice. -/
theorem no_double_weak_cut {α : Type}
    (ownA localA ownB localB : α → Bool) (k : Cut α)
    (oldA : ownA k.pivot = true ∨ ownA k.below = true → localA k.below = true)
    (newA : ownA k.oldHead = true ∨ ownA k.below = true → localA k.below = true)
    (oldB : ownB k.pivot = true ∨ ownB k.below = true → localB k.below = true)
    (newB : ownB k.oldHead = true ∨ ownB k.below = true → localB k.below = true)
    (disjoint : ∀ a, localA a = true → localB a = false) :
    ¬ ((ownA k.oldHead || ownA k.pivot || ownA k.below) = true ∧
       (ownB k.oldHead || ownB k.pivot || ownB k.below) = true) := by
  rintro ⟨hA,hB⟩
  have ha := touched_below_is_local ownA localA k oldA newA hA
  have hb := touched_below_is_local ownB localB k oldB newB hB
  rw [disjoint _ ha] at hb
  contradiction

/-- Zero-based witness labels: strong max of period i is 13i+8;
the first strong label in period i+1 is 13i+13. All six labels form the interval. -/
def weakZone (i n : Nat) : Bool := 13*i+8 ≤ n && n ≤ 13*i+13

theorem weakZone_disjoint {i j : Nat} (h : i ≠ j) (n : Nat) :
    weakZone i n = true → weakZone j n = false := by
  intro hi
  apply Bool.eq_false_iff.mpr
  intro hj
  unfold weakZone at hi hj
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp hj
  simp only [decide_eq_true_eq] at h1 h2 h3 h4
  omega

end Pancake

namespace Pancake.Weak

/-- The suffix endpoint of a valid weak-touching cut carries a guard or
body label, not a wildcard exterior token or the bottom sentinel. -/
theorem local_below (k : Cut Nat) (hv : validCut k) (hm : touchesBlock k = true) :
    k.below ≤ 5 := by
  have hx : ∀ a b, sourceEdges.contains (edge a b) = true → b ≤ 5 := by
    intro a b h
    have H := List.contains_iff_mem.mp h
    simp [sourceEdges, edge] at H
    rcases H with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
  have hy : ∀ a b, targetEdges.contains (edge a b) = true → b ≤ 5 := by
    intro a b h
    have H := List.contains_iff_mem.mp h
    simp [targetEdges, edge] at H
    rcases H with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
  apply of_decide_eq_true
  apply touched_below_is_local w (fun x => decide (x ≤ 5)) k _ _ hm
  · intro h
    have ho := hv.1
    unfold allowedOld at ho
    have hh := Bool.or_eq_true_iff.mpr h
    simp only [hh, Bool.true_and, Bool.not_not] at ho
    exact decide_eq_true (hx _ _ (Bool.and_eq_true_iff.mp ho).1)
  · intro h
    have hn := hv.2
    unfold allowedNew at hn
    have hh := Bool.or_eq_true_iff.mpr h
    simp only [hh, Bool.true_and, Bool.not_not] at hn
    exact decide_eq_true (hy _ _ (Bool.and_eq_true_iff.mp hn).1)

def weakLabel (i bottom x : Nat) : Nat :=
  if x = bottom then 7 else if weakZone i x then x-(13*i+8) else 6

def relabelCut (f : Nat → Nat) (k : Cut Nat) : Cut Nat :=
  ⟨f k.oldHead, f k.pivot, f k.below⟩

theorem weak_label_local {i bottom x : Nat} (h : weakLabel i bottom x ≤ 5) :
    weakZone i x = true := by
  by_cases hh : x = bottom
  · simp [weakLabel, hh] at h
  · by_cases kk : weakZone i x = true
    · exact kk
    · simp [weakLabel, hh, kk] at h

/-- Two distinct unpaid weak regions cannot both touch the same physical move. -/
theorem witness_weak_cuts_disjoint {i j bottom : Nat} (ne : i ≠ j) (k : Cut Nat)
    (hi : validCut (relabelCut (weakLabel i bottom) k))
    (hj : validCut (relabelCut (weakLabel j bottom) k)) :
    ¬ (touchesBlock (relabelCut (weakLabel i bottom) k) = true ∧
       touchesBlock (relabelCut (weakLabel j bottom) k) = true) := by
  rintro ⟨h1,h2⟩
  have ha := weak_label_local (local_below _ hi h1)
  have hb := weak_label_local (local_below _ hj h2)
  rw [weakZone_disjoint ne _ ha] at hb
  contradiction

theorem weak_if_body (i bottom x : Nat) (h : w (weakLabel i bottom x) = true) :
    13*i+9 ≤ x ∧ x ≤ 13*i+12 := by
  by_cases hh : x = bottom
  · simp [weakLabel, hh, w] at h
  · by_cases hz : weakZone i x = true
    · rw [weakLabel, if_neg hh, if_pos hz, w] at h
      have ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
      simp only [decide_eq_true_eq] at hlo hhi
      omega
    · simp [weakLabel, hh,hz,w] at h

/-- No guard label belongs to the weak body of any witness block. -/
theorem guard_outside_every_weak_body (i j bottom : Nat) :
    w (weakLabel j bottom (13*i+8)) = false ∧
    w (weakLabel j bottom (13*i+13)) = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro h
  · have := weak_if_body j bottom (13*i+8) h
    omega
  · have := weak_if_body j bottom (13*i+13) h
    omega

end Pancake.Weak
