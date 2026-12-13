import Adjacency

namespace Pancake

def gapWeight (a b : Nat) : Int :=
  if a + 1 = b ∨ b + 1 = a then 0 else 1

theorem gapWeight_symm (a b : Nat) : gapWeight a b = gapWeight b a := by
  simp only [gapWeight, or_comm]

theorem gapWeight_shift (k a b : Nat) : gapWeight (k+a) (k+b) = gapWeight a b := by
  unfold gapWeight
  have h : (k + a + 1 = k + b ∨ k + b + 1 = k + a) ↔ (a+1=b ∨ b+1=a) := by
    omega
  simp only [h]

theorem adjacencySum_gap_map (k : Nat) (xs : List Nat) :
    adjacencySum gapWeight (xs.map (k+·)) = adjacencySum gapWeight xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        change gapWeight (k+a) (k+b) + adjacencySum gapWeight ((b :: xs).map (k+·)) =
          gapWeight a b + adjacencySum gapWeight (b :: xs)
        rw [gapWeight_shift, ih]

theorem gap_period : adjacencySum gapWeight period = 12 := by decide

theorem witness_last (m : Nat) : (witness (m+1)).getLast? = some (13*m+11) := by
  change (witness m ++ period.map (13 * m + ·)).getLast? = some (13*m+11)
  rw [List.getLast?_append]
  rfl

theorem gap_witness_interior (m : Nat) :
    adjacencySum gapWeight (witness (m+1)) + 1 = 13*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
      change adjacencySum gapWeight (witness (m+1) ++ period.map (13 * (m+1) + ·)) + 1 =
        13*(m+1+1)
      rw [adjacencySum_append, adjacencySum_gap_map, gap_period, witness_last]
      change adjacencySum gapWeight (witness (m+1)) + 12 +
        gapWeight (13*m+11) (13*(m+1)+0) + 1 = 13*(m+1+1)
      have hg : gapWeight (13*m+11) (13*(m+1)+0) = 1 := by
        unfold gapWeight
        split <;> omega
      rw [hg]
      omega

/-- All 13m edges, including the last edge to the fixed sentinel, are initially gaps. -/
theorem witness_gaps (m : Nat) :
    adjacencySum gapWeight (witness m ++ [13*m]) = 13*m := by
  cases m with
  | zero => decide
  | succ m =>
      rw [adjacencySum_append, witness_last]
      change adjacencySum gapWeight (witness (m+1)) + 0 +
        gapWeight (13*m+11) (13*(m+1)) = 13*(m+1)
      have hg : gapWeight (13*m+11) (13*(m+1)) = 1 := by
        unfold gapWeight
        split <;> omega
      rw [hg]
      have h := gap_witness_interior m
      omega

end Pancake

namespace Pancake

theorem gapWeight_of_target (a : Nat) : gapWeight a (a+1) = 0 := by
  simp [gapWeight]

theorem sorted_gaps_zero (m : Nat) :
    adjacencySum gapWeight (List.range m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, adjacencySum_append, ih]
      cases m with
      | zero => decide
      | succ m =>
          have hlast : (List.range (m+1)).getLast? = some m := by
            rw [List.range_succ, List.getLast?_append]
            rfl
          rw [hlast]
          change (0 : Int) + 0 + gapWeight m (m+1) = 0
          simp [gapWeight_of_target]

end Pancake
