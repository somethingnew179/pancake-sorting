import PancakeLowerBound

open Pancake

/-- Release check against the advertised theorem type, imported as a client. -/
theorem released :
    ∀ n : Nat, 39 ≤ n → ∃ p : List Nat, p.Perm (List.range n) ∧
      ∀ ops : List Nat, applyFlips p ops = List.range n → 14 * (n / 13) - 2 ≤ ops.length :=
  pancake_diameter_lower_14_13

#print axioms released
