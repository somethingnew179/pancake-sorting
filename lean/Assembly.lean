import Baseline

namespace Pancake

/-- Numerical outputs of the mathematical weak-erasure and strong-block lifting arguments.
A proof of their existence for every actual trace is deliberately not assumed in the project. -/
structure ErasureBudget (m F : Nat) where
  reducedLength : Nat
  erasedWeak : Nat
  detached : Nat
  visits : Nat
  reducedGaps : Nat
  weakFee : Nat
  strongFee : Nat
  initialReduced : reducedGaps + 5 * erasedWeak = 13 * m
  deleted : reducedLength + 5 * erasedWeak + detached ≤ F
  gapLower : reducedGaps ≤ reducedLength
  bothRegions : weakFee + strongFee ≤ 2 * (reducedLength - reducedGaps)
  weakLower : m ≤ weakFee + 2 + erasedWeak + detached
  strongLower : m + visits ≤ strongFee + 3
  visitsLower : erasedWeak ≤ visits + detached

theorem ErasureBudget.cost {m F : Nat} (b : ErasureBudget m F) : 14 * m ≤ F + 2 :=
  markerAccounting m F b.reducedLength b.erasedWeak b.detached b.visits b.reducedGaps
    b.weakFee b.strongFee b.initialReduced b.deleted b.gapLower b.bothRegions
    b.weakLower b.strongLower b.visitsLower

/-- Padded 14/13 witness on exactly n ranks, including the finite-n remainder. -/
def paddedWitness (n : Nat) : List Nat :=
  witness (n/13) ++ (List.range (n-13*(n/13))).map (13*(n/13)+·)

theorem paddedWitness_perm (n : Nat) : (paddedWitness n).Perm (List.range n) := by
  unfold paddedWitness
  have h : 13*(n/13) ≤ n := by omega
  have hr : 13*(n/13) + (n-13*(n/13)) = n := by omega
  have hh : List.range n =
      List.range (13*(n/13)) ++ (List.range (n-13*(n/13))).map (13*(n/13)+·) := by
    conv => lhs; rw [← hr, List.range_add]
  rw [hh]
  exact (witness_perm (n/13)).append_right _

/-- Final assembly and padding. The remaining major obligation is to lift finite atlas
certificates to actual trace erasure and establish the fields of ErasureBudget. -/
theorem paddedWitness_cost_of_lift
    (lift : ∀ m, 3 ≤ m → ∀ ks,
      applyFlips (witness m) ks = List.range (13*m) →
      Nonempty (ErasureBudget m ks.length))
    (n : Nat) (hn : 39 ≤ n) {ops : List Nat}
    (hs : applyFlips (paddedWitness n) ops = List.range n) :
    14*(n/13)-2 ≤ ops.length := by
  have h13 : 13*(n/13) ≤ n := by omega
  have hm : 3 ≤ n/13 := by omega
  have hmem : ∀ a ∈ witness (n/13), a < 13*(n/13) :=
    fun a ha => List.mem_range.mp ((witness_perm (n/13)).mem_iff.mp ha)
  have hh (qs : List Nat) (hqs : applyFlips (witness (n/13)) qs = List.range (13*(n/13))) :
      14*(n/13)-2 ≤ qs.length := by
    obtain ⟨b⟩ := lift (n/13) hm qs hqs
    have hc := b.cost
    omega
  exact padding_bound h13 hmem hh ops hs

end Pancake
