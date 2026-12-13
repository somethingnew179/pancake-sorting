import Assembly

namespace Pancake

/-- All receipts can be tallied without choosing an order in which the markers occurred. -/
theorem sumLocalLower (slots : List (Nat × Nat)) (base : Nat)
    (bounds : ∀ s ∈ slots, base + s.1 ≤ s.2) :
    base * slots.length + (slots.map Prod.fst).sum ≤ (slots.map Prod.snd).sum := by
  induction slots with
  | nil => simp
  | cons s slots ih =>
      have h := bounds s (by simp)
      have ht := ih (fun z hz => bounds z (by simp [hz]))
      simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
      omega

/-- Even raw fees convert a failed low-cost search into one more normalized unit.
This can be used uniformly for the three strong-certificate budgets. -/
theorem normalizedOfCertificate (marks raw normalized : Nat)
    (even : raw = 2 * normalized) (fail : ¬ raw ≤ 2 * marks) :
    marks + 1 ≤ normalized := by omega

/-- Counting the retained interior strong blocks and their paid visits. Only the single
marker assigned to the final strong block may fall outside the tally. -/
theorem strongTally (m visits : Nat) (slots : List (Nat × Nat))
    (size : slots.length + 2 = m)
    (marked : visits ≤ (slots.map Prod.fst).sum + 1)
    (bounds : ∀ s ∈ slots, 1 + s.1 ≤ s.2) :
    m + visits ≤ 3 + (slots.map Prod.snd).sum := by
  have hh := sumLocalLower slots 1 bounds
  simp only [Nat.one_mul] at hh
  omega

theorem lossOrFee (slots : List (Nat × Nat))
    (bounds : ∀ s ∈ slots, 1 ≤ s.1 + s.2) :
    slots.length ≤ (slots.map Prod.fst).sum + (slots.map Prod.snd).sum := by
  induction slots with
  | nil => simp
  | cons s slots ih =>
      have hs := bounds s (by simp)
      have ht := ih (fun z hz => bounds z (by simp [hz]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Encode a selected or damaged region by a loss bit. An unaffected region requires at
least one unit of normalized fee. This is purely a tally, not a physical erasure claim. -/
theorem weakTally (m w detached : Nat) (slots : List (Nat × Nat))
    (size : slots.length + 2 = m)
    (loss : (slots.map Prod.fst).sum ≤ w + detached)
    (bounds : ∀ s ∈ slots, 1 ≤ s.1 + s.2) :
    m ≤ 2 + w + detached + (slots.map Prod.snd).sum := by
  have hb := lossOrFee slots bounds
  omega

end Pancake
