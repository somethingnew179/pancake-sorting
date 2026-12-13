import Fee

namespace Pancake

def rawStep {α : Type} (f : α → α → Int) (init target : α → α → Bool)
    (k : Cut α) : Int :=
  f k.pivot k.below * rawDelete (init k.pivot k.below) (target k.pivot k.below) +
  f k.oldHead k.below * rawInsert (init k.oldHead k.below) (target k.oldHead k.below)

theorem rawTotal_cons {α : Type} (f : α → α → Int) (i t : α → α → Bool)
    (k : Cut α) (ks : List (Cut α)) :
    rawTotal f i t (k::ks) = rawStep f i t k + rawTotal f i t ks := by
  unfold rawStep
  cases hI : i k.pivot k.below <;> cases hT : t k.pivot k.below <;>
  cases hI' : i k.oldHead k.below <;> cases hT' : t k.oldHead k.below <;>
    simp [rawTotal, delWeight, addWeight, weightedMembership, rawDelete, rawInsert,
      hI,hT,hI',hT'] <;> omega

theorem rawTotal_asSum {α : Type} (f : α → α → Int) (i t : α → α → Bool)
    (ks : List (Cut α)) :
    rawTotal f i t ks = (ks.map (rawStep f i t)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [rawTotal_cons, ih, List.map_cons, List.sum_cons]

theorem rawStep_nonneg {α : Type} {f : α → α → Int} {i t : α → α → Bool}
    (k : Cut α) (h : ∀ a b, 0 ≤ f a b) :
    0 ≤ rawStep f i t k := by
  unfold rawStep
  apply Int.add_nonneg
  · exact Int.mul_nonneg (h _ _) (rawDelete_nonneg _ _)
  · exact Int.mul_nonneg (h _ _) (rawInsert_nonneg _ _)

theorem rawTotal_nonneg {α : Type} {f : α → α → Int} {i t : α → α → Bool}
    (ks : List (Cut α)) (h : ∀ a b, 0 ≤ f a b) :
    0 ≤ rawTotal f i t ks := by
  induction ks with
  | nil => simp [rawTotal, delWeight, addWeight]
  | cons k ks ih =>
      rw [rawTotal_cons]
      exact Int.add_nonneg (rawStep_nonneg k h) ih

theorem rawTotal_mono {α : Type} (f g : α → α → Int) (i t : α → α → Bool)
    (ks : List (Cut α)) (h : ∀ a b, f a b ≤ g a b) :
    rawTotal f i t ks ≤ rawTotal g i t ks := by
  induction ks with
  | nil => exact Int.le_refl _
  | cons k ks ih =>
      rw [rawTotal_cons, rawTotal_cons]
      apply Int.add_le_add _ ih
      unfold rawStep
      apply Int.add_le_add
      · exact Int.mul_le_mul_of_nonneg_right (h _ _) (rawDelete_nonneg _ _)
      · exact Int.mul_le_mul_of_nonneg_right (h _ _) (rawInsert_nonneg _ _)

theorem rawTotal_add {α : Type} (f g : α → α → Int) (i t : α → α → Bool)
    (ks : List (Cut α)) :
    rawTotal (fun a b => f a b + g a b) i t ks = rawTotal f i t ks + rawTotal g i t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      rw [rawTotal_cons, rawTotal_cons, rawTotal_cons, ih]
      simp only [rawStep, Int.add_mul]
      omega

def addRegions {α : Type} (fs : List (α → α → Int)) (a b : α) : Int :=
  (fs.map (fun f => f a b)).sum

theorem rawTotal_addRegions {α : Type} (fs : List (α → α → Int)) (i t : α → α → Bool)
    (ks : List (Cut α)) :
    rawTotal (addRegions fs) i t ks = (fs.map (fun f => rawTotal f i t ks)).sum := by
  induction fs with
  | nil =>
      induction ks with
      | nil => rfl
      | cons k ks ih =>
          rw [rawTotal_cons, ih]
          simp [rawStep, addRegions]
  | cons f fs ih =>
      change rawTotal (fun a b => f a b + addRegions fs a b) i t ks =
        rawTotal f i t ks + (fs.map (fun f => rawTotal f i t ks)).sum
      rw [rawTotal_add, ih]

/-- Summing local fees of disjoint regions never overcharges the global trace. The hypothesis
is the exact pointwise incidence check, so can also be used for a partial partition. -/
theorem localRawBudget {α : Type} (fs : List (α → α → Int)) (i t : α → α → Bool)
    (ks : List (Cut α))
    (h : ∀ a b, addRegions fs a b ≤ 2) :
    (fs.map (fun f => rawTotal f i t ks)).sum ≤ rawTotal (fun _ _ => 2) i t ks := by
  rw [← rawTotal_addRegions]
  exact rawTotal_mono _ _ _ _ _ h

end Pancake

namespace Pancake

theorem adjacencySum_constant {α : Type} (p : List α) (c : Int) :
    adjacencySum (fun _ _ => c) p = c * ((p.length - 1 : Nat) : Int) := by
  induction p with
  | nil => simp [adjacencySum]
  | cons a xs ih =>
      cases xs with
      | nil => simp [adjacencySum, border]
      | cons b ys =>
          have hl : (a :: b :: ys).length - 1 = ((b :: ys).length - 1) + 1 := by simp
          rw [hl, Int.natCast_succ, Int.mul_add, Int.mul_one]
          change c + adjacencySum (fun _ _ : α => c) (b :: ys) = _
          rw [ih, Int.add_comm]

theorem delWeight_constant {α : Type} (ks : List (Cut α)) (c : Int) :
    delWeight (fun _ _ => c) ks = c * (ks.length : Int) := by
  induction ks with
  | nil => simp [delWeight]
  | cons k ks ih =>
      have h : delWeight (fun _ _ => c) (k::ks) =
          c + delWeight (fun _ _ => c) ks := rfl
      rw [h, List.length_cons, Int.natCast_succ, ih, Int.mul_add, Int.mul_one, Int.add_comm]

/-- Global fee is four times the excess move count once the common-edge count is identified.
Premises name only boundary adjacency incidences; no conditions on the interior history. -/
theorem wholeFee_of_boundaries {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) (init target : α → α → Bool)
    (symI : ∀ a b, init a b = init b a)
    (symT : ∀ a b, target a b = target b a)
    (gap common : Int) (hGap : (xs.length - 1 : Nat) = gap + common)
    (initAll : adjacencySum (weightedMembership init (fun _ _ => 2)) xs = 2 * (gap+common))
    (targetAll : adjacencySum (weightedMembership target (fun _ _ => 2)) zs =
      adjacencySum (fun _ _ => 2) zs)
    (crossI : adjacencySum (weightedMembership init (fun _ _ => 2)) zs = 2*common)
    (crossT : adjacencySum (weightedMembership target (fun _ _ => 2)) xs = 2*common) :
    rawTotal (fun _ _ => 2) init target ks = 4*((ks.length : Int)-gap) := by
  have hs : adjacencySum (fun _ _ => (2 : Int)) xs = 2*(gap+common) := by
    rw [adjacencySum_constant, hGap]
  have hi := initAll.trans hs.symm
  have ht := traceRawFee tr (fun _ _ => 2) init target (fun _ _ => rfl)
    symI symT (2*common) hi targetAll crossI crossT
  rw [hs, delWeight_constant] at ht
  omega

end Pancake

namespace Pancake

/-- Assembly-facing budget bound: fee totals for two disjoint collections of regions,
already represented in normalized units. -/
theorem normalizedRegionBudget {α : Type} (f g : α → α → Int) (i t : α → α → Bool)
    (ks : List (Cut α)) (weak strong gap : Nat)
    (disjoint : ∀ a b, f a b + g a b ≤ 2)
    (feeF : rawTotal f i t ks = 2 * (weak : Int))
    (feeG : rawTotal g i t ks = 2 * (strong : Int))
    (whole : rawTotal (fun _ _ => 2) i t ks = 4*((ks.length : Int)-gap)) :
    weak + strong ≤ 2*(ks.length-gap) := by
  have h := rawTotal_mono (fun a b => f a b + g a b) (fun _ _ => 2) i t ks disjoint
  rw [rawTotal_add, feeF, feeG, whole] at h
  omega

end Pancake
