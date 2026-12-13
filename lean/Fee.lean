import Adjacency

namespace Pancake

structure Cut (α : Type) where
  oldHead : α
  pivot : α
  below : α

/-- Prefix-reversal histories with a fixed suffix sentinel, recording the three edge endpoints. -/
inductive CutTrace {α : Type} : List α → List α → List (Cut α) → Prop
  | nil (xs : List α) : CutTrace xs xs []
  | cons {pre suf zs : List α} {k : Cut α} {ks : List (Cut α)}
      (h : pre.head? = some k.oldHead) (x : pre.getLast? = some k.pivot)
      (y : suf.head? = some k.below)
      (tail : CutTrace (pre.reverse ++ suf) zs ks) :
      CutTrace (pre ++ suf) zs (k :: ks)

def delWeight {α : Type} (f : α → α → Int) (ks : List (Cut α)) : Int :=
  (ks.map (fun k => f k.pivot k.below)).sum
def addWeight {α : Type} (f : α → α → Int) (ks : List (Cut α)) : Int :=
  (ks.map (fun k => f k.oldHead k.below)).sum

theorem cutTrace_telescope {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) (f : α → α → Int) (hs : ∀ a b, f a b = f b a) :
    addWeight f ks - delWeight f ks = adjacencySum f zs - adjacencySum f xs := by
  induction tr with
  | nil => simp [addWeight, delWeight]
  | @cons pre suf zs k ks h x y tail ih =>
      have hcut := oneCut f hs pre suf k.oldHead k.pivot k.below h x y
      simp only [addWeight, delWeight, List.map_cons, List.sum_cons] at ⊢
      change f k.oldHead k.below + addWeight f ks - (f k.pivot k.below + delWeight f ks)
        = adjacencySum f zs - adjacencySum f (pre ++ suf)
      omega

def endpointWeight {α : Type} [DecidableEq α] (v a b : α) : Int :=
  (if v = a then 1 else 0) + (if v = b then 1 else 0)

def weightedMembership {α : Type} (m : α → α → Bool) (f : α → α → Int)
    (a b : α) : Int := if m a b then f a b else 0

def rawTotal {α : Type} (f : α → α → Int) (init target : α → α → Bool)
    (ks : List (Cut α)) : Int :=
  delWeight f ks + addWeight f ks -
    delWeight (weightedMembership init f) ks + delWeight (weightedMembership target f) ks -
    addWeight (weightedMembership target f) ks + addWeight (weightedMembership init f) ks

theorem weightedMembership_symm {α : Type} {m : α → α → Bool} {f : α → α → Int}
    (hm : ∀ a b, m a b = m b a) (hf : ∀ a b, f a b = f b a) (a b : α) :
    weightedMembership m f a b = weightedMembership m f b a := by
  simp [weightedMembership, hm a b, hf a b]

/-- Trace fees telescope without assuming the flip sequence is shortest.
The four boundary incidence hypotheses are checked separately for the chosen adjacency
classification. -/
theorem traceRawFee {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) (f : α → α → Int)
    (init target : α → α → Bool)
    (symF : ∀ a b, f a b = f b a)
    (symI : ∀ a b, init a b = init b a)
    (symT : ∀ a b, target a b = target b a)
    (common : Int)
    (initAll : adjacencySum (weightedMembership init f) xs = adjacencySum f xs)
    (targetAll : adjacencySum (weightedMembership target f) zs = adjacencySum f zs)
    (crossI : adjacencySum (weightedMembership init f) zs = common)
    (crossT : adjacencySum (weightedMembership target f) xs = common) :
    rawTotal f init target ks = 2 * (delWeight f ks - adjacencySum f xs + common) := by
  have hD := cutTrace_telescope tr f symF
  have hI := cutTrace_telescope tr (weightedMembership init f)
    (weightedMembership_symm symI symF)
  have hT := cutTrace_telescope tr (weightedMembership target f)
    (weightedMembership_symm symT symF)
  rw [initAll, crossI] at hI
  rw [targetAll, crossT] at hT
  exact endpointFee _ _ _ _ _ _ _ _ _ hD hI hT

theorem traceRawFee_even {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) (f : α → α → Int)
    (init target : α → α → Bool)
    (symF : ∀ a b, f a b = f b a)
    (symI : ∀ a b, init a b = init b a)
    (symT : ∀ a b, target a b = target b a)
    (common : Int)
    (initAll : adjacencySum (weightedMembership init f) xs = adjacencySum f xs)
    (targetAll : adjacencySum (weightedMembership target f) zs = adjacencySum f zs)
    (crossI : adjacencySum (weightedMembership init f) zs = common)
    (crossT : adjacencySum (weightedMembership target f) xs = common) :
    2 ∣ rawTotal f init target ks := by
  exact ⟨_, traceRawFee tr f init target symF symI symT common initAll targetAll crossI crossT⟩

end Pancake
