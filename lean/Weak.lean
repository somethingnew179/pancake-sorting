import Std

/-! Finite certificate used by the unpaid weak-block (2413) argument.
Labels 0,5 are guards, 1..4 belong to the weak block, 6 is an exterior run,
and 7 is the fixed bottom. The theorem below concerns this projected graph. -/
namespace Pancake.Weak

structure State where
  stack : List Nat
  active : Option (Nat × Bool) -- true is a detached excursion
  left : Nat
  right : Nat
  bad : Bool
  deriving DecidableEq, Repr

instance : BEq State where beq a b := decide (a = b)

instance : LawfulBEq State where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def w (x : Nat) : Bool := 1 ≤ x && x ≤ 4

def edge (x y : Nat) : Nat × Nat := (min x y, max x y)
def sourceEdges : List (Nat × Nat) := [(0,2),(2,4),(1,4),(1,3),(3,5)]
def targetEdges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,5)]

def canonAux (prevRun : Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if x == 6 then
      if prevRun then canonAux true xs else x :: canonAux true xs
    else x :: canonAux false xs

def canon := canonAux false
def getToken (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 8

def flips (p : List Nat) : List (Nat × Nat × List Nat) :=
  let boundaries := (List.range (p.length - 1)).map fun j =>
    (getToken p j, getToken p (j+1), canon ((p.take (j+1)).reverse ++ p.drop (j+1)))
  let insideRuns := (List.range (p.length - 1)).filterMap fun j =>
    if getToken p j == 6 then some (6, 6, canon ((p.take (j+1)).reverse ++ p.drop j))
    else none
  boundaries ++ insideRuns

def hasExactly (got want : List Nat) : Bool :=
  want.all (fun x => got.contains x) && got.all (fun x => want.contains x)

def outsidePacket (p : List Nat) : Bool :=
  (List.range p.length).any fun i =>
    i > 0 && w (getToken p i) && hasExactly ((p.drop i).take 4) [1,2,3,4] &&
      hasExactly [getToken p (i-1), getToken p (i+4)] [0,5]

def guard (e : Nat × Nat) : Nat :=
  if e.1 == 0 || e.2 == 0 then 0 else if e.1 == 5 || e.2 == 5 then 5 else 8

def updateMetadata (s : State) (move : Nat × Nat × List Nat) : Option (Nat × Bool) × Nat × Nat × Bool := Id.run do
  let (x,y,b) := move
  let h := getToken s.stack 0
  let prev := edge x y
  let next := edge h y
  let mut a := s.active
  let mut l := s.left
  let mut r := s.right
  let mut bad := s.bad
  if !w h && w x then
    let gate := if !w y then (guard prev, true) else (guard next, false)
    bad := bad || a.isSome || gate.1 == 8
    a := some gate
  else if w h && !w x then
    let gate := if w y then (guard prev, true) else (guard next, false)
    bad := bad || gate.1 == 8 || a != some (gate.1, !gate.2)
    if gate.1 == 0 then l := l + 1 else r := r + 1
    bad := bad || l > 1 || r > 1
    a := none
  if !w (getToken b 0) then
    bad := bad || !outsidePacket b
  else
    match a with
    | none => bad := true
    | some (g, detached) =>
      if detached then
        bad := bad || !hasExactly (b.take 4) [1,2,3,4]
      else
        bad := bad || !hasExactly (b.take 5) [1,2,3,4,g]
  return (a, if bad then min l 2 else l, if bad then min r 2 else r, bad)


def step (s : State) (move : Nat × Nat × List Nat) : Option State := Id.run do
  let (x,y,b) := move
  let h := getToken s.stack 0
  let prev := edge x y
  let next := edge h y
  if (w x || w y) && !(sourceEdges.contains prev && !targetEdges.contains prev) then
    return none
  if (w h || w y) && !(targetEdges.contains next && !sourceEdges.contains next) then
    return none
  let q := updateMetadata s move
  return some ⟨b, q.1, q.2.1, q.2.2.1, q.2.2.2⟩

def next (s : State) : List State := (flips s.stack).filterMap (step s)
def start : State := ⟨[6,0,2,4,1,3,5,6,7], none, 0, 0, false⟩
def goal : List Nat := [6,0,1,2,3,4,5,6,7]
def good (s : State) : Bool :=
  s.active.isNone && !s.bad &&
    ((s.left == 1 && s.right == 0) ||
     (s.left == 0 && s.right == 1) ||
     (s.left == 1 && s.right == 1))

inductive Reach : State → Prop
  | init : Reach start
  | step {a b : State} : Reach a → b ∈ next a → Reach b

/-- The bad-history flag can never be cleared. -/
theorem metadata_bad (s : State) (move : Nat × Nat × List Nat) (hs : s.bad = true) :
    (updateMetadata s move).2.2.2 = true := by
  rcases move with ⟨x,y,b⟩
  unfold updateMetadata
  cases h0 : w (getToken s.stack 0) <;> cases h1 : w x <;>
    cases h2 : w (getToken b 0) <;> cases h3 : s.active <;>
    simp [hs,h0,h1,h2,h3] <;> repeat first | rfl | split

theorem step_bad {s t : State} (h : t ∈ next s) (hs : s.bad = true) : t.bad = true := by
  obtain ⟨m, _, hm⟩ := List.mem_filterMap.mp h
  rcases m with ⟨x,y,b⟩
  have hh := metadata_bad s (x,y,b) hs
  unfold step at hm
  dsimp only at hm
  split at hm
  · contradiction
  · split at hm
    · contradiction
    · cases hm
      exact hh

end Pancake.Weak

namespace Pancake.Weak

private def atlas : List State := [
  ⟨[0, 1, 2, 3, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[0, 1, 2, 3, 4, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[0, 1, 2, 3, 4, 5, 6, 7], none, 1, 1, false⟩,
  ⟨[0, 1, 2, 4, 3, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[0, 1, 3, 2, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[0, 1, 3, 2, 4, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[0, 1, 4, 2, 3, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[0, 2, 1, 3, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[0, 2, 3, 1, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[0, 2, 4, 1, 3, 5, 6, 7], none, 0, 0, false⟩,
  ⟨[1, 0, 2, 3, 4, 5, 6, 7], (some (0, false)), 0, 0, false⟩,
  ⟨[1, 0, 2, 3, 4, 5, 6, 7], (some (0, false)), 0, 1, false⟩,
  ⟨[1, 0, 2, 4, 3, 5, 6, 7], (some (0, false)), 0, 0, false⟩,
  ⟨[1, 2, 3, 4, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 2, 3, 4, 5, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[1, 2, 3, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 2, 3, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[1, 2, 3, 4, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 2, 3, 4, 5, 6, 0, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[1, 2, 4, 3, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 2, 4, 3, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 2, 4, 3, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 3, 4, 2, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[1, 3, 4, 2, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[1, 3, 4, 2, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[1, 3, 5, 4, 2, 0, 6, 7], (some (5, false)), 0, 0, false⟩,
  ⟨[1, 4, 2, 3, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 4, 2, 3, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 4, 2, 3, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[1, 4, 3, 2, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[1, 4, 3, 2, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[1, 4, 3, 2, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 0, 1, 3, 4, 5, 6, 7], (some (0, false)), 0, 0, false⟩,
  ⟨[2, 1, 3, 4, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 1, 3, 4, 5, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 1, 3, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 1, 3, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 1, 3, 4, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 1, 3, 4, 5, 6, 0, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 3, 1, 4, 5, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 3, 1, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 3, 1, 4, 5, 6, 0, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[2, 3, 4, 1, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 3, 4, 1, 0, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[2, 3, 4, 1, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 3, 4, 1, 0, 6, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[2, 3, 4, 1, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 3, 4, 1, 0, 6, 5, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[2, 3, 5, 4, 1, 0, 6, 7], (some (5, false)), 1, 0, false⟩,
  ⟨[2, 4, 1, 3, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 4, 1, 3, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 4, 1, 3, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[2, 4, 3, 1, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 4, 3, 1, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 4, 3, 1, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[2, 4, 5, 3, 1, 0, 6, 7], (some (5, false)), 0, 0, false⟩,
  ⟨[3, 1, 0, 2, 4, 5, 6, 7], (some (0, false)), 0, 0, false⟩,
  ⟨[3, 1, 2, 4, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 1, 2, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 1, 2, 4, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 1, 4, 2, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 1, 4, 2, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 1, 4, 2, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 2, 0, 1, 4, 5, 6, 7], (some (0, false)), 0, 1, false⟩,
  ⟨[3, 2, 1, 4, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 2, 1, 4, 5, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[3, 2, 1, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 2, 1, 4, 5, 6, 0, 6, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[3, 2, 1, 4, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[3, 2, 1, 4, 5, 6, 0, 7], (some (0, true)), 0, 1, false⟩,
  ⟨[3, 2, 4, 1, 0, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 2, 4, 1, 0, 6, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 2, 4, 1, 0, 6, 5, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 6, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[3, 4, 2, 1, 0, 6, 5, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[3, 5, 4, 2, 1, 0, 6, 7], (some (5, false)), 0, 0, false⟩,
  ⟨[4, 1, 2, 3, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 1, 2, 3, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 1, 2, 3, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 1, 3, 2, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 1, 3, 2, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 1, 3, 2, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 2, 0, 1, 3, 5, 6, 7], (some (0, false)), 0, 0, false⟩,
  ⟨[4, 2, 1, 3, 5, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 2, 1, 3, 5, 6, 0, 6, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 2, 1, 3, 5, 6, 0, 7], (some (0, true)), 0, 0, false⟩,
  ⟨[4, 3, 1, 2, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 1, 2, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 1, 2, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 6, 5, 6, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 6, 5, 6, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 6, 5, 7], (some (5, true)), 0, 0, false⟩,
  ⟨[4, 3, 2, 1, 0, 6, 5, 7], (some (5, true)), 1, 0, false⟩,
  ⟨[4, 5, 3, 1, 2, 0, 6, 7], (some (5, false)), 0, 0, false⟩,
  ⟨[4, 5, 3, 2, 1, 0, 6, 7], (some (5, false)), 0, 0, false⟩,
  ⟨[4, 5, 3, 2, 1, 0, 6, 7], (some (5, false)), 1, 0, false⟩,
  ⟨[5, 3, 1, 4, 2, 0, 6, 7], none, 0, 0, false⟩,
  ⟨[5, 3, 2, 4, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[5, 3, 4, 2, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[5, 4, 1, 3, 2, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[5, 4, 2, 3, 1, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[5, 4, 2, 3, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[5, 4, 3, 1, 2, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[5, 4, 3, 2, 1, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[5, 4, 3, 2, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[5, 4, 3, 2, 1, 0, 6, 7], none, 1, 1, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 6, 7], none, 1, 1, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 2, 3, 4, 5, 7], none, 1, 1, false⟩,
  ⟨[6, 0, 1, 2, 4, 3, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 2, 4, 3, 5, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 3, 2, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 1, 3, 2, 4, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 3, 2, 4, 5, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 1, 3, 2, 4, 5, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 4, 2, 3, 5, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 1, 4, 2, 3, 5, 7], none, 1, 0, false⟩,
  ⟨[6, 0, 2, 1, 3, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 2, 1, 3, 4, 5, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 2, 3, 1, 4, 5, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 2, 3, 1, 4, 5, 7], none, 0, 1, false⟩,
  ⟨[6, 0, 2, 4, 1, 3, 5, 6, 7], none, 0, 0, false⟩,
  ⟨[6, 0, 2, 4, 1, 3, 5, 7], none, 0, 0, false⟩,
  ⟨[6, 5, 3, 1, 4, 2, 0, 6, 7], none, 0, 0, false⟩,
  ⟨[6, 5, 3, 1, 4, 2, 0, 7], none, 0, 0, false⟩,
  ⟨[6, 5, 3, 2, 4, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 3, 2, 4, 1, 0, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 3, 4, 2, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 3, 4, 2, 1, 0, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 4, 1, 3, 2, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 1, 3, 2, 0, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 2, 3, 1, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 2, 3, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 4, 2, 3, 1, 0, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 2, 3, 1, 0, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 4, 3, 1, 2, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 3, 1, 2, 0, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 6, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 6, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 6, 7], none, 1, 1, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 7], none, 0, 1, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 7], none, 1, 0, false⟩,
  ⟨[6, 5, 4, 3, 2, 1, 0, 7], none, 1, 1, false⟩
]

set_option maxHeartbeats 0 in
private theorem atlas_checks :
    (atlas.contains start &&
    atlas.all (fun a =>
      ((a.stack != goal) || good a) &&
      (next a).all atlas.contains)) = true := by native_decide

private theorem atlas_initial : start ∈ atlas := by
  have h := (Bool.and_eq_true_iff.mp atlas_checks).1
  simpa only [List.contains_iff_mem] using h

private theorem atlas_row {a : State} (h : a ∈ atlas) :
    (((a.stack != goal) || good a) && (next a).all atlas.contains) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp atlas_checks).2 _ h

private theorem atlas_closed {a b : State} (ha : a ∈ atlas) (hb : b ∈ next a) :
    b ∈ atlas := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (atlas_row ha)).2 _ hb
  simpa only [List.contains_iff_mem] using h

private theorem reaches_atlas {a : State} (h : Reach a) : a ∈ atlas := by
  induction h with
  | init => exact atlas_initial
  | step _ hs ih => exact atlas_closed ih hs

/-- Every accepting path in the projected graph has a good completed signature. -/
theorem accepting_is_good {a : State} (h : Reach a) (hs : a.stack = goal) :
    good a = true := by
  have h' := (Bool.and_eq_true_iff.mp (atlas_row (reaches_atlas h))).1
  simpa [hs] using h'

/-- Start-to-finish walks are unbounded; this is the reflexive transitive closure. -/
inductive Walk : State → State → Prop
  | refl (a : State) : Walk a a
  | step {a b c : State} : b ∈ next a → Walk b c → Walk a c

theorem walk_preserves_bad {a b : State} (h : Walk a b) (ha : a.bad = true) :
    b.bad = true := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (step_bad hs ha)

theorem walk_reach {a b : State} (h : Walk a b) (ha : Reach a) :
    Reach b := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (Reach.step ha hs)

/-- Since the flag is sticky, every prefix that extends to a sorted walk has
already met every local rule in the certificate. -/
theorem accepting_prefix_no_bad {a b : State} (ha : Reach a) (hw : Walk a b)
    (hb : b.stack = goal) : a.bad = false := by
  have hg := accepting_is_good (walk_reach hw ha) hb
  have hbad : b.bad = false := by
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).2
    simpa using this
  cases h : a.bad
  · rfl
  · have h' := walk_preserves_bad hw h
    rw [hbad] at h'
    contradiction

def detachEntry (h x y : Nat) : Bool := !w h && w x && !w y
def detachExit (h x y : Nat) : Bool := w h && !w x && !w y
def detached (s : State) : Nat := if s.active.any Prod.snd then 1 else 0
def bit (b : Bool) : Nat := if b then 1 else 0

def balanced (s : State) (move : Nat × Nat × List Nat) (t : State) : Bool :=
  let (x,y,_) := move
  let h := getToken s.stack 0
  detached s + bit (detachEntry h x y) == detached t + bit (detachExit h x y)

private def balanceRow (s : State) : Bool := (flips s.stack).all fun m =>
  match step s m with
  | none => true
  | some t => t.bad || balanced s m t

set_option maxHeartbeats 0 in
private theorem atlasBalance : atlas.all balanceRow = true := by native_decide

theorem step_detached_balance {s t : State} {m : Nat × Nat × List Nat}
    (hs : Reach s) (hm : m ∈ flips s.stack) (ht : step s m = some t)
    (hbad : t.bad = false) :
    detached s + bit (detachEntry (getToken s.stack 0) m.1 m.2.1) =
    detached t + bit (detachExit (getToken s.stack 0) m.1 m.2.1) := by
  have hrow := List.all_eq_true.mp atlasBalance _ (reaches_atlas hs)
  have hc := List.all_eq_true.mp hrow _ hm
  rw [ht] at hc
  change (t.bad || balanced s m t) = true at hc
  rw [hbad] at hc
  change balanced s m t = true at hc
  rcases m with ⟨x,y,b⟩
  exact beq_iff_eq.mp hc

/-- Re-use the checked closure for separate finite invariants. -/
def checkInvariant (p : State → Bool) : Bool := atlas.all p

theorem reach_invariant {p : State → Bool} (h : checkInvariant p = true)
    {s : State} (hs : Reach s) : p s = true :=
  List.all_eq_true.mp h _ (reaches_atlas hs)

end Pancake.Weak

#print axioms Pancake.Weak.accepting_is_good
