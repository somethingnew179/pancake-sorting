import Std
/-! Verification of the relaxed strong-block projection. Label 12 encodes
the initial exterior predecessor when the left stitch is absent. -/
namespace Pancake.Strong

abbrev Label := Nat
abbrev Edge := Label × Label
def edge (a b : Label) : Edge := (min a b, max a b)
def sortEdges (a : List Edge) : List Edge := a.mergeSort (fun a b => compare a b != .gt)
def Q : List Label := [1,3,6,2,5,8,4,7,9]
def owned (a : Label) : Bool := 1 ≤ a && a ≤ 9
def ghosts : List Label := [100,101,102,103]
def links (a : List Label) : List Edge := (a.zip a.tail).map (fun (x,y) => edge x y)

structure Config where
  left : Bool
  right : Bool
  need : List Label
  budget : Nat
  deriving Repr, DecidableEq

def initial (c : Config) : List Edge :=
  sortEdges (links ((if c.left then 0 else 12) :: Q ++ [if c.right then 10 else 11]))
def target : List Edge := links (List.range 11)
def canonical (c : Config) : List Edge := initial c ++ target
def locked (c : Config) (e : Edge) : Bool := (initial c).contains e && target.contains e

def labels (E : List Edge) : List Label :=
  (E.flatMap fun (x,y) => [x,y]).eraseDups.mergeSort
def exterior (c : Config) : List Label :=
  (((labels (canonical c)).filter (!owned ·)) ++ ghosts).mergeSort
def neigh (E : List Edge) (x : Label) : List Label :=
  E.filterMap (fun (u,v) => if u == x then some v else if v == x then some u else none)

def toll (p q : Bool) : Nat := if p then (if q then 1 else 0) else (if q then 2 else 1)
def incident (e : Edge) : Nat := (if owned e.1 then 1 else 0) + (if owned e.2 then 1 else 0)
def delCost (c : Config) (e : Edge) : Nat :=
  incident e * toll ((initial c).contains e) (target.contains e)
def addCost (c : Config) (e : Edge) : Nat :=
  incident e * toll (target.contains e) ((initial c).contains e)

structure State where
  edges : List Edge
  order : List Label
  fee : Nat
  visits : List Label
  deriving Repr, Hashable, DecidableEq

instance : BEq State := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq State where
  eq_of_beq := by intro a b h; simpa [BEq.beq] using h
  rfl := by intro a; simp [BEq.beq]

def normalize (c : Config) (s : State) : State :=
  let sig := fun x => (neigh s.edges x).mergeSort
  let active := ghosts.filter (fun x => !(sig x).isEmpty)
  let active := active.mergeSort (fun a b => compare (sig a, a) (sig b, b) != .gt)
  let ren := active.zip ghosts
  let r := fun v => (ren.lookup v).getD v
  { edges := sortEdges (s.edges.map fun (a,b) => edge (r a) (r b))
    order := s.order.map r
    fee := s.fee
    visits := (c.need.filter fun x => s.order.head? == some x || s.visits.contains x).mergeSort }

def allowed (c : Config) (s : State) : Bool :=
  s.fee + ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤ c.budget
def isGoal (c : Config) (s : State) : Bool :=
  s.edges == target && s.order.isEmpty && s.visits == c.need

def walk (E : List Edge) : Nat → Option Label → Label → List Label
  | 0, _, x => [x]
  | fuel+1, previous, x =>
    match (neigh E x).find? (fun y => some y != previous) with
    | none => [x]
    | some y => x :: walk E fuel (some x) y

def packets (s : State) : Option (List (List Label)) := do
  let E := s.edges
  let V := labels E
  let deg := fun x => (neigh E x).length
  if !(Q.all (fun a => deg a == (if s.order.head? == some a then 1 else 2))) ||
      !(V.all fun a => deg a ≤ 2) then none else
    let ends := V.filter (fun x => deg x == 1)
    let pieces := (ends.map fun x => walk E V.length none x).filter
      (fun p => p.head! < p.getLast!)
    if (pieces.flatten.mergeSort == V) then some pieces else none

def oriented : List (List Label) → List (List Label)
  | [] => [[]]
  | p :: ps => let tail := oriented ps
               tail.flatMap (fun a => [p ++ a, p.reverse ++ a])

def useCut (c : Config) (s : State) (a : List Label) (x y : Label)
    (old : Option Edge) (cut : Nat) : Option State := do
  let h ← a.head?
  if (old.any (locked c)) then none else
  let E := match old with | none => s.edges | some e => s.edges.erase e
  let e := edge h y
  let protect := owned h || owned y
  if protect && E.contains e then none else
  let E' := if protect then sortEdges (e :: E) else E
  if E' == s.edges then none else
  let involved := labels E'
  let newOrder := if owned x then
      (((a.take cut).reverse ++ a.drop cut).filter (involved.contains ·)) else []
  let plus := (old.map (delCost c)).getD 0 + (if protect then addCost c e else 0)
  let raw : State := ⟨E', newOrder, s.fee + plus, s.visits⟩
  if allowed c raw then some (normalize c raw) else none

def cuts (c : Config) (s : State) (a : List Label) : List State :=
  let protectedCuts := ((a.zip a.tail).zipIdx).filterMap fun ((x,y),i) =>
    let e := edge x y
    if i != 0 && s.edges.contains e then useCut c s a x y (some e) (i+1) else none
  let exteriorCuts := if !owned (a.head?.getD 0) then [] else (exterior c).filterMap fun y =>
    if (neigh s.edges y).length > 1 || (a.zip a.tail).any (fun (x,z) => z == y && owned x)
    then none else useCut c s a 103 y none 0
  protectedCuts ++ exteriorCuts

def insertEverywhere (x : α) : List α → List (List α)
  | [] => [[x]]
  | a :: as => (x :: a :: as) :: (insertEverywhere x as).map (fun p => a :: p)
def permutations : List α → List (List α)
  | [] => [[]]
  | a :: as => (permutations as).flatMap (insertEverywhere a)

def next (c : Config) (s : State) : List State :=
  match packets s with
  | none => []
  | some ps =>
    if s.order.isEmpty then
      let single := (exterior c).filter fun a => (neigh s.edges a).isEmpty
      (permutations ps).flatMap fun p => (oriented p).flatMap fun a =>
        cuts c s a ++ single.flatMap (fun h => cuts c s (h :: a))
    else cuts c s s.order

def start (c : Config) : State := normalize c ⟨initial c, [], 0, []⟩

def explore (c : Config) : Nat → List State → Std.HashSet State → List State → Option (List State)
  | _, [], _, all => some all
  | 0, _ :: _, _, _ => none
  | fuel+1, s :: todo, seen, all =>
    let (fresh, seen) := (next c s).foldl (fun (ts, set) t =>
      if set.contains t then (ts,set) else (t :: ts,set.insert t)) (([],seen) : List State × Std.HashSet State)
    explore c fuel (fresh ++ todo) seen (s :: all)

def compute (c : Config) : Option (List State) :=
  explore c 100000 [start c] (({} : Std.HashSet State).insert (start c)) []

def cases : List Config := [
  ⟨false,false,[],0⟩, ⟨false,true,[],0⟩,
  ⟨true,false,[],0⟩, ⟨true,true,[],0⟩,
  ⟨true,false,[1],2⟩, ⟨true,true,[1],2⟩,
  ⟨false,true,[9],2⟩, ⟨true,true,[9],2⟩,
  ⟨true,true,[1,9],4⟩]

def searchTable (c : Config) : List State := (compute c).getD []

def check (c : Config) : Bool :=
  let table := searchTable c
  let present := (Std.HashSet.ofList table).contains
  present (start c) && table.all (fun s => !isGoal c s && (next c s).all present)

inductive Reach (c : Config) : State → Prop
  | root : Reach c (start c)
  | step {s t : State} : Reach c s → t ∈ next c s → Reach c t

private theorem present_iff (c : Config) (s : State) :
    (Std.HashSet.ofList (searchTable c)).contains s = true ↔ s ∈ searchTable c := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem]

private theorem row_for (c : Config) (hc : check c = true) (s : State)
    (hs : s ∈ searchTable c) :
    (!isGoal c s && (next c s).all (Std.HashSet.ofList (searchTable c)).contains) = true := by
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 s hs

private theorem reaches_table (c : Config) (hc : check c = true) (s : State)
    (h : Reach c s) : s ∈ searchTable c := by
  induction h with
  | root => exact (present_iff c _).mp (Bool.and_eq_true_iff.mp hc).1
  | step _ ht ih =>
    exact (present_iff c _).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row_for c hc _ ih)).2 _ ht)

set_option maxHeartbeats 0 in
private theorem all_cases_check : cases.all check = true := by native_decide

/-- The nine strong-block budgets admit no accepting path in the finite relaxed projection. -/
theorem no_accepting_path (c : Config) (hc : c ∈ cases) (s : State) (hs : Reach c s) :
    isGoal c s = false := by
  have checked := List.all_eq_true.mp all_cases_check c hc
  have row := row_for c checked s (reaches_table c checked s hs)
  simpa using (Bool.and_eq_true_iff.mp row).1

end Pancake.Strong

#print axioms Pancake.Strong.no_accepting_path
