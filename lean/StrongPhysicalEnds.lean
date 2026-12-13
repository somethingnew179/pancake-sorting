import ReducedGaps
import StrongPhysicalVisit

namespace Pancake.StrongPhysicalEnds

open Strong StrongPackets StrongPhysicalVisit

def fixedName (b a : Nat) : Nat :=
  if b ≤ a ∧ a < b+9 then a-b+1
  else if a+1 = b then 0
  else if a = b+9 then 10
  else if a = b+10 then 11
  else if a+2 = b then 12
  else a+200

theorem owned_fixedName (b a : Nat) : owned (fixedName b a) = decide (b ≤ a ∧ a < b+9) := by
  unfold fixedName
  split <;> rename_i h
  · have h₁ : 1 ≤ a-b+1 := by omega
    have h₂ : a-b+1 ≤ 9 := by omega
    simp [owned, h, h₁, h₂]
  · simp only [h, decide_false]
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    simp [owned]

theorem fixedName_local (b i : Nat) (hi : i < 9) :
    fixedName b (b+i) = i+1 := by
  have hh : b ≤ b+i ∧ b+i < b+9 := by omega
  have hsub : b+i-b = i := by omega
  simp [fixedName, hh, hsub]

theorem fixedName_left (b a : Nat) (e : Bool)
    (h : a + (if e then 1 else 2) = b) :
    fixedName b a = if e then 0 else 12 := by
  cases e
  · simp at h
    have n : ¬ (b ≤ a ∧ a < b+9) := by omega
    have n₁ : a+1 ≠ b := by omega
    have n₂ : a ≠ b+9 := by omega
    have n₃ : a ≠ b+10 := by omega
    simp [fixedName, n, n₁, n₂, n₃, h]
  · simp at h
    have n : ¬ (b ≤ a ∧ a < b+9) := by omega
    simp [fixedName, n, h]

theorem fixedName_right (b : Nat) (e : Bool) :
    fixedName b (b + (if e then 9 else 10)) = if e then 10 else 11 := by
  have h₁ : ¬ (b ≤ b+9 ∧ b+9 < b+9) := by omega
  have h₂ : ¬ (b ≤ b+10 ∧ b+10 < b+9) := by omega
  have h₃ : b+9+1 ≠ b := by omega
  have h₄ : b+10+1 ≠ b := by omega
  have h₅ : b+10 ≠ b+9 := by omega
  cases e <;> simp [fixedName, h₁, h₂, h₃, h₄, h₅]

theorem physicalEdges_exterior (xs : List Label) (hh : ∀ a ∈ xs, owned a = false) :
    physicalEdges xs = [] := by
  unfold physicalEdges protectedPairs
  have h : (adjacent xs).filter (fun (a,b) => protects a b) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨a,b⟩ hpair
    obtain ⟨ha,hb⟩ := mem_adjacent_left hpair
    simp [protects, hh a ha, hh b hb]
  rw [h]
  rfl

theorem physicalEdges_singleton (a : Label) : physicalEdges [a] = [] := rfl

theorem physicalEdges_exterior_context (L M R : List Label)
    (a b : Label) (hL : L.getLast? = some a) (hR : R.head? = some b)
    (eL : ∀ x ∈ L, owned x = false) (eR : ∀ x ∈ R, owned x = false) :
    physicalEdges (L ++ M ++ R) = physicalEdges (a :: (M ++ [b])) := by
  cases M with
  | nil =>
    rw [List.append_nil, physicalEdges_append_exact L R a b hL hR,
      physicalEdges_exterior _ eL, physicalEdges_exterior _ eR]
    have ha := eL a (List.mem_of_getLast? hL)
    have hb := eR b (by obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hR; simp)
    change [] ++ protectedSeam a b ++ [] = physicalEdges [a,b]
    rw [physicalEdges_exterior [a,b] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)]
    simp [protectedSeam, protects, ha, hb]
  | cons m ms =>
    have hM : (m :: ms).head? = some m := rfl
    have hMn : m :: ms ≠ [] := by simp
    have hex : ∃ z, (m :: ms).getLast? = some z := by
      cases hl : (m :: ms).getLast? with
      | none => exact (hMn (List.getLast?_eq_none_iff.mp hl)).elim
      | some z => exact ⟨z,rfl⟩
    obtain ⟨z,hz⟩ := hex
    have hLM : (L ++ m :: ms).getLast? = some z := by simp [List.getLast?_append, hz]
    have h1 := physicalEdges_append_exact L (m :: ms) a m hL hM
    have h2 := physicalEdges_append_exact [a] (m :: ms) a m rfl hM
    change physicalEdges ((L ++ m :: ms) ++ R) = physicalEdges (([a] ++ m :: ms) ++ [b])
    rw [physicalEdges_append_exact _ _ z b hLM hR, h1, physicalEdges_exterior _ eL,
      physicalEdges_exterior _ eR,
      physicalEdges_append_exact _ _ z b (by simp [List.getLast?_append, hz]) rfl,
      h2, physicalEdges_singleton, physicalEdges_singleton]

theorem physicalGraph_exterior_context (L M R : List Label)
    (a b : Label) (hL : L.getLast? = some a) (hR : R.head? = some b)
    (eL : ∀ x ∈ L, owned x = false) (eR : ∀ x ∈ R, owned x = false) :
    physicalGraph (L ++ M ++ R) = physicalGraph (a :: (M ++ [b])) := by
  unfold physicalGraph
  rw [physicalEdges_exterior_context L M R a b hL hR eL eR]

theorem named_initial_local (c : Config) :
    physicalGraph ((if c.left then 0 else 12) :: Q ++ [if c.right then 10 else 11]) =
    initial c := by
  rcases c with ⟨l,r,need,budget⟩
  cases l <;> cases r <;> rfl

theorem named_target_local : physicalGraph (List.range 11) = target := by
  change sortEdges target = target
  apply List.mergeSort_of_sorted
  decide

def prefixBody (base : Nat) : List Bool → List Nat
  | [] => []
  | e :: fs => (keptPeriod e).map (base+·) ++ prefixBody (base + keptSize e) fs

theorem reducedStack_split (b : Nat) (pre tail : List Bool) :
    reducedStack b (pre ++ tail) = prefixBody b pre ++ reducedStack (b+reducedSize pre) tail := by
  induction pre generalizing b with
  | nil => simp [prefixBody, reducedSize]
  | cons e pre ih =>
    rw [List.cons_append, reducedStack, prefixBody, ih]
    simp [reducedSize, Nat.add_assoc, List.append_assoc]

theorem keptPeriod_bounds (e : Bool) (x : Nat) (hx : x ∈ keptPeriod e) : x < keptSize e := by
  cases e <;> simp [keptPeriod, keptSize, period] at hx ⊢ <;> omega

theorem prefixBody_bounds (b : Nat) (fs : List Bool) :
    ∀ x ∈ prefixBody b fs, b ≤ x ∧ x < b+reducedSize fs := by
  induction fs generalizing b with
  | nil => simp [prefixBody]
  | cons e fs ih =>
    intro x hx
    simp only [prefixBody, List.mem_append] at hx
    rw [reducedSize]
    rcases hx with hx | hx
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have hh := keptPeriod_bounds e i hi
      omega
    · have hh := ih (b+keptSize e) x hx
      omega

theorem reducedStack_lower (b : Nat) (fs : List Bool) :
    ∀ x ∈ reducedStack b fs, b ≤ x := by
  induction fs generalizing b with
  | nil => simp [reducedStack]
  | cons e fs ih =>
    intro x hx
    simp only [reducedStack, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      omega
    · have hh := ih (b+keptSize e) x hx
      omega


def rightWeak (e : Bool) : List Nat := if e then [] else [10,12,9,11]

theorem keptPeriod_core_weak (e : Bool) :
    keptPeriod e = keptPeriod true ++ rightWeak e := by cases e <;> rfl

theorem keptPeriod_true_lt (x : Nat) (hx : x ∈ keptPeriod true) : x < 9 := by
  exact keptPeriod_bounds true x hx

theorem initial_core_map (b : Nat) :
    ((keptPeriod true).map (b+·)).map (fixedName b) = Q := by
  rw [List.map_map]
  have he : (keptPeriod true).map (fun i => (fixedName b ∘ (b+·)) i) =
    (keptPeriod true).map (fun i => i+1) := by
    apply List.map_congr_left
    intro x hx
    exact fixedName_local b x (keptPeriod_true_lt x hx)
  exact he

theorem rightWeak_ge (e : Bool) (x : Nat) (hx : x ∈ rightWeak e) : 9 ≤ x := by
  cases e <;> simp [rightWeak] at hx <;> omega

/-- The actual reduced initial stack, with a retained strong block whose prior
and following weak parts are selected by c.left and c.right, names to
exactly the finite verifier's initial protected graph in all four contexts. -/
theorem reduced_initial_graph (c : Config) (pre tail : List Bool) :
    let b := reducedSize pre + keptSize c.left
    physicalGraph ((reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (fixedName b)) = initial c := by
  dsimp only
  let d := reducedSize pre
  let b := d + keptSize c.left
  change physicalGraph ((reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (fixedName b)) = initial c
  let L := prefixBody 0 pre ++ (keptPeriod c.left).map (d+·)
  let M := (keptPeriod true).map (b+·)
  let R := (rightWeak c.right).map (b+·) ++ reducedStack (b+keptSize c.right) tail
  have hStack : reducedStack 0 (pre ++ c.left :: c.right :: tail) = L ++ M ++ R := by
    rw [reducedStack_split]
    simp only [Nat.zero_add]
    change prefixBody 0 pre ++ ((keptPeriod c.left).map (d+·) ++
      ((keptPeriod c.right).map (b+·) ++ reducedStack (b+keptSize c.right) tail)) = _
    rw [keptPeriod_core_weak c.right, List.map_append]
    simp only [L, M, R, List.append_assoc]
  have hL : L.getLast? = some (d + (if c.left then 8 else 11)) := by
    simp only [L, List.getLast?_append, keptPeriod_last, Option.some_or]
  have hR : R.head? = some (b + (if c.right then 9 else 10)) := by
    cases hr : c.right <;> simp [R,hr,rightWeak,keptSize,List.head?_append,reducedStack_head]
  have eL : ∀ a ∈ L, a < b := by
    intro a ha
    simp only [L, List.mem_append] at ha
    rcases ha with ha | ha
    · have hp := prefixBody_bounds 0 pre a ha
      have hk : 1 ≤ keptSize c.left := by cases c.left <;> decide
      dsimp only [b,d]
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hh := keptPeriod_bounds c.left i hi
      dsimp only [b]
      omega
  have eR : ∀ a ∈ R, b+9 ≤ a := by
    intro a ha
    simp only [R,List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hh := rightWeak_ge c.right i hi
      omega
    · have hh := reducedStack_lower (b+keptSize c.right) tail a ha
      have hk : 9 ≤ keptSize c.right := by cases c.right <;> decide
      omega
  rw [hStack]
  simp only [List.map_append]
  rw [physicalGraph_exterior_context]
  · rw [show M.map (fixedName b) = Q from initial_core_map b]
    exact named_initial_local c
  · rw [List.getLast?_map, hL]
    have h := fixedName_left b (d + (if c.left then 8 else 11)) c.left (by
      cases he : c.left <;> simp [b, he, keptSize] <;> omega)
    exact congrArg some h
  · rw [List.head?_map, hR]
    exact congrArg some (fixedName_right b c.right)
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by have hh := eL r hr; omega)
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by have hh := eR r hr; omega)


theorem target_core_map (b : Nat) :
    (List.range' b 9).map (fixedName b) = List.range' 1 9 := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hh := fixedName_local b i (List.mem_range.mp hi)
  simp only [Function.comp_apply, hh, Nat.add_comm]

/-- Naming a complete sorted target creates the verifier target graph whenever
the strong block has an actual left neighbor and right neighbor. -/
theorem reduced_target_graph (b n : Nat) (hb : 1 ≤ b) (hn : b+9 < n) :
    physicalGraph ((List.range n).map (fixedName b)) = target := by
  let L := List.range' 0 b
  let M := List.range' b 9
  let R := List.range' (b+9) (n-(b+9))
  have hs : List.range n = L ++ M ++ R := by
    unfold L M R
    rw [List.range_eq_range']
    have h₁ := @List.range'_append 0 b 9 1
    simp only [Nat.one_mul, Nat.zero_add] at h₁
    rw [h₁]
    have h₂ := @List.range'_append 0 (b+9) (n-(b+9)) 1
    simp only [Nat.one_mul, Nat.zero_add] at h₂
    rw [h₂]
    congr 1
    omega
  have hL : L.getLast? = some (b-1) := by
    have hh : b ≠ 0 := by omega
    simp [L, List.getLast?_range', hh]
  have hR : R.head? = some (b+9) := by
    have hh : n-(b+9) ≠ 0 := by omega
    simp [R, List.head?_range', hh]
  rw [hs]
  simp only [List.map_append]
  rw [physicalGraph_exterior_context]
  · rw [show M.map (fixedName b) = List.range' 1 9 from target_core_map b]
    exact named_target_local
  · rw [List.getLast?_map, hL]
    have hh := fixedName_left b (b-1) true (by simp; omega)
    exact congrArg some hh
  · rw [List.head?_map, hR]
    exact congrArg some (fixedName_right b true)
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,hir⟩ := List.mem_range'.mp hr
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by omega)
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,hir⟩ := List.mem_range'.mp hr
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by omega)

/-- Start, including physical stored order and zero fee/visits, exactly agrees
with the finite machine's prescribed normalized start state. -/
theorem reduced_initial_state (c : Config) (pre tail : List Bool) :
    let b := reducedSize pre + keptSize c.left
    let xs := (reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (fixedName b)
    normalize c ⟨physicalGraph xs, StrongPhysicalVisit.physicalOrder xs (fixedName b 0), 0, []⟩ = start c := by
  dsimp only
  rw [reduced_initial_graph c pre tail]
  have hsz : 1 ≤ keptSize c.left := by cases c.left <;> decide
  have hout : owned (fixedName (reducedSize pre + keptSize c.left) 0) = false := by
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by omega)
  simp [StrongPhysicalVisit.physicalOrder, hout, start]

theorem target_graph_normalize (c : Config) (fee : Nat) (visits : List Label) :
    (normalize c ⟨target, [], fee, visits⟩).edges = target := by
  have he : ∀ a ∈ target, a.1 ∉ ghosts ∧ a.2 ∉ ghosts := by decide
  rw [normalize_edges]
  have hm : (target.map (fun (a,b) =>
      edge (normalizeName ⟨target, [], fee, visits⟩ a) (normalizeName ⟨target, [], fee, visits⟩ b))) =
      target := by
    conv => rhs; rw [← List.map_id target]
    apply List.map_congr_left
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := he (a,b) hab
    change edge (normalizeName ⟨target, [], fee, visits⟩ a)
      (normalizeName ⟨target, [], fee, visits⟩ b) = (a,b)
    exact (by
      rw [normalizeName_fixed _ (show a ∉ ghosts from ha), normalizeName_fixed _ (show b ∉ ghosts from hb)]
      have hsort : ∀ e ∈ target, e.1 ≤ e.2 := by decide
      have h := hsort (a,b) hab
      exact Prod.ext (Nat.min_eq_left h) (Nat.max_eq_right h))
  rw [hm]
  exact List.mergeSort_of_sorted (by decide)

theorem normalized_target_goal (c : Config) (fee : Nat) (visits : List Label)
    (hs : c.need.mergeSort = c.need)
    (hv : ∀ v ∈ c.need, v ∈ visits) :
    isGoal c (normalize c ⟨target, [], fee, visits⟩) = true := by
  unfold isGoal
  rw [target_graph_normalize, normalize_order]
  have hV : (normalize c ⟨target, [], fee, visits⟩).visits = c.need := by
    change (c.need.filter fun x => ([] : List Label).head? == some x || visits.contains x).mergeSort = _
    have hf : (c.need.filter fun x => ([] : List Label).head? == some x || visits.contains x) = c.need := by
      exact List.filter_eq_self.mpr fun x hx => by simp [hv x hx]
    rw [hf, hs]
  simp [hV]

/-- The actual ranked sorted endpoint, when all required physical visits are
recorded, is accepted by the finite verifier, regardless of accumulated fee. -/
theorem reduced_target_goal (b n : Nat) (c : Config) (fee : Nat) (visits : List Label)
    (hb : 1 ≤ b) (hn : b+9 < n)
    (hs : c.need.mergeSort = c.need)
    (hv : ∀ v ∈ c.need, v ∈ visits) :
    let xs := (List.range n).map (fixedName b)
    isGoal c (normalize c ⟨physicalGraph xs, StrongPhysicalVisit.physicalOrder xs (fixedName b 0), fee, visits⟩) = true := by
  dsimp only
  rw [reduced_target_graph b n hb hn]
  have hout : owned (fixedName b 0) = false := by
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by omega)
  simpa only [StrongPhysicalVisit.physicalOrder, hout, Bool.false_eq_true, if_false] using normalized_target_goal c fee visits hs hv

end Pancake.StrongPhysicalEnds

#print axioms Pancake.StrongPhysicalEnds.reduced_initial_state
#print axioms Pancake.StrongPhysicalEnds.reduced_target_goal
