import StrongPhysicalEnds
import StrongPhysicalBudget
import WeakWitness

namespace Pancake.StrongRankClassification
open Strong StrongPackets StrongPhysicalEnds

/-- Injective alias substitutions are allowed to move ghost and overflow names,
but not any rank stamp occurring in an initial or target edge. -/
def StampPreserving (c : Config) (f : Nat → Nat) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ a ∈ labels (canonical c), f a = a) ∧
  (∀ a, owned (f a) = owned a)

theorem initial_small_ordered (c : Config) :
    ∀ e ∈ initial c, e.1 ≤ e.2 ∧ e.1 ≤ 12 ∧ e.2 ≤ 12 := by
  have H (l r : Bool) : ∀ e ∈ initial ⟨l,r,[],0⟩, e.1 ≤ e.2 ∧ e.1 ≤ 12 ∧ e.2 ≤ 12 := by
    cases l <;> cases r <;> native_decide
  exact H c.left c.right

theorem target_small_ordered :
    ∀ e ∈ target, e.1 ≤ e.2 ∧ e.1 ≤ 12 ∧ e.2 ≤ 12 := by native_decide

theorem edge_mem_labels {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 ∈ labels es ∧ e.2 ∈ labels es := by
  simp only [labels,List.mem_mergeSort,mem_eraseDups_std]
  constructor <;> exact List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem classified_edge_rename (es : List Edge) (f : Nat → Nat)
    (inj : ∀ a b, f a = f b → a = b)
    (ordered : ∀ e ∈ es, e.1 ≤ e.2)
    (fixed : ∀ e ∈ es, f e.1 = e.1 ∧ f e.2 = e.2) (a b : Nat) :
    es.contains (edge (f a) (f b)) = es.contains (edge a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  constructor
  · intro hm
    have H := ordered _ hm
    obtain ⟨ha,hb⟩ := fixed _ hm
    let x := (edge (f a) (f b)).1
    let y := (edge (f a) (f b)).2
    have HS : edge x y = edge (f a) (f b) :=
      Prod.ext (Nat.min_eq_left H) (Nat.max_eq_right H)
    have HF : edge (f a) (f b) = edge (f x) (f y) := by
      change f x = x at ha
      change f y = y at hb
      rw [ha,hb,HS]
    have hxy : edge a b = edge x y := by
      exact normEdge_eq_iff.mpr ((normEdge_eq_iff.mp HF).imp
        (fun h => ⟨inj _ _ h.1,inj _ _ h.2⟩) (fun h => ⟨inj _ _ h.1,inj _ _ h.2⟩))
    rwa [hxy,HS]
  · intro hm
    obtain ⟨ha,hb⟩ := fixed _ hm
    rcases Nat.le_total a b with h|h
    · have hfa : f a = a := by simpa [edge,Nat.min_eq_left h] using ha
      have hfb : f b = b := by simpa [edge,Nat.max_eq_right h] using hb
      rwa [hfa,hfb]
    · have hfa : f a = a := by simpa [edge,Nat.max_eq_left h] using hb
      have hfb : f b = b := by simpa [edge,Nat.min_eq_right h] using ha
      rwa [hfa,hfb]

theorem atlasI_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (a b : Nat) :
    atlasI c (f a) (f b) = atlasI c a b := by
  apply classified_edge_rename (initial c) f hf.1 (fun e he => (initial_small_ordered c e he).1)
  intro e he
  have H := edge_mem_labels (List.mem_append_left target he)
  exact ⟨hf.2.1 _ H.1,hf.2.1 _ H.2⟩

theorem atlasT_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (a b : Nat) :
    atlasT (f a) (f b) = atlasT a b := by
  apply classified_edge_rename target f hf.1 (fun e he => (target_small_ordered e he).1)
  intro e he
  have H := edge_mem_labels (List.mem_append_right (initial c) he)
  exact ⟨hf.2.1 _ H.1,hf.2.1 _ H.2⟩

theorem incident_edge_sum (a b : Nat) :
    incident (edge a b) = (if owned a then 1 else 0) + (if owned b then 1 else 0) := by
  rcases Nat.le_total a b with h|h
  · simp [incident,edge,Nat.min_eq_left h,Nat.max_eq_right h]
  · simp [incident,edge,Nat.min_eq_right h,Nat.max_eq_left h,Nat.add_comm]

theorem atlasIncidence_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (a b : Nat) :
    atlasIncidence (f a) (f b) = atlasIncidence a b := by
  unfold atlasIncidence
  rw [incident_edge_sum,incident_edge_sum,hf.2.2,hf.2.2]

theorem locked_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (a b : Nat) :
    locked c (edge (f a) (f b)) = locked c (edge a b) := by
  change (atlasI c (f a) (f b) && atlasT (f a) (f b)) =
    (atlasI c a b && atlasT a b)
  rw [atlasI_rename c f hf,atlasT_rename c f hf]

theorem atlas_physicalFee_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f)
    (h x y : Nat) : physicalFee c (f h) (f x) (f y) = physicalFee c h x y := by
  apply Int.ofNat_inj.mp
  rw [show (physicalFee c (f h) (f x) (f y) : Int) =
    rawStep atlasIncidence (atlasI c) atlasT ⟨f h,f x,f y⟩
    from atlas_physicalFee_rawStep c ⟨f h,f x,f y⟩, 
    show (physicalFee c h x y : Int) = rawStep atlasIncidence (atlasI c) atlasT ⟨h,x,y⟩
    from atlas_physicalFee_rawStep c ⟨h,x,y⟩]
  simp only [rawStep,atlasI_rename c f hf,atlasT_rename c f hf,atlasIncidence_rename c f hf]

def nameRank (b x : Nat) : Nat :=
  if x = 0 then b-1
  else if x ≤ 9 then b+(x-1)
  else if x = 10 then b+9
  else if x = 11 then b+10
  else if x = 12 then b-2
  else x-200

theorem nameRank_fixedName (b a : Nat) : nameRank b (fixedName b a) = a := by
  unfold fixedName
  split
  · rename_i h
    have H0 : a-b+1 ≠ 0 := by omega
    have H9 : a-b+1 ≤ 9 := by omega
    simp [nameRank,H0,H9]
    omega
  · split
    · rename_i h
      simp [nameRank]; omega
    · split
      · rename_i h
        simp [nameRank,h]
      · split
        · rename_i h
          simp [nameRank,h]
        · split
          · rename_i h
            simp [nameRank]; omega
          · have H0 : a+200 ≠ 0 := by omega
            have H9 : ¬ a+200 ≤ 9 := by omega
            have H10 : a+200 ≠ 10 := by omega
            have H11 : a+200 ≠ 11 := by omega
            have H12 : a+200 ≠ 12 := by omega
            simp [nameRank,H0,H9,H10,H11,H12]

theorem fixedName_injective (b a d : Nat) (h : fixedName b a = fixedName b d) : a = d := by
  simpa only [nameRank_fixedName] using congrArg (nameRank b) h

def renameCut (f : Nat → Nat) (k : Cut Nat) : Cut Nat :=
  ⟨f k.oldHead,f k.pivot,f k.below⟩

theorem rawStep_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (k : Cut Nat) :
    rawStep atlasIncidence (atlasI c) atlasT (renameCut f k) =
      rawStep atlasIncidence (atlasI c) atlasT k := by
  simp only [rawStep,renameCut,atlasI_rename c f hf,atlasT_rename c f hf,atlasIncidence_rename c f hf]

theorem rawTotal_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (ks : List (Cut Nat)) :
    rawTotal atlasIncidence (atlasI c) atlasT (ks.map (renameCut f)) =
      rawTotal atlasIncidence (atlasI c) atlasT ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,rawTotal_cons,rawTotal_cons,rawStep_rename c f hf,ih]

theorem temporaryWeight_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (a b : Nat) :
    temporaryWeight atlasIncidence (atlasI c) atlasT (f a) (f b) =
      temporaryWeight atlasIncidence (atlasI c) atlasT a b := by
  simp only [temporaryWeight,atlasI_rename c f hf,atlasT_rename c f hf,atlasIncidence_rename c f hf]

theorem reserve_rename (c : Config) (f : Nat → Nat) (hf : StampPreserving c f) (xs : List Nat) :
    adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) (xs.map f) =
      adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b tl =>
      change temporaryWeight atlasIncidence (atlasI c) atlasT (f a) (f b) +
          adjacencySum _ ((b::tl).map f) =
        temporaryWeight atlasIncidence (atlasI c) atlasT a b + adjacencySum _ (b::tl)
      rw [temporaryWeight_rename c f hf,ih]

/-- Boolean membership in the unordered physical adjacency set. -/
def rankEdgeIn (xs : List Nat) (a b : Nat) : Bool :=
  (adjacent xs).any fun (p,q) => edge p q == edge a b

def rankIncidence (b a d : Nat) : Int :=
  (if b ≤ a ∧ a < b+9 then 1 else 0) + (if b ≤ d ∧ d < b+9 then 1 else 0)

theorem atlasIncidence_fixedName (b a d : Nat) :
    atlasIncidence (fixedName b a) (fixedName b d) = rankIncidence b a d := by
  unfold atlasIncidence rankIncidence
  rw [incident_edge_sum,owned_fixedName,owned_fixedName]
  simp only [Int.natCast_add,decide_eq_true_eq]
  split <;> split <;> rfl

theorem captured_named_adjacency (xs : List Nat) (f : Nat → Nat) (inj : ∀ a b, f a = f b → a = b)
    (a b : Nat) (hp : protects (f a) (f b) = true) :
    (physicalGraph (xs.map f)).contains (edge (f a) (f b)) = rankEdgeIn xs a b := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,rankEdgeIn,List.any_eq_true]
  have P := (physicalGraph_perm (xs := xs.map f)).mem_iff (a := edge (f a) (f b))
  rw [P]
  unfold physicalEdges protectedPairs
  simp only [adjacent_map]
  constructor
  · intro hm
    obtain ⟨⟨u,v⟩, huv, heq⟩ := List.mem_map.mp hm
    obtain ⟨H,_⟩ := List.mem_filter.mp huv
    obtain ⟨⟨x,y⟩, Hxy, hpq⟩ := List.mem_map.mp H
    cases hpq
    refine ⟨(x,y),Hxy,beq_iff_eq.mpr ?_⟩
    exact normEdge_eq_iff.mpr ((normEdge_eq_iff.mp heq).imp
      (fun h => ⟨inj _ _ h.1,inj _ _ h.2⟩) (fun h => ⟨inj _ _ h.1,inj _ _ h.2⟩))
  · rintro ⟨⟨u,v⟩,huv,heq⟩
    have H := normEdge_eq_iff.mp (beq_iff_eq.mp heq)
    have E : edge (f u) (f v) = edge (f a) (f b) :=
      normEdge_eq_iff.mpr (H.imp (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
          (fun h => ⟨congrArg f h.1,congrArg f h.2⟩))
    have Z : protects (f u) (f v) = true := by
      rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hp
      · simpa only [protects,Bool.or_comm] using hp
    exact List.mem_map.mpr ⟨(f u,f v),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨(u,v),huv,rfl⟩,Z⟩,E⟩

theorem initial_membership_at_rank (c : Config) (pre tail : List Bool) (a d : Nat) :
    let b := reducedSize pre + keptSize c.left
    protects (fixedName b a) (fixedName b d) = true →
    atlasI c (fixedName b a) (fixedName b d) =
      rankEdgeIn (reducedStack 0 (pre ++ c.left :: c.right :: tail)) a d := by
  dsimp only
  intro hp
  unfold atlasI
  rw [← reduced_initial_graph c pre tail]
  exact captured_named_adjacency _ _ (fixedName_injective _) a d hp

theorem target_membership_at_rank (b n : Nat) (hb : 1 ≤ b) (hn : b+9 < n) (a d : Nat) :
    protects (fixedName b a) (fixedName b d) = true →
    atlasT (fixedName b a) (fixedName b d) = rankEdgeIn (List.range n) a d := by
  intro hp
  unfold atlasT
  rw [← reduced_target_graph b n hb hn]
  exact captured_named_adjacency _ _ (fixedName_injective _) a d hp

def trueRankFee (b : Nat) (xs zs : List Nat) (k : Cut Nat) : Int :=
  rawStep (rankIncidence b) (rankEdgeIn xs) (rankEdgeIn zs) k

/-- Alias choices have no effect on the fee charged for a real rank seam.
The original and target classifiers here inspect the actual whole stacks,
not data supplied by the finite graph. -/
theorem physical_cost_correspondence (c : Config) (pre tail : List Bool) (n : Nat)
    (alias : Nat → Nat) (ha : StampPreserving c alias) (k : Cut Nat)
    (hn : reducedSize pre + keptSize c.left + 9 < n) :
    let b := reducedSize pre + keptSize c.left
    let f := alias ∘ fixedName b
    (physicalFee c (f k.oldHead) (f k.pivot) (f k.below) : Int) =
      trueRankFee b (reducedStack 0 (pre ++ c.left :: c.right :: tail)) (List.range n) k := by
  dsimp only
  let b := reducedSize pre + keptSize c.left
  have hb : 1 ≤ b := by
    have H : 1 ≤ keptSize c.left := by cases c.left <;> decide
    dsimp [b]; omega
  simp only [Function.comp_apply]
  rw [atlas_physicalFee_rename c alias ha]
  rw [show (physicalFee c (fixedName b k.oldHead) (fixedName b k.pivot) (fixedName b k.below) : Int)
    = rawStep atlasIncidence (atlasI c) atlasT (renameCut (fixedName b) k)
    from atlas_physicalFee_rawStep c (renameCut (fixedName b) k)]
  unfold trueRankFee rawStep
  simp only [renameCut]
  rw [atlasIncidence_fixedName,atlasIncidence_fixedName]
  have term (a d : Nat) (tollFn : Bool → Bool → Int) :
      rankIncidence b a d * tollFn (atlasI c (fixedName b a) (fixedName b d))
        (atlasT (fixedName b a) (fixedName b d)) =
      rankIncidence b a d * tollFn (rankEdgeIn (reducedStack 0 (pre ++ c.left :: c.right :: tail)) a d)
        (rankEdgeIn (List.range n) a d) := by
    cases hp : protects (fixedName b a) (fixedName b d)
    · have Hr : rankIncidence b a d = 0 := by
        rw [← atlasIncidence_fixedName]
        simp [atlasIncidence, incident_edge_unprotected hp]
      simp [Hr]
    · rw [initial_membership_at_rank c pre tail a d hp,
        target_membership_at_rank b n hb hn a d hp]
  rw [term _ _ rawDelete,term _ _ rawInsert]

theorem physical_lock_correspondence (c : Config) (pre tail : List Bool) (n : Nat)
    (alias : Nat → Nat) (ha : StampPreserving c alias) (a d : Nat)
    (hn : reducedSize pre + keptSize c.left + 9 < n) :
    let b := reducedSize pre + keptSize c.left
    let f := alias ∘ fixedName b
    protects (fixedName b a) (fixedName b d) = true →
    locked c (edge (f a) (f d)) =
      (rankEdgeIn (reducedStack 0 (pre ++ c.left :: c.right :: tail)) a d &&
        rankEdgeIn (List.range n) a d) := by
  dsimp only
  intro hp
  let b := reducedSize pre + keptSize c.left
  have hb : 1 ≤ b := by
    have H : 1 ≤ keptSize c.left := by cases c.left <;> decide
    dsimp [b]; omega
  simp only [Function.comp_apply]
  rw [locked_rename c alias ha]
  change ((atlasI c (fixedName b a) (fixedName b d)) &&
    (atlasT (fixedName b a) (fixedName b d))) = _
  rw [initial_membership_at_rank c pre tail a d hp,
      target_membership_at_rank b n hb hn a d hp]

theorem locks_exact (c : Config) :
    (initial c).filter target.contains =
      (if c.left then [(0,1)] else []) ++ (if c.right then [(9,10)] else []) := by
  have H (l r : Bool) : (initial ⟨l,r,[],0⟩).filter target.contains =
      (if l then [(0,1)] else []) ++ (if r then [(9,10)] else []) := by
    cases l <;> cases r <;> native_decide
  exact H c.left c.right

theorem locked_iff_sewn (c : Config) (e : Edge) :
    locked c e = true ↔ (c.left = true ∧ e = (0,1)) ∨ (c.right = true ∧ e = (9,10)) := by
  have H : locked c e = true ↔ e ∈ (initial c).filter target.contains := by
    simp [locked,and_comm]
  rw [H,locks_exact,List.mem_append]
  cases c.left <;> cases c.right <;> simp

theorem namedPair_image_iff (b a d x y : Nat) :
    edge (fixedName b a) (fixedName b d) = edge (fixedName b x) (fixedName b y) ↔
      edge a d = edge x y := by
  constructor
  · intro hh
    exact normEdge_eq_iff.mpr ((normEdge_eq_iff.mp hh).imp
      (fun h => ⟨fixedName_injective _ _ _ h.1,fixedName_injective _ _ _ h.2⟩)
      (fun h => ⟨fixedName_injective _ _ _ h.1,fixedName_injective _ _ _ h.2⟩))
  · intro hh
    exact normEdge_eq_iff.mpr ((normEdge_eq_iff.mp hh).imp
      (fun h => ⟨congrArg (fixedName b) h.1,congrArg (fixedName b) h.2⟩)
      (fun h => ⟨congrArg (fixedName b) h.1,congrArg (fixedName b) h.2⟩))

theorem locked_at_rank_iff_sewn (c : Config) (b : Nat) (hb : 1 ≤ b) (a d : Nat)
    (alias : Nat → Nat) (ha : StampPreserving c alias) :
    locked c (edge (alias (fixedName b a)) (alias (fixedName b d))) = true ↔
      (c.left = true ∧ edge a d = edge (b-1) b) ∨
      (c.right = true ∧ edge a d = edge (b+8) (b+9)) := by
  have hL : edge (fixedName b (b-1)) (fixedName b b) = (0,1) := by
    have H := fixedName_local b 0 (by decide)
    simp only [Nat.add_zero] at H
    rw [fixedName_left b (b-1) true (by simp; omega),H]
    rfl
  have hR : edge (fixedName b (b+8)) (fixedName b (b+9)) = (9,10) := by
    rw [fixedName_local b 8 (by decide)]
    have H := fixedName_right b true
    simp at H
    rw [H]
    rfl
  rw [locked_rename c alias ha,locked_iff_sewn,← hL,← hR,
    namedPair_image_iff,namedPair_image_iff]

def rankRaw (c : Config) (pre tail : List Bool) (n : Nat) (ks : List (Cut Nat)) : Int :=
  rawTotal (rankIncidence (reducedSize pre + keptSize c.left))
    (rankEdgeIn (reducedStack 0 (pre ++ c.left :: c.right :: tail)))
    (rankEdgeIn (List.range n)) ks

theorem atlasRaw_eq_rankRaw (c : Config) (pre tail : List Bool) (n : Nat)
    (alias : Nat → Nat) (ha : StampPreserving c alias) (ks : List (Cut Nat))
    (hn : reducedSize pre + keptSize c.left + 9 < n) :
    let b := reducedSize pre + keptSize c.left
    let f := alias ∘ fixedName b
    rawTotal atlasIncidence (atlasI c) atlasT (ks.map (renameCut f)) = rankRaw c pre tail n ks := by
  dsimp only
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,rawTotal_cons,rankRaw,rawTotal_cons]
    rw [← atlas_physicalFee_rawStep c (renameCut (alias ∘ fixedName _) k)]
    have H := physical_cost_correspondence c pre tail n alias ha k hn
    exact (congrArg (fun x : Int => x + _) H).trans (congrArg (fun x : Int => _ + x) ih)

theorem no_temp_of_physicalGraph_subset (c : Config) (xs : List Nat)
    (hs : ∀ e ∈ physicalGraph xs, e ∈ canonical c) :
    adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs = 0 := by
  rw [physical_reserve_eq_graph]
  have H : ((physicalGraph xs).filter fun e => !(canonical c).contains e) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by simp [hs x hx])
  rw [H]; rfl

theorem rank_history_alias_prefix_budget
    (c : Config) (pre tail : List Bool) (n : Nat)
    (alias : Nat → Nat) (ha : StampPreserving c alias)
    {ys : List Nat} {ks ls : List (Cut Nat)}
    (tr1 : CutTrace (reducedStack 0 (pre ++ c.left :: c.right :: tail)) ys ks)
    (tr2 : CutTrace ys (List.range n) ls)
    (hn : reducedSize pre + keptSize c.left + 9 < n)
    (htotal : rankRaw c pre tail n (ks++ls) ≤ c.budget)
    (s : State)
    (hgraph : s.edges = physicalGraph (ys.map (alias ∘ fixedName (reducedSize pre + keptSize c.left))))
    (hfee : (s.fee : Int) = rankRaw c pre tail n ks) :
    allowed c s = true ∧
      ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤ s.fee := by
  let b := reducedSize pre + keptSize c.left
  let f := alias ∘ fixedName b
  have hb : 1 ≤ b := by
    have H : 1 ≤ keptSize c.left := by cases c.left <;> decide
    dsimp [b]; omega
  have initial_reserve : adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT)
      ((reducedStack 0 (pre ++ c.left :: c.right :: tail)).map f) = 0 := by
    change adjacencySum _ ((reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (alias ∘ fixedName b)) = 0
    rw [← List.map_map,reserve_rename c alias ha]
    apply no_temp_of_physicalGraph_subset c
    rw [reduced_initial_graph c pre tail]
    exact fun e he => List.mem_append_left target he
  have target_reserve : adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT)
      ((List.range n).map f) = 0 := by
    change adjacencySum _ ((List.range n).map (alias ∘ fixedName b)) = 0
    rw [← List.map_map,reserve_rename c alias ha]
    apply no_temp_of_physicalGraph_subset c
    rw [reduced_target_graph b n hb hn]
    exact fun e he => List.mem_append_right (initial c) he
  have rawh := atlasRaw_eq_rankRaw c pre tail n alias ha ks hn
  have rawt := atlasRaw_eq_rankRaw c pre tail n alias ha (ks++ls) hn
  simp only [List.map_append] at rawt
  exact atlas_allowed_and_paid_on_prefix (tr1.map f) (tr2.map f)
    c s hgraph (hfee.trans rawh.symm) initial_reserve target_reserve (rawt ▸ htotal)

end Pancake.StrongRankClassification
