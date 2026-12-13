import StrongPhysicalBudget
import StrongPhysicalEnds
import StrongRankClassification

namespace Pancake.StrongPhysicalInduction
open Strong StrongPackets

def admissible (c : Config) (a : Nat) : Prop := owned a = true ∨ a ∈ exterior c

instance (c : Config) (a : Nat) : Decidable (admissible c a) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem ghost_admissible (c : Config) (a : Nat) (ha : a ∈ ghosts) : admissible c a :=
  Or.inr (by simp [exterior,ha])

theorem known_admissible (c : Config) (a : Nat) (ha : a ∈ labels (canonical c)) :
    admissible c a := by
  by_cases ho : owned a = true
  · exact Or.inl ho
  · exact Or.inr (by simp [exterior,ha,Bool.eq_false_iff.mpr ho])

theorem owned_ghost_false (a : Nat) (ha : a ∈ ghosts) : owned a = false := by
  simp only [ghosts,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> decide

theorem admissible_lt1000 {c : Config} {a : Nat} (ha : admissible c a) : a < 1000 := by
  rcases ha with ha|ha
  · have H := Bool.and_eq_true_iff.mp ha
    have hb : a ≤ 9 := of_decide_eq_true H.2
    omega
  · have bound : (exterior c).all (fun n => decide (n < 1000)) = true := by
      obtain ⟨l,r,need,budget⟩ := c
      change (exterior ⟨l,r,[],0⟩).all _ = true
      cases l <;> cases r <;> native_decide
    exact of_decide_eq_true (List.all_eq_true.mp bound _ ha)

/-- Label a single prospective endpoint without changing the existing graph,
stored order, ownership, or any of the fixed names seen by the atlas. -/
theorem one_prospective_name (c : Config) (xs : List Nat) (a b : Nat)
    (hgraph : ∀ z ∈ labels (physicalGraph xs), admissible c z)
    (hb : b ∈ ghosts) (hbn : b ∉ xs) :
    ∃ ren : Nat → Nat,
      (∀ u v, ren u = ren v → u = v) ∧
      (∀ u, owned (ren u) = owned u) ∧
      (∀ u, admissible c u → u ≠ b → ren u = u) ∧
      admissible c (ren a) ∧
      physicalGraph (xs.map ren) = physicalGraph xs ∧
      physicalOrder (xs.map ren) = physicalOrder xs ∧
      (∀ u, u ≠ a → u ≠ b → ren u = u) := by
  by_cases ha : admissible c a
  · exact ⟨id,fun _ _ h => h,fun _ => rfl,fun _ _ _ => rfl,ha,by simp,by simp,fun _ _ _ => rfl⟩
  · have hnA : a ∉ labels (physicalGraph xs) := fun h => ha (hgraph _ h)
    have hnB : b ∉ labels (physicalGraph xs) := fun h => hbn (labels_physicalGraph_mem_stack h)
    have hn : owned a = false := Bool.eq_false_iff.mpr (fun h => ha (Or.inl h))
    have hg := owned_ghost_false b hb
    let ren := swapName a b
    have H := physical_insert_ghost_code xs hnA hnB (hn.trans hg.symm)
    -- Used ghost codes are admissible, so swaps need only fix those in the actual stack.
    -- The newly reserved (absent) code itself is the unique allowed exception.
    exact ⟨ren,swapName_inj a b,swapName_owned (hn.trans hg.symm),
      fun u hu huv => swapName_of_ne (fun he => ha (he ▸ hu)) huv,
      by simpa [ren,swapName_self_left] using ghost_admissible c b hb,H.1,H.2,fun _ => swapName_of_ne⟩


theorem ghost_live_mem_stack_label (c : Config) (s : State) (xs : List Nat)
    (he : s.edges = physicalGraph xs) (hc : ∀ a ∈ ghosts, a ∈ xs → a ∈ labels s.edges)
    (a : Nat) (ha : a ∈ ghosts) (hm : a ∈ xs) : a ∈ activeGhosts s := by
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp (by simpa only [labels,List.mem_mergeSort,mem_eraseDups_std] using hc a ha hm)
  obtain ⟨u,v⟩ := e
  have H := ghost_live_of_incident s u v he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact H.1.resolve_right (fun k => k ha)
  · exact H.2.resolve_right (fun k => k ha)

theorem reserve_two_stack_codes (c : Config) (s : State) (xs : List Nat)
    (he : s.edges = physicalGraph xs) (hc : ∀ a ∈ ghosts, a ∈ xs → a ∈ labels s.edges)
    (hN : (activeGhosts s).length ≤ 2) :
    ∃ b₁ b₂, b₁ ∈ ghosts ∧ b₂ ∈ ghosts ∧ b₁ ≠ b₂ ∧ b₁ ∉ xs ∧ b₂ ∉ xs := by
  have hnd : (activeGhosts s).Nodup := by
    unfold activeGhosts
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup (by decide : ghosts.Nodup))
  obtain ⟨ex,heq,hn,hs⟩ := reserve_codes ghosts (activeGhosts s) 2 (by decide) hnd
    (active_subset s) (by change _ ≤ 4; omega)
  obtain ⟨b₁,b₂,rfl⟩ : ∃ b₁ b₂, ex = [b₁,b₂] := by
    cases ex with
    | nil => simp at heq
    | cons h t =>
      cases t with
      | nil => simp at heq
      | cons h' t' =>
        have ht : t' = [] := by simpa using heq
        exact ⟨h,h',congrArg (fun l => h :: h' :: l) ht⟩
  have hd := (List.pairwise_append.mp hn).2.2
  have hg1 := hs (show b₁ ∈ activeGhosts s ++ [b₁,b₂] by simp)
  have hg2 := hs (show b₂ ∈ activeGhosts s ++ [b₁,b₂] by simp)
  refine ⟨b₁,b₂,hg1,hg2,(List.nodup_cons.mp (List.pairwise_append.mp hn).2.1).1 ∘
    (fun h => h ▸ List.mem_cons_self),?_,?_⟩
  · intro hm
    exact hd b₁ (ghost_live_mem_stack_label c s xs he hc b₁ hg1 hm) b₁ (by simp) rfl
  · intro hm
    exact hd b₂ (ghost_live_mem_stack_label c s xs he hc b₂ hg2 hm) b₂ (by simp) rfl


theorem ghost_not_known (c : Config) (a : Nat) (hg : a ∈ ghosts) :
    a ∉ labels (canonical c) := by
  intro hk
  obtain ⟨⟨b,e⟩,he,h⟩ := List.mem_flatMap.mp
    (by simpa only [labels,List.mem_mergeSort,mem_eraseDups_std] using hk)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (canonical_ghostfree c _ _ he).1 hg
  · exact (canonical_ghostfree c _ _ he).2 hg

/-- Name both prospective ends before making a cut. No existing represented
label changes, only two fresh slots can be used, and the same global map
can be applied to the unprocessed suffix of the physical history. -/
theorem two_prospective_names (c : Config) (s : State) (xs : List Nat) (h y : Nat)
    (hs : s.edges = physicalGraph xs)
    (hgraph : ∀ a ∈ labels s.edges, admissible c a)
    (hc : ∀ a ∈ ghosts, a ∈ xs → a ∈ labels s.edges)
    (hN : (activeGhosts s).length ≤ 2) (hmh : h ∈ xs) :
    ∃ ren : Nat → Nat,
      (∀ a b, ren a = ren b → a = b) ∧
      (∀ a, owned (ren a) = owned a) ∧
      (∀ a ∈ labels (canonical c), ren a = a) ∧
      admissible c (ren h) ∧ admissible c (ren y) ∧
      physicalGraph (xs.map ren) = physicalGraph xs ∧
      physicalOrder (xs.map ren) = physicalOrder xs := by
  obtain ⟨b₁,b₂,hb₁,hb₂,hne,hb₁n,hb₂n⟩ := reserve_two_stack_codes c s xs hs hc hN
  obtain ⟨r₁,inj₁,own₁,fix₁,ha,gr₁,ord₁,unch⟩ :=
    one_prospective_name c xs h b₁ (by simpa [← hs] using hgraph) hb₁ hb₁n
  have b₂not : b₂ ∉ xs.map r₁ := by
    intro hm
    have H := unch b₂ (fun e => hb₂n (e ▸ hmh)) hne.symm
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    exact hb₂n (inj₁ u b₂ (he.trans H.symm) ▸ hu)
  obtain ⟨r₂,inj₂,own₂,fix₂,hy,gr₂,ord₂,_⟩ :=
    one_prospective_name c (xs.map r₁) (r₁ y) b₂ (by simpa [gr₁,← hs] using hgraph) hb₂ b₂not
  have aNe : r₁ h ≠ b₂ := by
    intro he
    exact b₂not (List.mem_map.mpr ⟨h,hmh,he⟩)
  refine ⟨r₂ ∘ r₁, fun a b he => inj₁ _ _ (inj₂ _ _ he),?_,?_,?_,hy,?_,?_⟩
  · intro a
    exact (own₂ _).trans (own₁ _)
  · intro a ha'
    have h₁ : a ≠ b₁ := fun he => ghost_not_known c b₁ hb₁ (he ▸ ha')
    have h₂ : a ≠ b₂ := fun he => ghost_not_known c b₂ hb₂ (he ▸ ha')
    have hA := known_admissible c a ha'
    change r₂ (r₁ a) = a
    rw [fix₁ _ hA h₁,fix₂ _ hA h₂]
  · simpa only [Function.comp_apply,fix₂ _ ha aNe] using ha
  · rw [← List.map_map,gr₂,gr₁]
  · rw [← List.map_map,ord₂,ord₁]


theorem labels_activeGhosts (s : State) {a : Nat}
    (ha : a ∈ labels s.edges) : a ∈ activeGhosts s ∨ a ∉ ghosts := by
  obtain ⟨⟨b,e⟩,he,h⟩ := List.mem_flatMap.mp
    (by simpa only [labels,List.mem_mergeSort,mem_eraseDups_std] using ha)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (ghost_live_of_incident s _ _ he).1
  · exact (ghost_live_of_incident s _ _ he).2

theorem activeGhosts_labels (s : State) {a : Nat}
    (ha : a ∈ activeGhosts s) : a ∈ labels s.edges := by
  have hn := (activeGhosts_iff s a).mp ha |>.2
  obtain ⟨x,hx⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using hn)
  obtain ⟨⟨u,v⟩,hp,h⟩ := List.mem_filterMap.mp (show x ∈ neigh s.edges a from hx)
  change (if u == a then some v else if v == a then some u else none) = some x at h
  have he : a ∈ [u,v] := by
    by_cases h₁ : a=u
    · simp [h₁]
    by_cases h₂ : a=v
    · simp [h₂]
    have hn₁ : (u == a) = false := by simpa using Ne.symm h₁
    have hn₂ : (v == a) = false := by simpa using Ne.symm h₂
    simp [hn₁,hn₂] at h
  simp only [labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap]
  exact ⟨(u,v),hp,he⟩

theorem stableNormalizeName_known (c : Config) (s : State) {a : Nat}
    (h : a ∈ labels (canonical c)) : stableNormalizeName s a = a := by
  have hg : a ∉ ghosts := fun ha => ghost_not_known c a ha h
  have ht := admissible_lt1000 (known_admissible c a h)
  simp [stableNormalizeName,canNormalize,ht,hg,normalizeName_fixed s hg]

theorem stable_admissible (c : Config) (s : State) (a : Nat)
    (ha : a ∈ labels s.edges) (hk : admissible c a) :
    admissible c (stableNormalizeName s a) := by
  rcases labels_activeGhosts s ha with h|h
  · exact ghost_admissible c _ (stableNormalizeName_active_image.mpr h)
  · have ht := admissible_lt1000 hk
    simpa [stableNormalizeName,canNormalize,ht,h,normalizeName_fixed s h] using hk

/-- All newly normalized names are in a finite domain when live; every unused
ghost disappears from the whole stack, ready for the next physical step. -/
theorem normalize_passport (c : Config) (raw : State) (xs : List Nat)
    (he : raw.edges = physicalGraph xs) (ho : raw.order = physicalOrder xs)
    (hA : ∀ a ∈ labels raw.edges, admissible c a) :
    let ren := stableNormalizeName raw
    let out := normalize c raw
    (out.edges = physicalGraph (xs.map ren)) ∧
    (out.order = physicalOrder (xs.map ren)) ∧
    (∀ a ∈ labels out.edges, admissible c a) ∧
    (∀ a ∈ ghosts, a ∈ xs.map ren → a ∈ labels out.edges) := by
  dsimp only
  have ⟨E,O⟩ := normalize_physical_graph_order c raw xs he ho
    (fun a ha => admissible_lt1000 (hA a ha))
  refine ⟨E,O,?_,?_⟩
  · intro a ha
    rw [E, labels_physicalGraph_map _ _ (fun x _ => stableNormalizeName_owned raw x)] at ha
    obtain ⟨p,hp,rfl⟩ := ha
    rw [← he] at hp
    exact stable_admissible c raw p hp (hA _ hp)
  · intro a hG h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    have ha := activeGhosts_labels raw (stableNormalizeName_active_image.mp hG)
    rw [he] at ha
    rw [E,labels_physicalGraph_map _ _ (fun x _ => stableNormalizeName_owned raw x)]
    exact ⟨p,ha,rfl⟩


theorem Q_known (c : Config) : ∀ a ∈ Q, a ∈ labels (canonical c) := by
  have H : Q.all (fun a => (labels (canonical c)).contains a) = true := by
    obtain ⟨l,r,need,budget⟩ := c
    change Q.all (fun a => (labels (canonical ⟨l,r,[],0⟩)).contains a) = true
    cases l <;> cases r <;> native_decide
  intro a ha
  exact List.contains_iff_mem.mp (List.all_eq_true.mp H _ ha)

structure Passport (c : Config) (s : State) (xs : List Nat) : Prop where
  graph : s.edges = physicalGraph xs
  order : s.order = physicalOrder xs
  live : ∀ a ∈ labels s.edges, admissible c a
  unused : ∀ a ∈ ghosts, a ∈ xs → a ∈ labels s.edges

structure StableMap (c : Config) (ren : Nat → Nat) : Prop where
  inj : ∀ a b, ren a = ren b → a = b
  own : ∀ a, owned (ren a) = owned a
  known : ∀ a ∈ labels (canonical c), ren a = a

theorem StableMap.id (c : Config) : StableMap c id :=
  ⟨fun _ _ h => h,fun _ => rfl,fun _ _ => rfl⟩

theorem StableMap.comp {c : Config} {ren next : Nat → Nat}
    (h : StableMap c ren) (g : StableMap c next) : StableMap c (next ∘ ren) :=
  ⟨fun _ _ v => h.inj _ _ (g.inj _ _ v),fun a => (g.own _).trans (h.own a),
    fun a ha => by simp [Function.comp_apply,h.known _ ha,g.known _ ha]⟩

/-- A physical step lifts without any free-name assumption; the only caller
obligations are the usual locked-edge test and physical budget comparison,
stable under a change of noncanonical exterior names. -/
theorem Passport.lift_live {c : Config} {s : State} {pre tail : List Nat}
    {h x y : Nat} (old : Passport c s (pre++tail))
    (hn : (pre++tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y)
    (hne : h ≠ x) (hp : protects x y = true ∨ protects h y = true)
    (hall : ∀ a ∈ Q, a ∈ pre ++ tail ∧ (pre ++ tail).getLast? ≠ some a)
    (hN : (activeGhosts s).length ≤ 2)
    (good : ∀ ren, StableMap c ren →
      (protectedOld (ren x) (ren y)).any (locked c) = false ∧
      allowed c (physicalRaw c s (pre.map ren) (tail.map ren) (ren h) (ren x) (ren y)) = true) :
    ∃ (ren r : Nat → Nat) (t : State),
      StableMap c ren ∧ StableMap c r ∧ t ∈ Strong.next c s ∧
      Passport c t ((pre.reverse++tail).map ren) ∧
      t.fee = s.fee + physicalFee c (r h) (r x) (r y) ∧
      (∀ a ∈ Q, a ∈ t.visits ↔ a ∈ c.need ∧ (x = a ∨ a ∈ s.visits)) := by
  have hmh : h ∈ pre ++ tail := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hh
    simp
  obtain ⟨r,I,W,K,H,Y,E,O⟩ := two_prospective_names c s (pre++tail) h
    y old.graph old.live old.unused hN hmh
  have R : StableMap c r := ⟨I,W,K⟩
  have hn' : (pre.map r ++ tail.map r).Nodup := by
    rw [← List.map_append,List.Nodup,List.pairwise_map]
    exact hn.imp (fun ne h => ne (I _ _ h))
  have hh' : (pre.map r).head? = some (r h) := by simp [List.head?_map,hh]
  have hx' : (pre.map r).getLast? = some (r x) := by simp [List.getLast?_map,hx]
  have hy' : (tail.map r).head? = some (r y) := by simp [List.head?_map,hy]
  have hne' : r h ≠ r x := fun v => hne (I _ _ v)
  have hp' : protects (r x) (r y) = true ∨ protects (r h) (r y) = true := by
    simpa [protects,W] using hp
  have E' : s.edges = physicalGraph (pre.map r ++ tail.map r) := by
    rw [← List.map_append,E]; exact old.graph
  have O' : s.order = physicalOrder (pre.map r ++ tail.map r) := by
    rw [← List.map_append,O]; exact old.order
  have hall' : ∀ a ∈ Q,
      a ∈ pre.map r ++ tail.map r ∧ (pre.map r ++ tail.map r).getLast? ≠ some a := by
    intro a ha
    obtain ⟨hm,hl⟩ := hall a ha
    have H := K a (Q_known c a ha)
    rw [← List.map_append]
    refine ⟨List.mem_map.mpr ⟨a,hm,H⟩,?_⟩
    rw [List.getLast?_map]
    cases e : (pre++tail).getLast? with
    | none => simp
    | some b =>
      intro eb
      have be : r b = r a := (Option.some.inj eb).trans H.symm
      exact hl (e.trans (congrArg some (I _ _ be)))
  have HA : owned (r h) = false → r h ∈ exterior c := by
    intro ha
    rcases H with ht|he
    · simp [ht] at ha
    · exact he
  have YA : owned (r y) = false → r y ∈ exterior c := by
    intro ha
    rcases Y with ht|he
    · simp [ht] at ha
    · exact he
  obtain ⟨lock,allow⟩ := good r R
  let raw := physicalRaw c s (pre.map r) (tail.map r) (r h) (r x) (r y)
  let t := normalize c raw
  have tr : t ∈ Strong.next c s :=
    physical_move_in_next hn' hh' hx' hy' hne' hp' E' O' hall' HA YA lock allow
  have admiss : ∀ a ∈ labels raw.edges, admissible c a := by
    intro a ha
    rcases labels_physical_reversal_subset hh' hx' hy' ha with rfl|rfl|he
    · exact H
    · exact Y
    · rw [← E'] at he
      exact old.live a he
  have ⟨hE,hO,hA,hU⟩ := normalize_passport c raw
    ((pre.map r).reverse ++ tail.map r) rfl rfl admiss
  let N := stableNormalizeName raw
  have hM : ((pre.map r).reverse ++ tail.map r).map N =
      (pre.reverse ++ tail).map (N ∘ r) := by
    rw [← List.map_reverse,← List.map_append,List.map_map]
  rw [hM] at hE hO hU
  have NR : StableMap c N := ⟨stableNormalizeName_inj raw,stableNormalizeName_owned raw,
    fun _ ha => stableNormalizeName_known c raw ha⟩
  refine ⟨N ∘ r,r,t,R.comp NR,R,tr,⟨hE,hO,hA,hU⟩,rfl,?_⟩
  intro a ha
  have cap : 2 ≤ ((pre.map r).reverse ++ tail.map r).length := by
    have H := StrongProjection.length_two_of_head_ne_last _ _ _ hh' hx' hne'
    simp only [List.length_append,List.length_reverse]
    omega
  obtain ⟨ps,psP⟩ := physicalPackets_exists protects ((pre.map r).reverse ++ tail.map r)
  have he := physicalGraph_fromPackets psP
  have pf := StrongPhysicalVisit.physical_packet_visit_exact c ps raw.fee s.visits _
    _ (r x) a psP hx' cap (owned_Q a ha)
  dsimp only at pf
  have hr : r x = a ↔ x = a := by
    have ka := K _ (Q_known c a ha)
    exact ⟨fun ne => I _ _ (ne.trans ka.symm),fun e => e.symm ▸ ka⟩
  have rawEq : raw = ⟨fromPackets ps,
      if owned (r x) then ((pre.map r).reverse ++ tail.map r).filter
         ((labels (fromPackets ps)).contains ·) else [],
      raw.fee,s.visits⟩ := by
    simp [raw,physicalRaw,physicalOrder_reversal hx',he,projectedWord]
  change a ∈ (normalize c raw).visits ↔ _
  rwa [rawEq, ← hr]


theorem physicalGraph_is_protected (xs : List Nat) (a b : Nat)
    (h : (a,b) ∈ physicalGraph xs) : owned a = true ∨ owned b = true := by
  obtain ⟨⟨u,v⟩,hp,he⟩ := List.mem_map.mp ((physicalGraph_perm (xs:=xs)).mem_iff.mp h)
  have ho : owned u = true ∨ owned v = true :=
    Bool.or_eq_true_iff.mp (List.mem_filter.mp hp).2
  rcases Nat.le_total u v with uv|vu
  · simp [edge,Nat.min_eq_left uv,Nat.max_eq_right uv] at he
    simpa [he.1,he.2] using ho
  · simp [edge,Nat.min_eq_right vu,Nat.max_eq_left vu] at he
    simpa [he.1,he.2] using ho.symm

def AtlasTotal (c : Config) (ks : List (Cut Nat)) : Int :=
  rawTotal atlasIncidence (atlasI c) atlasT ks

def AtlasReserve (c : Config) (xs : List Nat) : Int :=
  adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs

structure RenameAccounting (c : Config) : Prop where
  fee : ∀ (r : Nat → Nat), StableMap c r → ∀ h x y,
    physicalFee c (r h) (r x) (r y) = physicalFee c h x y
  reserve : ∀ (r : Nat → Nat), StableMap c r → ∀ xs,
    AtlasReserve c (xs.map r) = AtlasReserve c xs
  lock : ∀ (r : Nat → Nat), StableMap c r → ∀ x y,
    (protectedOld (r x) (r y)).any (locked c) = (protectedOld x y).any (locked c)

theorem physical_prefix_atlas_budget
    {c : Config} (ac : RenameAccounting c) {init now goal : List Nat}
    {pre post : List (Cut Nat)}
    (tr1 : CutTrace init now pre) (tr2 : CutTrace now goal post)
    (hinit : AtlasReserve c init = 0) (hgoal : AtlasReserve c goal = 0)
    (hb : AtlasTotal c (pre++post) ≤ c.budget)
    (s : State) (r : Nat → Nat) (hr : StableMap c r)
    (hgraph : s.edges = physicalGraph (now.map r))
    (hfee : (s.fee : Int) = AtlasTotal c pre) :
    allowed c s = true ∧
      ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤ s.fee := by
  obtain ⟨H,V⟩ := physical_prefix_reserve tr1 tr2 atlasIncidence (atlasI c) atlasT
    atlasIncidence_symm (atlasI_symm c) atlasT_symm atlasIncidence_nonneg hinit hgoal c.budget hb
  have E := ac.reserve r hr now
  have A : AtlasReserve c (now.map r) ≤ AtlasReserve c now := E ▸ Int.le_refl _
  refine ⟨physical_atlas_allowed_of_fee c s _ hgraph hfee A H,?_⟩
  apply Int.ofNat_le.mp
  rw [hgraph,← physical_reserve_eq_graph c (now.map r),hfee]
  change AtlasReserve c (now.map r) ≤ _
  rw [E]
  exact V

theorem physical_prefix_two_ghosts
    {c : Config} (ac : RenameAccounting c) {init now goal : List Nat}
    {pre post : List (Cut Nat)}
    (tr1 : CutTrace init now pre) (tr2 : CutTrace now goal post)
    (hinit : AtlasReserve c init = 0) (hgoal : AtlasReserve c goal = 0)
    (hbudget : c.budget ≤ 4) (hb : AtlasTotal c (pre++post) ≤ c.budget)
    (s : State) (r : Nat → Nat) (hr : StableMap c r)
    (hgraph : s.edges = physicalGraph (now.map r))
    (hfee : (s.fee : Int) = AtlasTotal c pre) :
    (activeGhosts s).length ≤ 2 := by
  obtain ⟨A,P⟩ := physical_prefix_atlas_budget ac tr1 tr2 hinit hgoal hb s r hr hgraph hfee
  refine activeGhosts_le_two c s (fun a b ha => ?_) P A hbudget
  rw [hgraph] at ha
  exact physicalGraph_is_protected _ a b ha


theorem appendCutTrace {α : Type} {a b d : List α} {us vs : List (Cut α)}
    (p : CutTrace a b us) (q : CutTrace b d vs) : CutTrace a d (us++vs) := by
  induction p with
  | nil => exact q
  | cons h x y _ ih => exact CutTrace.cons h x y (ih q)

/-- Induction over the original physical tape. The physical tape is never
reinterpreted when anonymous names change, and the total fee bound supplies
all local budget and freshness tests. -/
theorem lift_physical_trace
    {c : Config} (ac : RenameAccounting c) {init now goal : List Nat}
    {pre post : List (Cut Nat)}
    (tr1 : CutTrace init now pre) (tr2 : CutTrace now goal post)
    (hinit : AtlasReserve c init = 0) (hgoal : AtlasReserve c goal = 0)
    (hbudget : c.budget ≤ 4) (hb : AtlasTotal c (pre++post) ≤ c.budget)
    (hn : now.Nodup)
    (hall : ∀ a ∈ Q, a ∈ now ∧ now.getLast? ≠ some a)
    (nontrivial : ∀ k ∈ post, k.oldHead ≠ k.pivot)
    (noLock : ∀ k ∈ post, (protectedOld k.pivot k.below).any (locked c) = false)
    (s : State) (r : Nat → Nat) (hr : StableMap c r)
    (hp : Passport c s (now.map r))
    (hfee : (s.fee : Int) = AtlasTotal c pre)
    (hre : Reach c s) (seed : ∀ a ∈ Q, a ∈ s.visits → a ∈ c.need) :
    ∃ (t : State) (f : Nat → Nat), StableMap c f ∧ Reach c t ∧
      Passport c t (goal.map f) ∧ (t.fee : Int) = AtlasTotal c (pre++post) ∧
      (∀ a ∈ Q, a ∈ t.visits ↔ a ∈ s.visits ∧ a ∈ c.need ∨
        (∃ k ∈ post, k.pivot = a) ∧ a ∈ c.need) := by
  revert pre s r
  induction tr2 with
  | nil a =>
    intro pre tr1 hb s r hr hp hf hre seed
    refine ⟨s,r,hr,hre,hp,by simpa using hf,?_⟩
    intro x hQ
    simpa using seed x hQ
  | @cons a b zs k ks hh hx hy tail ih =>
    intro pre tr1 hb s r hr hp hf hre seed
    have Cut := CutTrace.cons hh hx hy (CutTrace.nil (a.reverse++b))
    have pp := appendCutTrace tr1 Cut
    have Hnext : AtlasTotal c ((pre++[k])++ks) ≤ c.budget := by simpa [List.append_assoc] using hb
    have hn' := ((List.reverse_perm a).append_right b).nodup_iff.mpr hn
    have all' : ∀ v ∈ Q, v ∈ a.reverse++b ∧ (a.reverse++b).getLast? ≠ some v := by
      intro v hv
      obtain ⟨m,l⟩ := hall v hv
      refine ⟨((List.reverse_perm a).append_right b).mem_iff.mpr m,?_⟩
      have hb₀ : b.getLast? ≠ none := by
        obtain ⟨d,rfl⟩ := List.head?_eq_some_iff.mp hy
        simp
      rw [List.getLast?_append] at l ⊢
      cases e : b.getLast? with
      | none => exact (hb₀ e).elim
      | some z => simpa [e,Option.or] using l
    have hnextFee : AtlasTotal c (pre++[k]) = AtlasTotal c pre +
        (physicalFee c k.oldHead k.pivot k.below : Int) := by
      unfold AtlasTotal
      rw [rawTotal_append, rawTotal_cons, ← atlas_physicalFee_rawStep]
      simp [rawTotal,delWeight,addWeight]
    have hhR : (a.map r).head? = some (r k.oldHead) := by simp [List.head?_map,hh]
    have hxR : (a.map r).getLast? = some (r k.pivot) := by simp [List.getLast?_map,hx]
    have hyR : (b.map r).head? = some (r k.below) := by simp [List.head?_map,hy]
    have hnR : (a.map r ++ b.map r).Nodup := by
      rw [← List.map_append,List.Nodup,List.pairwise_map]
      exact hn.imp (fun ne v => ne (hr.inj _ _ v))
    have passportR : Passport c s (a.map r ++ b.map r) := by
      simpa only [List.map_append] using hp
    have hallR : ∀ v ∈ Q, v ∈ a.map r ++ b.map r ∧
        (a.map r ++ b.map r).getLast? ≠ some v := by
      intro v hv
      have kr := hr.known _ (Q_known c v hv)
      obtain ⟨hm,hl⟩ := hall v hv
      rw [← List.map_append]
      refine ⟨List.mem_map.mpr ⟨v,hm,kr⟩,?_⟩
      rw [List.getLast?_map]
      cases he : (a++b).getLast? with
      | none => simp
      | some a =>
        intro h
        have h' := (Option.some.inj h).trans kr.symm
        exact hl (he.trans (congrArg some (hr.inj _ _ h')))
    have lift : ∃ (q : Nat → Nat) (u : State), StableMap c q ∧ Reach c u ∧
        Passport c u ((a.reverse++b).map q) ∧ (u.fee : Int) = AtlasTotal c (pre++[k]) ∧
        (∀ v ∈ Q, v ∈ u.visits ↔ v ∈ c.need ∧ (k.pivot = v ∨ v ∈ s.visits)) := by
      by_cases marked : protects k.pivot k.below = true ∨ protects k.oldHead k.below = true
      · have markR : protects (r k.pivot) (r k.below) = true ∨
            protects (r k.oldHead) (r k.below) = true := by simpa [protects,hr.own] using marked
        have hnex : r k.oldHead ≠ r k.pivot :=
          fun v => nontrivial k (by simp) (hr.inj _ _ v)
        have hN := physical_prefix_two_ghosts ac tr1 (CutTrace.cons hh hx hy tail)
          hinit hgoal hbudget hb s r hr hp.graph hf
        have good (z : Nat → Nat) (hz : StableMap c z) :
            (protectedOld (z (r k.pivot)) (z (r k.below))).any (locked c) = false ∧
            allowed c (physicalRaw c s ((a.map r).map z) ((b.map r).map z)
              (z (r k.oldHead)) (z (r k.pivot)) (z (r k.below))) = true := by
          let w := z ∘ r
          have hw := hr.comp hz
          have hl := (ac.lock w hw k.pivot k.below).trans (noLock k (by simp))
          refine ⟨hl,?_⟩
          let out := physicalRaw c s ((a.map r).map z) ((b.map r).map z)
            (z (r k.oldHead)) (z (r k.pivot)) (z (r k.below))
          have hgr : out.edges = physicalGraph ((a.reverse++b).map w) := by
            simp only [out,w,physicalRaw,List.map_map,List.map_append,List.map_reverse]
          have hfee : (out.fee : Int) = AtlasTotal c (pre++[k]) := by
            change (↑(s.fee + physicalFee c (w k.oldHead) (w k.pivot) (w k.below)) : Int) = _
            rw [Int.natCast_add,hf,hnextFee,ac.fee w hw]
          exact (physical_prefix_atlas_budget ac pp tail hinit hgoal Hnext out w hw hgr hfee).1
        obtain ⟨q,q₀,u,hq,hq₀,reach,pass,fee,seen⟩ :=
          passportR.lift_live hnR hhR hxR hyR hnex markR hallR hN good
        refine ⟨q ∘ r,u,hr.comp hq,Reach.step hre reach,?_,?_,?_⟩
        · simpa only [← List.map_reverse,← List.map_append,List.map_map] using pass
        · have e := ac.fee (q₀ ∘ r) (hr.comp hq₀) k.oldHead k.pivot k.below
          rw [fee,Int.natCast_add,hf,hnextFee]
          exact congrArg (fun n : Nat => AtlasTotal c pre + (n : Int)) e
        · intro v hv
          have qk := hr.known _ (Q_known c v hv)
          have vEq : r k.pivot = v ↔ k.pivot = v :=
            ⟨fun h => hr.inj _ _ (h.trans qk.symm),fun h => h.symm ▸ qk⟩
          simpa only [vEq] using seen v hv
      · have hO : protects k.pivot k.below = false :=
          Bool.eq_false_iff.mpr (fun h => marked (Or.inl h))
        have hA : protects k.oldHead k.below = false :=
          Bool.eq_false_iff.mpr (fun h => marked (Or.inr h))
        have oR : protects (r k.pivot) (r k.below) = false := by simpa [protects,hr.own] using hO
        have aR : protects (r k.oldHead) (r k.below) = false := by simpa [protects,hr.own] using hA
        have ppR := physical_raw_stutter (c:=c) hhR hxR hyR oR aR passportR.graph passportR.order
        have Ea : s.edges = physicalGraph ((a.reverse++b).map r) := by
          simpa only [physicalRaw,List.map_append,List.map_reverse] using (congrArg State.edges ppR).symm
        have Oa : s.order = physicalOrder ((a.reverse++b).map r) := by
          simpa only [physicalRaw,List.map_append,List.map_reverse] using (congrArg State.order ppR).symm
        have U : ∀ v ∈ ghosts, v ∈ (a.reverse++b).map r → v ∈ labels s.edges := by
          intro v hv vm
          exact hp.unused v hv ((((List.reverse_perm a).append_right b).map r).mem_iff.mp vm)
        have fee0 : physicalFee c k.oldHead k.pivot k.below = 0 := by
          simp [physicalFee,protectedOld,hO,hA]
        refine ⟨r,s,hr,hre,⟨Ea,Oa,hp.live,U⟩,?_,?_⟩
        · rw [hnextFee,fee0]
          simpa using hf
        · intro v hv
          have hnv := (StrongPhysicalVisit.exterior_stutter_does_not_visit _ _ _ _
            (owned_Q v hv) hO hA).2
          constructor
          · intro h
            exact ⟨seed v hv h,Or.inr h⟩
          · intro h
            exact h.2.resolve_left hnv
    obtain ⟨q,u,hq,hur,pass,hf',vis⟩ := lift
    have seed' (a) (ha : a ∈ Q) (h : a ∈ u.visits) : a ∈ c.need := ((vis a ha).mp h).1
    obtain ⟨t,f,hs,reach,pas,hfee,seen⟩ := ih hgoal hn' all'
      (fun z hz => nontrivial z (by simp [hz]))
      (fun z hz => noLock z (by simp [hz])) pp Hnext u q hq pass hf' hur seed'
    refine ⟨t,f,hs,reach,pas,by simpa [List.append_assoc] using hfee,?_⟩
    intro v hv
    have P : (∃ h ∈ k::ks, h.pivot = v) ↔ k.pivot = v ∨ ∃ h ∈ ks, h.pivot = v := by
      constructor
      · rintro ⟨h,hh,he⟩
        rcases List.mem_cons.mp hh with rfl|mem
        · exact Or.inl he
        · exact Or.inr ⟨h,mem,he⟩
      · rintro (he|⟨h,hm,he⟩)
        · exact ⟨k,by simp,he⟩
        · exact ⟨h,by simp [hm],he⟩
    rw [seen v hv,vis v hv,P]
    constructor
    · rintro (⟨⟨need,hv'⟩,_⟩|⟨kv,need⟩)
      · rcases hv' with hk|hm
        · exact Or.inr ⟨Or.inl hk,need⟩
        · exact Or.inl ⟨hm,need⟩
      · exact Or.inr ⟨Or.inr kv,need⟩
    · rintro (⟨seed,need⟩|⟨kv,need⟩)
      · exact Or.inl ⟨⟨need,Or.inr seed⟩,need⟩
      · rcases kv with hk|hm
        · exact Or.inl ⟨⟨need,Or.inl hk⟩,need⟩
        · exact Or.inr ⟨hm,need⟩


theorem stableStamp {c : Config} {ren : Nat → Nat} (h : StableMap c ren) :
    StrongRankClassification.StampPreserving c ren := ⟨h.inj,h.known,h.own⟩

theorem actualRenameAccounting (c : Config) : RenameAccounting c := by
  constructor
  · intro r hr h x y
    exact StrongRankClassification.atlas_physicalFee_rename c r (stableStamp hr) h x y
  · intro r hr xs
    exact StrongRankClassification.reserve_rename c r (stableStamp hr) xs
  · intro r hr x y
    have H : protects (r x) (r y) = protects x y := by simp [protects,hr.own]
    unfold protectedOld
    rw [H]
    cases h : protects x y
    · rfl
    · simp [StrongRankClassification.locked_rename c r (stableStamp hr) x y]


theorem useCut_normalized {c : Config} {s t : State} {a : List Nat} {x y : Nat}
    {old : Option Edge} {cut : Nat} (h : useCut c s a x y old cut = some t) :
    ∃ raw, t = normalize c raw := by
  cases eo : a.head? with
  | none => simp [useCut,eo,bind,Option.bind] at h
  | some hd =>
    cases old <;> simp only [useCut,eo,bind,Option.bind] at h
    all_goals
      repeat first
      | exact ⟨_,(Option.some.inj h).symm⟩
      | contradiction
      | split at h

theorem cuts_normalized {c : Config} {s t : State} {a : List Nat} (h : t ∈ cuts c s a) :
    ∃ raw, t = normalize c raw := by
  unfold cuts at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨⟨x,y⟩,i⟩,_,H⟩ := List.mem_filterMap.mp h
    dsimp only at H
    split at H
    · exact useCut_normalized H
    · contradiction
  · split at h
    · simp at h
    · obtain ⟨y,_,H⟩ := List.mem_filterMap.mp h
      split at H
      · contradiction
      · exact useCut_normalized H

theorem reach_normalized {c : Config} {s : State} (h : Reach c s) :
    ∃ raw, s = normalize c raw := by
  cases h with
  | root => exact ⟨_,rfl⟩
  | @step p s hp h =>
    unfold Strong.next at h
    split at h
    · simp at h
    · split at h
      · obtain ⟨l,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h|h
        · exact cuts_normalized h
        · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
          exact cuts_normalized h
      · exact cuts_normalized h

theorem goal_visits_eq {c : Config} {s : State} (h : Reach c s)
    (hs : c.need.mergeSort = c.need)
    (hv : ∀ a ∈ c.need, a ∈ s.visits) : s.visits = c.need := by
  obtain ⟨raw,rfl⟩ := reach_normalized h
  rw [← hs]
  change ((c.need.filter fun x => raw.order.head? == some x || raw.visits.contains x).mergeSort) = _
  congr 1
  apply List.filter_eq_self.mpr
  intro a ha
  have H := ((StrongPhysicalVisit.normalize_visit_iff c raw a).mp (hv _ ha)).2
  simpa [Bool.or_eq_true] using H

theorem source_reserve_zero (c : Config) (xs : List Nat)
    (h : physicalGraph xs = initial c) : AtlasReserve c xs = 0 := by
  unfold AtlasReserve
  rw [physical_reserve_eq_graph c xs,h]
  have F : (initial c).filter (fun e => !(canonical c).contains e) = [] :=
    List.filter_eq_nil_iff.mpr (fun e he => by
      have hh : e ∈ canonical c := List.mem_append.mpr (Or.inl he)
      simpa using hh)
  rw [F]
  rfl

theorem target_reserve_zero (c : Config) (xs : List Nat)
    (h : physicalGraph xs = target) : AtlasReserve c xs = 0 := by
  unfold AtlasReserve
  rw [physical_reserve_eq_graph c xs,h]
  have F : target.filter (fun e => !(canonical c).contains e) = [] :=
    List.filter_eq_nil_iff.mpr (fun e he => by
      have hh : e ∈ canonical c := List.mem_append.mpr (Or.inr he)
      simpa using hh)
  rw [F]
  rfl

theorem easy_start_passport (c : Config) (xs : List Nat)
    (rawGraph : physicalGraph xs = initial c)
    (rawOrder : physicalOrder xs = []) :
    let raw : State := ⟨initial c, [], 0, []⟩
    let r := stableNormalizeName raw
    StableMap c r ∧ Passport c (start c) (xs.map r) := by
  let raw : State := ⟨initial c, [], 0, []⟩
  have hA : ∀ a ∈ labels raw.edges, admissible c a := by
    intro a ha
    apply known_admissible c
    simp only [labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap] at ha ⊢
    obtain ⟨e,he,hm⟩ := ha
    exact ⟨e,List.mem_append.mpr (Or.inl he),hm⟩
  have ⟨E,O,A,U⟩ := normalize_passport c raw xs rawGraph.symm rawOrder.symm hA
  exact ⟨⟨stableNormalizeName_inj raw,stableNormalizeName_owned raw,
    fun _ ha => stableNormalizeName_known c raw ha⟩,⟨E,O,A,U⟩⟩


theorem target_endpoint (c : Config) (s : State) (xs : List Nat) (r : Nat → Nat)
    (hr : StableMap c r) (P : Passport c s (xs.map r))
    (he : physicalGraph xs = target) (ho : physicalOrder xs = []) :
    s.edges = target ∧ s.order = [] := by
  have K : ∀ a ∈ labels (physicalGraph xs), r a = a := by
    intro a ha
    apply hr.known
    rw [he] at ha
    simp only [labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap] at ha ⊢
    obtain ⟨e,he,hm⟩ := ha
    exact ⟨e,List.mem_append.mpr (Or.inr he),hm⟩
  have ⟨E,O⟩ := proj_fixes_of_labels_fixed xs r (fun a _ => hr.own a)
    (fun a b _ _ h => hr.inj a b h) K
  exact ⟨P.graph.trans (E.trans he),P.order.trans (O.trans ho)⟩

end Pancake.StrongPhysicalInduction
