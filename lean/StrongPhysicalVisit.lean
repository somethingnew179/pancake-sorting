import StrongPackets
import GhostTransport
import StrongPhysicalEdit
import StrongProjection

namespace Pancake.StrongPhysicalVisit

open Strong

theorem filter_twice_of_subset {α : Type} (p q : α → Bool) (xs : List α)
    (hs : ∀ x ∈ xs, q x = true → p x = true) :
    (xs.filter p).filter q = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have htail := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    cases hp : p a <;> cases hq : q a
    · simpa [List.filter_cons, hp, hq] using htail
    · have h := hs a List.mem_cons_self hq
      simp [hp] at h
    · simpa [List.filter_cons, hp, hq] using htail
    · simp [List.filter_cons, hp, hq, htail]

theorem projected_reverse_refilter
    (p q : Nat → Bool) (pre suf : List Nat)
    (hs : ∀ x ∈ pre.reverse ++ suf, q x = true → p x = true) :
    let a := pre.filter p ++ suf.filter p
    let i := (pre.filter p).length
    (((a.take i).reverse ++ a.drop i).filter q) = (pre.reverse ++ suf).filter q := by
  dsimp only
  simp only [List.take_left, List.drop_left]
  rw [← List.filter_reverse, ← List.filter_append]
  exact filter_twice_of_subset _ _ _ hs

theorem normalize_visit_iff (c : Config) (raw : State) (v : Label) :
    v ∈ (normalize c raw).visits ↔
      v ∈ c.need ∧ (raw.order.head? = some v ∨ v ∈ raw.visits) := by
  change v ∈ (c.need.filter fun x => raw.order.head? == some x ||
    raw.visits.contains x).mergeSort ↔ _
  simp [List.mem_filter, Bool.or_eq_true]

theorem useCut_of_guards (c : Config) (s : State) (a : List Label)
    (h x y : Label) (old : Option Edge) (i : Nat)
    (hh : a.head? = some h)
    (hl : old.any (locked c) = false)
    (ha : let E := match old with | none => s.edges | some e => s.edges.erase e
          ((owned h || owned y) && E.contains (edge h y)) = false)
    (E' : List Edge)
    (he : E' =
      let E := match old with | none => s.edges | some e => s.edges.erase e
      if owned h || owned y then sortEdges (edge h y :: E) else E)
    (hm : E' ≠ s.edges) :
    let raw : State := ⟨E',
      if owned x then (((a.take i).reverse ++ a.drop i).filter ((labels E').contains ·)) else [],
      s.fee + ((old.map (delCost c)).getD 0 + (if owned h || owned y then addCost c (edge h y) else 0)),
      s.visits⟩
    useCut c s a x y old i = if allowed c raw then some (normalize c raw) else none := by
  dsimp only at he ha ⊢
  subst E'
  cases old <;> simp_all [useCut, bind, Option.bind]

/-- In a represented protected cut the pivot is the physical next head.
Filtering twice yields the same new stored order as filtering the physical
post-move stack directly. This handles both owned and exterior pivots. -/
theorem protected_raw_order
    (E' : List Edge) (p : Nat → Bool) (pre suf : List Nat) (x : Nat)
    (hs : ∀ v ∈ pre.reverse ++ suf, (labels E').contains v = true → p v = true) :
    let a := pre.filter p ++ suf.filter p
    let i := (pre.filter p).length
    (if owned x then (((a.take i).reverse ++ a.drop i).filter ((labels E').contains ·)) else []) =
    (if owned x then (pre.reverse ++ suf).filter ((labels E').contains ·) else []) := by
  dsimp only
  rw [projected_reverse_refilter p ((labels E').contains ·) pre suf hs]

/-- Normalization records only requested visits, exactly when the physical new
head is that requested owned vertex (or the visit was already recorded). -/
theorem normalize_physical_visit
    (c : Config) (E' : List Edge) (fee : Nat) (visited : List Label)
    (pre suf : List Label) (pivot v : Label)
    (hx : pre.getLast? = some pivot)
    (hlive : owned pivot = true → (labels E').contains pivot = true)
    (hown : owned v = true) :
    let raw : State := ⟨E',
      if owned pivot then (pre.reverse ++ suf).filter ((labels E').contains ·) else [],
      fee, visited⟩
    v ∈ (normalize c raw).visits ↔
      v ∈ c.need ∧ (pivot = v ∨ v ∈ visited) := by
  dsimp only
  rw [normalize_visit_iff]
  obtain ⟨ini, rfl⟩ := List.getLast?_eq_some_iff.mp hx
  cases ho : owned pivot
  · have hn : pivot ≠ v := by
      intro h; rw [h, hown] at ho; contradiction
    simp [ho, hn]
  · have hp := hlive ho
    exact by simp [ho, List.contains_iff_mem.mp hp, List.reverse_append]

open StrongPackets

theorem labels_contains_left_of_edge {E : List Edge} {a b : Label}
    (hm : edge a b ∈ E) : (labels E).contains a = true := by
  apply List.contains_iff_mem.mpr
  simp only [labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap]
  refine ⟨edge a b, hm, ?_⟩
  rcases Nat.le_total a b with h | h
  · simp [edge, Nat.min_eq_left h]
  · simp [edge, Nat.max_eq_left h]

theorem protected_physical_head_live {xs : List Label} {ps : List (List Label)}
    {x : Label} (hp : PhysicalPackets protects xs ps)
    (hx : xs.head? = some x) (h2 : 2 ≤ xs.length) (ho : owned x = true) :
    (labels (fromPackets ps)).contains x = true := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hx
  cases tail with
  | nil => simp at h2
  | cons y ys =>
    have hpair : (x,y) ∈ protectedPairs protects (x :: y :: ys) := by
      simp [protectedPairs, adjacent, protects, ho]
    rw [hp.pairs] at hpair
    obtain ⟨r, hr, hpair⟩ := List.mem_flatMap.mp hpair
    exact labels_contains_left_of_edge (mem_fromPackets.mpr ⟨r, hr, Or.inl hpair⟩)

theorem protected_cut_exact
    (c : Config) (s : State) (p : Label → Bool)
    (pre suf : List Label) (h x y : Label)
    (hh : (pre.filter p ++ suf.filter p).head? = some h)
    (hl : locked c (edge x y) = false)
    (ha : ((owned h || owned y) && (s.edges.erase (edge x y)).contains (edge h y)) = false)
    (ps : List (List Label))
    (he : fromPackets ps =
      if owned h || owned y then sortEdges (edge h y :: s.edges.erase (edge x y))
      else s.edges.erase (edge x y))
    (hm : fromPackets ps ≠ s.edges)
    (hs : ∀ v ∈ pre.reverse ++ suf, (labels (fromPackets ps)).contains v = true → p v = true) :
    let a := pre.filter p ++ suf.filter p
    let i := (pre.filter p).length
    let raw : State := ⟨fromPackets ps,
      if owned x then (pre.reverse ++ suf).filter ((labels (fromPackets ps)).contains ·) else [],
      s.fee + (delCost c (edge x y) + (if owned h || owned y then addCost c (edge h y) else 0)),
      s.visits⟩
    useCut c s a x y (some (edge x y)) i = if allowed c raw then some (normalize c raw) else none := by
  simpa only [Option.any_some, Option.map_some, Option.getD_some,
    protected_raw_order _ p pre suf x hs] using
    useCut_of_guards c s (pre.filter p ++ suf.filter p) h x y (some (edge x y))
      (pre.filter p).length hh (by simpa using hl) ha (fromPackets ps) he hm

/-- On an exterior cut, the anonymous atlas pivot 103 is legitimate for visit
tracking: both actual and anonymous pivot are exterior, so there is no new
requested owned visit. -/
theorem exterior_cut_exact
    (c : Config) (s : State) (word : List Label) (h x y : Label)
    (hh : word.head? = some h)
    (hho : owned h = true) (hxo : owned x = false)
    (hnew : s.edges.contains (edge h y) = false)
    (ps : List (List Label))
    (he : fromPackets ps = sortEdges (edge h y :: s.edges))
    (hm : fromPackets ps ≠ s.edges) :
    let raw : State := ⟨fromPackets ps, if owned x then word else [],
      s.fee + addCost c (edge h y), s.visits⟩
    useCut c s word 103 y none 0 = if allowed c raw then some (normalize c raw) else none := by
  have ha : ((owned h || owned y) && s.edges.contains (edge h y)) = false := by rw [hnew, Bool.and_false]
  have ho : owned 103 = false := by decide
  simpa [ho, hxo, hho] using
    useCut_of_guards c s word h 103 y none 0 hh rfl ha (fromPackets ps) (by simpa [hho] using he) hm

theorem physical_packet_visit_exact
    (c : Config) (ps : List (List Label)) (fee : Nat) (visited : List Label)
    (pre suf : List Label) (pivot v : Label)
    (hp : PhysicalPackets protects (pre.reverse ++ suf) ps)
    (hx : pre.getLast? = some pivot)
    (h2 : 2 ≤ (pre.reverse ++ suf).length) (hv : owned v = true) :
    let raw : State := ⟨fromPackets ps,
      if owned pivot then (pre.reverse ++ suf).filter ((labels (fromPackets ps)).contains ·) else [],
      fee, visited⟩
    v ∈ (normalize c raw).visits ↔ v ∈ c.need ∧ (pivot = v ∨ v ∈ visited) := by
  apply normalize_physical_visit c _ fee visited pre suf pivot v hx _ hv
  intro ho
  have hh : (pre.reverse ++ suf).head? = some pivot := by
    obtain ⟨ini, rfl⟩ := List.getLast?_eq_some_iff.mp hx
    simp [List.reverse_append]
  exact protected_physical_head_live hp hh h2 ho


theorem labels_contains_iff_incident {E : List Edge} {a : Label} :
    (labels E).contains a = true ↔ ∃ e ∈ E, a = e.1 ∨ a = e.2 := by
  rw [List.contains_iff_mem]
  simp only [labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]

theorem post_edge_labels_in_projection
    (p : Label → Bool) (E E' : List Edge) (h y : Label)
    (hOld : ∀ a, (labels E).contains a = true → p a = true)
    (hh : p h = true) (hy : p y = true)
    (hUpdate : ∀ e ∈ E', e ∈ E ∨ e = edge h y) :
    ∀ a, (labels E').contains a = true → p a = true := by
  intro a ha
  obtain ⟨e, he, hj⟩ := labels_contains_iff_incident.mp ha
  rcases hUpdate e he with he' | rfl
  · exact hOld a (labels_contains_iff_incident.mpr ⟨e,he',hj⟩)
  · rcases Nat.le_total h y with hle | hle
    · simp [edge, Nat.min_eq_left hle, Nat.max_eq_right hle] at hj
      rcases hj with rfl | rfl <;> assumption
    · simp [edge, Nat.min_eq_right hle, Nat.max_eq_left hle] at hj
      rcases hj with rfl | rfl <;> assumption

theorem next_contains_stored_order_cut {c : Config} {s t : State}
    {ps : List (List Label)}
    (hp : packets s = some ps) (hs : s.order.isEmpty = false)
    (ht : t ∈ cuts c s s.order) : t ∈ next c s := by
  simpa [next, hp, hs] using ht

theorem no_protected_cut_has_exterior_heads
    (h x y : Label)
    (hold : protects x y = false) (hnew : protects h y = false) :
    owned h = false ∧ owned x = false := by
  exact ⟨(Bool.or_eq_false_iff.mp hnew).1, (Bool.or_eq_false_iff.mp hold).1⟩

/-- On an atlas stutter the physical head cannot newly witness a requested
owned vertex. This statement does not need any graph normalization. -/
theorem exterior_stutter_does_not_visit
    (h x y v : Label) (hv : owned v = true)
    (hold : protects x y = false) (hnew : protects h y = false) :
    h ≠ v ∧ x ≠ v := by
  obtain ⟨hho,hxo⟩ := no_protected_cut_has_exterior_heads h x y hold hnew
  exact ⟨fun he => by simp [he, hv] at hho, fun he => by simp [he,hv] at hxo⟩

/-- A represented nontrivial protected flip with a stored (owned-top) order
produces a genuine atlas transition, with precisely the normalized physical
post-state as successor. -/
theorem protected_stored_step
    (c : Config) (s : State) (p : Label → Bool)
    (pre suf : List Label) (h x y : Label)
    (hs : s.order = pre.filter p ++ suf.filter p)
    (hn : 2 ≤ (pre.filter p).length)
    (hh : s.order.head? = some h)
    (hx : (pre.filter p).getLast? = some x)
    (hy : (suf.filter p).head? = some y)
    (hold : edge x y ∈ s.edges)
    (hl : locked c (edge x y) = false)
    (ha : ((owned h || owned y) && (s.edges.erase (edge x y)).contains (edge h y)) = false)
    (ps qs : List (List Label)) (hps : packets s = some ps)
    (he : fromPackets qs =
      if owned h || owned y then sortEdges (edge h y :: s.edges.erase (edge x y))
      else s.edges.erase (edge x y))
    (hm : fromPackets qs ≠ s.edges)
    (hkeep : ∀ v ∈ pre.reverse ++ suf, (labels (fromPackets qs)).contains v = true → p v = true) :
    let raw : State := ⟨fromPackets qs,
      if owned x then (pre.reverse ++ suf).filter ((labels (fromPackets qs)).contains ·) else [],
      s.fee + (delCost c (edge x y) + (if owned h || owned y then addCost c (edge h y) else 0)),
      s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  have hnonempty : s.order.isEmpty = false := by
    obtain ⟨b, hb⟩ := List.head?_eq_some_iff.mp hh
    simp [hb]
  apply next_contains_stored_order_cut hps hnonempty
  have ho := protected_cut_exact c s p pre suf h x y (hs ▸ hh) hl ha qs he hm hkeep
  dsimp only at ho
  simp only [hab, if_true] at ho
  rw [hs]
  exact protectedBoundary_in_cuts hn hx hy hold ho


theorem exterior_stored_step
    (c : Config) (s : State) (h x y : Label)
    (hh : s.order.head? = some h)
    (hho : owned h = true) (hxo : owned x = false)
    (ht : y ∈ exterior c)
    (hd : (neigh s.edges y).length ≤ 1)
    (hn : ∀ a z, (a,z) ∈ s.order.zip s.order.tail → z = y → owned a = false)
    (hf : s.edges.contains (edge h y) = false)
    (ps qs : List (List Label)) (hps : packets s = some ps)
    (he : fromPackets qs = sortEdges (edge h y :: s.edges))
    (hm : fromPackets qs ≠ s.edges) :
    let raw : State := ⟨fromPackets qs, [],
      s.fee + addCost c (edge h y), s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  have hnonempty : s.order.isEmpty = false := by
    obtain ⟨b, hb⟩ := List.head?_eq_some_iff.mp hh
    simp [hb]
  apply next_contains_stored_order_cut hps hnonempty
  have ho := exterior_cut_exact c s s.order h x y hh hho hxo hf qs he hm
  dsimp only at ho
  simp only [hxo, Bool.false_eq_true, if_false, hab, if_true] at ho
  exact exteriorBoundary_in_cuts hh hho ht hd hn ho

theorem protected_external_top_step
    (c : Config) (s : State) (p : Label → Bool)
    (pre suf : List Label) (h x y : Label)
    (hs : s.order.isEmpty = true)
    (hn : 2 ≤ (pre.filter p).length)
    (hh : (pre.filter p ++ suf.filter p).head? = some h)
    (hx : (pre.filter p).getLast? = some x)
    (hy : (suf.filter p).head? = some y)
    (hold : edge x y ∈ s.edges)
    (hl : locked c (edge x y) = false)
    (ha : ((owned h || owned y) && (s.edges.erase (edge x y)).contains (edge h y)) = false)
    (ps qs : List (List Label)) (hps : packets s = some ps)
    (hword :
      let a := pre.filter p ++ suf.filter p
      a ∈ (permutations ps).flatMap oriented ∨
        ∃ b ∈ (permutations ps).flatMap oriented,
          a = h :: b ∧ h ∈ exterior c ∧ (neigh s.edges h).isEmpty = true)
    (he : fromPackets qs =
      if owned h || owned y then sortEdges (edge h y :: s.edges.erase (edge x y))
      else s.edges.erase (edge x y))
    (hm : fromPackets qs ≠ s.edges)
    (hkeep : ∀ v ∈ pre.reverse ++ suf, (labels (fromPackets qs)).contains v = true → p v = true) :
    let raw : State := ⟨fromPackets qs,
      if owned x then (pre.reverse ++ suf).filter ((labels (fromPackets qs)).contains ·) else [],
      s.fee + (delCost c (edge x y) + (if owned h || owned y then addCost c (edge h y) else 0)),
      s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only at hword ⊢
  intro hab
  have ho := protected_cut_exact c s p pre suf h x y hh hl ha qs he hm hkeep
  dsimp only at ho
  simp only [hab, if_true] at ho
  have ht := protectedBoundary_in_cuts hn hx hy hold ho
  rcases hword with hw | ⟨b,hb,hr,he,hn⟩
  · exact next_contains_external_cut hs hps hw (Or.inl ht)
  · rw [hr] at ht
    exact next_contains_external_cut hs hps hb (Or.inr ⟨h,he,hn,ht⟩)


theorem addDelete_mem_old_or_new (E : List Edge) (old : Option Edge) (h y : Label)
    (e : Edge) (he : e ∈ afterAdd (afterDelete E old) h y) :
    e ∈ E ∨ e = edge h y := by
  have hd : ∀ a ∈ afterDelete E old, a ∈ E := by
    intro a ha
    cases old with
    | none => exact ha
    | some o => exact List.erase_sublist.subset ha
  cases hp : protects h y with
  | false =>
    exact Or.inl (hd e (by simpa [afterAdd, hp] using he))
  | true =>
    have hh : e ∈ edge h y :: afterDelete E old := by simpa [afterAdd, hp, sortEdges] using he
    rcases List.mem_cons.mp hh with h | h
    · exact Or.inr h
    · exact Or.inl (hd e h)

/-- Physical simulation in the protected, owned-top branch. Exact graph update,
freshness, projected cut index, packet admissibility and post-order are all
derived from physical geometry. Classifier locking and the fee guard remain
explicit, to be supplied by the trace/prefix budget theorem. -/
theorem physical_owned_top_protected_step
    (c : Config) (s : State)
    (pre suf : List Label) (h x y : Label)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x) (hy : suf.head? = some y)
    (hne : h ≠ x) (hnd : (pre ++ suf).Nodup)
    (hho : owned h = true) (hod : protects x y = true)
    (hall : ∀ a ∈ Q, a ∈ pre ++ suf ∧ (pre ++ suf).getLast? ≠ some a)
    (hgs : s.edges = physicalGraph (pre ++ suf))
    (hos : s.order = (pre ++ suf).filter ((labels s.edges).contains ·))
    (hl : locked c (edge x y) = false) :
    let E' := physicalGraph (pre.reverse ++ suf)
    let raw : State := ⟨E',
      if owned x then (pre.reverse ++ suf).filter ((labels E').contains ·) else [],
      s.fee + (delCost c (edge x y) + addCost c (edge h y)), s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  obtain ⟨ps, hps⟩ := physicalPackets_exists protects (pre ++ suf)
  obtain ⟨qs, hqs⟩ := physicalPackets_exists protects (pre.reverse ++ suf)
  have he := physicalGraph_fromPackets hps
  have hse : s.edges = fromPackets ps := hgs.trans he
  have hqe := physicalGraph_fromPackets hqs
  let p := (labels s.edges).contains
  have hOld : edge x y ∈ s.edges :=
    List.contains_iff_mem.mp (hgs ▸ physical_protected_old_present hx hy hod)
  have hpx : p x = true := labels_contains_left_of_edge hOld
  have hpy : p y = true := @labels_contains_left_of_edge s.edges y x (by
    simpa [edge, Nat.min_comm, Nat.max_comm] using hOld)
  have hph : p h = true := by
    rw [show p h = (labels s.edges).contains h from rfl, hse]
    apply protected_physical_head_live hps
    · have hhh := List.head?_eq_some_iff.mp hh
      obtain ⟨tl, rfl⟩ := hhh
      rfl
    · have hpre := StrongProjection.length_two_of_head_ne_last pre h x hh hx hne
      simp only [List.length_append]
      omega
    · exact hho
  have hword := StrongProjection.protected_cut_order p pre suf h x y hh hx hy hne hph hpx hpy
  dsimp only at hword
  have horder : s.order = pre.filter p ++ suf.filter p := by simpa only [p, List.filter_append] using hos
  have hhorder : s.order.head? = some h := by
    rw [horder]
    obtain ⟨bins, hb⟩ := List.head?_eq_some_iff.mp hword.2.1
    simp [hb]
  have hhactual : (pre ++ suf).head? = some h := by
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hh
    rfl
  have hdeg := physical_owned_degree_guard hps hnd s hse hall (by
    intro a _
    rw [hhorder, hhactual])
  have hpack := (actual_packets_complete (hps.flatten ▸ hnd) s hse hdeg).1
  have hno : protects h y = true := by simp [protects, hho]
  have hE : fromPackets qs = sortEdges (edge h y :: s.edges.erase (edge x y)) := by
    rw [← hqe, physical_graph_reversal hh hx hy, ← hgs]
    simp [afterAdd, afterDelete, protectedOld, hod, hno]
  have hkeep : ∀ v ∈ pre.reverse ++ suf, (labels (fromPackets qs)).contains v = true → p v = true := by
    intro v _
    apply post_edge_labels_in_projection p s.edges (fromPackets qs) h y (fun _ z => z) hph hpy
    intro e hmem
    apply addDelete_mem_old_or_new s.edges (protectedOld x y) h y e
    simpa [afterAdd, afterDelete, protectedOld, hod, hno, ← hE] using hmem
  have hFresh : ((owned h || owned y) && (s.edges.erase (edge x y)).contains (edge h y)) = false := by
    have hfr := physical_new_edge_fresh hnd hh hx hy
    simpa [hho, protectedOld, hod, afterDelete, ← hgs] using hfr
  have hDiff : fromPackets qs ≠ s.edges := by
    simpa [hqe, hgs] using physical_graph_change hnd hh hx hy hne (Or.inl hod)
  have hr := protected_stored_step c s p pre suf h x y horder hword.1 hhorder hword.2.2.1
    hword.2.2.2.1 hOld hl hFresh _ qs hpack
    (by simpa [hho] using hE) hDiff hkeep
  simpa [hho, ← hqe] using hr (by simpa [hho, ← hqe] using hab)


/-- Physical simulation in the branch whose old seam is unprotected and
new seam is protected. The actual unowned pivot is invisible, justifying the
atlas anonymous pivot without a physical name for it. -/
theorem physical_owned_top_exterior_step
    (c : Config) (s : State)
    (pre suf : List Label) (h x y : Label)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x) (hy : suf.head? = some y)
    (hnd : (pre ++ suf).Nodup)
    (hho : owned h = true) (hod : protects x y = false)
    (hall : ∀ a ∈ Q, a ∈ pre ++ suf ∧ (pre ++ suf).getLast? ≠ some a)
    (hgs : s.edges = physicalGraph (pre ++ suf))
    (hos : s.order = (pre ++ suf).filter ((labels s.edges).contains ·))
    (hname : y ∈ exterior c) :
    let E' := physicalGraph (pre.reverse ++ suf)
    let raw : State := ⟨E', [], s.fee + addCost c (edge h y), s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  obtain ⟨ps, hps⟩ := physicalPackets_exists protects (pre ++ suf)
  obtain ⟨qs, hqs⟩ := physicalPackets_exists protects (pre.reverse ++ suf)
  have he := physicalGraph_fromPackets hps
  have hse : s.edges = fromPackets ps := hgs.trans he
  have hqe := physicalGraph_fromPackets hqs
  have hhactual : (pre ++ suf).head? = some h := by
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hh
    rfl
  have ⟨hxo,hyo⟩ : owned x = false ∧ owned y = false := Bool.or_eq_false_iff.mp hod
  have h2 : 2 ≤ (pre ++ suf).length := by
    have hl := List.head?_eq_some_iff.mp hh
    have hr := List.head?_eq_some_iff.mp hy
    obtain ⟨xs,hpl⟩ := hl
    obtain ⟨ys,hpr⟩ := hr
    simp [hpl,hpr]
    omega
  have hph : (labels s.edges).contains h = true := by
    rw [hse]
    exact protected_physical_head_live hps hhactual h2 hho
  have hhorder : s.order.head? = some h := by
    rw [hos]
    exact StrongProjection.kept_head _ _ _ hhactual hph
  have hdeg := physical_owned_degree_guard hps hnd s hse hall (by
    intro a _
    rw [hhorder, hhactual])
  have hpack := (actual_packets_complete (hps.flatten ▸ hnd) s hse hdeg).1
  have hno : protects h y = true := by simp [protects, hho]
  have hE : fromPackets qs = sortEdges (edge h y :: s.edges) := by
    rw [← hqe, physical_graph_reversal hh hx hy, ← hgs]
    simp [afterAdd, afterDelete, protectedOld, hod, hno]
  have hFresh : s.edges.contains (edge h y) = false := by
    have hfr := physical_new_edge_fresh hnd hh hx hy
    simpa [protectedOld, hod, afterDelete, ← hgs] using hfr
  have hne : h ≠ x := by
    intro he
    rw [he, hxo] at hho
    contradiction
  have hDiff : fromPackets qs ≠ s.edges := by
    simpa [hqe, hgs] using physical_graph_change hnd hh hx hy hne (Or.inr hno)
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hy
  have hbelow : (neigh s.edges y).length ≤ 1 := by
    rw [hse]
    exact exterior_boundary_degree hnd hps hx hxo hyo
  have hpred : ∀ a z, (a,z) ∈ s.order.zip s.order.tail → z = y → owned a = false := by
    have hword : s.order =
        (pre ++ y :: tl).filter (fun z => (endpoints (protectedPairs protects (pre ++ y :: tl))).contains z) := by
      rw [hos, hgs]
      congr 1
      funext a
      exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, labels_physicalGraph_iff])
    rw [hword]
    exact physical_exterior_no_spurious_owned_predecessor hnd hx hxo
  have hr := exterior_stored_step c s h x y hhorder hho hxo hname hbelow hpred hFresh
    _ qs hpack hE hDiff
  simpa [← hqe] using hr (by simpa [← hqe] using hab)


theorem labels_missing_neigh_empty {E : List Edge} {a : Label}
    (hna : (labels E).contains a = false) : (neigh E a).isEmpty = true := by
  apply List.isEmpty_iff.mpr
  match hh : neigh E a with
  | [] => rfl
  | b :: bs =>
    have hm : b ∈ neigh E a := by simp [hh]
    obtain ⟨⟨u,v⟩, huv, hsome⟩ := List.mem_filterMap.mp hm
    have hu : a = u ∨ a = v := by
      by_cases h₁ : u = a
      · exact Or.inl h₁.symm
      by_cases h₂ : v = a
      · exact Or.inr h₂.symm
      simp [h₁,h₂] at hsome
    have hb := labels_contains_iff_incident.mpr ⟨(u,v),huv,hu⟩
    rw [hb] at hna
    contradiction

theorem filter_keep_head_or_active (h : Label) (E : List Edge) (xs : List Label)
    (hh : xs.head? = some h) (hd : xs.Nodup) :
    let q := (labels E).contains
    let p : Label → Bool := fun v => (v == h) || q v
    if q h then xs.filter p = xs.filter q else xs.filter p = h :: xs.filter q := by
  dsimp only
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hh
  have hn := (List.nodup_cons.mp hd).1
  have htail : tail.filter (fun v => (v == h) || (labels E).contains v) =
      tail.filter ((labels E).contains ·) := by
    apply List.filter_congr
    intro x hx
    have hne : x ≠ h := fun hxh => hn (hxh ▸ hx)
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_or]
  cases hq : (labels E).contains h <;> simp only [List.filter_cons, beq_self_eq_true,
    Bool.true_or, if_true, hq, Bool.false_eq_true, if_false, htail]

/-- Physical simulation in the exterior-top and protected-old-seam branch.
The only extra name needed here is the inactive physical old head, for which
the atlas allows prepending an isolated exterior name to the packet order. -/
theorem physical_exterior_top_protected_step
    (c : Config) (s : State)
    (pre suf : List Label) (h x y : Label)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x) (hy : suf.head? = some y)
    (hne : h ≠ x) (hnd : (pre ++ suf).Nodup)
    (hho : owned h = false) (hod : protects x y = true)
    (hall : ∀ a ∈ Q, a ∈ pre ++ suf ∧ (pre ++ suf).getLast? ≠ some a)
    (hgs : s.edges = physicalGraph (pre ++ suf))
    (hos : s.order.isEmpty = true)
    (hname : (labels s.edges).contains h = false → h ∈ exterior c)
    (hl : locked c (edge x y) = false) :
    let E' := physicalGraph (pre.reverse ++ suf)
    let raw : State := ⟨E',
      if owned x then (pre.reverse ++ suf).filter ((labels E').contains ·) else [],
      s.fee + (delCost c (edge x y) + (if owned h || owned y then addCost c (edge h y) else 0)),
      s.visits⟩
    allowed c raw = true → normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  obtain ⟨ps, hps⟩ := physicalPackets_exists protects (pre ++ suf)
  obtain ⟨qs, hqs⟩ := physicalPackets_exists protects (pre.reverse ++ suf)
  have he := physicalGraph_fromPackets hps
  have hse : s.edges = fromPackets ps := hgs.trans he
  have hqe := physicalGraph_fromPackets hqs
  have hhactual : (pre ++ suf).head? = some h := by
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hh
    rfl
  let q := (labels s.edges).contains
  let p : Label → Bool := fun a => (a == h) || q a
  have hOld : edge x y ∈ s.edges :=
    List.contains_iff_mem.mp (hgs ▸ physical_protected_old_present hx hy hod)
  have hpx : p x = true := by
    simp only [p, q, labels_contains_left_of_edge hOld, Bool.or_true]
  have hpy : p y = true := by
    have hyq := @labels_contains_left_of_edge s.edges y x (by
      simpa [edge, Nat.min_comm, Nat.max_comm] using hOld)
    simp only [p, q, hyq, Bool.or_true]
  have hph : p h = true := by simp [p]
  have hc := StrongProjection.protected_cut_order p pre suf h x y hh hx hy hne hph hpx hpy
  dsimp only at hc
  have hwordhead : (pre.filter p ++ suf.filter p).head? = some h := by
    rw [List.head?_append, hc.2.1]
    rfl
  have hdeg := physical_owned_degree_guard hps hnd s hse hall (by
    intro a ha
    have hna : h ≠ a := by
      intro hh
      rw [hh, owned_Q a ha] at hho
      contradiction
    rw [List.isEmpty_iff.mp hos, hhactual]
    simp [hna])
  obtain ⟨hpack,hw⟩ := actual_packets_complete (hps.flatten ▸ hnd) s hse hdeg
  have hproj : (pre ++ suf).filter q = ps.flatten.filter
      (fun a => (endpoints (ps.flatMap adjacent)).contains a) := by
    rw [hps.flatten]
    congr 1
    funext a
    change (labels s.edges).contains a = (endpoints (ps.flatMap adjacent)).contains a
    rw [hgs, ← hps.pairs]
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, labels_physicalGraph_iff])
  have hfilter := hps.filtered hnd
  rw [hps.pairs, ← hps.flatten] at hfilter
  have hwq : (pre ++ suf).filter q ∈ (permutations (packetPieces (fromPackets ps))).flatMap oriented := by
    simpa only [hproj, hfilter] using hw
  have hpq := filter_keep_head_or_active h s.edges (pre ++ suf) hhactual hnd
  have hword :
      pre.filter p ++ suf.filter p ∈ (permutations (packetPieces (fromPackets ps))).flatMap oriented ∨
      ∃ b ∈ (permutations (packetPieces (fromPackets ps))).flatMap oriented,
        pre.filter p ++ suf.filter p = h :: b ∧ h ∈ exterior c ∧ (neigh s.edges h).isEmpty = true := by
    rw [← List.filter_append]
    cases hq : q h with
    | false =>
      apply Or.inr
      refine ⟨_, hwq, ?_, hname hq, labels_missing_neigh_empty hq⟩
      simpa only [p, q, hq, Bool.false_eq_true, if_false] using hpq
    | true =>
      apply Or.inl
      have hhq : (pre ++ suf).filter p = (pre ++ suf).filter q := by
        simpa only [p, q, hq, if_true] using hpq
      rwa [hhq]
  have hE : fromPackets qs =
      if owned h || owned y then sortEdges (edge h y :: s.edges.erase (edge x y))
      else s.edges.erase (edge x y) := by
    rw [← hqe, physical_graph_reversal hh hx hy, ← hgs]
    simp only [afterAdd, afterDelete, protectedOld, hod, if_true]
    rfl
  have hkeep : ∀ v ∈ pre.reverse ++ suf, (labels (fromPackets qs)).contains v = true → p v = true := by
    intro v _
    apply post_edge_labels_in_projection p s.edges (fromPackets qs) h y
      (fun a ha => by simp only [p, q, ha, Bool.or_true]) hph hpy
    intro e hmem
    apply addDelete_mem_old_or_new s.edges (protectedOld x y) h y e
    rwa [← hqe, physical_graph_reversal hh hx hy, ← hgs] at hmem
  have hFresh : ((owned h || owned y) && (s.edges.erase (edge x y)).contains (edge h y)) = false := by
    have hfr := physical_new_edge_fresh hnd hh hx hy
    simp only [protectedOld, hod, if_true, afterDelete, ← hgs] at hfr
    rw [hfr, Bool.and_false]
  have hDiff : fromPackets qs ≠ s.edges := by
    simpa [hqe, hgs] using physical_graph_change hnd hh hx hy hne (Or.inl hod)
  have hr := protected_external_top_step c s p pre suf h x y hos hc.1 hwordhead
    hc.2.2.1 hc.2.2.2.1 hOld hl hFresh _ qs hpack hword hE hDiff hkeep
  simpa only [← hqe] using hr (by simpa only [← hqe] using hab)


def physicalOrder (xs : List Label) (head : Label) : List Label :=
  if owned head then xs.filter ((labels (physicalGraph xs)).contains ·) else []

def moveFee (c : Config) (h x y : Label) : Nat :=
  ((protectedOld x y).map (delCost c)).getD 0 + (if protects h y then addCost c (edge h y) else 0)

def physicalSuccessor (c : Config) (s : State) (post : List Label) (h x y : Label) : State :=
  ⟨physicalGraph post, physicalOrder post x, s.fee + moveFee c h x y, s.visits⟩

/-- Strong atlas one-step lifting for an already named physical stack. The
semantic obligations (palette for fresh relevant names, locked edges and
running budget) are explicit and separated from geometry. A flip which does
not edit any protected edge has exactly the same raw state. -/
theorem physical_step_geometry
    (c : Config) (s : State) (pre suf : List Label) (h x y : Label)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x) (hy : suf.head? = some y)
    (hne : h ≠ x) (hnd : (pre ++ suf).Nodup)
    (hall : ∀ a ∈ Q, a ∈ pre ++ suf ∧ (pre ++ suf).getLast? ≠ some a)
    (hgs : s.edges = physicalGraph (pre ++ suf))
    (hos : s.order = physicalOrder (pre ++ suf) h)
    (hBelow : protects x y = false → owned h = true → y ∈ exterior c)
    (hHead : owned h = false → (labels s.edges).contains h = false → h ∈ exterior c)
    (hlock : (protectedOld x y).any (locked c) = false) :
    let raw := physicalSuccessor c s (pre.reverse ++ suf) h x y
    allowed c raw = true → raw = s ∨ normalize c raw ∈ next c s := by
  dsimp only
  intro hab
  cases ho : protects x y
  · have ⟨hx0,hy0⟩ := Bool.or_eq_false_iff.mp (show (owned x || owned y) = false from ho)
    cases hh0 : owned h
    · apply Or.inl
      have ha : protects h y = false := by simp [protects, hh0, hy0]
      have hStut := physical_graph_stutter hh hx hy ho ha
      have hs : s.order = [] := by simpa [physicalOrder, hh0] using hos
      cases s
      simp only [physicalSuccessor, physicalOrder, hx0, Bool.false_eq_true, if_false,
        moveFee, protectedOld, ho, ha, Option.map_none, Option.getD_none, Nat.add_zero]
      simp_all
    · apply Or.inr
      have ha : protects h y = true := by simp [protects, hh0]
      have hp : s.order = (pre ++ suf).filter ((labels s.edges).contains ·) := by
        simpa [physicalOrder, hh0, hgs] using hos
      have hw := physical_owned_top_exterior_step c s pre suf h x y hh hx hy hnd hh0 ho
        hall hgs hp (hBelow ho hh0)
      simpa [physicalSuccessor, physicalOrder, hx0, moveFee, protectedOld, ho, ha] using
        hw (by simpa [physicalSuccessor, physicalOrder, hx0, moveFee, protectedOld, ho, ha] using hab)
  · apply Or.inr
    have hl : locked c (edge x y) = false := by simpa [protectedOld, ho] using hlock
    cases hh0 : owned h
    · have hEmpty : s.order.isEmpty = true := by simp [hos, physicalOrder, hh0]
      have hw := physical_exterior_top_protected_step c s pre suf h x y hh hx hy hne hnd hh0 ho
        hall hgs hEmpty (hHead hh0) hl
      simpa only [physicalSuccessor, physicalOrder, moveFee, protectedOld, ho, if_true,
        Option.map_some, Option.getD_some] using
        hw (by simpa only [physicalSuccessor, physicalOrder, moveFee, protectedOld, ho, if_true,
          Option.map_some, Option.getD_some] using hab)
    · have ha : protects h y = true := by simp [protects, hh0]
      have hp : s.order = (pre ++ suf).filter ((labels s.edges).contains ·) := by
        simpa [physicalOrder, hh0, hgs] using hos
      have hw := physical_owned_top_protected_step c s pre suf h x y hh hx hy hne hnd hh0 ho
        hall hgs hp hl
      simpa only [physicalSuccessor, physicalOrder, moveFee, protectedOld, ho, ha, if_true,
        Option.map_some, Option.getD_some] using
        hw (by simpa only [physicalSuccessor, physicalOrder, moveFee, protectedOld, ho, ha, if_true,
          Option.map_some, Option.getD_some] using hab)

end Pancake.StrongPhysicalVisit

#print axioms Pancake.StrongPhysicalVisit.physical_packet_visit_exact
#print axioms Pancake.StrongPhysicalVisit.physical_step_geometry
