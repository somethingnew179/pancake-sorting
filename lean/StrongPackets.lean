import StrongEnumeration

/-! Splitting a physical stack along unprotected adjacencies. -/
namespace Pancake.StrongPackets

variable {α : Type}

def adjacent : List α → List (α × α)
  | a :: (b :: tail) => (a,b) :: adjacent (b :: tail)
  | _ => []

def protectedPairs (p : α → α → Bool) (xs : List α) : List (α × α) :=
  (adjacent xs).filter (fun (a,b) => p a b)

inductive PhysicalPackets (p : α → α → Bool) : List α → List (List α) → Prop
  | nil : PhysicalPackets p [] []
  | singleton (a : α) : PhysicalPackets p [a] [[a]]
  | join {a b : α} {xs seg : List α} {rest : List (List α)}
      (h : p a b = true) (tail : PhysicalPackets p (b :: xs) ((b :: seg) :: rest)) :
      PhysicalPackets p (a :: b :: xs) ((a :: b :: seg) :: rest)
  | cut {a b : α} {xs seg : List α} {rest : List (List α)}
      (h : p a b = false) (tail : PhysicalPackets p (b :: xs) ((b :: seg) :: rest)) :
      PhysicalPackets p (a :: b :: xs) ([a] :: (b :: seg) :: rest)

theorem physicalPackets_exists (p : α → α → Bool) (xs : List α) :
    ∃ ps, PhysicalPackets p xs ps := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[[a]], .singleton a⟩
    | cons b xs =>
      obtain ⟨ps, hh⟩ := ih
      have hh' : ∃ seg rest, ps = (b :: seg) :: rest := by
        cases hh with
        | singleton => exact ⟨[],[],rfl⟩
        | join => exact ⟨_,_,rfl⟩
        | cut => exact ⟨_,_,rfl⟩
      obtain ⟨seg, rest, rfl⟩ := hh'
      cases h : p a b
      · exact ⟨_,.cut h hh⟩
      · exact ⟨_,.join h hh⟩

theorem PhysicalPackets.flatten {p : α → α → Bool} {xs : List α} {ps : List (List α)}
    (h : PhysicalPackets p xs ps) : ps.flatten = xs := by
  induction h with
  | nil => rfl
  | singleton => rfl
  | join h tail ih =>
    simp only [List.flatten_cons, List.cons_append] at ih ⊢
    rw [ih]
  | cut h tail ih =>
    exact congrArg (List.cons _) ih

theorem PhysicalPackets.nonempty {p : α → α → Bool}
    {xs : List α} {ps : List (List α)} (h : PhysicalPackets p xs ps) :
    ∀ q ∈ ps, q ≠ [] := by
  induction h with
  | nil => simp
  | singleton => simp
  | join h tail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hh
    · simp
    · exact ih q (List.mem_cons_of_mem _ hh)
  | cut h tail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hh
    · simp
    · exact ih q hh

/-- All protected edges, in their orientation in the physical stack, are exactly the edges
within the maximal contiguous packets. No protected edge crosses a packet boundary. -/
theorem PhysicalPackets.pairs {p : α → α → Bool}
    {xs : List α} {ps : List (List α)} (h : PhysicalPackets p xs ps) :
    protectedPairs p xs = ps.flatMap adjacent := by
  induction h with
  | nil => rfl
  | singleton => rfl
  | join h tail ih =>
    simp only [protectedPairs, adjacent, List.filter_cons, h, if_true,
      List.flatMap_cons, List.cons_append] at ih ⊢
    rw [ih]
  | cut h tail ih =>
    simp only [protectedPairs, adjacent, List.filter_cons, h, if_false,
      List.flatMap_cons, List.nil_append] at ih ⊢
    exact ih

def endpoints (es : List (α × α)) : List α :=
  es.flatMap fun (a,b) => [a,b]

theorem endpoint_adjacent_iff {a x y : α} {xs : List α} :
    a ∈ endpoints (adjacent (x :: y :: xs)) ↔ a ∈ x :: y :: xs := by
  induction xs generalizing x y with
  | nil => simp [endpoints, adjacent]
  | cons z zs ih =>
      change a ∈ [x,y] ++ endpoints (adjacent (y :: z :: zs)) ↔ _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

theorem endpoint_packet_iff {a : α} {q : List α} :
    a ∈ endpoints (adjacent q) ↔ 2 ≤ q.length ∧ a ∈ q := by
  cases q with
  | nil => simp [endpoints, adjacent]
  | cons x q => cases q with
    | nil => simp [endpoints, adjacent]
    | cons y q => simp [endpoint_adjacent_iff]

theorem endpoints_flatMap (ps : List (List α)) :
    endpoints (ps.flatMap adjacent) = ps.flatMap (fun q => endpoints (adjacent q)) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [endpoints, List.flatMap_cons, List.flatMap_append] at ih ⊢
    rw [ih]

theorem incident_iff_nontrivial_packet {a : α} {ps : List (List α)} :
    a ∈ endpoints (ps.flatMap adjacent) ↔ a ∈ (ps.filter (fun q => 2 ≤ q.length)).flatten := by
  rw [endpoints_flatMap, List.mem_flatMap, List.mem_flatten]
  simp only [List.mem_filter, decide_eq_true_eq, endpoint_packet_iff]
  constructor
  · rintro ⟨q,hq,hl,ha⟩
    exact ⟨q,⟨hq,hl⟩,ha⟩
  · rintro ⟨q,⟨hq,hl⟩,ha⟩
    exact ⟨q,hq,hl,ha⟩

/-- Each component projects either identically (length at least two), or to empty
(a singleton separated at both ends). Here the global distinctness condition is
essential: otherwise an occurrence in a singleton could have the same label as
a protected endpoint in a different packet. -/
theorem filter_flatten_packets [DecidableEq α] (ps : List (List α))
    (distinct : ps.flatten.Nodup) :
    ps.flatten.filter (fun a => (endpoints (ps.flatMap adjacent)).contains a)
      = (ps.filter (fun q => 2 ≤ q.length)).flatten := by
  have generic (qs : List (List α)) (sub : ∀ q ∈ qs, q ∈ ps) :
      qs.flatten.filter (fun a => (endpoints (ps.flatMap adjacent)).contains a)
        = (qs.filter (fun q => 2 ≤ q.length)).flatten := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
        have qi := sub q (by simp)
        have dis (r : List α) (ri : r ∈ ps) (neq : q ≠ r) :
            ∀ a ∈ q, a ∉ r := by
          intro a qa ra
          have bad : ¬ ps.flatten.Nodup := by
            -- A label in two separately indexed packets appears twice in the flattening.
            obtain ⟨pre, suf, hps⟩ := List.mem_iff_append.mp qi
            subst ps
            have hh : r ∈ pre ∨ r ∈ suf := by
              simpa [List.mem_append, Ne.symm neq] using ri
            have qa' : a ∈ q ++ suf.flatten := List.mem_append_left _ qa
            have qa'' : a ∈ pre.flatten ++ q := List.mem_append_right _ qa
            rcases hh with hh | hh
            · have ra' : a ∈ pre.flatten := List.mem_flatten.mpr ⟨_,hh,ra⟩
              have hd := List.pairwise_append.mp (by simpa using distinct :
                (pre.flatten ++ (q ++ suf.flatten)).Nodup)
              exact fun _ => hd.2.2 a ra' a qa' rfl
            · have ra' : a ∈ suf.flatten := List.mem_flatten.mpr ⟨_,hh,ra⟩
              have hd := List.pairwise_append.mp (by simpa [List.append_assoc] using distinct :
                ((pre.flatten ++ q) ++ suf.flatten).Nodup)
              exact fun _ => hd.2.2 a qa'' a ra' rfl
          exact bad distinct
        have hi := ih (fun r hr => sub r (List.mem_cons_of_mem _ hr))
        simp only [List.flatten_cons, List.filter_append, List.filter_cons, hi]
        by_cases h : 2 ≤ q.length
        · have hf : q.filter (fun a => (endpoints (ps.flatMap adjacent)).contains a) = q := by
            apply List.filter_eq_self.mpr
            intro a ha
            apply List.contains_iff_mem.mpr
            rw [incident_iff_nontrivial_packet, List.mem_flatten]
            exact ⟨q, List.mem_filter.mpr ⟨qi, by simpa⟩, ha⟩
          rw [hf]
          simp [h]
        · have hf : q.filter (fun a => (endpoints (ps.flatMap adjacent)).contains a) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro a ha hc
            have hit := List.contains_iff_mem.mp hc
            rw [incident_iff_nontrivial_packet, List.mem_flatten] at hit
            obtain ⟨r, hr, hmem⟩ := hit
            obtain ⟨rp, rl⟩ := List.mem_filter.mp hr
            have hn : q ≠ r := fun e => h (by simpa [← e] using rl)
            exact dis r rp hn a ha hmem
          rw [hf]
          simp [h]
  exact generic ps (fun _ x => x)

theorem PhysicalPackets.filtered [DecidableEq α] {p : α → α → Bool}
    {xs : List α} {ps : List (List α)} (h : PhysicalPackets p xs ps) (hd : xs.Nodup) :
    xs.filter (fun a => (endpoints (protectedPairs p xs)).contains a)
      = (ps.filter (fun q => 2 ≤ q.length)).flatten := by
  rw [h.pairs, ← h.flatten]
  exact filter_flatten_packets _ (h.flatten ▸ hd)

def seam : Option α → Option α → List (α × α)
  | some a, some b => [(a,b)]
  | _, _ => []

theorem adjacent_append (a b : List α) :
    adjacent (a ++ b) = adjacent a ++ seam a.getLast? b.head? ++ adjacent b := by
  induction a with
  | nil => simp [adjacent, seam]
  | cons x a ih =>
    cases a with
    | nil =>
      cases b <;> simp [adjacent, seam]
    | cons y a =>
      simp only [List.cons_append, adjacent, List.getLast?_cons_cons] at ⊢
      simpa only [List.cons_append] using congrArg (List.cons (x,y)) ih

theorem mem_adjacent_left {a b : α} {xs : List α} (h : (a,b) ∈ adjacent xs) :
    a ∈ xs ∧ b ∈ xs := by
  cases xs with
  | nil => simp [adjacent] at h
  | cons x xs =>
    cases xs with
    | nil => simp [adjacent] at h
    | cons y xs =>
      have h' : a ∈ endpoints (adjacent (x :: y :: xs)) ∧
          b ∈ endpoints (adjacent (x :: y :: xs)) := by
        simp only [endpoints, List.mem_flatMap]
        exact ⟨⟨(a,b),h,by simp⟩,⟨(a,b),h,by simp⟩⟩
      exact ⟨endpoint_adjacent_iff.mp h'.1, endpoint_adjacent_iff.mp h'.2⟩

theorem adjacent_zip (a : List α) : adjacent a = a.zip a.tail := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      exact congrArg (List.cons (x,y)) ih

private theorem find_unique {α : Type} [BEq α] {p : α → Bool} {xs : List α}
    (b : α) (hb : b ∈ xs) (hp : p b = true)
    (hu : ∀ a ∈ xs, p a = true → a = b) : xs.find? p = some b := by
  cases h : xs.find? p with
  | none => exact (List.find?_eq_none.mp h b hb hp).elim
  | some a => have ha := hu a (List.mem_of_find?_eq_some h) (List.find?_some h)
              simp [ha]

/-- At every step the drawn strip supplies exactly the current forward neighbor, if one
exists. The remaining graph is arbitrary and does not have to be a globally disjoint union. -/
inductive WalkStrip (E : List Strong.Edge) :
    Option Strong.Label → List Strong.Label → Prop
  | terminal {previous : Option Strong.Label} {a : Strong.Label}
      (endHere : ∀ z ∈ Strong.neigh E a, some z = previous) :
      WalkStrip E previous [a]
  | forward {previous : Option Strong.Label} {a b : Strong.Label} {xs : List Strong.Label}
      (nextMem : b ∈ Strong.neigh E a) (nextNotPrev : some b ≠ previous)
      (onlyNext : ∀ z ∈ Strong.neigh E a, some z ≠ previous → z = b)
      (tail : WalkStrip E (some a) (b :: xs)) :
      WalkStrip E previous (a :: b :: xs)

theorem WalkStrip.recovers {E : List Strong.Edge} {previous : Option Strong.Label}
    {a : Strong.Label} {xs : List Strong.Label} (h : WalkStrip E previous (a :: xs))
    (fuel : Nat) (hf : xs.length ≤ fuel) : Strong.walk E fuel previous a = a :: xs := by
  induction fuel generalizing previous a xs with
  | zero =>
    have hn : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    simp [hn, Strong.walk]
  | succ f ih =>
    cases h with
    | terminal hend =>
      unfold Strong.walk
      have hh : (Strong.neigh E a).find? (fun y => some y != previous) = none := by
        apply List.find?_eq_none.mpr
        intro z hz
        simp [hend z hz]
      rw [hh]
    | @forward prev old b xs hm hn hu ht =>
      unfold Strong.walk
      have hh : (Strong.neigh E a).find? (fun y => some y != previous) = some b := by
        refine find_unique b hm (by simpa using hn) ?_
        intro z hz hn'
        exact hu z hz (by simpa using hn')
      rw [hh]; simp only
      rw [ih ht]
      simpa using hf

theorem packets_label_disjoint {ps : List (List α)} (distinct : ps.flatten.Nodup)
    {q r : List α} (hq : q ∈ ps) (hr : r ∈ ps) {a : α} (ha : a ∈ q) (ha' : a ∈ r) :
    q = r := by
  classical
  by_cases hn : q = r
  · exact hn
  exfalso
  obtain ⟨pre, suf, hps⟩ := List.mem_iff_append.mp hq
  subst ps
  have hh : r ∈ pre ∨ r ∈ suf := by
    simpa [List.mem_append, Ne.symm hn] using hr
  rcases hh with hh | hh
  · have hh' : a ∈ pre.flatten := List.mem_flatten.mpr ⟨_,hh,ha'⟩
    have hd := List.pairwise_append.mp (by simpa using distinct :
      (pre.flatten ++ (q ++ suf.flatten)).Nodup)
    exact hd.2.2 a hh' a (List.mem_append_left _ ha) rfl
  · have hh' : a ∈ suf.flatten := List.mem_flatten.mpr ⟨_,hh,ha'⟩
    have hd := List.pairwise_append.mp (by simpa [List.append_assoc] using distinct :
      ((pre.flatten ++ q) ++ suf.flatten).Nodup)
    exact hd.2.2 a (List.mem_append_right _ ha) a hh' rfl

theorem normEdge_eq_iff {a b x y : Nat} :
    Strong.edge a b = Strong.edge x y ↔
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  · intro h
    have h₁ : min a b = min x y := congrArg Prod.fst h
    have h₂ : max a b = max x y := congrArg Prod.snd h
    rcases Nat.le_total a b with hab | hba
    · rcases Nat.le_total x y with hxy | hyx
      · exact Or.inl ⟨by simpa [Nat.min_eq_left hab,Nat.min_eq_left hxy] using h₁,
          by simpa [Nat.max_eq_right hab,Nat.max_eq_right hxy] using h₂⟩
      · exact Or.inr ⟨by simpa [Nat.min_eq_left hab,Nat.min_eq_right hyx] using h₁,
          by simpa [Nat.max_eq_right hab,Nat.max_eq_left hyx] using h₂⟩
    · rcases Nat.le_total x y with hxy | hyx
      · exact Or.inr ⟨by simpa [Nat.max_eq_left hba,Nat.max_eq_right hxy] using h₂,
          by simpa [Nat.min_eq_right hba,Nat.min_eq_left hxy] using h₁⟩
      · exact Or.inl ⟨by simpa [Nat.max_eq_left hba,Nat.max_eq_left hyx] using h₂,
          by simpa [Nat.min_eq_right hba,Nat.min_eq_right hyx] using h₁⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp [Strong.edge, Nat.min_comm, Nat.max_comm]

theorem neigh_mem_iff {E : List Strong.Edge} {a b : Nat}
    (ordered : ∀ e ∈ E, e.1 ≤ e.2) : b ∈ Strong.neigh E a ↔ Strong.edge a b ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,hy⟩ := List.mem_filterMap.mp h
    change (if x == a then some y else if y == a then some x else none) = some b at hy
    have ho := ordered (x,y) hm
    simp only [Prod.fst, Prod.snd] at ho
    by_cases hxa : x = a
    · have hby : y = b := by simpa [hxa] using hy
      subst a; subst b
      simpa [Strong.edge, Nat.min_eq_left ho, Nat.max_eq_right ho] using hm
    · have hya : y = a := by
        by_cases hya : y = a
        · exact hya
        · simp [hxa,hya] at hy
      have hbx : x = b := by simpa [hxa,hya] using hy
      subst a; subst b
      simpa [Strong.edge, Nat.min_eq_right ho, Nat.max_eq_left ho] using hm
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨Strong.edge a b,h,?_⟩
    rcases Nat.le_total a b with hab | hba
    · simp [Strong.edge, Nat.min_eq_left hab, Nat.max_eq_right hab]
    · by_cases he : a = b
      · subst b; simp [Strong.edge]
      · simp [Strong.edge, Nat.min_eq_right hba, Nat.max_eq_left hba, Ne.symm he]

def fromPackets (ps : List (List Nat)) : List Strong.Edge :=
  Strong.sortEdges (((ps.flatMap adjacent).map fun (a,b) => Strong.edge a b))

theorem mem_fromPackets {ps : List (List Nat)} {x y : Nat} :
    Strong.edge x y ∈ fromPackets ps ↔
    ∃ r ∈ ps, (x,y) ∈ adjacent r ∨ (y,x) ∈ adjacent r := by
  simp only [fromPackets, Strong.sortEdges, List.mem_mergeSort, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩,⟨r,hr,hab⟩,he⟩
    rcases normEdge_eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨r,hr,Or.inl hab⟩
    · exact ⟨r,hr,Or.inr hab⟩
  · rintro ⟨r,hr,hh | hh⟩
    · exact ⟨(x,y),⟨r,hr,hh⟩,rfl⟩
    · exact ⟨(y,x),⟨r,hr,hh⟩,normEdge_eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩

theorem neigh_in_packet {ps : List (List Nat)} (distinct : ps.flatten.Nodup)
    {q : List Nat} (hq : q ∈ ps) {x z : Nat} (hx : x ∈ q) :
    z ∈ Strong.neigh (fromPackets ps) x ↔ (x,z) ∈ adjacent q ∨ (z,x) ∈ adjacent q := by
  rw [neigh_mem_iff, mem_fromPackets]
  · constructor
    · rintro ⟨r,hr,hh | hh⟩
      · have he := packets_label_disjoint distinct hq hr hx (mem_adjacent_left hh).1
        exact Or.inl (he ▸ hh)
      · have he := packets_label_disjoint distinct hq hr hx (mem_adjacent_left hh).2
        exact Or.inr (he ▸ hh)
    · exact fun h => ⟨q,hq,h⟩
  · intro e he
    simp only [fromPackets, Strong.sortEdges, List.mem_mergeSort, List.mem_map] at he
    obtain ⟨⟨a,b⟩,_,rfl⟩ := he
    change min a b ≤ max a b
    omega

/-- In a stack with distinct labels, any neighbor of the selected current label is
the left or right adjacent label in the selected packet. -/
theorem incident_split {pre tail : List Nat} {x z : Nat} (h : (pre ++ x :: tail).Nodup) :
    ((x,z) ∈ adjacent (pre ++ x :: tail) ∨ (z,x) ∈ adjacent (pre ++ x :: tail)) ↔
      pre.getLast? = some z ∨ tail.head? = some z := by
  have ndPre : x ∉ pre := by
    have hn := List.pairwise_append.mp h
    intro hm
    exact hn.2.2 x hm x (by simp) rfl
  have ndTail : x ∉ tail := (List.nodup_cons.mp (List.pairwise_append.mp h).2.1).1
  have np₁ : (x,z) ∉ adjacent pre := fun he => ndPre (mem_adjacent_left he).1
  have np₂ : (z,x) ∉ adjacent pre := fun he => ndPre (mem_adjacent_left he).2
  have nt₁ : (x,z) ∉ adjacent tail := fun he => ndTail (mem_adjacent_left he).1
  have nt₂ : (z,x) ∉ adjacent tail := fun he => ndTail (mem_adjacent_left he).2
  have hb (a b : Option Nat) : (x,z) ∈ seam a b ↔ a = some x ∧ b = some z := by
    cases a <;> cases b <;> simp [seam, eq_comm]
  have hc (a b : Option Nat) : (z,x) ∈ seam a b ↔ a = some z ∧ b = some x := by
    cases a <;> cases b <;> simp [seam, eq_comm]
  have na : pre.getLast? ≠ some x := fun he => ndPre (List.mem_of_getLast? he)
  have nb : tail.head? ≠ some x := by
    intro he
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp he
    exact ndTail List.mem_cons_self
  have he : adjacent (x :: tail) = seam (some x) tail.head? ++ adjacent tail := by
    simpa [adjacent] using adjacent_append [x] tail
  rw [adjacent_append, he]
  simp [adjacent, np₁, np₂, nt₁, nt₂, hb, hc, na, nb, or_comm]

theorem walk_strip_packet {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {pre tail : List Nat} {x : Nat} (hq : pre ++ x :: tail ∈ ps) :
    WalkStrip (fromPackets ps) pre.getLast? (x :: tail) := by
  induction tail generalizing pre x with
  | nil =>
    apply WalkStrip.terminal
    intro z hz
    have hn := (neigh_in_packet hd hq (by simp)).mp hz
    have hnd : (pre ++ [x]).Nodup := by
      obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hq
      rw [he] at hd
      exact (List.pairwise_append.mp (List.pairwise_append.mp (by simpa using hd : (l.flatten ++ ((pre ++ [x]) ++ r.flatten)).Nodup)).2.1).1
    have hh := (incident_split hnd).mp hn
    exact (by simpa using hh : pre.getLast? = some z).symm
  | cons y ys ih =>
    have hnd : (pre ++ x :: y :: ys).Nodup := by
      obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hq
      rw [he] at hd
      exact (List.pairwise_append.mp (List.pairwise_append.mp (by simpa using hd : (l.flatten ++ ((pre ++ x :: y :: ys) ++ r.flatten)).Nodup)).2.1).1
    have hs (z : Nat) : z ∈ Strong.neigh (fromPackets ps) x ↔
        pre.getLast? = some z ∨ z = y := by
      rw [neigh_in_packet hd hq (by simp), incident_split hnd]
      simp [eq_comm]
    have hn : some y ≠ pre.getLast? := by
      intro he
      have hy : y ∈ pre := List.mem_of_getLast? he.symm
      exact (List.pairwise_append.mp hnd).2.2 y hy y (by simp) rfl
    refine .forward ((hs y).mpr (Or.inr rfl)) hn ?_ ?_
    · intro z hz hz'
      rcases (hs z).mp hz with hh | hh
      · exact (hz' hh.symm).elim
      · exact hh
    · have hm : (pre ++ [x]) ++ y :: ys ∈ ps := by simpa [List.append_assoc] using hq
      simpa [List.getLast?_append] using ih hm

theorem adjacent_reverse (q : List α) :
    adjacent q.reverse = (adjacent q).reverse.map Prod.swap := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      rw [List.reverse_cons, adjacent_append, ih, List.getLast?_reverse]
      simp [adjacent, seam]

def packetNorm (q : List Nat) : List Nat :=
  if q.head! < q.getLast! then q else q.reverse

theorem packetNorm_orientation (q : List Nat) :
    q = packetNorm q ∨ q = (packetNorm q).reverse := by
  unfold packetNorm
  split
  · exact Or.inl rfl
  · exact Or.inr (List.reverse_reverse _).symm

theorem nodup_packet_of_nodup_flatten {ps : List (List α)} (hd : ps.flatten.Nodup)
    {q : List α} (hq : q ∈ ps) : q.Nodup := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hq
  rw [he] at hd
  exact (List.pairwise_append.mp
    (List.pairwise_append.mp (by simpa using hd : (l.flatten ++ (q ++ r.flatten)).Nodup)).2.1).1

theorem walkStrip_of_neighbors {E : List Strong.Edge}
    {pre tail : List Nat} {x : Nat}
    (nd : (pre ++ x :: tail).Nodup)
    (link : ∀ a ∈ pre ++ x :: tail, ∀ b,
      b ∈ Strong.neigh E a ↔ (a,b) ∈ adjacent (pre ++ x :: tail) ∨ (b,a) ∈ adjacent (pre ++ x :: tail)) :
    WalkStrip E pre.getLast? (x :: tail) := by
  induction tail generalizing pre x with
  | nil =>
    apply WalkStrip.terminal
    intro z hz
    have hh := (incident_split nd).mp ((link x (by simp) z).mp hz)
    exact (by simpa using hh : pre.getLast? = some z).symm
  | cons y ys ih =>
    have hs (z : Nat) : z ∈ Strong.neigh E x ↔ pre.getLast? = some z ∨ z = y := by
      rw [link x (by simp) z, incident_split nd]
      simp [eq_comm]
    have hn : some y ≠ pre.getLast? := by
      intro he
      have hy : y ∈ pre := List.mem_of_getLast? he.symm
      exact (List.pairwise_append.mp nd).2.2 y hy y (by simp) rfl
    refine .forward ((hs y).mpr (Or.inr rfl)) hn ?_ ?_
    · intro z hz hz'
      rcases (hs z).mp hz with hh | hh
      · exact (hz' hh.symm).elim
      · exact hh
    · have hnd : ((pre ++ [x]) ++ y :: ys).Nodup := by simpa [List.append_assoc] using nd
      have hnxt :
          ∀ a ∈ (pre ++ [x]) ++ y :: ys, ∀ b, b ∈ Strong.neigh E a ↔
            (a,b) ∈ adjacent ((pre ++ [x]) ++ y :: ys) ∨
            (b,a) ∈ adjacent ((pre ++ [x]) ++ y :: ys) := by
        simpa [List.append_assoc] using link
      simpa [List.getLast?_append] using ih hnd hnxt

theorem neighbor_reverse (q : List Nat) (a b : Nat) :
    ((a,b) ∈ adjacent q.reverse ∨ (b,a) ∈ adjacent q.reverse) ↔
    ((a,b) ∈ adjacent q ∨ (b,a) ∈ adjacent q) := by
  rw [adjacent_reverse]
  have h (x y : Nat) : (x,y) ∈ (adjacent q).reverse.map Prod.swap ↔ (y,x) ∈ adjacent q := by
    constructor
    · intro hh
      obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp hh
      cases he
      simpa using hm
    · intro hh
      exact List.mem_map.mpr ⟨(y,x), by simpa using hh, rfl⟩
  rw [h, h, or_comm]

/-- At the corresponding endpoint the atlas walk reconstructs exactly the packet, in either
physical orientation. No separate hypothesis about connectivity beyond the physical chain. -/
theorem walks_both_directions {ps : List (List Nat)} (distinct : ps.flatten.Nodup)
    {q : List Nat} (hq : q ∈ ps) (fuel : Nat) (hf : q.length ≤ fuel + 1) :
    (∀ a, q.head? = some a → Strong.walk (fromPackets ps) fuel none a = q) ∧
    (∀ a, q.reverse.head? = some a → Strong.walk (fromPackets ps) fuel none a = q.reverse) := by
  have hn := nodup_packet_of_nodup_flatten distinct hq
  constructor
  · intro a ha
    obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp ha
    have h := walk_strip_packet distinct (pre := []) hq
    exact h.recovers fuel (by simp at hf; omega)
  · intro a ha
    have hr : q.reverse.Nodup := (List.reverse_perm q).nodup_iff.mpr hn
    have hl (z : Nat) (hz : z ∈ q.reverse) (b : Nat) :
        b ∈ Strong.neigh (fromPackets ps) z ↔
           (z,b) ∈ adjacent q.reverse ∨ (b,z) ∈ adjacent q.reverse :=
      (neigh_in_packet distinct hq (by simpa using hz)).trans (neighbor_reverse q z b).symm
    have hf' : q.reverse.length ≤ fuel+1 := by simpa using hf
    obtain ⟨xs,he⟩ := List.head?_eq_some_iff.mp ha
    rw [he] at hr hl hf' ⊢
    have h := walkStrip_of_neighbors (pre := []) (by simpa using hr) (by simpa using hl)
    exact h.recovers fuel (by simp at hf'; omega)

private theorem eraseDups_loop_mem [BEq α] [LawfulBEq α] {a : α} (xs acc : List α) :
    a ∈ List.eraseDups.loop xs acc ↔ a ∈ acc ∨ a ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    cases h : acc.elem x
    · rw [List.eraseDups.loop, h, ih]
      simp only [List.mem_cons]
      rw [show (a = x ∨ a ∈ acc) ↔ (a ∈ acc ∨ a = x) from or_comm, or_assoc]
    · have hacc : x ∈ acc := List.contains_iff_mem.mp h
      rw [List.eraseDups.loop, h, ih]
      constructor
      · rintro (ha | ha)
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem _ ha)
      · rintro (ha | ha)
        · exact Or.inl ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl hacc
          · exact Or.inr ha

private theorem eraseDups_loop_nodup [BEq α] [LawfulBEq α] (xs acc : List α) (hd : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact (List.reverse_perm acc).nodup_iff.mpr hd
  | cons x xs ih =>
    cases h : acc.elem x
    · rw [List.eraseDups.loop, h]
      apply ih
      refine List.nodup_cons.mpr ⟨?_, hd⟩
      intro hmem
      have hTrue : acc.elem x = true := List.contains_iff_mem.mpr hmem
      rw [h] at hTrue
      cases hTrue
    · rw [List.eraseDups.loop, h]
      exact ih acc hd

theorem mem_eraseDups_std [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    a ∈ xs.eraseDups ↔ a ∈ xs := by
  simpa [List.eraseDups] using (eraseDups_loop_mem (a:=a) xs [])

theorem nodup_eraseDups_std [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup :=
  eraseDups_loop_nodup xs [] (by simp)

private theorem count_nodup_of_mem [DecidableEq α] {a : α}
    {xs : List α} (hn : xs.Nodup) (hm : a ∈ xs) : xs.count a = 1 := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with rfl | hm
    · have hzero := List.count_eq_zero.mpr hx
      simp [hzero]
    · have hne : a ≠ x := fun he => hx (he ▸ hm)
      simpa [List.count_cons, hne, Ne.symm hne] using ih hnd hm

theorem perm_of_nodup_same_members [DecidableEq α]
    {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a ∈ xs
  · rw [count_nodup_of_mem hx h, count_nodup_of_mem hy ((hm a).mp h)]
  · rw [List.count_eq_zero.mpr h, List.count_eq_zero.mpr (fun k => h ((hm a).mpr k))]

theorem labels_mem_fromPackets {ps : List (List Nat)} {x : Nat} :
    x ∈ Strong.labels (fromPackets ps) ↔ x ∈ (ps.filter (fun q => 2 ≤ q.length)).flatten := by
  rw [← incident_iff_nontrivial_packet]
  simp only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap, fromPackets,
    Strong.sortEdges, List.mem_mergeSort, List.mem_map, endpoints]
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,hab,rfl⟩,hx⟩
    have hh : x = a ∨ x = b := by
      simp [Strong.edge] at hx
      omega
    exact ⟨(a,b),hab,by simpa using hh⟩
  · rintro ⟨⟨a,b⟩,hab,hx⟩
    have hh : x = min a b ∨ x = max a b := by
      simp at hx
      omega
    exact ⟨Strong.edge a b,⟨(a,b),hab,rfl⟩,by simpa [Strong.edge] using hh⟩

theorem labels_perm_nontrivial {ps : List (List Nat)} (hd : ps.flatten.Nodup) :
    (Strong.labels (fromPackets ps)).Perm (ps.filter (fun q => 2 ≤ q.length)).flatten := by
  apply perm_of_nodup_same_members
  · unfold Strong.labels
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_std _)
  · rw [← filter_flatten_packets ps hd]
    exact hd.filter _
  · intro a
    exact labels_mem_fromPackets

theorem labels_enough_fuel {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {q : List Nat} (hq : q ∈ ps) (h2 : 2 ≤ q.length) :
    q.length ≤ (Strong.labels (fromPackets ps)).length := by
  have hh := (labels_perm_nontrivial hd).length_eq
  rw [hh]
  have hm : q ∈ ps.filter (fun q => 2 ≤ q.length) := List.mem_filter.mpr ⟨hq, by simpa⟩
  obtain ⟨a,b,he⟩ := List.mem_iff_append.mp hm
  rw [he]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

def neighborFrom (x : Nat) (e : Nat × Nat) : Option Nat :=
  if e.1 == x then some e.2 else if e.2 == x then some e.1 else none

theorem normEdge_neighbor (x a b : Nat) :
    neighborFrom x (Strong.edge a b) = neighborFrom x (a,b) := by
  rcases Nat.le_total a b with hab | hba
  · simp [Strong.edge, Nat.min_eq_left hab, Nat.max_eq_right hab]
  · simp only [Strong.edge, Nat.min_eq_right hba, Nat.max_eq_left hba]
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [neighborFrom, ha, hb]

theorem neigh_perm_directed (ps : List (List Nat)) (x : Nat) :
    (Strong.neigh (fromPackets ps) x).Perm
      ((ps.flatMap adjacent).filterMap (neighborFrom x)) := by
  have hp := List.mergeSort_perm
    ((ps.flatMap adjacent).map fun (a,b) => Strong.edge a b)
    (fun a b => compare a b != .gt)
  have h := hp.filterMap (neighborFrom x)
  change (Strong.neigh (fromPackets ps) x).Perm _ at h
  simpa only [List.filterMap_map, Function.comp_def, normEdge_neighbor] using h

theorem no_directed_neighbors_of_outside {xs : List Nat} {x : Nat} (h : x ∉ xs) :
    (adjacent xs).filterMap (neighborFrom x) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  rcases e with ⟨a,b⟩
  have hh := mem_adjacent_left he
  have ha : a ≠ x := fun he => h (he ▸ hh.1)
  have hb : b ≠ x := fun he => h (he ▸ hh.2)
  simp [neighborFrom, ha,hb]

theorem only_packet_contributes {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {q : List Nat} (hq : q ∈ ps) {x : Nat} (hx : x ∈ q) :
    ((ps.flatMap adjacent).filterMap (neighborFrom x)) =
      (adjacent q).filterMap (neighborFrom x) := by
  obtain ⟨pre,suf,he⟩ := List.mem_iff_append.mp hq
  have hf (ls : List (List Nat)) (hs : ∀ r ∈ ls, r ∈ ps ∧ q ≠ r) :
      ((ls.flatMap adjacent).filterMap (neighborFrom x)) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hm, hn⟩ := hs r hr
    have hh : x ∉ r := fun hit => hn (packets_label_disjoint hd hq hm hx hit)
    exact List.filterMap_eq_nil_iff.mp (no_directed_neighbors_of_outside hh) e he
  have lift_dis (ls : List (List Nat)) (hs : ∀ r ∈ ls, r ∈ ps)
      (hxr : x ∉ ls.flatten) : ∀ r ∈ ls, r ∈ ps ∧ q ≠ r := by
    intro r hr
    refine ⟨hs r hr,?_⟩
    rintro rfl
    exact hxr (List.mem_flatten.mpr ⟨q,hr,hx⟩)
  have hd' : (pre.flatten ++ (q ++ suf.flatten)).Nodup := by simpa [he] using hd
  have hp : x ∉ pre.flatten := by
    intro h
    exact (List.pairwise_append.mp hd').2.2 x h x (List.mem_append_left _ hx) rfl
  have hs : x ∉ suf.flatten := by
    intro h
    exact (List.pairwise_append.mp (List.pairwise_append.mp hd').2.1).2.2 x hx x h rfl
  have hm₁ : ∀ r ∈ pre, r ∈ ps := by
    intro r hr
    rw [he]
    exact List.mem_append_left _ hr
  have hm₂ : ∀ r ∈ suf, r ∈ ps := by
    intro r hr
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  rw [he, List.flatMap_append, List.flatMap_cons, List.filterMap_append, List.filterMap_append,
    hf _ (lift_dis _ hm₁ hp), hf _ (lift_dis _ hm₂ hs)]
  simp

/-- The actual atlas degree, including exact multiplicities, is its two physical
neighbors, when present. -/
theorem physical_packet_neighbors {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {pre tail : List Nat} {x : Nat} (hq : pre ++ x :: tail ∈ ps) :
    (Strong.neigh (fromPackets ps) x).Perm ([pre.getLast?,tail.head?].filterMap id) := by
  have hx : x ∈ pre ++ x :: tail := by simp
  have hn := (neigh_perm_directed ps x).trans
    (List.Perm.refl _ : ((ps.flatMap adjacent).filterMap (neighborFrom x)).Perm _)
  rw [only_packet_contributes hd hq hx] at hn
  have hnd := nodup_packet_of_nodup_flatten hd hq
  have hcut := List.pairwise_append.mp hnd
  have hnPre : x ∉ pre := fun hmem => hcut.2.2 x hmem x (by simp) rfl
  have hnTail : x ∉ tail := (List.nodup_cons.mp hcut.2.1).1
  have hf (l : List Nat) (hn : x ∉ l) :
      List.filterMap (neighborFrom x) (seam l.getLast? (some x)) =
        [l.getLast?].filterMap id := by
    cases he : l.getLast? with
    | none => rfl
    | some a =>
      have hne : a ≠ x := fun hax => hn (hax ▸ List.mem_of_getLast? he)
      simp [seam,neighborFrom,hne]
  have hg (l : List Nat) :
      List.filterMap (neighborFrom x) (seam (some x) l.head?) =
        [l.head?].filterMap id := by
    cases he : l.head? <;> simp [seam,neighborFrom]
  have ha : adjacent (x :: tail) = seam (some x) tail.head? ++ adjacent tail := by
    simpa [adjacent] using adjacent_append [x] tail
  rw [adjacent_append, ha] at hn
  simp only [List.filterMap_append,List.head?_cons,
    no_directed_neighbors_of_outside hnPre,no_directed_neighbors_of_outside hnTail,
    hf _ hnPre,hg,List.nil_append,List.append_nil] at hn
  simpa only [← List.filterMap_append] using hn

theorem physical_packet_degree {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {pre tail : List Nat} {x : Nat} (hq : pre ++ x :: tail ∈ ps) :
    (Strong.neigh (fromPackets ps) x).length = (if pre.isEmpty then 0 else 1) +
      (if tail.isEmpty then 0 else 1) := by
  rw [(physical_packet_neighbors hd hq).length_eq]
  cases pre with
  | nil => cases tail <;> simp
  | cons a pre =>
    rw [List.getLast?_cons]
    cases tail <;> simp

theorem degree_le_two {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {x : Nat} (hx : x ∈ Strong.labels (fromPackets ps)) :
    (Strong.neigh (fromPackets ps) x).length ≤ 2 := by
  have hh := labels_mem_fromPackets.mp hx
  obtain ⟨q,hq,hmem⟩ := List.mem_flatten.mp hh
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp hmem
  rw [physical_packet_degree hd (List.mem_filter.mp hq).1]
  split <;> split <;> decide

theorem degree_one_iff_end {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    {q : List Nat} (hq : q ∈ ps) (h2 : 2 ≤ q.length) {x : Nat} (hx : x ∈ q) :
    (Strong.neigh (fromPackets ps) x).length = 1 ↔ q.head? = some x ∨ q.getLast? = some x := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp hx
  have nd := nodup_packet_of_nodup_flatten hd hq
  rw [physical_packet_degree hd hq]
  cases pre with
  | nil =>
    cases tail with
    | nil => simp at h2
    | cons a tail => simp
  | cons a pre =>
    cases tail with
    | nil =>
      have hh : ((a :: pre) ++ [x]).getLast? = some x := by rw [List.getLast?_append]; rfl
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.isEmpty_nil, if_true,
        Nat.add_zero, true_iff]
      exact Or.inr hh
    | cons b tail =>
      have hx₁ : a ≠ x := by
        intro he
        exact (List.pairwise_append.mp nd).2.2 a (by simp) x (by simp) he
      have hx₂ : (b :: tail).getLast? ≠ some x := by
        intro he
        have hx := List.mem_of_getLast? he
        have hn := (List.nodup_cons.mp (List.pairwise_append.mp nd).2.1).1
        exact hn hx
      have hlast : tail.getLast?.getD b ≠ x := by
        rw [List.getLast?_cons] at hx₂
        exact fun h => hx₂ (congrArg some h)
      simp [List.getLast?_append, List.getLast?_cons, hx₁, hlast]

def packetPieces (E : List Strong.Edge) : List (List Nat) :=
  let v := Strong.labels E
  let ends := v.filter (fun x => (Strong.neigh E x).length == 1)
  (ends.map fun x => Strong.walk E v.length none x).filter (fun p => p.head! < p.getLast!)

theorem headBang_of_some {q : List Nat} {a : Nat} (h : q.head? = some a) :
    q.head! = a := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp h
  rfl

theorem lastBang_of_some {q : List Nat} {a : Nat} (h : q.getLast? = some a) :
    q.getLast! = a := List.getLast!_of_getLast? h

theorem packet_endpoints_distinct {q : List Nat} (hn : q.Nodup) (h2 : 2 ≤ q.length)
    {a b : Nat} (ha : q.head? = some a) (hb : q.getLast? = some b) :
    a ≠ b := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp ha
  have he : xs ≠ [] := by
    rintro rfl
    simp at h2
  obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil he
  rw [List.getLast?_cons_cons] at hb
  intro heq
  have hh : a ∈ z :: zs := heq ▸ List.mem_of_getLast? hb
  exact (List.nodup_cons.mp hn).1 hh

theorem normEndpoints {q : List Nat} (hnd : q.Nodup) (h2 : 2 ≤ q.length) :
    ∃ a b, q.head? = some a ∧ q.getLast? = some b ∧ a ≠ b := by
  cases q with
  | nil => simp at h2
  | cons a xs =>
    obtain ⟨b,hb⟩ : ∃ b, (a :: xs).getLast? = some b :=
      ⟨xs.getLast?.getD a,List.getLast?_cons⟩
    exact ⟨a,b,rfl,hb,packet_endpoints_distinct hnd h2 rfl hb⟩

theorem mem_packetPieces_iff {ps : List (List Nat)} (hd : ps.flatten.Nodup) {s : List Nat} :
    s ∈ packetPieces (fromPackets ps) ↔
      s ∈ (ps.filter (fun q => 2 ≤ q.length)).map packetNorm := by
  unfold packetPieces
  simp only [List.mem_filter, List.mem_map, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,⟨av,ae⟩,hp⟩,hlt⟩
    obtain ⟨q,hq,ha⟩ := List.mem_flatten.mp (labels_mem_fromPackets.mp av)
    have hne := List.mem_filter.mp hq
    have h2 : 2 ≤ q.length := by simpa using hne.2
    have hw := walks_both_directions hd hne.1 (Strong.labels (fromPackets ps)).length (by have hl := labels_enough_fuel hd hne.1 h2; omega)
    have he := (degree_one_iff_end hd hne.1 h2 ha).mp ae
    obtain ⟨b,c,hb,hc,hdiff⟩ := normEndpoints (nodup_packet_of_nodup_flatten hd hne.1) h2
    rcases he with he | he
    · have hq' := (hw.1 a he).symm.trans hp
      refine ⟨q,⟨hne.1,h2⟩,?_⟩
      have hpos : q.head! < q.getLast! := by rw [hq']; exact hlt
      rw [packetNorm, if_pos hpos, hq']
    · have he' : q.reverse.head? = some a := by simpa [List.head?_reverse] using he
      have hq' := (hw.2 a he').symm.trans hp
      have hb' : a = c := by rw [he] at hc; exact Option.some.inj hc
      have hl' : c < b := by
        have h1 := headBang_of_some (by simpa [List.head?_reverse] using hc : q.reverse.head? = some c)
        have h2 := lastBang_of_some (by simpa [List.getLast?_reverse] using hb : q.reverse.getLast? = some b)
        simpa only [← hq', h1,h2] using hlt
      refine ⟨q,⟨hne.1,h2⟩,?_⟩
      have hh : ¬ q.head! < q.getLast! := by rw [headBang_of_some hb,lastBang_of_some hc]; omega
      rw [packetNorm, if_neg hh, hq']
  · rintro ⟨q,⟨hq,h2⟩,rfl⟩
    obtain ⟨a,b,ha,hb,hne⟩ := normEndpoints (nodup_packet_of_nodup_flatten hd hq) h2
    have hq' : q ∈ ps.filter (fun q => 2 ≤ q.length) := List.mem_filter.mpr ⟨hq, by simpa⟩
    have ha' : a ∈ q := by obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp ha; simp
    have hb' : b ∈ q := List.mem_of_getLast? hb
    have av : a ∈ Strong.labels (fromPackets ps) :=
      labels_mem_fromPackets.mpr (List.mem_flatten.mpr ⟨q,hq',ha'⟩)
    have bv : b ∈ Strong.labels (fromPackets ps) :=
      labels_mem_fromPackets.mpr (List.mem_flatten.mpr ⟨q,hq',hb'⟩)
    have hw := walks_both_directions hd hq (Strong.labels (fromPackets ps)).length (by have hh:=labels_enough_fuel hd hq h2; omega)
    rw [packetNorm, headBang_of_some ha, lastBang_of_some hb]
    by_cases hab : a < b
    · simp only [hab,if_true]
      refine ⟨⟨a,⟨av,(degree_one_iff_end hd hq h2 ha').mpr (Or.inl ha)⟩,hw.1 a ha⟩,?_⟩
      simpa only [headBang_of_some ha,lastBang_of_some hb] using hab
    · simp only [hab,if_false]
      have h1 : q.reverse.head? = some b := by simpa [List.head?_reverse] using hb
      have h2' : q.reverse.getLast? = some a := by simpa [List.getLast?_reverse] using ha
      refine ⟨⟨b,⟨bv,(degree_one_iff_end hd hq h2 hb').mpr (Or.inr hb)⟩,hw.2 b h1⟩,?_⟩
      rw [headBang_of_some h1,lastBang_of_some h2']
      omega

theorem walk_head (E : List Strong.Edge) (k : Nat) (prev : Option Nat) (a : Nat) :
    (Strong.walk E k prev a).head? = some a := by
  cases k with
  | zero => rfl
  | succ k => unfold Strong.walk; split <;> rfl

theorem packetPieces_nodup (E : List Strong.Edge) :
    (packetPieces E).Nodup := by
  unfold packetPieces
  apply List.Pairwise.filter
  apply List.Pairwise.map (R := fun (a b : Nat) => a ≠ b)
  · intro a b hneq he
    have hh := congrArg List.head? he
    rw [walk_head, walk_head] at hh
    exact hneq (Option.some.inj hh)
  · apply List.Pairwise.filter
    unfold Strong.labels
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_std _)

theorem packetNorm_perm (q : List Nat) : (packetNorm q).Perm q := by
  unfold packetNorm
  split
  · exact .refl _
  · exact List.reverse_perm _

theorem normalizedPackets_nodup {ps : List (List Nat)} (hd : ps.flatten.Nodup) :
    ((ps.filter (fun q => 2 ≤ q.length)).map packetNorm).Nodup := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hsplit : q.Nodup ∧ qs.flatten.Nodup ∧ ∀ x ∈ q, ∀ y ∈ qs.flatten, x ≠ y :=
      List.pairwise_append.mp hd
    have hh := ih hsplit.2.1
    by_cases h2 : 2 ≤ q.length
    · simp only [List.filter_cons, h2, decide_true, if_true, List.map_cons, List.nodup_cons]
      refine ⟨?_,hh⟩
      intro hq
      obtain ⟨r, hr, hq⟩ := List.mem_map.mp hq
      cases q with
      | nil => simp at h2
      | cons a q =>
        have aqr : a ∈ packetNorm (a :: q) := (packetNorm_perm (a :: q)).mem_iff.mpr List.mem_cons_self
        rw [← hq] at aqr
        have ar := (packetNorm_perm r).mem_iff.mp aqr
        have hrs := (List.mem_filter.mp hr).1
        exact hsplit.2.2 a List.mem_cons_self a (List.mem_flatten.mpr ⟨r,hrs,ar⟩) rfl
    · simpa only [List.filter_cons, h2, decide_false, if_false] using hh

theorem packetPieces_perm {ps : List (List Nat)} (hd : ps.flatten.Nodup) :
    (packetPieces (fromPackets ps)).Perm ((ps.filter (fun q => 2 ≤ q.length)).map packetNorm) :=
  perm_of_nodup_same_members (packetPieces_nodup _) (normalizedPackets_nodup hd)
    (fun _ => mem_packetPieces_iff hd)

theorem norm_flatten_perm (ps : List (List Nat)) : (ps.map packetNorm).flatten.Perm ps.flatten := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact ((packetNorm_perm q).append_right _).trans (ih.append_left _)

theorem packetPieces_flatten_sorted {ps : List (List Nat)} (hd : ps.flatten.Nodup) :
    (packetPieces (fromPackets ps)).flatten.mergeSort = Strong.labels (fromPackets ps) := by
  apply List.Perm.eq_of_sorted (le := (· ≤ ·))
  · intro a b _ _ h₁ h₂; exact Nat.le_antisymm h₁ h₂
  · have hs := List.sorted_mergeSort
      (le := fun (a b : Nat) => decide (a ≤ b))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; cases Nat.le_total a b with | inl h => simp [h] | inr h => simp [h])
      (packetPieces (fromPackets ps)).flatten
    simpa only [decide_eq_true_eq] using hs
  · unfold Strong.labels
    have hs := List.sorted_mergeSort
      (le := fun (a b : Nat) => decide (a ≤ b))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; cases Nat.le_total a b with | inl h => simp [h] | inr h => simp [h])
      (((fromPackets ps).flatMap (fun (x,y) => [x,y])).eraseDups)
    simpa only [decide_eq_true_eq] using hs
  · exact (List.mergeSort_perm _ _).trans
      ((packetPieces_perm hd).flatten.trans ((norm_flatten_perm _).trans (labels_perm_nontrivial hd).symm))

theorem physical_is_oriented (ps : List (List Nat)) :
    Strong.Orientation (ps.map packetNorm) ps.flatten := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rcases packetNorm_orientation p with hp | hp
    · have h := Strong.Orientation.cons (p:=packetNorm p) ih
      have hh := congrArg (fun q => q ++ ps.flatten) hp
      exact Eq.mpr (congrArg (Strong.Orientation (packetNorm p :: ps.map packetNorm)) hh) h
    · have h := Strong.Orientation.reverse (p:=packetNorm p) ih
      have hh := congrArg (fun q => q ++ ps.flatten) hp
      exact Eq.mpr (congrArg (Strong.Orientation (packetNorm p :: ps.map packetNorm)) hh) h

/-- The atlas' actual packet extractor succeeds and its external order enumerator
includes the exact physical endpoint sequence. The queue's protected graph is the
one extracted from the physical stack; only the owned-degree guard for the current
head is supplied by the caller. -/
theorem actual_packets_complete {ps : List (List Nat)} (hd : ps.flatten.Nodup)
    (s : Strong.State) (he : s.edges = fromPackets ps)
    (hdeg : ∀ a ∈ Strong.Q, (Strong.neigh s.edges a).length =
        if s.order.head? == some a then 1 else 2) :
    Strong.packets s = some (packetPieces (fromPackets ps)) ∧
    (ps.filter (fun q => 2 ≤ q.length)).flatten ∈
      (Strong.permutations (packetPieces (fromPackets ps))).flatMap Strong.oriented := by
  constructor
  · have hq : Strong.Q.all (fun a =>
        (Strong.neigh s.edges a).length == (if s.order.head? == some a then 1 else 2)) = true := by
      exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (hdeg x hx))
    have hv : (Strong.labels s.edges).all (fun a => (Strong.neigh s.edges a).length ≤ 2) = true := by
      rw [he]
      exact List.all_eq_true.mpr (fun a ha => decide_eq_true (degree_le_two hd ha))
    unfold Strong.packets
    dsimp only
    rw [hq]
    simp only [Bool.not_true, Bool.false_or]
    rw [hv]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [he]
    change (if (packetPieces (fromPackets ps)).flatten.mergeSort ==
        Strong.labels (fromPackets ps) then some _ else none) = some _
    rw [packetPieces_flatten_sorted hd]
    simp only [beq_self_eq_true, if_true]
    rfl
  · exact Strong.packet_orders_complete (packetPieces_perm hd) (physical_is_oriented _)

end Pancake.StrongPackets
namespace Pancake.StrongPackets

/-- Inclusion of the two allowed representations of an exterior-top physical stack:
keep every protected packet, and optionally restore an isolated old head. -/
theorem next_contains_external_cut {c : Strong.Config} {s t : Strong.State}
    {ps : List (List Nat)} {word : List Nat}
    (hex : s.order.isEmpty = true) (hpa : Strong.packets s = some ps)
    (hw : word ∈ (Strong.permutations ps).flatMap Strong.oriented)
    (ht : t ∈ Strong.cuts c s word ∨
      ∃ head, head ∈ Strong.exterior c ∧ (Strong.neigh s.edges head).isEmpty = true ∧
        t ∈ Strong.cuts c s (head :: word)) :
    t ∈ Strong.next c s := by
  obtain ⟨perm,hp,ho⟩ := List.mem_flatMap.mp hw
  unfold Strong.next
  rw [hpa]
  simp only [hex, if_true]
  apply List.mem_flatMap.mpr
  refine ⟨perm,hp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨word,ho,?_⟩
  rw [List.mem_append]
  rcases ht with ht | ⟨head,he,hne,ht⟩
  · exact Or.inl ht
  · exact Or.inr (List.mem_flatMap.mpr ⟨head,List.mem_filter.mpr ⟨he,hne⟩,ht⟩)

theorem exterior_cut_of_physical_packet_order {c : Strong.Config} {s t : Strong.State}
    {xs : List Nat} {ps : List (List Nat)} {p : Nat → Nat → Bool}
    (h : PhysicalPackets p xs ps) (hd : xs.Nodup)
    (he : s.edges = fromPackets ps)
    (hdeg : ∀ a ∈ Strong.Q, (Strong.neigh s.edges a).length =
        if s.order.head? == some a then 1 else 2)
    (hex : s.order.isEmpty = true)
    (ht :
      let word := xs.filter (fun a => (endpoints (protectedPairs p xs)).contains a)
      t ∈ Strong.cuts c s word ∨
        ∃ head, head ∈ Strong.exterior c ∧ (Strong.neigh s.edges head).isEmpty = true ∧
          t ∈ Strong.cuts c s (head :: word)) :
    t ∈ Strong.next c s := by
  have hh := actual_packets_complete (h.flatten ▸ hd) s he hdeg
  have hword := h.filtered hd
  rw [hword] at ht
  exact next_contains_external_cut hex hh.1 hh.2 ht

end Pancake.StrongPackets
namespace Pancake.StrongPackets

def protects (a b : Nat) : Bool := Strong.owned a || Strong.owned b

theorem owned_Q (x : Nat) (hx : x ∈ Strong.Q) : Strong.owned x = true := by
  have hh : Strong.Q.all Strong.owned = true := by decide
  exact List.all_eq_true.mp hh x hx

theorem filterMap_owned_neighbor (x : Nat) (ho : Strong.owned x = true) (es : List (Nat × Nat)) :
    (es.filter (fun (a,b) => protects a b)).filterMap (neighborFrom x) =
      es.filterMap (neighborFrom x) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    by_cases h : protects a b = true
    · simp only [List.filter_cons,h,if_true,List.filterMap_cons,ih]
    · have hp : protects a b = false := Bool.eq_false_iff.mpr h
      have ha : a ≠ x := fun he => h (by simp [protects,he,ho])
      have hb : b ≠ x := fun he => h (by simp [protects,he,ho])
      have hh : neighborFrom x (a,b) = none := by simp [neighborFrom,ha,hb]
      simp only [List.filter_cons,hp,Bool.false_eq_true,if_false,List.filterMap_cons,hh,ih]

theorem directedNeighbors_exact {pre tail : List Nat} {x : Nat}
    (nd : (pre ++ x :: tail).Nodup) :
    (adjacent (pre ++ x :: tail)).filterMap (neighborFrom x) =
      [pre.getLast?,tail.head?].filterMap id := by
  have hcut := List.pairwise_append.mp nd
  have hp : x ∉ pre := fun hmem => hcut.2.2 x hmem x (by simp) rfl
  have ht : x ∉ tail := (List.nodup_cons.mp hcut.2.1).1
  have hf (l : List Nat) (hn : x ∉ l) :
      List.filterMap (neighborFrom x) (seam l.getLast? (some x)) =
        [l.getLast?].filterMap id := by
    cases he : l.getLast? with
    | none => rfl
    | some a =>
      have hne : a ≠ x := fun hax => hn (hax ▸ List.mem_of_getLast? he)
      simp [seam,neighborFrom,hne]
  have hg (l : List Nat) :
      List.filterMap (neighborFrom x) (seam (some x) l.head?) =
        [l.head?].filterMap id := by
    cases he : l.head? <;> simp [seam,neighborFrom]
  have ha : adjacent (x :: tail) = seam (some x) tail.head? ++ adjacent tail := by
    simpa [adjacent] using adjacent_append [x] tail
  rw [adjacent_append, ha]
  simp only [List.filterMap_append,List.head?_cons,
    no_directed_neighbors_of_outside hp,no_directed_neighbors_of_outside ht,
    hf _ hp,hg,List.nil_append,List.append_nil]
  rw [← List.filterMap_append]
  rfl

/-- An owned label keeps both incident physical edges, so a nonbottom owned
label has exactly degree 1 at the true head and degree 2 everywhere else. -/
theorem real_owned_degree {xs : List Nat} {ps : List (List Nat)}
    (h : PhysicalPackets protects xs ps) (hd : xs.Nodup)
    {x : Nat} (hx : x ∈ xs) (ho : Strong.owned x = true)
    (hEnd : xs.getLast? ≠ some x) :
    (Strong.neigh (fromPackets ps) x).length = if xs.head? == some x then 1 else 2 := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp hx
  have hlen := (neigh_perm_directed ps x).length_eq
  rw [← h.pairs, protectedPairs, filterMap_owned_neighbor x ho, directedNeighbors_exact hd] at hlen
  rw [hlen]
  cases tail with
  | nil =>
    have hh : (pre ++ [x]).getLast? = some x := by rw [List.getLast?_append]; rfl
    exact (hEnd hh).elim
  | cons y ys =>
    cases pre with
    | nil => simp
    | cons a pre =>
      have hneq : a ≠ x := fun he => (List.pairwise_append.mp hd).2.2 a (by simp) x (by simp) he
      simp [List.getLast?_cons, hneq]

/-- Every physical owned label is included in the projection, so order only needs
to track the actual head if that head is owned. This exposes the exact precondition
for the atlas packet extractor on an actual physical state. -/
theorem physical_owned_degree_guard {xs : List Nat} {ps : List (List Nat)}
    (h : PhysicalPackets protects xs ps) (hd : xs.Nodup)
    (s : Strong.State) (he : s.edges = fromPackets ps)
    (hall : ∀ a ∈ Strong.Q, a ∈ xs ∧ xs.getLast? ≠ some a)
    (hHead : ∀ a ∈ Strong.Q, (s.order.head? == some a) = (xs.head? == some a)) :
    ∀ a ∈ Strong.Q, (Strong.neigh s.edges a).length =
        if s.order.head? == some a then 1 else 2 := by
  intro a ha
  have hh := hall a ha
  rw [he, real_owned_degree h hd hh.1 (owned_Q a ha) hh.2, hHead a ha]

end Pancake.StrongPackets
namespace Pancake.StrongPackets
variable {α : Type}

theorem adjacent_length (a : List α) : (adjacent a).length = a.length - 1 := by
  rw [adjacent_zip, List.length_zip, List.length_tail]
  omega

theorem seam_zipIdx_member {l r : List α} {x y : α}
    (hx : l.getLast? = some x) (hy : r.head? = some y) :
    ((x,y),l.length-1) ∈ (((l ++ r).zip (l ++ r).tail).zipIdx) := by
  rw [← adjacent_zip, adjacent_append, hx, hy]
  simp only [seam, List.append_assoc, List.singleton_append]
  rw [List.zipIdx_append, List.zipIdx_cons, adjacent_length, Nat.zero_add]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The actual protected boundary at the end of a prefix of at least two retained vertices
is present with its exact index in the atlas cut list. -/
theorem protectedBoundary_in_cuts {c : Strong.Config} {s t : Strong.State}
    {l r : List Nat} {x y : Nat}
    (hl : 2 ≤ l.length)
    (hx : l.getLast? = some x) (hy : r.head? = some y)
    (he : (Strong.edge x y) ∈ s.edges)
    (hu : Strong.useCut c s (l ++ r) x y (some (Strong.edge x y)) l.length = some t) :
    t ∈ Strong.cuts c s (l ++ r) := by
  unfold Strong.cuts
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  refine ⟨((x,y),l.length-1),seam_zipIdx_member hx hy,?_⟩
  have hn : l.length - 1 ≠ 0 := by omega
  have hi : l.length - 1 + 1 = l.length := by omega
  have hb : (l.length-1 != 0) = true := by simpa using hn
  have hc : s.edges.contains (Strong.edge x y) = true := List.contains_iff_mem.mpr he
  simpa only [hb,hc,Bool.true_and,if_true,hi] using hu

/-- The unprotected-cut branch of the atlas exactly implements its two local guards. -/
theorem exteriorBoundary_in_cuts {c : Strong.Config} {s t : Strong.State}
    {word : List Nat} {h y : Nat}
    (hh : word.head? = some h) (ho : Strong.owned h = true)
    (he : y ∈ Strong.exterior c) (hd : (Strong.neigh s.edges y).length ≤ 1)
    (hn : ∀ a z, (a,z) ∈ word.zip word.tail → z = y → Strong.owned a = false)
    (hu : Strong.useCut c s word 103 y none 0 = some t) :
    t ∈ Strong.cuts c s word := by
  unfold Strong.cuts
  apply List.mem_append_right
  simp only [hh, Option.getD_some, ho, Bool.not_true, Bool.false_eq_true, if_false]
  apply List.mem_filterMap.mpr
  refine ⟨y,he,?_⟩
  have hd' : ¬ (Strong.neigh s.edges y).length > 1 := by omega
  have ha : (word.zip word.tail).any (fun (x,z) => z == y && Strong.owned x) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨⟨a,z⟩,hm,hk⟩ := List.any_eq_true.mp ht
    obtain ⟨hy,ho⟩ := Bool.and_eq_true_iff.mp hk
    have hh := hn a z hm (beq_iff_eq.mp hy)
    rw [hh] at ho
    cases ho
  simpa only [hd', decide_false, ha, Bool.or_self, Bool.false_eq_true, if_false] using hu

end Pancake.StrongPackets
namespace Pancake.StrongPackets

/-- An adjacency out of a named left vertex cannot be invented by filtering, if the
true successor of any such vertex is always retained. -/
theorem filtered_adjacent_from_named {α : Type} (keep named : α → Bool)
    (xs : List α)
    (succ : ∀ a b, (a,b) ∈ adjacent xs → named a = true → keep b = true)
    {a b : α} (ha : named a = true) (h : (a,b) ∈ adjacent (xs.filter keep)) :
    (a,b) ∈ adjacent xs := by
  induction xs with
  | nil => simp [adjacent] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases hk : keep x <;> simp [hk,adjacent] at h
    | cons y ys =>
      have keepTail (u v : α) (h : (u,v) ∈ adjacent (y::ys)) (hu : named u = true) :
          keep v = true :=
        succ u v (by unfold adjacent; exact List.mem_cons_of_mem _ h) hu
      have tailLift (h : (a,b) ∈ adjacent ((y::ys).filter keep)) :
          (a,b) ∈ adjacent (x::y::ys) := by
        unfold adjacent
        exact List.mem_cons_of_mem _ (ih keepTail h)
      by_cases hk : keep x = true
      · have hk' : (x :: y :: ys).filter keep = x :: ((y :: ys).filter keep) := by
          simp only [List.filter_cons,hk,if_true]
        rw [hk'] at h
        cases hh : (y :: ys).filter keep with
        | nil => simp [hh,adjacent] at h
        | cons z zs =>
          rw [hh] at h
          have hd : (a,b) ∈ (x,z) :: adjacent (z :: zs) := h
          rcases List.mem_cons.mp hd with he | ht
          · cases he
            have hy : keep y = true := succ a y (by simp [adjacent]) ha
            have hactual : (y :: ys).filter keep = y :: ys.filter keep := by
              simp only [List.filter_cons,hy,if_true]
            rw [hactual] at hh
            have hz := (List.cons.inj hh).1
            cases hz
            exact List.mem_cons_self
          · exact tailLift (hh.symm ▸ ht)
      · have hf : keep x = false := Bool.eq_false_iff.mpr hk
        exact tailLift (by simpa only [List.filter_cons,hf,Bool.false_eq_true,if_false] using h)

theorem true_successor_retained {xs : List Nat}
    (a b : Nat) (hab : (a,b) ∈ adjacent xs)
    (ha : Strong.owned a = true) :
    (endpoints (protectedPairs protects xs)).contains b = true := by
  apply List.contains_iff_mem.mpr
  apply List.mem_flatMap.mpr
  refine ⟨(a,b),?_,by simp⟩
  apply List.mem_filter.mpr
  exact ⟨hab,by simp [protects,ha]⟩

theorem physical_word_predecessor {xs : List Nat} {a b : Nat}
    (ho : Strong.owned a = true)
    (ha : (a,b) ∈ adjacent (xs.filter (fun x => (endpoints (protectedPairs protects xs)).contains x))) :
    (a,b) ∈ adjacent xs :=
  filtered_adjacent_from_named _ _ xs true_successor_retained ho ha

theorem physical_predecessor_exact {pre tail : List Nat} {a y : Nat}
    (nd : (pre ++ y :: tail).Nodup) (h : (a,y) ∈ adjacent (pre ++ y :: tail)) :
    pre.getLast? = some a := by
  have hn := List.pairwise_append.mp nd
  have hp : y ∉ pre := fun hy => hn.2.2 y hy y (by simp) rfl
  have ht : y ∉ tail := (List.nodup_cons.mp hn.2.1).1
  have hn1 : (a,y) ∉ adjacent pre := fun hm => hp (mem_adjacent_left hm).2
  have hn2 : (a,y) ∉ adjacent tail := fun hm => ht (mem_adjacent_left hm).2
  have hnn : tail.head? ≠ some y := by
    intro he
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp he
    exact ht List.mem_cons_self
  have ha : adjacent (y :: tail) = seam (some y) tail.head? ++ adjacent tail := by
    simpa [adjacent] using adjacent_append [y] tail
  have hs (c d : Option Nat) : (a,y) ∈ seam c d ↔ c = some a ∧ d = some y := by
    cases c <;> cases d <;> simp [seam,eq_comm]
  rw [adjacent_append, ha] at h
  simp [hn1, hn2,hs,hnn] at h
  exact h

theorem physical_exterior_no_spurious_owned_predecessor {pre tail : List Nat} {x y : Nat}
    (nd : (pre ++ y :: tail).Nodup)
    (hx : pre.getLast? = some x) (hxo : Strong.owned x = false) :
    let word := (pre ++ y :: tail).filter
      (fun z => (endpoints (protectedPairs protects (pre ++ y :: tail))).contains z)
    ∀ a z, (a,z) ∈ word.zip word.tail → z = y → Strong.owned a = false := by
  intro word a z hm he
  subst z
  apply Bool.eq_false_iff.mpr
  intro hh
  rw [← adjacent_zip] at hm
  have he := physical_predecessor_exact nd (physical_word_predecessor hh hm)
  rw [hx] at he
  cases he
  rw [hxo] at hh
  cases hh

theorem filterMap_zero_of_filtered {α β : Type} {xs : List α} {f : α → Option β}
    (p : α → Bool) (hh : xs.filterMap f = []) :
    (xs.filter p).filterMap f = [] := by
  exact List.filterMap_eq_nil_iff.mpr
      fun x hx => List.filterMap_eq_nil_iff.mp hh x (List.mem_filter.mp hx).1

theorem exterior_boundary_degree {pre tail : List Nat} {x y : Nat} {ps : List (List Nat)}
    (nd : (pre ++ y :: tail).Nodup)
    (hp : PhysicalPackets protects (pre ++ y :: tail) ps)
    (hx : pre.getLast? = some x) (hxo : Strong.owned x = false) (hyo : Strong.owned y = false) :
    (Strong.neigh (fromPackets ps) y).length ≤ 1 := by
  have hn := List.pairwise_append.mp nd
  have npre : y ∉ pre := fun hy => hn.2.2 y hy y (by simp) rfl
  have ntail : y ∉ tail := (List.nodup_cons.mp hn.2.1).1
  have hzero1 := filterMap_zero_of_filtered (fun (a,b) => protects a b)
    (no_directed_neighbors_of_outside npre)
  have hzero2 := filterMap_zero_of_filtered (fun (a,b) => protects a b)
    (no_directed_neighbors_of_outside ntail)
  have hlen := (neigh_perm_directed ps y).length_eq
  rw [← hp.pairs, protectedPairs] at hlen
  have hs : adjacent (y :: tail) = seam (some y) tail.head? ++ adjacent tail := by
    simpa [adjacent] using adjacent_append [y] tail
  rw [adjacent_append, hs] at hlen
  simp only [List.filter_append, List.filterMap_append, hx, List.head?_cons,
    hzero1,hzero2,List.nil_append,List.append_nil] at hlen
  have hzero : (seam (some x) (some y)).filter (fun (a,b) => protects a b) = [] := by
    simp [seam,protects,hxo,hyo]
  rw [hzero] at hlen
  simp only [List.filterMap_nil, List.nil_append] at hlen
  rw [hlen]
  cases hh : tail.head? with
  | none => simp [seam]
  | some z =>
    simp only [seam]
    by_cases hz : Strong.owned z = true
    · simp [protects, hyo,hz,neighborFrom]
    · have hzf : Strong.owned z = false := Bool.eq_false_iff.mpr hz
      simp [protects,hyo,hzf,neighborFrom]

end Pancake.StrongPackets
