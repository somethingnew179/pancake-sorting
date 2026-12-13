import Strong
import Fee

/-! Local relabeling using the four names of the finite strong atlas. These
lemmas concern consistency of naming, not completeness of physical traces. -/
namespace Pancake.Strong

private def available (pool used : List Nat) : List Nat :=
  pool.filter fun a => !(used.contains a)

private theorem filter_ne_length (l : List Nat) (hn : l.Nodup) (a : Nat) :
    l.length ≤ (l.filter (fun b => b != a)).length + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h := List.nodup_cons.mp hn
    by_cases hab : b = a
    · subst b
      have hh : l.filter (fun b => b != a) = l := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hne : x ≠ a := by
          intro hEq
          subst x
          exact h.1 hx
        simpa using hne
      simp [hh]
    · have htail := ih h.2
      simpa [hab, Nat.add_right_comm] using Nat.succ_le_succ htail

private theorem available_length (pool used : List Nat) (hn : pool.Nodup) :
    pool.length ≤ (available pool used).length + used.length := by
  induction used with
  | nil => simp [available, List.filter_eq_self.mpr]
  | cons a us ih =>
    have hp : (available pool us).Nodup := (List.filter_sublist).nodup hn
    have hh := filter_ne_length _ hp a
    have he : available pool (a :: us) =
        (available pool us).filter (fun b => b != a) := by
      simp only [available, List.filter_filter, List.contains_cons, Bool.not_or, bne]

    rw [he, List.length_cons]
    omega

/-- Prolong a list of already assigned slots by distinct fresh ones, without
changing any old assignment. It suffices that old + fresh fit the pool. -/
theorem reserve_codes (pool used : List Nat) (n : Nat)
    (hp : pool.Nodup) (hu : used.Nodup) (hsub : used ⊆ pool)
    (hcap : used.length + n ≤ pool.length) :
    ∃ extra : List Nat, extra.length = n ∧ (used ++ extra).Nodup ∧ (used ++ extra) ⊆ pool := by
  let ext := (available pool used).take n
  have ha := available_length pool used hp
  have hlen : ext.length = n := by
    simp only [ext, List.length_take]
    omega
  have hs : ext.Sublist (available pool used) := List.take_sublist _ _
  have hx : ext.Nodup := hs.nodup ((List.filter_sublist).nodup hp)
  have he : ∀ a ∈ ext, a ∈ pool ∧ a ∉ used := by
    intro a aa
    have hh := List.mem_filter.mp (hs.subset aa)
    exact ⟨hh.1, by simpa using hh.2⟩
  refine ⟨ext, hlen, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    exact ⟨hu, hx, fun a ha b hb hab => (he b hb).2 (hab ▸ ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hsub h
    · exact (he a h).1

private theorem lookup_pair {rs : List (Nat × Nat)} {x y : Nat}
    (hn : (rs.map Prod.fst).Nodup) (hm : (x,y) ∈ rs) :
    rs.lookup x = some y := by
  induction rs with
  | nil => simp at hm
  | cons a rs ih =>
    obtain ⟨ak,av⟩ := a
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      simp
    · have ha : x ∈ rs.map Prod.fst := List.mem_map.mpr ⟨(x,y),hm,rfl⟩
      have hne : x ≠ ak := fun e => hh.1 (e ▸ ha)
      rw [List.lookup_cons]
      have hb : (x == ak) = false := by simpa using hne
      simp [hb, ih hh.2 hm]

private theorem unique_value {rs : List (Nat × Nat)} {x x' y : Nat}
    (hn : (rs.map Prod.snd).Nodup)
    (hx : (x,y) ∈ rs) (hx' : (x',y) ∈ rs) :
    x = x' := by
  induction rs with
  | nil => simp at hx
  | cons h rs ih =>
    obtain ⟨hk,hv⟩ := h
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with hx | hx <;>
      rcases List.mem_cons.mp hx' with hx' | hx'
    · simpa using congrArg Prod.fst (hx.trans hx'.symm)
    · have ha : y ∈ rs.map Prod.snd := List.mem_map.mpr ⟨(x',y),hx',rfl⟩
      exact False.elim (hh.1 ((congrArg Prod.snd hx) ▸ ha))
    · have ha : y ∈ rs.map Prod.snd := List.mem_map.mpr ⟨(x,y),hx,rfl⟩
      exact False.elim (hh.1 ((congrArg Prod.snd hx') ▸ ha))
    · exact ih hh.2 hx hx'

private theorem lookup_mem {rs : List (Nat × Nat)} {x y : Nat}
    (h : rs.lookup x = some y) : (x,y) ∈ rs := by
  obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A finite map by simultaneous distinct lists of keys and names. -/
def ghostMap (used codes : List Nat) (x : Nat) : Nat :=
  ((used.zip codes).lookup x).getD x

theorem ghostMap_agrees (used codes fresh extra : List Nat)
    (hlen : used.length = codes.length) {x : Nat} (hx : x ∈ used) :
    ghostMap (used ++ fresh) (codes ++ extra) x = ghostMap used codes x := by
  have he : (used.zip codes).map Prod.fst = used := List.map_fst_zip (by omega)
  have hn : (used.zip codes).lookup x ≠ none := by
    intro h
    obtain ⟨p,hp,hxe⟩ := List.mem_map.mp (he.symm ▸ hx)
    have hnn := List.lookup_eq_none_iff.mp h p hp
    simp [hxe] at hnn
  unfold ghostMap
  rw [List.zip_append hlen, List.lookup_append]
  cases hh : (used.zip codes).lookup x with
  | none => exact False.elim (hn hh)
  | some _ => rfl

theorem ghostMap_uses_code (keys codes : List Nat)
    (hlen : keys.length = codes.length) {x : Nat} (hx : x ∈ keys) :
    ghostMap keys codes x ∈ codes := by
  let rs := keys.zip codes
  have he : rs.map Prod.fst = keys := List.map_fst_zip (by omega)
  have hf : rs.map Prod.snd = codes := List.map_snd_zip (by omega)
  have hn : rs.lookup x ≠ none := by
    intro h
    obtain ⟨p,hp,hxe⟩ := List.mem_map.mp (he.symm ▸ hx)
    have hnn := List.lookup_eq_none_iff.mp h p hp
    simp [hxe] at hnn
  change (rs.lookup x).getD x ∈ codes
  cases hh : rs.lookup x with
  | none => exact False.elim (hn hh)
  | some y =>
    change y ∈ codes
    rw [← hf]
    exact List.mem_map.mpr ⟨(x,y),lookup_mem hh,rfl⟩

theorem ghostMap_inj (keys codes : List Nat) (nC : codes.Nodup)
    (hlen : keys.length = codes.length) {x y : Nat}
    (hx : x ∈ keys) (hy : y ∈ keys) (heq : ghostMap keys codes x = ghostMap keys codes y) :
    x = y := by
  let rs := keys.zip codes
  have he : rs.map Prod.fst = keys := List.map_fst_zip (by omega)
  have hf : rs.map Prod.snd = codes := List.map_snd_zip (by omega)
  have hn (z : Nat) (hz : z ∈ keys) : rs.lookup z ≠ none := by
    intro h
    obtain ⟨p,hp,hze⟩ := List.mem_map.mp (he.symm ▸ hz)
    have hnn := List.lookup_eq_none_iff.mp h p hp
    simp [hze] at hnn
  change (rs.lookup x).getD x = (rs.lookup y).getD y at heq
  cases h₁ : rs.lookup x with
  | none => exact False.elim (hn _ hx h₁)
  | some a =>
    cases h₂ : rs.lookup y with
    | none => exact False.elim (hn _ hy h₂)
    | some b =>
      have heq : a = b := by simpa [h₁,h₂] using heq
      subst b
      exact unique_value (hf.symm ▸ nC) (lookup_mem h₁) (lookup_mem h₂)

/-- Four actual ghost names suffice for an extension of any current
assignment to up to four distinct simultaneously relevant anonymous pancakes.
The extended assignment preserves every old name. -/
theorem extend_ghostMap (live codes fresh : List Nat)
    (hlen : live.length = codes.length) (hcodes : codes.Nodup)
    (hsub : codes ⊆ ghosts) (hcap : live.length + fresh.length ≤ 4) :
    ∃ newCodes : List Nat,
      newCodes.length = (live ++ fresh).length ∧
      newCodes.Nodup ∧ newCodes ⊆ ghosts ∧
      (∀ x ∈ live, ghostMap (live ++ fresh) newCodes x = ghostMap live codes x) := by
  have hd : ghosts.Nodup := by decide
  have hc : codes.length + fresh.length ≤ ghosts.length := by
    change codes.length + fresh.length ≤ 4
    omega
  obtain ⟨extra,hL,hN,hS⟩ := reserve_codes ghosts codes fresh.length hd hcodes hsub hc
  exact ⟨codes ++ extra, by simp [hlen,hL], hN,hS,
    fun x hx => ghostMap_agrees live codes fresh extra hlen hx⟩

theorem ghostMap_fixes_unlisted (keys codes : List Nat) (x : Nat) (hx : x ∉ keys) :
    ghostMap keys codes x = x := by
  let rs := keys.zip codes
  have hh : rs.lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have hm : p.1 ∈ keys := (List.of_mem_zip (by simpa using hp : (p.1, p.2) ∈ keys.zip codes)).1
    have hne : x ≠ p.1 := fun e => hx (e.symm ▸ hm)
    simpa using hne
  change (rs.lookup x).getD x = x
  simp [hh]

def activeGhosts (s : State) : List Label :=
  let sig := fun x => (neigh s.edges x).mergeSort
  let a := ghosts.filter (fun x => !(sig x).isEmpty)
  a.mergeSort (fun a b => compare (sig a, a) (sig b, b) != .gt)

def normalizeName (s : State) : Label → Label := ghostMap (activeGhosts s) ghosts

private theorem active_length (s : State) : (activeGhosts s).length ≤ ghosts.length := by
  unfold activeGhosts
  simp [List.length_filter_le]

theorem active_subset (s : State) : activeGhosts s ⊆ ghosts := by
  intro a ha
  unfold activeGhosts at ha
  exact List.filter_sublist.subset ((List.mergeSort_perm _ _).mem_iff.mp ha)

private theorem active_zip (s : State) :
    (activeGhosts s).zip ghosts =
      (activeGhosts s).zip (ghosts.take (activeGhosts s).length) := by
  have h := List.zip_eq_zip_take_min (l₁ := activeGhosts s) (l₂ := ghosts)
  simpa [Nat.min_eq_left (active_length s)] using h

private theorem normalizeName_take (s : State) (x : Label) :
    normalizeName s x = ghostMap (activeGhosts s) (ghosts.take (activeGhosts s).length) x := by
  unfold normalizeName ghostMap
  rw [← active_zip]

theorem normalizeName_fixed (s : State) {x : Label} (hx : x ∉ ghosts) :
    normalizeName s x = x :=
  ghostMap_fixes_unlisted _ _ x (fun h => hx (active_subset s h))

theorem normalizeName_active (s : State) {x : Label} (hx : x ∈ activeGhosts s) :
    normalizeName s x ∈ ghosts := by
  rw [normalizeName_take]
  have hlen : (activeGhosts s).length = (ghosts.take (activeGhosts s).length).length := by
    simp [Nat.min_eq_left (active_length s)]
  exact (List.take_sublist _ _).subset (ghostMap_uses_code _ _ hlen hx)

/-- Normalization preserves distinctions between live ghosts, between ordinary
labels, and between a live ghost and an ordinary label. Inactive ghost names
are deliberately excluded: they are available for later reuse. -/
theorem normalizeName_inj (s : State) {x y : Label}
    (hx : x ∈ activeGhosts s ∨ x ∉ ghosts)
    (hy : y ∈ activeGhosts s ∨ y ∉ ghosts)
    (he : normalizeName s x = normalizeName s y) : x = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hlen : (activeGhosts s).length = (ghosts.take (activeGhosts s).length).length := by
      simp [Nat.min_eq_left (active_length s)]
    have hn : (ghosts.take (activeGhosts s).length).Nodup :=
      (List.take_sublist _ _).nodup (by decide)
    rw [normalizeName_take, normalizeName_take] at he
    exact ghostMap_inj _ _ hn hlen hx hy he
  · rw [normalizeName_fixed s hy] at he
    exact False.elim (hy (he ▸ normalizeName_active s hx))
  · rw [normalizeName_fixed s hx] at he
    exact False.elim (hx (he.symm ▸ normalizeName_active s hy))
  · simpa only [normalizeName_fixed s hx, normalizeName_fixed s hy] using he

theorem normalize_edges (c : Config) (s : State) :
    (normalize c s).edges = sortEdges (s.edges.map fun (a,b) =>
      edge (normalizeName s a) (normalizeName s b)) := rfl

theorem normalize_order (c : Config) (s : State) :
    (normalize c s).order = s.order.map (normalizeName s) := rfl

theorem activeGhosts_iff (s : State) (x : Label) :
    x ∈ activeGhosts s ↔ x ∈ ghosts ∧ neigh s.edges x ≠ [] := by
  unfold activeGhosts
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  rw [(List.mergeSort_perm _ _).isEmpty_eq]
  simp

theorem ghost_live_of_incident (s : State) (x y : Label)
    (hxy : (x,y) ∈ s.edges) :
    (x ∈ activeGhosts s ∨ x ∉ ghosts) ∧ (y ∈ activeGhosts s ∨ y ∉ ghosts) := by
  have hleft : y ∈ neigh s.edges x := by
    apply List.mem_filterMap.mpr
    exact ⟨(x,y), hxy, by simp⟩
  have hright : x ∈ neigh s.edges y := by
    apply List.mem_filterMap.mpr
    refine ⟨(x,y), hxy, ?_⟩
    by_cases h : y = x
    · simp [h]
    · have hh : (y == x) = false := by simpa using h
      have hh2 : (x == y) = false := by simpa using Ne.symm h
      simp [neigh,hh,hh2]
  constructor
  · by_cases hg : x ∈ ghosts
    · exact Or.inl ((activeGhosts_iff s x).mpr ⟨hg, by
        intro he
        rw [he] at hleft
        exact List.not_mem_nil hleft⟩)
    · exact Or.inr hg
  · by_cases hg : y ∈ ghosts
    · exact Or.inl ((activeGhosts_iff s y).mpr ⟨hg, by
        intro he
        rw [he] at hright
        exact List.not_mem_nil hright⟩)
    · exact Or.inr hg

theorem edge_eq_iff_unordered (x y a b : Label) :
    edge x y = edge a b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold edge
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change min x y = min a b at h₁
    change max x y = max a b at h₂
    by_cases hxy : x ≤ y <;> by_cases hab : a ≤ b <;>
      simp only [Nat.min_def, Nat.max_def, hxy, hab, if_true, if_false] at h₁ h₂ <;>
      simp [h₁,h₂]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [Nat.min_comm, Nat.max_comm]

theorem normalizeName_owned (s : State) {x : Label}
    (hx : x ∈ activeGhosts s ∨ x ∉ ghosts) :
    owned (normalizeName s x) = owned x := by
  have hg (a : Label) (hh : a ∈ ghosts) : owned a = false := by
    simp only [ghosts, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with h|h|h|h <;> subst a <;> decide
  rcases hx with hx | hx
  · rw [hg _ (normalizeName_active s hx), hg _ (active_subset s hx)]
  · rw [normalizeName_fixed s hx]

/-- Independently of the sorting implementation inside normalization, an
edge with fixed nonghost endpoints belongs to the old edge list iff its
unchanged pair belongs to the normalized edge list. -/
theorem normalize_mem_fixed_edge (c : Config) (s : State) (a b : Label)
    (ha : a ∉ ghosts) (hb : b ∉ ghosts)
    (hs : ∀ e ∈ s.edges, e.1 ≤ e.2) :
    edge a b ∈ (normalize c s).edges ↔ edge a b ∈ s.edges := by
  rw [normalize_edges]
  unfold sortEdges
  rw [(List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro he
    obtain ⟨⟨x,y⟩,hxy,h⟩ := List.mem_map.mp he
    have hxhy := ghost_live_of_incident s x y hxy
    have hex := (edge_eq_iff_unordered _ _ _ _).mp h
    have hf (u v : Label) (hu : u ∈ activeGhosts s ∨ u ∉ ghosts)
        (hv : v ∉ ghosts) (h : normalizeName s u = v) : u = v :=
      normalizeName_inj s hu (Or.inr hv) (h.trans (normalizeName_fixed s hv).symm)
    have hsort : edge x y = (x,y) := by
      have h := hs _ hxy
      change x ≤ y at h
      simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
    rcases hex with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
    · rw [← hf x a hxhy.1 ha hxa, ← hf y b hxhy.2 hb hyb, hsort]
      exact hxy
    · rw [← hf x b hxhy.1 hb hxb, ← hf y a hxhy.2 ha hya]
      have heq : edge y x = edge x y := by exact (edge_eq_iff_unordered _ _ _ _).2 (Or.inr ⟨rfl,rfl⟩)
      rw [heq,hsort]
      exact hxy
  · intro he
    refine List.mem_map.mpr ⟨edge a b, he, ?_⟩
    by_cases hh : a ≤ b
    · simp only [edge,Nat.min_eq_left hh,Nat.max_eq_right hh]
      rw [normalizeName_fixed s ha, normalizeName_fixed s hb]
      simp [Nat.min_eq_left hh,Nat.max_eq_right hh]
    · have hh' : b ≤ a := Nat.le_of_not_ge hh
      simp only [edge,Nat.min_eq_right hh',Nat.max_eq_left hh']
      rw [normalizeName_fixed s ha, normalizeName_fixed s hb]
      simp [Nat.min_eq_left hh',Nat.max_eq_right hh']

/-- Extend an actual physical passport (a finite bijective naming of canonical
and live-anonymous physical ranks). Keep canonical codes and all live names.
Only the supplied, mutually distinct fresh ranks draw new ghost codes. -/
theorem extend_passport (known fixed live codes fresh : List Nat)
    (hk : known.length = fixed.length) (hl : live.length = codes.length)
    (hfixed : fixed.Nodup) (hsep : ∀ a ∈ fixed, a ∉ ghosts)
    (hcodes : codes.Nodup) (hsub : codes ⊆ ghosts)
    (hranks : (known ++ live ++ fresh).Nodup)
    (hcap : live.length + fresh.length ≤ 4) :
    ∃ newCodes : List Nat,
      newCodes.length = (known ++ live ++ fresh).length ∧
      newCodes.Nodup ∧
      (∀ x ∈ known ++ live,
        ghostMap (known ++ live ++ fresh) newCodes x =
        ghostMap (known ++ live) (fixed ++ codes) x) ∧
      (∀ x ∈ fresh, ghostMap (known ++ live ++ fresh) newCodes x ∈ ghosts) ∧
      (∀ x y, x ∈ known ++ live ++ fresh → y ∈ known ++ live ++ fresh →
        ghostMap (known ++ live ++ fresh) newCodes x =
        ghostMap (known ++ live ++ fresh) newCodes y → x = y) := by
  have hn : ghosts.Nodup := by decide
  have hc : codes.length + fresh.length ≤ ghosts.length := by
    change codes.length + fresh.length ≤ 4
    omega
  obtain ⟨extra,hL,hN,hS⟩ := reserve_codes ghosts codes fresh.length hn hcodes hsub hc
  have hP : ((fixed ++ codes) ++ extra).Nodup := by
    rw [List.append_assoc, List.Nodup, List.pairwise_append]
    exact ⟨hfixed,hN,fun a ha b hb he => hsep a ha (he.symm ▸ hS hb)⟩
  have hlen : (known ++ live ++ fresh).length = ((fixed ++ codes) ++ extra).length := by
    simp [hk,hl,hL]
  refine ⟨(fixed ++ codes) ++ extra, hlen.symm, hP, ?_, ?_, ?_⟩
  · intro x hx
    apply ghostMap_agrees
    · simp [hk,hl]
    · exact hx
  · intro x hx
    have hhL : (known ++ live).length = (fixed ++ codes).length := by simp [hk,hl]
    have hnot : x ∉ (known ++ live) := by
      have hh := (List.pairwise_append.mp hranks).2.2
      exact fun he => hh x he x hx rfl
    have hnone : ((known ++ live).zip (fixed ++ codes)).lookup x = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      have hp₁ := (List.of_mem_zip (by simpa using hp :
        (p.1,p.2) ∈ (known ++ live).zip (fixed ++ codes))).1
      have hne : x ≠ p.1 := fun e => hnot (e.symm ▸ hp₁)
      simpa using hne
    unfold ghostMap
    rw [List.zip_append hhL, List.lookup_append, hnone]
    have hi := ghostMap_uses_code fresh extra hL.symm hx
    exact hS (List.mem_append.mpr (Or.inr hi))
  · intro x y hx hy he
    exact ghostMap_inj _ _ hP hlen hx hy he

theorem map_ghostMap (keys codes : List Nat) (hn : keys.Nodup)
    (hlen : keys.length = codes.length) :
    keys.map (ghostMap keys codes) = codes := by
  induction keys generalizing codes with
  | nil => cases codes <;> simp_all
  | cons x keys ih =>
    cases codes with
    | nil => simp at hlen
    | cons a codes =>
      have h := List.nodup_cons.mp hn
      have hh : keys.length = codes.length := by simpa using hlen
      have he : ghostMap (x :: keys) (a :: codes) x = a := by
        simp [ghostMap]
      simp only [List.map_cons, he, List.cons.injEq, true_and]
      refine Eq.trans ?_ (ih codes h.2 hh)
      apply List.map_congr_left
      intro y hy
      have hn : y ≠ x := fun he => h.1 (he ▸ hy)
      have hb : (y == x) = false := by simpa using hn
      unfold ghostMap
      rw [List.zip_cons_cons, List.lookup_cons]
      simp [hb]

theorem ghostMap_compose (keys codes : List Nat)
    (hn : keys.Nodup) (hlen : keys.length = codes.length)
    (f : Nat → Nat) {x : Nat} (hx : x ∈ keys) :
    ghostMap keys (codes.map f) x = f (ghostMap keys codes x) := by
  have hh : keys.map (ghostMap keys (codes.map f)) =
      keys.map (fun x => f (ghostMap keys codes x)) := by
    rw [map_ghostMap _ _ hn (by simpa using hlen)]
    change codes.map f = keys.map (f ∘ ghostMap keys codes)
    rw [← List.map_map, map_ghostMap _ _ hn hlen]
  exact List.map_inj_left.mp hh x hx

theorem normalize_edge_equality (s : State) {x y a b : Label}
    (hx : x ∈ activeGhosts s ∨ x ∉ ghosts)
    (hy : y ∈ activeGhosts s ∨ y ∉ ghosts)
    (ha : a ∈ activeGhosts s ∨ a ∉ ghosts)
    (hb : b ∈ activeGhosts s ∨ b ∉ ghosts) :
    edge (normalizeName s x) (normalizeName s y) =
      edge (normalizeName s a) (normalizeName s b) ↔ edge x y = edge a b := by
  rw [edge_eq_iff_unordered, edge_eq_iff_unordered]
  constructor
  · intro h
    rcases h with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
    · exact Or.inl ⟨normalizeName_inj s hx ha hxa, normalizeName_inj s hy hb hyb⟩
    · exact Or.inr ⟨normalizeName_inj s hx hb hxb, normalizeName_inj s hy ha hya⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

/-- After a transition, compose the physical passport with the algorithm's
normalization function. This formalizes an admissible updated choice of name;
no assumption of canonical equivalence of differently named input states. -/
theorem passport_after_normalize (s : State) (keys codes : List Nat)
    (hn : keys.Nodup) (hlen : keys.length = codes.length)
    (hLive : ∀ a ∈ codes, a ∈ activeGhosts s ∨ a ∉ ghosts)
    (hCodes : codes.Nodup) :
    ∃ newCodes : List Nat, keys.length = newCodes.length ∧ newCodes.Nodup ∧
      (∀ a ∈ keys, ghostMap keys newCodes a = normalizeName s (ghostMap keys codes a)) ∧
      (∀ a ∈ codes, a ∉ ghosts → a ∈ newCodes) ∧
      (∀ a ∈ codes, a ∈ ghosts → normalizeName s a ∈ newCodes ∧ normalizeName s a ∈ ghosts) := by
  let newCodes := codes.map (normalizeName s)
  have hn' : newCodes.Nodup := by
    have H (l : List Nat) (hN : l.Nodup) (hS : l ⊆ codes) :
      (l.map (normalizeName s)).Nodup := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.nodup_cons]
        have h := List.nodup_cons.mp hN
        refine ⟨?_,ih h.2 (fun x hx => hS (List.mem_cons_of_mem _ hx))⟩
        intro he
        obtain ⟨x,hx,heq⟩ := List.mem_map.mp he
        have h₁ := hLive a (hS List.mem_cons_self)
        have h₂ := hLive x (hS (List.mem_cons_of_mem _ hx))
        exact h.1 ((normalizeName_inj s h₂ h₁ heq) ▸ hx)
    exact H codes hCodes (fun _ hx => hx)
  refine ⟨newCodes,by simpa [newCodes] using hlen,hn',?_,?_,?_⟩
  · intro a ha
    exact ghostMap_compose keys codes hn hlen _ ha
  · intro a ha hf
    exact List.mem_map.mpr ⟨a,ha,normalizeName_fixed s hf⟩
  · intro a ha hg
    rcases hLive a ha with h | h
    · exact ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,normalizeName_active s h⟩
    · exact (h hg).elim

/-- If a protected edge disappears, a physical rank may cease to matter. The
restriction retains all name assignments on survivors and forgets dead ghosts. -/
theorem restrict_passport (keys codes : List Nat) (keep : Nat → Bool)
    (hkeys : keys.Nodup) (hcodes : codes.Nodup)
    (hlen : keys.length = codes.length) :
    let keys' := keys.filter keep
    let codes' := keys'.map (ghostMap keys codes)
    keys'.Nodup ∧ codes'.Nodup ∧ codes'.Sublist codes ∧
      (∀ a ∈ keys', ghostMap keys' codes' a = ghostMap keys codes a) := by
  dsimp only
  have hh : (keys.filter keep).Nodup := List.filter_sublist.nodup hkeys
  have hs : ((keys.filter keep).map (ghostMap keys codes)).Sublist codes := by
    have hs0 := (List.filter_sublist (p := keep) (l := keys)).map (ghostMap keys codes)
    rw [map_ghostMap keys codes hkeys hlen] at hs0
    exact hs0
  refine ⟨hh,hs.nodup hcodes,hs,?_⟩
  have he := map_ghostMap (keys.filter keep) ((keys.filter keep).map (ghostMap keys codes))
    hh (by simp)
  exact List.map_inj_left.mp he

theorem normalize_head_observation (c : Config) (s : State) (x : Label)
    (hx : x ∉ ghosts)
    (hh : ∀ a, s.order.head? = some a → a ∈ activeGhosts s ∨ a ∉ ghosts) :
    (normalize c s).order.head? = some x ↔ s.order.head? = some x := by
  rw [normalize_order, List.head?_map]
  cases hd : s.order.head? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro he
      exact normalizeName_inj s (hh a hd) (Or.inr hx) ((Option.some.inj he).trans (normalizeName_fixed s hx).symm)
    · intro he
      simpa [he] using normalizeName_fixed s hx

end Pancake.Strong

#print axioms Pancake.Strong.extend_passport
#print axioms Pancake.Strong.passport_after_normalize

namespace Pancake

/-- Weight only nontarget, noninitial edges. The weight may count strong
endpoints, or may just count the number of protected temporary edges. -/
def temporaryWeight (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (a b : Nat) : Int :=
  if I a b || T a b then 0 else f a b

private theorem temp_symm (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (hf : ∀ a b, f a b = f b a) (hI : ∀ a b, I a b = I b a)
    (hT : ∀ a b, T a b = T b a) (a b : Nat) :
    temporaryWeight f I T a b = temporaryWeight f I T b a := by
  simp only [temporaryWeight, hf a b, hI a b, hT a b]

theorem temporary_cost_bounds (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (hn : ∀ a b, 0 ≤ f a b) (ks : List (Cut Nat)) :
    0 ≤ addWeight (temporaryWeight f I T) ks ∧
    0 ≤ delWeight (temporaryWeight f I T) ks ∧
    addWeight (temporaryWeight f I T) ks ≤ rawTotal f I T ks ∧
    delWeight (temporaryWeight f I T) ks ≤ rawTotal f I T ks := by
  induction ks with
  | nil => simp [addWeight,delWeight,rawTotal]
  | cons k ks ih =>
    have hd := hn k.pivot k.below
    have ha := hn k.oldHead k.below
    obtain ⟨ihA,ihD,ihAR,ihDR⟩ := ih
    simp only [rawTotal,addWeight,delWeight,List.map_cons,List.sum_cons,weightedMembership,
      temporaryWeight] at *
    cases h₁ : I k.pivot k.below <;> cases h₂ : T k.pivot k.below <;>
      cases h₃ : I k.oldHead k.below <;> cases h₄ : T k.oldHead k.below <;>
      simp only [h₁,h₂,h₃,h₄,Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true] at * <;>
      omega

/-- Every unfinished temporary edge is accounted for both in the spent fees
and in the residual fee of a completed path. The endpoint assumptions say
there are no temporary edges at the source or sorted target. -/
theorem live_temp_pays_twice {xs ys zs : List Nat} {pre post : List (Cut Nat)}
    (tr1 : CutTrace xs ys pre) (tr2 : CutTrace ys zs post)
    (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (hf : ∀ a b, f a b = f b a) (hI : ∀ a b, I a b = I b a)
    (hT : ∀ a b, T a b = T b a) (hn : ∀ a b, 0 ≤ f a b)
    (hx : adjacencySum (temporaryWeight f I T) xs = 0)
    (hz : adjacencySum (temporaryWeight f I T) zs = 0) :
    adjacencySum (temporaryWeight f I T) ys ≤ rawTotal f I T pre ∧
    adjacencySum (temporaryWeight f I T) ys ≤ rawTotal f I T post := by
  have P := cutTrace_telescope tr1 _ (temp_symm _ _ _ hf hI hT)
  have Q := cutTrace_telescope tr2 _ (temp_symm _ _ _ hf hI hT)
  rw [hx] at P
  rw [hz] at Q
  have ⟨_,pd,pa,_⟩ := temporary_cost_bounds f I T hn pre
  have ⟨qa,_,_,qd⟩ := temporary_cost_bounds f I T hn post
  omega

end Pancake

#print axioms Pancake.live_temp_pays_twice

namespace Pancake.Strong

private theorem nodup_subset_length (a b : List Nat)
    (hN : a.Nodup) (hS : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    have h := List.nodup_cons.mp hN
    have hx : x ∈ b := hS List.mem_cons_self
    have hh : a ⊆ b.erase x := by
      intro y hy
      have hxy : y ≠ x := fun e => h.1 (e ▸ hy)
      exact (List.mem_erase_of_ne hxy).mpr (hS (List.mem_cons_of_mem _ hy))
    have ih := ih _ h.2 hh
    rw [List.length_erase_of_mem hx] at ih
    have hp : b.length > 0 := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem ghost_not_owned {x : Label} (hx : x ∈ ghosts) : owned x = false := by
  simp only [ghosts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h|h|h|h <;> subst x <;> decide

private def pickGhost (e : Edge) : Option Label :=
  if ghosts.contains e.1 then some e.1
  else if ghosts.contains e.2 then some e.2 else none

private theorem pickGhost_of_incident {x y : Label} (hx : x ∈ ghosts)
    (ho : owned x = true ∨ owned y = true) :
    pickGhost (x,y) = some x ∧ pickGhost (y,x) = some x := by
  have hh : ghosts.contains x = true := List.contains_iff_mem.mpr hx
  have hn : y ∉ ghosts := by
    intro hy
    simp [ghost_not_owned hx, ghost_not_owned hy] at ho
  have hf : ghosts.contains y = false := by simpa using hn
  simp [pickGhost,hx,hn]

/-- Every active ghost is an endpoint of a temporary edge, and each
protected edge carries at most one ghost. This compensates for two ghosts
sharing an owned neighbor; disjoint ghost names do not require distinct
owned labels. -/
theorem activeGhosts_le_temporary (c : Config) (s : State)
    (hp : ∀ a b, (a,b) ∈ s.edges → owned a = true ∨ owned b = true)
    (ht : ∀ a b, (a,b) ∈ canonical c → a ∉ ghosts ∧ b ∉ ghosts) :
    (activeGhosts s).length ≤ (s.edges.filter fun e => !(canonical c).contains e).length := by
  let E := s.edges.filter fun e => !(canonical c).contains e
  have hs : activeGhosts s ⊆ E.filterMap pickGhost := by
    intro a ha
    obtain ⟨hg,ha⟩ := (activeGhosts_iff s a).mp ha
    have hpos : (neigh s.edges a).isEmpty = false := List.isEmpty_eq_false_iff.mpr ha
    obtain ⟨p,hp'⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hpos
    obtain ⟨⟨b,d⟩,hE,he⟩ := List.mem_filterMap.mp hp'
    change (if b == a then some d else if d == a then some b else none) = some p at he
    by_cases hab : a = b
    · subst b
      have hno : (a,d) ∉ canonical c := fun ht' => (ht _ _ ht').1 hg
      exact List.mem_filterMap.mpr ⟨(a,d), List.mem_filter.mpr ⟨hE, by simpa using hno⟩,
        (pickGhost_of_incident hg (hp _ _ hE)).1⟩
    · have hFalse : (b == a) = false := by simpa using Ne.symm hab
      by_cases had : a = d
      · subst d
        have hno : (b,a) ∉ canonical c := fun ht' => (ht _ _ ht').2 hg
        have hh : owned a = true ∨ owned b = true := (hp _ _ hE).symm
        exact List.mem_filterMap.mpr ⟨(b,a), List.mem_filter.mpr ⟨hE, by simpa using hno⟩,
          (pickGhost_of_incident hg hh).2⟩
      · have hd : (d == a) = false := by simpa using Ne.symm had
        simp [hFalse,hd] at he
  have hn : (activeGhosts s).Nodup := by
    unfold activeGhosts
    exact (List.mergeSort_perm _ _).nodup_iff.mpr
      (List.filter_sublist.nodup (by decide : ghosts.Nodup))
  exact Nat.le_trans (nodup_subset_length _ _ hn hs) (List.length_filterMap_le _ _)

end Pancake.Strong

namespace Pancake.Strong

theorem canonical_ghostfree (c : Config) :
    ∀ a b, (a,b) ∈ canonical c → a ∉ ghosts ∧ b ∉ ghosts := by
  let raw := links ((if c.left then 0 else 12) :: Q ++ [if c.right then 10 else 11])
  have hc : (raw ++ target).all
    (fun e => !(ghosts.contains e.1) && !(ghosts.contains e.2)) = true := by
      obtain ⟨l,r,need,budget⟩ := c
      cases l <;> cases r <;> rfl
  intro a b hab
  change (a,b) ∈ sortEdges raw ++ target at hab
  rw [List.mem_append] at hab
  rcases hab with hab | hab
  · have hm : (a,b) ∈ raw := (List.mergeSort_perm _ _).mem_iff.mp hab
    have hh := List.all_eq_true.mp hc _ (List.mem_append.mpr (Or.inl hm))
    simpa using hh
  · have hh := List.all_eq_true.mp hc _ (List.mem_append.mpr (Or.inr hab))
    simpa using hh

theorem temporary_protection_units (E : List Edge)
    (hp : ∀ a b, (a,b) ∈ E → owned a = true ∨ owned b = true) :
    E.length ≤ (E.map incident).sum := by
  induction E with
  | nil => simp
  | cons h E ih =>
    obtain ⟨a,b⟩ := h
    have hh := ih (fun x y hy => hp x y (List.mem_cons_of_mem _ hy))
    have hj : 1 ≤ incident (a,b) := by
      rcases hp a b List.mem_cons_self with h | h <;> simp [incident,h]
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- If the prefix fee already pays for the current temporary edges and the
finite transition's residual-fee check passes at budget four, there are at
most two live ghost names. -/
theorem activeGhosts_le_two (c : Config) (s : State)
    (hp : ∀ a b, (a,b) ∈ s.edges → owned a = true ∨ owned b = true)
    (hpaid : ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤ s.fee)
    (ha : allowed c s = true) (hbudget : c.budget ≤ 4) :
    (activeGhosts s).length ≤ 2 := by
  have hL := activeGhosts_le_temporary c s hp (canonical_ghostfree c)
  have hP := temporary_protection_units (s.edges.filter fun e => !(canonical c).contains e)
    (fun a b hab => hp a b (List.mem_filter.mp hab).1)
  have hb : s.fee + ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤
      c.budget := by simpa [allowed] using ha
  omega

end Pancake.Strong
