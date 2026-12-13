import StrongPackets
import StrongProjection
import GhostTransport

/-! Exact protected-edge multiset transport across one physical prefix reversal. -/
namespace Pancake.StrongPackets

def physicalEdges (xs : List Nat) : List Strong.Edge :=
  (protectedPairs protects xs).map fun (a,b) => Strong.edge a b

def protectedSeam (a b : Nat) : List Strong.Edge :=
  if protects a b then [Strong.edge a b] else []

theorem protectedSeam_symm (a b : Nat) : protectedSeam a b = protectedSeam b a := by
  simp [protectedSeam, protects, Bool.or_comm, Strong.edge, Nat.min_comm, Nat.max_comm]

theorem physicalEdges_eq_flatMap (xs : List Nat) :
    physicalEdges xs = (adjacent xs).flatMap (fun (a,b) => protectedSeam a b) := by
  unfold physicalEdges protectedPairs
  induction adjacent xs with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    cases hp : protects a b <;> simp [protectedSeam, hp, ih]

theorem physicalEdges_append_exact (pre tail : List Nat) (x y : Nat)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) :
    physicalEdges (pre ++ tail) = physicalEdges pre ++ protectedSeam x y ++ physicalEdges tail := by
  simp only [physicalEdges_eq_flatMap, adjacent_append, hx, hy, seam, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem flatMap_reverse_perm {α β : Type} (f : α → List β) (xs : List α) :
    (xs.reverse.flatMap f).Perm (xs.flatMap f) := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
      rw [List.reverse_cons, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (ih.append_right _).trans List.perm_append_comm

theorem physicalEdges_reverse_perm (xs : List Nat) :
    (physicalEdges xs.reverse).Perm (physicalEdges xs) := by
  rw [physicalEdges_eq_flatMap, physicalEdges_eq_flatMap, adjacent_reverse, List.flatMap_map]
  have h : (fun (e : Nat × Nat) => protectedSeam e.1 e.2) ∘ Prod.swap =
      (fun (e : Nat × Nat) => protectedSeam e.1 e.2) := by
    funext e
    exact protectedSeam_symm e.2 e.1
  change (((adjacent xs).reverse).flatMap ((fun (e : Nat × Nat) =>
    protectedSeam e.1 e.2) ∘ Prod.swap)).Perm
      ((adjacent xs).flatMap (fun (e : Nat × Nat) => protectedSeam e.1 e.2))
  rw [h]
  exact flatMap_reverse_perm _ _

/-- Only one protected gap can be deleted and only one can be added.
The list (R) of all other protected edges is the same up to order. -/
theorem physical_protected_reversal (pre tail : List Nat) (h x y : Nat)
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) :
    let residual := physicalEdges pre ++ physicalEdges tail
    (physicalEdges (pre ++ tail)).Perm (protectedSeam x y ++ residual) ∧
    (physicalEdges (pre.reverse ++ tail)).Perm (protectedSeam h y ++ residual) := by
  dsimp only
  constructor
  · rw [physicalEdges_append_exact _ _ _ _ hx hy]
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := physicalEdges pre) (l₂ := protectedSeam x y)).append_right
        (physicalEdges tail)
  · rw [physicalEdges_append_exact _ _ _ _ (List.getLast?_reverse.trans hh) hy]
    simp only [List.append_assoc]
    refine ((physicalEdges_reverse_perm pre).append_right
      (protectedSeam h y ++ physicalEdges tail)).trans ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := physicalEdges pre) (l₂ := protectedSeam h y)).append_right
        (physicalEdges tail)


theorem physicalEdges_mem_endpoints {xs : List Nat} {a b : Nat}
    (hm : Strong.edge a b ∈ physicalEdges xs) : a ∈ xs ∧ b ∈ xs := by
  obtain ⟨⟨u,v⟩, huv, heq⟩ := List.mem_map.mp hm
  obtain ⟨hu,hv⟩ := mem_adjacent_left (List.mem_filter.mp huv).1
  rcases normEdge_eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

theorem physical_seam_not_residual {pre tail : List Nat} {a y : Nat}
    (hn : (pre ++ tail).Nodup) (ha : a ∈ pre) (hy : y ∈ tail) :
    Strong.edge a y ∉ physicalEdges pre ++ physicalEdges tail := by
  have hd := (List.pairwise_append.mp hn).2.2
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hd y (physicalEdges_mem_endpoints hm).2 y hy rfl
  · exact hd a ha a (physicalEdges_mem_endpoints hm).1 rfl

private theorem cmp_le_iff (a b : Strong.Edge) :
    (compare a b != .gt) = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  change (((compare a.1 b.1).then (compare a.2 b.2)) != .gt) = true ↔ _
  cases hf : compare a.1 b.1 with
  | lt => exact iff_of_true rfl (Or.inl (Nat.compare_eq_lt.mp hf))
  | eq =>
      have he := Nat.compare_eq_eq.mp hf
      cases hs : compare a.2 b.2 with
      | lt => exact iff_of_true rfl (Or.inr ⟨he, Nat.le_of_lt (Nat.compare_eq_lt.mp hs)⟩)
      | eq => exact iff_of_true rfl (Or.inr ⟨he, Nat.le_of_eq (Nat.compare_eq_eq.mp hs)⟩)
      | gt =>
          have hh := Nat.compare_eq_gt.mp hs
          exact iff_of_false (by decide) (fun ht =>
            ht.elim (fun h => (Nat.ne_of_lt h) he) (fun h => (Nat.not_le_of_lt hh) h.2))
  | gt =>
      have hh := Nat.compare_eq_gt.mp hf
      exact iff_of_false (by simp [Ordering.then]) (fun ht =>
        ht.elim (fun h => (Nat.not_lt_of_ge (Nat.le_of_lt hh)) h)
          (fun h => (Nat.ne_of_gt hh) h.1))

private theorem cmp_sorted (es : List Strong.Edge) :
    (Strong.sortEdges es).Pairwise (fun a b => (compare a b != .gt) = true) := by
  apply List.sorted_mergeSort
  · intro a b c hab hbc
    rw [cmp_le_iff] at hab hbc ⊢
    rcases hab with hab | ⟨ehab,sab⟩ <;> rcases hbc with hbc | ⟨ehbc,sbc⟩
    · exact Or.inl (Nat.lt_trans hab hbc)
    · exact Or.inl (ehbc ▸ hab)
    · exact Or.inl (ehab.symm ▸ hbc)
    · exact Or.inr ⟨ehab.trans ehbc, Nat.le_trans sab sbc⟩
  · intro a b
    rw [Bool.or_eq_true, cmp_le_iff, cmp_le_iff]
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Nat.le_total a.2 b.2 with he | he
      · exact Or.inl (Or.inr ⟨h,he⟩)
      · exact Or.inr (Or.inr ⟨h.symm,he⟩)
    · exact Or.inr (Or.inl h)

private theorem cmp_perm_unique {as bs : List Strong.Edge}
    (ha : as.Pairwise (fun a b => (compare a b != .gt) = true))
    (hb : bs.Pairwise (fun a b => (compare a b != .gt) = true))
    (hp : as.Perm bs) : as = bs := by
  apply List.Perm.eq_of_sorted _ ha hb hp
  intro a b _ _ h₁ h₂
  rw [cmp_le_iff] at h₁ h₂
  rcases h₁ with h₁ | ⟨he₁,hs₁⟩ <;> rcases h₂ with h₂ | ⟨he₂,hs₂⟩
  · exact (Nat.lt_asymm h₁ h₂).elim
  · exact ((Nat.ne_of_lt h₁) he₂.symm).elim
  · exact ((Nat.ne_of_lt h₂) he₁.symm).elim
  · exact Prod.ext he₁ (Nat.le_antisymm hs₁ hs₂)

theorem sortEdges_of_perm {as bs : List Strong.Edge} (hp : as.Perm bs) :
    Strong.sortEdges as = Strong.sortEdges bs :=
  cmp_perm_unique (cmp_sorted _) (cmp_sorted _)
    ((List.mergeSort_perm _ _).trans (hp.trans (List.mergeSort_perm _ _).symm))

def physicalGraph (xs : List Nat) : List Strong.Edge := Strong.sortEdges (physicalEdges xs)

def protectedOld (x y : Nat) : Option Strong.Edge :=
  if protects x y then some (Strong.edge x y) else none

def afterDelete (E : List Strong.Edge) (old : Option Strong.Edge) : List Strong.Edge :=
  match old with | none => E | some e => E.erase e

def afterAdd (E : List Strong.Edge) (h y : Nat) : List Strong.Edge :=
  if protects h y then Strong.sortEdges (Strong.edge h y :: E) else E

private theorem afterDelete_sorted (xs : List Nat) (old : Option Strong.Edge) :
    (afterDelete (physicalGraph xs) old).Pairwise (fun a b => (compare a b != .gt) = true) := by
  cases old with
  | none => exact cmp_sorted _
  | some e => exact List.Pairwise.sublist List.erase_sublist (cmp_sorted _)

private theorem edge_erase_beq (l : List Strong.Edge) (e : Strong.Edge) :
    l.erase e = @List.erase Strong.Edge instBEqOfDecidableEq l e := by
  rw [@List.erase_eq_eraseP' Strong.Edge instBEqProd,
    @List.erase_eq_eraseP' Strong.Edge instBEqOfDecidableEq]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]

theorem physical_graph_reversal {pre tail : List Nat} {h x y : Nat}
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) :
    physicalGraph (pre.reverse ++ tail) =
      afterAdd (afterDelete (physicalGraph (pre ++ tail)) (protectedOld x y)) h y := by
  obtain ⟨ho,ha⟩ := physical_protected_reversal _ _ _ _ _ hh hx hy
  let R := physicalEdges pre ++ physicalEdges tail
  have hp : (physicalGraph (pre ++ tail)).Perm (protectedSeam x y ++ R) :=
    (List.mergeSort_perm (physicalEdges (pre ++ tail)) _).trans ho
  have hd : (afterDelete (physicalGraph (pre ++ tail)) (protectedOld x y)).Perm R := by
    cases hb : protects x y with
    | false => simpa [protectedOld, afterDelete, protectedSeam, hb, physicalGraph, R] using hp
    | true =>
        have he : (physicalGraph (pre ++ tail)).Perm (Strong.edge x y :: R) := by
          simpa [physicalGraph, protectedSeam, hb, R] using hp
        simpa [protectedOld, afterDelete, hb, edge_erase_beq, List.erase_cons_head] using
          he.erase (Strong.edge x y)
  cases hb : protects h y with
  | true =>
      simp only [afterAdd, hb, if_true, physicalGraph]
      apply sortEdges_of_perm
      have he : (physicalEdges (pre.reverse ++ tail)).Perm (Strong.edge h y :: R) := by
        simpa [protectedSeam, hb, R] using ha
      exact he.trans (hd.symm.cons _)
  | false =>
      simp only [afterAdd, hb, Bool.false_eq_true, if_false]
      apply cmp_perm_unique (cmp_sorted _) (afterDelete_sorted _ _)
      exact (List.mergeSort_perm _ _).trans
        ((by simpa [protectedSeam, hb, R] using ha :
          (physicalEdges (pre.reverse ++ tail)).Perm R).trans hd.symm)


theorem physicalGraph_fromPackets {xs : List Nat} {ps : List (List Nat)}
    (pp : PhysicalPackets protects xs ps) : physicalGraph xs = fromPackets ps := by
  rw [physicalGraph, physicalEdges, pp.pairs, fromPackets]

theorem physicalGraph_perm {xs : List Nat} : (physicalGraph xs).Perm (physicalEdges xs) :=
  List.mergeSort_perm _ _

theorem physicalGraph_residual_perm {pre tail : List Nat} {x y : Nat}
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) :
    (afterDelete (physicalGraph (pre ++ tail)) (protectedOld x y)).Perm
      (physicalEdges pre ++ physicalEdges tail) := by
  have hp := physicalGraph_perm (xs := pre ++ tail)
  rw [physicalEdges_append_exact _ _ _ _ hx hy] at hp
  have hp' : (physicalGraph (pre ++ tail)).Perm
      (protectedSeam x y ++ (physicalEdges pre ++ physicalEdges tail)) :=
    hp.trans (by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := physicalEdges pre) (l₂ := protectedSeam x y)).append_right
          (physicalEdges tail))
  cases hb : protects x y with
  | false => simpa [protectedOld, afterDelete, protectedSeam, hb] using hp'
  | true =>
      have he : (physicalGraph (pre ++ tail)).Perm
          (Strong.edge x y :: (physicalEdges pre ++ physicalEdges tail)) := by
        simpa [protectedSeam, hb] using hp'
      simpa [protectedOld, afterDelete, hb, edge_erase_beq, List.erase_cons_head] using
        he.erase (Strong.edge x y)

theorem physical_protected_old_present {pre tail : List Nat} {x y : Nat}
    (hx : pre.getLast? = some x) (hy : tail.head? = some y)
    (hp : protects x y = true) :
    (physicalGraph (pre ++ tail)).contains (Strong.edge x y) = true := by
  have h := physicalGraph_perm (xs := pre ++ tail)
  rw [List.contains_eq_mem, decide_eq_true_iff, h.mem_iff,
    physicalEdges_append_exact _ _ _ _ hx hy, protectedSeam, hp]
  simp

/-- The new edge cannot already appear in the graph remaining after deleting the old edge. -/
theorem physical_new_edge_fresh {pre tail : List Nat} {h x y : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) :
    (afterDelete (physicalGraph (pre ++ tail)) (protectedOld x y)).contains
      (Strong.edge h y) = false := by
  have hm : h ∈ pre := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp hh
    exact List.mem_cons_self
  have hm' : y ∈ tail := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp hy
    exact List.mem_cons_self
  rw [List.contains_eq_mem, decide_eq_false_iff_not,
    (physicalGraph_residual_perm hx hy).mem_iff]
  exact physical_seam_not_residual hn hm hm'

theorem physical_graph_stutter {pre tail : List Nat} {h x y : Nat}
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) (ho : protects x y = false) (ha : protects h y = false) :
    physicalGraph (pre.reverse ++ tail) = physicalGraph (pre ++ tail) := by
  rw [physical_graph_reversal hh hx hy]
  simp [afterAdd, afterDelete, protectedOld, ho, ha]

/-- Every nontrivial protected edit genuinely changes the physical graph.
This establishes the second rejection guard in the finite transition. -/
theorem physical_graph_change {pre tail : List Nat} {h x y : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) (hne : h ≠ x)
    (hp : protects x y = true ∨ protects h y = true) :
    physicalGraph (pre.reverse ++ tail) ≠ physicalGraph (pre ++ tail) := by
  have hm : h ∈ pre := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp hh
    exact List.mem_cons_self
  have hm' : y ∈ tail := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp hy
    exact List.mem_cons_self
  have hmx : x ∈ pre := List.mem_of_getLast? hx
  have he : Strong.edge h y ≠ Strong.edge x y := by
    intro he
    rcases normEdge_eq_iff.mp he with ⟨he,_⟩ | ⟨he,hx'⟩
    · exact hne he
    · exact (List.pairwise_append.mp hn).2.2 h hm y hm' he
  obtain ⟨po,pa⟩ := physical_protected_reversal _ _ _ _ _ hh hx hy
  intro heq
  have H := (physicalGraph_perm (xs := pre.reverse ++ tail)).symm.trans
      ((List.Perm.of_eq heq).trans (physicalGraph_perm (xs := pre ++ tail)))
  have P := pa.symm.trans (H.trans po)
  rcases hp with ho | ha
  · have hin : Strong.edge x y ∈ protectedSeam x y ++ (physicalEdges pre ++ physicalEdges tail) := by
      simp [protectedSeam, ho]
    have hout := P.mem_iff.mpr hin
    rcases List.mem_append.mp hout with hout | hout
    · apply he
      cases hb : protects h y <;> simp [protectedSeam,hb] at hout
      exact hout.symm
    · exact physical_seam_not_residual hn hmx hm' hout
  · have hin : Strong.edge h y ∈ protectedSeam h y ++ (physicalEdges pre ++ physicalEdges tail) := by
      simp [protectedSeam, ha]
    have hout := P.mem_iff.mp hin
    rcases List.mem_append.mp hout with hout | hout
    · apply he
      cases hb : protects x y <;> simp [protectedSeam,hb] at hout
      exact hout
    · exact physical_seam_not_residual hn hm hm' hout

theorem labels_physicalGraph_iff (xs : List Nat) (a : Nat) :
    a ∈ Strong.labels (physicalGraph xs) ↔ a ∈ endpoints (protectedPairs protects xs) := by
  simp only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap, physicalGraph,
    Strong.sortEdges, List.mem_mergeSort, physicalEdges, List.mem_map, endpoints]
  constructor
  · rintro ⟨⟨u,v⟩, ⟨⟨b,c⟩,hm,he⟩,ha⟩
    cases he
    refine ⟨(b,c),hm,?_⟩
    rcases Nat.le_total b c with hbc | hcb
    · simpa [Strong.edge, Nat.min_eq_left hbc, Nat.max_eq_right hbc] using ha
    · have hp : [c,b].Perm [b,c] := List.Perm.swap _ _ _
      apply hp.mem_iff.mp
      simpa [Strong.edge, Nat.min_eq_right hcb, Nat.max_eq_left hcb] using ha
  · rintro ⟨⟨b,c⟩,hm,ha⟩
    refine ⟨Strong.edge b c,⟨(b,c),hm,rfl⟩,?_⟩
    rcases Nat.le_total b c with hbc | hcb
    · simpa [Strong.edge, Nat.min_eq_left hbc, Nat.max_eq_right hbc] using ha
    · have hp : [b,c].Perm [c,b] := List.Perm.swap _ _ _
      have hh := hp.mem_iff.mp ha
      simpa [Strong.edge, Nat.min_eq_right hcb, Nat.max_eq_left hcb] using hh


def projectedWord (E : List Strong.Edge) (xs : List Nat) : List Nat :=
  xs.filter ((Strong.labels E).contains ·)

def physicalOrder (xs : List Nat) : List Nat :=
  if Strong.owned (xs.head?.getD 0) then projectedWord (physicalGraph xs) xs else []

def physicalFee (c : Strong.Config) (h x y : Nat) : Nat :=
  ((protectedOld x y).map (Strong.delCost c)).getD 0 +
    (if protects h y then Strong.addCost c (Strong.edge h y) else 0)

def physicalRaw (c : Strong.Config) (s : Strong.State)
    (pre tail : List Nat) (h x y : Nat) : Strong.State :=
  ⟨physicalGraph (pre.reverse ++ tail), physicalOrder (pre.reverse ++ tail),
    s.fee + physicalFee c h x y, s.visits⟩

theorem physicalOrder_reversal {pre tail : List Nat} {x : Nat}
    (hx : pre.getLast? = some x) :
    physicalOrder (pre.reverse ++ tail) = if Strong.owned x then
      projectedWord (physicalGraph (pre.reverse ++ tail)) (pre.reverse ++ tail) else [] := by
  have hh : pre.reverse.head? = some x := by rw [List.head?_reverse, hx]
  simp [physicalOrder, List.head?_append, hh]

/-- A projected cut has exactly the physical post-cut protected order
as soon as the projection holds all vertices needed by the new graph. -/
theorem projectedWord_reversal {pre tail : List Nat} {E : List Strong.Edge} (p : Nat → Bool)
    (kept : ∀ a ∈ Strong.labels E, p a = true) :
    projectedWord E
      (((((pre ++ tail).filter p).take (pre.filter p).length).reverse) ++
        ((pre ++ tail).filter p).drop (pre.filter p).length) =
      projectedWord E (pre.reverse ++ tail) := by
  simp only [projectedWord, List.filter_append, List.filter_reverse, List.take_left, List.drop_left,
    List.filter_filter]
  have hP : (fun a => (Strong.labels E).contains a && p a) =
      (fun a => (Strong.labels E).contains a) := by
    funext a
    cases ha : (Strong.labels E).contains a with
    | false => rfl
    | true => simp [kept a (List.contains_iff_mem.mp ha)]
  rw [hP]

theorem labels_afterAdd_mem {E : List Strong.Edge} {a h y : Nat}
    (hm : a ∈ Strong.labels (afterAdd E h y)) :
    a = h ∨ a = y ∨ a ∈ Strong.labels E := by
  unfold afterAdd at hm
  split at hm
  · have hm' : ∃ e ∈ Strong.edge h y :: E, a ∈ [e.1,e.2] := by
      simpa only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std,
        Strong.sortEdges, List.mem_flatMap] using hm
    obtain ⟨e,he,hm⟩ := hm'
    rcases List.mem_cons.mp he with he | he
    · subst e
      simp only [Strong.edge, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases Nat.le_total h y with hhy | hyh
      · rcases (by simpa [Nat.min_eq_left hhy,Nat.max_eq_right hhy] using hm : a = h ∨ a = y)
          with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (by simpa [Nat.min_eq_right hyh,Nat.max_eq_left hyh] using hm : a = y ∨ a = h)
          with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
    · apply Or.inr ∘ Or.inr
      simpa only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap] using
        (show ∃ f ∈ E, a ∈ [f.1,f.2] from ⟨e,he,hm⟩)
  · exact Or.inr (Or.inr hm)

theorem labels_afterDelete_subset {E : List Strong.Edge} {old : Option Strong.Edge} :
    Strong.labels (afterDelete E old) ⊆ Strong.labels E := by
  intro a hm
  cases old with
  | none => exact hm
  | some e =>
      simp only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap] at hm ⊢
      obtain ⟨f,hf,ha⟩ := hm
      exact ⟨f,List.erase_sublist.subset hf,ha⟩

theorem labels_physical_reversal_subset {pre tail : List Nat} {h x y : Nat}
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hy : tail.head? = some y) {a : Nat}
    (ha : a ∈ Strong.labels (physicalGraph (pre.reverse ++ tail))) :
    a = h ∨ a = y ∨ a ∈ Strong.labels (physicalGraph (pre ++ tail)) := by
  rw [physical_graph_reversal hh hx hy] at ha
  rcases labels_afterAdd_mem ha with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (labels_afterDelete_subset h))

/-- The state returned by useCut is the normalized physical successor, once its
representative word identifies the physical old head and the exact filtered
order if the pivot is owned. A non-owned pivot can use a dummy representative. -/
theorem useCut_physical_exact {c : Strong.Config} {s : Strong.State}
    {pre tail word : List Nat} {h x y pivot k : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) (hne : h ≠ x)
    (hp : protects x y = true ∨ protects h y = true)
    (hs : s.edges = physicalGraph (pre ++ tail)) (hw : word.head? = some h)
    (hxo : Strong.owned pivot = Strong.owned x)
    (horder : Strong.owned x = true →
      projectedWord (physicalGraph (pre.reverse ++ tail)) ((word.take k).reverse ++ word.drop k) =
        projectedWord (physicalGraph (pre.reverse ++ tail)) (pre.reverse ++ tail))
    (hlock : (protectedOld x y).any (Strong.locked c) = false)
    (hallowed : Strong.allowed c (physicalRaw c s pre tail h x y) = true) :
    Strong.useCut c s word pivot y (protectedOld x y) k =
      some (Strong.normalize c (physicalRaw c s pre tail h x y)) := by
  have he := physical_graph_reversal hh hx hy
  have hd := physical_new_edge_fresh hn hh hx hy
  have hc := physical_graph_change hn hh hx hy hne hp
  have hr :
      { edges := afterAdd (afterDelete s.edges (protectedOld x y)) h y
        order := if Strong.owned pivot then
          projectedWord (afterAdd (afterDelete s.edges (protectedOld x y)) h y)
            ((word.take k).reverse ++ word.drop k) else []
        fee := s.fee + physicalFee c h x y
        visits := s.visits : Strong.State } = physicalRaw c s pre tail h x y := by
    rw [physicalRaw, hs, ← he, physicalOrder_reversal hx, hxo]
    cases hb : Strong.owned x
    · rfl
    · simp only [hb, if_true]
      rw [horder hb]
  unfold Strong.useCut
  simp only [hw, Option.bind_some, hlock, Bool.false_eq_true, if_false]
  have hd' : (afterDelete s.edges (protectedOld x y)).contains (Strong.edge h y) = false := by
    rwa [hs]
  change (if protects h y && (afterDelete s.edges (protectedOld x y)).contains (Strong.edge h y)
      then none else _) = _
  rw [hd', Bool.and_false]
  simp only [Bool.false_eq_true, if_false]
  have hc' : (afterAdd (afterDelete s.edges (protectedOld x y)) h y == s.edges) = false := by
    rw [hs, ← he]
    exact Bool.eq_false_iff.mpr (fun hh => hc (beq_iff_eq.mp hh))
  change (if afterAdd (afterDelete s.edges (protectedOld x y)) h y == s.edges
      then none else _) = _
  rw [hc']
  simp only [Bool.false_eq_true, if_false]
  change (if Strong.allowed c
      { edges := afterAdd (afterDelete s.edges (protectedOld x y)) h y
        order := if Strong.owned pivot then
          projectedWord (afterAdd (afterDelete s.edges (protectedOld x y)) h y)
            ((word.take k).reverse ++ word.drop k) else []
        fee := s.fee + physicalFee c h x y
        visits := s.visits } then some (Strong.normalize c _) else none) = _
  rw [hr, hallowed]
  simp only [if_true]
  exact congrArg (fun r => some (Strong.normalize c r)) hr


theorem labels_contains_physical {xs : List Nat} (a : Nat) :
    (Strong.labels (physicalGraph xs)).contains a =
      (endpoints (protectedPairs protects xs)).contains a := by
  simp only [List.contains_eq_mem, labels_physicalGraph_iff]

theorem physical_old_endpoints_kept {pre tail : List Nat} {x y : Nat}
    (hx : pre.getLast? = some x) (hy : tail.head? = some y)
    (hp : protects x y = true) :
    x ∈ Strong.labels (physicalGraph (pre ++ tail)) ∧ y ∈ Strong.labels (physicalGraph (pre ++ tail)) := by
  have hm := List.contains_iff_mem.mp (physical_protected_old_present hx hy hp)
  simp only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap]
  constructor
  · refine ⟨Strong.edge x y, hm, ?_⟩
    rcases Nat.le_total x y with hxy | hyx
    · simp [Strong.edge, Nat.min_eq_left hxy, Nat.max_eq_right hxy]
    · simp [Strong.edge, Nat.min_eq_right hyx, Nat.max_eq_left hyx]
  · refine ⟨Strong.edge x y, hm, ?_⟩
    rcases Nat.le_total x y with hxy | hyx
    · simp [Strong.edge, Nat.min_eq_left hxy, Nat.max_eq_right hxy]
    · simp [Strong.edge, Nat.min_eq_right hyx, Nat.max_eq_left hyx]

/-- Every protected physical cut has a representative in the exact atlas cut list.
The projection need only keep the physical head and every old protected vertex. -/
theorem physical_protected_in_cuts {c : Strong.Config} {s : Strong.State}
    {pre tail : List Nat} {h x y : Nat} (p : Nat → Bool)
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) (hne : h ≠ x)
    (hp : protects x y = true)
    (ph : p h = true)
    (kept : ∀ a ∈ Strong.labels (physicalGraph (pre ++ tail)), p a = true)
    (hs : s.edges = physicalGraph (pre ++ tail))
    (hlock : Strong.locked c (Strong.edge x y) = false)
    (hallowed : Strong.allowed c (physicalRaw c s pre tail h x y) = true) :
    Strong.normalize c (physicalRaw c s pre tail h x y) ∈
      Strong.cuts c s ((pre ++ tail).filter p) := by
  let l := pre.filter p
  let r := tail.filter p
  have hxy := physical_old_endpoints_kept hx hy hp
  have px := kept x hxy.1
  have py := kept y hxy.2
  have hl := StrongProjection.kept_head p pre h hh ph
  have hl' := StrongProjection.kept_pivot p pre x hx px
  have hr := StrongProjection.kept_head p tail y hy py
  have hlen := StrongProjection.length_two_of_head_ne_last _ _ _ hl hl' hne
  have hh' : ((pre ++ tail).filter p).head? = some h := by
    rw [List.filter_append, List.head?_append, hl]
    rfl
  have ho : (protectedOld x y).any (Strong.locked c) = false := by
    simpa [protectedOld, hp] using hlock
  have hU := useCut_physical_exact (c := c) (s := s) (word := (pre ++ tail).filter p)
    (pivot := x) (k := l.length) hn hh hx hy hne (Or.inl hp) hs hh' rfl
    (fun _ => projectedWord_reversal p (fun a ha => by
      rcases labels_physical_reversal_subset hh hx hy ha with he | he | he
      · simpa [he] using ph
      · simpa [he] using py
      · exact kept a he)) ho hallowed
  rw [List.filter_append] at hU ⊢
  refine protectedBoundary_in_cuts hlen hl' hr ?_ ?_
  · rw [hs]
    exact List.contains_iff_mem.mp (physical_protected_old_present hx hy hp)
  · simpa [protectedOld, hp, l] using hU

/-- An unprotected cut with an owned old head is exactly the exterior atlas cut.
The physical pivot is unowned, so the atlas may use its dummy pivot without
changing the projected order or fee. -/
theorem physical_exterior_in_cuts {c : Strong.Config} {s : Strong.State}
    {pre tail : List Nat} {h x y : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) (hne : h ≠ x)
    (ho : Strong.owned h = true) (hxo : Strong.owned x = false) (hyo : Strong.owned y = false)
    (hye : y ∈ Strong.exterior c) (hs : s.edges = physicalGraph (pre ++ tail))
    (hallowed : Strong.allowed c (physicalRaw c s pre tail h x y) = true) :
    Strong.normalize c (physicalRaw c s pre tail h x y) ∈
      Strong.cuts c s (projectedWord s.edges (pre ++ tail)) := by
  have hxy : protects x y = false := by simp [protects, hxo, hyo]
  have hhy : protects h y = true := by simp [protects, ho]
  let word := projectedWord s.edges (pre ++ tail)
  have hhead : (pre ++ tail).head? = some h := by simp [List.head?_append, hh]
  have hkeep : (Strong.labels s.edges).contains h = true := by
    obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp hx
    have hnot : pre ≠ [h] := by
      intro he
      rw [he] at hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      exact hne hx
    obtain ⟨body,rfl⟩ := List.head?_eq_some_iff.mp hh
    cases body with
    | nil => exact (hnot rfl).elim
    | cons b body =>
        rw [hs, labels_contains_physical, List.contains_eq_mem, decide_eq_true_iff]
        apply List.mem_flatMap.mpr
        exact ⟨(h,b), List.mem_filter.mpr ⟨by simp [adjacent], by simp [protects,ho]⟩, by simp⟩
  have hw : word.head? = some h :=
    StrongProjection.kept_head ((Strong.labels s.edges).contains ·) _ _ hhead hkeep
  have hxys : (protectedOld x y).any (Strong.locked c) = false := by simp [protectedOld, hxy]
  have hpivot : Strong.owned 103 = Strong.owned x := by rw [hxo]; decide
  have u := useCut_physical_exact (c := c) (s := s) (word := word)
    (pivot := 103) (k := 0) hn hh hx hy hne (Or.inr hhy) hs hw hpivot
    (fun hc => by rw [hxo] at hc; cases hc) hxys hallowed
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hy
  obtain ⟨ps,hps⟩ := physicalPackets_exists protects (pre ++ y :: r)
  apply exteriorBoundary_in_cuts hw ho hye
  · rw [hs, physicalGraph_fromPackets hps]
    exact exterior_boundary_degree hn hps hx hxo hyo
  · dsimp [word, projectedWord]
    simp only [hs, labels_contains_physical]
    exact physical_exterior_no_spurious_owned_predecessor hn hx hxo
  · simpa only [protectedOld, hxy, Bool.false_eq_true, if_false] using u


theorem exact_old_head_kept {pre tail : List Nat} {h x : Nat}
    (hh : pre.head? = some h) (hx : pre.getLast? = some x)
    (hne : h ≠ x) (ho : Strong.owned h = true) :
    (Strong.labels (physicalGraph (pre ++ tail))).contains h = true := by
  obtain ⟨body,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases body with
  | nil => simp at hx; exact (hne hx).elim
  | cons b body =>
      rw [labels_contains_physical, List.contains_eq_mem, decide_eq_true_iff]
      apply List.mem_flatMap.mpr
      exact ⟨(h,b), List.mem_filter.mpr ⟨by simp [adjacent], by simp [protects,ho]⟩, by simp⟩

theorem absent_label_has_no_neighbors {E : List Strong.Edge} {a : Nat}
    (hn : a ∉ Strong.labels E) : (Strong.neigh E a).isEmpty = true := by
  apply List.isEmpty_iff.mpr
  apply List.filterMap_eq_nil_iff.mpr
  intro t ht
  rcases t with ⟨u,v⟩
  have work (he : a = u ∨ a = v) : False := by
    apply hn
    simp only [Strong.labels, List.mem_mergeSort, mem_eraseDups_std, List.mem_flatMap]
    exact ⟨(u,v),ht,by simpa using he⟩
  have hu : u ≠ a := fun h => work (Or.inl h.symm)
  have hv : v ≠ a := fun h => work (Or.inr h.symm)
  simp [BEq.beq, Strong.neigh, hu, hv]

theorem projectedWord_add_head {xs : List Nat} {h : Nat} {E : List Strong.Edge}
    (hn : xs.Nodup) (hh : xs.head? = some h)
    (ha : (Strong.labels E).contains h = false) :
    xs.filter (fun a => (Strong.labels E).contains a || a == h) = h :: projectedWord E xs := by
  obtain ⟨tl,rfl⟩ := List.head?_eq_some_iff.mp hh
  simp only [List.nodup_cons] at hn
  simp only [projectedWord, List.filter_cons, ha, Bool.false_or, beq_self_eq_true, if_true,
    Bool.false_eq_true, if_false, List.cons.injEq, true_and]
  apply List.filter_congr
  intro a hm
  have he : a ≠ h := fun he => hn.1 (he ▸ hm)
  simp [he]

private theorem physical_next_use_order {c : Strong.Config} {s t : Strong.State}
    {ps : List (List Nat)} (hpa : Strong.packets s = some ps)
    (hna : s.order.isEmpty = false) (hc : t ∈ Strong.cuts c s s.order) :
    t ∈ Strong.next c s := by
  unfold Strong.next
  rw [hpa]
  simp only [hna, Bool.false_eq_true, if_false]
  exact hc

/-- Single physical move simulation with fixed labels at both endpoints.
The caller supplies the passport, no locked cut and the remaining budget.
This theorem does not impose or establish cross-step passport consistency. -/
theorem physical_move_in_next {c : Strong.Config} {s : Strong.State}
    {pre tail : List Nat} {h x y : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some x) (hy : tail.head? = some y) (hne : h ≠ x)
    (hp : protects x y = true ∨ protects h y = true)
    (hs : s.edges = physicalGraph (pre ++ tail))
    (hso : s.order = physicalOrder (pre ++ tail))
    (hall : ∀ a ∈ Strong.Q, a ∈ pre ++ tail ∧ (pre ++ tail).getLast? ≠ some a)
    (hnamedH : Strong.owned h = false → h ∈ Strong.exterior c)
    (hnamedY : Strong.owned y = false → y ∈ Strong.exterior c)
    (hlock : (protectedOld x y).any (Strong.locked c) = false)
    (hallowed : Strong.allowed c (physicalRaw c s pre tail h x y) = true) :
    Strong.normalize c (physicalRaw c s pre tail h x y) ∈ Strong.next c s := by
  let t := Strong.normalize c (physicalRaw c s pre tail h x y)
  let xs := pre ++ tail
  have hhead : xs.head? = some h := by simp [xs,List.head?_append,hh]
  obtain ⟨ps,hps⟩ := physicalPackets_exists protects xs
  have he : s.edges = fromPackets ps := hs.trans (physicalGraph_fromPackets hps)
  have horder_head : ∀ a ∈ Strong.Q, (s.order.head? == some a) = (xs.head? == some a) := by
    intro a ha
    rw [hso,physicalOrder,hhead]
    cases hb : Strong.owned h
    · simp [hb]
      intro hh
      subst a
      have hbad := owned_Q h ha
      rw [hb] at hbad
      exact Bool.false_ne_true hbad
    · have hkeep := exact_old_head_kept (tail := tail) hh hx hne hb
      simp only [Option.getD_some,hb,if_true]
      rw [show (projectedWord (physicalGraph xs) xs).head? = some h from
        StrongProjection.kept_head ((Strong.labels (physicalGraph xs)).contains ·) xs h hhead hkeep]
  have hdeg := physical_owned_degree_guard hps hn s he hall horder_head
  have hpa := (actual_packets_complete (hps.flatten ▸ hn) s he hdeg).1
  cases hown : Strong.owned h with
  | true =>
      have hkeep := exact_old_head_kept (tail := tail) hh hx hne hown
      have horder : s.order = projectedWord s.edges xs := by
        rw [hso, physicalOrder,hhead]
        simp only [Option.getD_some,hown, if_true]
        rw [hs]
      have htop : s.order.head? = some h := by
        rw [horder,hs]
        exact StrongProjection.kept_head _ _ _ hhead hkeep
      have hnonempty : s.order.isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        rw [List.isEmpty_iff.mp he] at htop
        cases htop
      apply physical_next_use_order hpa hnonempty
      rw [horder]
      cases ho : protects x y with
      | true =>
          have hl : Strong.locked c (Strong.edge x y) = false := by
            simpa [protectedOld,ho] using hlock
          apply physical_protected_in_cuts _ hn hh hx hy hne ho _ _ hs hl hallowed
          · rwa [hs]
          · intro a ha
            rw [hs]
            exact List.contains_iff_mem.mpr ha
      | false =>
          have hxy : Strong.owned x = false ∧ Strong.owned y = false := by
            simpa [protects, Bool.or_eq_false_iff] using ho
          exact physical_exterior_in_cuts hn hh hx hy hne hown hxy.1 hxy.2
            (hnamedY hxy.2) hs hallowed
  | false =>
      have horder_empty : s.order.isEmpty = true := by
        rw [hso, physicalOrder,hhead]
        simp [hown]
      have ho : protects x y = true := by
        rcases hp with ho | ha
        · exact ho
        · have hb : Strong.owned y = true := by simpa [protects,hown] using ha
          simp [protects,hb]
      have hl : Strong.locked c (Strong.edge x y) = false := by
        simpa [protectedOld,ho] using hlock
      apply exterior_cut_of_physical_packet_order hps hn he hdeg horder_empty
      change t ∈ Strong.cuts c s _ ∨ _
      have hword : xs.filter (fun a => (endpoints (protectedPairs protects xs)).contains a)
          = projectedWord (physicalGraph xs) xs := by
        apply List.filter_congr
        intro a _
        exact (labels_contains_physical a).symm
      rw [hword]
      cases hb : (Strong.labels (physicalGraph xs)).contains h
      · right
        refine ⟨h,hnamedH hown,?_ ,?_⟩
        · apply absent_label_has_no_neighbors
          rw [hs]
          exact fun hm => Bool.false_ne_true (hb.symm.trans (List.contains_iff_mem.mpr hm))
        · rw [← projectedWord_add_head hn hhead hb]
          apply physical_protected_in_cuts _ hn hh hx hy hne ho _ _ hs hl hallowed
          · simp
          · intro a ha
            simpa [List.contains_iff_mem.mpr ha, xs] using
              (show a ∈ Strong.labels (physicalGraph xs) ∨ a = h from Or.inl ha)
      · left
        apply physical_protected_in_cuts _ hn hh hx hy hne ho hb _ hs hl hallowed
        exact fun a ha => List.contains_iff_mem.mpr ha


def mapProtectedEdge (f : Nat → Nat) (e : Strong.Edge) : Strong.Edge :=
  Strong.edge (f e.1) (f e.2)

theorem mapProtectedEdge_edge (f : Nat → Nat) (a b : Nat) :
    mapProtectedEdge f (Strong.edge a b) = Strong.edge (f a) (f b) := by
  rcases Nat.le_total a b with hab | hba
  · simp [mapProtectedEdge,Strong.edge,Nat.min_eq_left hab,Nat.max_eq_right hab]
  · simp [mapProtectedEdge,Strong.edge,Nat.min_eq_right hba,Nat.max_eq_left hba,
      Nat.min_comm, Nat.max_comm]

theorem adjacent_map {α β : Type} (f : α → β) (xs : List α) :
    adjacent (xs.map f) = (adjacent xs).map (fun (a,b) => (f a, f b)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs =>
          simp only [List.map_cons, adjacent] at ih ⊢
          rw [ih]

theorem protectedPairs_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a) :
    protectedPairs protects (xs.map f) =
      (protectedPairs protects xs).map (fun (a,b) => (f a, f b)) := by
  rw [protectedPairs, protectedPairs, adjacent_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro e hm
  obtain ⟨a,b⟩ := e
  have he := mem_adjacent_left hm
  change protects (f a) (f b) = protects a b
  simp [protects,ho _ he.1,ho _ he.2]

theorem physicalEdges_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a) :
    physicalEdges (xs.map f) = (physicalEdges xs).map (mapProtectedEdge f) := by
  rw [physicalEdges, physicalEdges, protectedPairs_map f xs ho, List.map_map, List.map_map]
  congr 1
  funext e
  rcases e with ⟨a,b⟩
  exact (mapProtectedEdge_edge f a b).symm

theorem physicalGraph_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a) :
    physicalGraph (xs.map f) = Strong.sortEdges ((physicalGraph xs).map (mapProtectedEdge f)) := by
  unfold physicalGraph
  rw [physicalEdges_map f xs ho]
  apply sortEdges_of_perm
  exact (physicalGraph_perm (xs := xs)).symm.map _

theorem labels_physicalGraph_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a) (z : Nat) :
    z ∈ Strong.labels (physicalGraph (xs.map f)) ↔
      ∃ a ∈ Strong.labels (physicalGraph xs), f a = z := by
  simp only [labels_physicalGraph_iff, protectedPairs_map f xs ho, endpoints,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,hm,rfl⟩,hz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h
    · exact ⟨a,⟨(a,b),hm,by simp⟩,h.symm⟩
    · exact ⟨b,⟨(a,b),hm,by simp⟩,h.symm⟩
  · rintro ⟨w,⟨⟨a,b⟩,hm,hw⟩,rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    refine ⟨(f a,f b),⟨(a,b),hm,rfl⟩,?_⟩
    rcases hw with rfl | rfl <;> simp

theorem labels_physicalGraph_mem_stack {xs : List Nat} {a : Nat}
    (hm : a ∈ Strong.labels (physicalGraph xs)) : a ∈ xs := by
  rw [labels_physicalGraph_iff, endpoints, List.mem_flatMap] at hm
  obtain ⟨⟨b,c⟩, hm, ha⟩ := hm
  obtain ⟨hb,hc⟩ := mem_adjacent_left (List.mem_filter.mp hm).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  exact ha.elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hc)

theorem projectedWord_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a)
    (hi : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    projectedWord (physicalGraph (xs.map f)) (xs.map f) =
      (projectedWord (physicalGraph xs) xs).map f := by
  unfold projectedWord
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, List.contains_iff_mem, List.contains_iff_mem,
    labels_physicalGraph_map f xs ho (f a)]
  constructor
  · rintro ⟨b,hb,hba⟩
    rw [← hi b a (labels_physicalGraph_mem_stack hb) ha hba]
    exact hb
  · intro hm
    exact ⟨a,hm,rfl⟩

theorem physicalOrder_map (f : Nat → Nat) (xs : List Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a)
    (hi : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    physicalOrder (xs.map f) = (physicalOrder xs).map f := by
  cases xs with
  | nil => rfl
  | cons a tl =>
      simp only [physicalOrder,List.map_cons,List.head?_cons,Option.getD_some,
        ho a List.mem_cons_self]
      split
      · exact projectedWord_map f (a :: tl) ho hi
      · rfl


def canNormalize (s : Strong.State) (a : Nat) : Prop :=
  a < 1000 ∧ (a ∈ Strong.activeGhosts s ∨ a ∉ Strong.ghosts)

instance (s : Strong.State) (a : Nat) : Decidable (canNormalize s a) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- Extend the finite normalization to an injective renaming of a whole stack.
Inactive ghost codes jump to overflow aliases, as do the existing high names,
so an old isolated pancake never collides with a newly assigned ghost code. -/
def stableNormalizeName (s : Strong.State) (a : Nat) : Nat :=
  if canNormalize s a then Strong.normalizeName s a else a + 1000

private theorem ghost_bounds (a : Nat) (ha : a ∈ Strong.ghosts) : 100 ≤ a ∧ a ≤ 103 := by
  simp only [Strong.ghosts,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem norm_below_overflow (s : Strong.State) (a : Nat) (ha : canNormalize s a) :
    Strong.normalizeName s a < 1000 := by
  rcases ha.2 with hg | hg
  · have hb := (ghost_bounds _ (Strong.normalizeName_active s hg)).2
    exact Nat.lt_of_le_of_lt hb (by decide)
  · rw [Strong.normalizeName_fixed s hg]
    exact ha.1

theorem stableNormalizeName_inj (s : Strong.State) :
    ∀ a b, stableNormalizeName s a = stableNormalizeName s b → a = b := by
  intro a b he
  unfold stableNormalizeName at he
  split at he <;> rename_i ha <;> split at he <;> rename_i hb
  · exact Strong.normalizeName_inj s ha.2 hb.2 he
  · have ht : b + 1000 < 1000 := he ▸ norm_below_overflow s a ha
    exact (Nat.not_lt_of_ge (by omega) ht).elim
  · have ht : a + 1000 < 1000 := he.symm ▸ norm_below_overflow s b hb
    exact (Nat.not_lt_of_ge (by omega) ht).elim
  · omega

theorem stableNormalizeName_owned (s : Strong.State) (a : Nat) :
    Strong.owned (stableNormalizeName s a) = Strong.owned a := by
  unfold stableNormalizeName
  split
  · rename_i h
    exact Strong.normalizeName_owned s h.2
  · rename_i h
    have hn (a : Nat) (ha : 9 < a) : Strong.owned a = false := by
      unfold Strong.owned
      simp [Nat.not_le_of_lt ha]
    rw [hn _ (by omega)]
    symm
    apply Bool.eq_false_iff.mpr
    intro ht
    have ha : a ≤ 9 := by
      unfold Strong.owned at ht
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
    exact h ⟨Nat.lt_of_le_of_lt ha (by decide),
      Or.inr (fun hf => Nat.not_le_of_lt (Nat.lt_of_le_of_lt ha (by decide : 9 < 100))
        (ghost_bounds a hf).1)⟩

private theorem normalized_label_agrees (s : Strong.State)
    (hsmall : ∀ a ∈ Strong.labels s.edges, a < 1000) {a : Nat} (ha : a ∈ Strong.labels s.edges) :
    stableNormalizeName s a = Strong.normalizeName s a := by
  have ha' := ha
  simp only [Strong.labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap] at ha'
  obtain ⟨⟨b,c⟩, hbc, he⟩ := ha'
  have hg := Strong.ghost_live_of_incident s b c hbc
  have hgood : canNormalize s a := by
    refine ⟨hsmall a ha,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hg.1
    · exact hg.2
  simp [stableNormalizeName,hgood]

theorem normalize_physical_graph_order (c : Strong.Config) (s : Strong.State) (xs : List Nat)
    (he : s.edges = physicalGraph xs) (ho : s.order = physicalOrder xs)
    (hsmall : ∀ a ∈ Strong.labels s.edges, a < 1000) :
    let ren := stableNormalizeName s
    (Strong.normalize c s).edges = physicalGraph (xs.map ren) ∧
    (Strong.normalize c s).order = physicalOrder (xs.map ren) := by
  dsimp only
  constructor
  · rw [Strong.normalize_edges, physicalGraph_map _ _
      (fun a _ => stableNormalizeName_owned s a), ← he]
    congr 1
    apply List.map_inj_left.mpr
    intro e hm
    obtain ⟨a,b⟩ := e
    have hl z (hz : z ∈ [a,b]) : z ∈ Strong.labels s.edges := by
      simp only [Strong.labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap]
      exact ⟨(a,b),hm,hz⟩
    simp only [mapProtectedEdge, normalized_label_agrees s hsmall (hl a (by simp)),
      normalized_label_agrees s hsmall (hl b (by simp))]
  · rw [Strong.normalize_order, physicalOrder_map _ _
      (fun a _ => stableNormalizeName_owned s a)
      (fun a b _ _ h => stableNormalizeName_inj s a b h), ← ho]
    apply List.map_inj_left.mpr
    intro a ha
    have hl : a ∈ Strong.labels s.edges := by
      rw [ho, physicalOrder] at ha
      split at ha
      · rw [he]
        exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
      · exact (List.not_mem_nil ha).elim
    exact (normalized_label_agrees s hsmall hl).symm


theorem stableNormalizeName_active_image {s : Strong.State} {a : Nat} :
    stableNormalizeName s a ∈ Strong.ghosts ↔ a ∈ Strong.activeGhosts s := by
  constructor
  · intro hm
    unfold stableNormalizeName at hm
    split at hm
    · rename_i h
      rcases h.2 with hg | hg
      · exact hg
      · rw [Strong.normalizeName_fixed s hg] at hm
        exact (hg hm).elim
    · exact (Nat.not_le_of_lt (by omega) (ghost_bounds _ hm).2).elim
  · intro ha
    have hg : canNormalize s a := ⟨
      Nat.lt_of_le_of_lt (ghost_bounds _ (Strong.active_subset s ha)).2 (by decide), Or.inl ha⟩
    simp [stableNormalizeName,hg,Strong.normalizeName_active s ha]

theorem stableNormalizeName_fixes_named {s : Strong.State} {a : Nat} (ha : a < 100)
    : stableNormalizeName s a = a := by
  have hn : a ∉ Strong.ghosts := fun hm => Nat.not_le_of_lt ha (ghost_bounds _ hm).1
  have h : canNormalize s a := ⟨Nat.lt_trans ha (by decide),Or.inr hn⟩
  simp [stableNormalizeName,h,Strong.normalizeName_fixed s hn]

/-- Swap an isolated anonymous rank with an unused ghost name. This is a true
permutation even on irrelevant labels, so global distinctness is unchanged. -/
def swapName (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swapName_self_left (a b : Nat) : swapName a b a = b := by simp [swapName]

theorem swapName_self_right (a b : Nat) : swapName a b b = a := by
  by_cases hab : b = a
  · subst b; simp [swapName]
  · simp [swapName,hab]

theorem swapName_of_ne {a b x : Nat} (ha : x ≠ a) (hb : x ≠ b) : swapName a b x = x := by
  simp [swapName,ha,hb]

theorem swapName_involutive (a b x : Nat) : swapName a b (swapName a b x) = x := by
  by_cases ha : x = a
  · subst x
    rw [swapName_self_left, swapName_self_right]
  · by_cases hb : x = b
    · subst x
      rw [swapName_self_right, swapName_self_left]
    · rw [swapName_of_ne ha hb, swapName_of_ne ha hb]

theorem swapName_inj (a b x y : Nat) (he : swapName a b x = swapName a b y) : x = y := by
  have h := congrArg (swapName a b) he
  simpa only [swapName_involutive] using h

theorem swapName_owned {a b : Nat} (ho : Strong.owned a = Strong.owned b) (x : Nat) :
    Strong.owned (swapName a b x) = Strong.owned x := by
  by_cases ha : x = a
  · subst x
    rw [swapName_self_left]
    exact ho.symm
  · by_cases hb : x = b
    · subst x
      rw [swapName_self_right]
      exact ho
    · rw [swapName_of_ne ha hb]

theorem proj_fixes_of_labels_fixed (xs : List Nat) (f : Nat → Nat)
    (ho : ∀ a ∈ xs, Strong.owned (f a) = Strong.owned a)
    (hi : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b)
    (hf : ∀ a ∈ Strong.labels (physicalGraph xs), f a = a) :
    physicalGraph (xs.map f) = physicalGraph xs ∧ physicalOrder (xs.map f) = physicalOrder xs := by
  constructor
  · rw [physicalGraph_map f xs ho]
    have hmap : (physicalGraph xs).map (mapProtectedEdge f) = physicalGraph xs := by
      have hId : (physicalGraph xs).map (fun x => x) = physicalGraph xs := List.map_id _
      refine (List.map_inj_left.mpr ?_).trans hId
      intro e he
      obtain ⟨a,b⟩ := e
      have hl z (hz : z ∈ [a,b]) : z ∈ Strong.labels (physicalGraph xs) := by
        simp only [Strong.labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap]
        exact ⟨(a,b),he,hz⟩
      have hh := physicalGraph_perm.mem_iff.mp he
      obtain ⟨⟨u,v⟩,_,he⟩ := List.mem_map.mp hh
      simp only [mapProtectedEdge,hf a (hl a (by simp)),hf b (hl b (by simp)),id]
      cases he
      exact Prod.ext (Nat.min_eq_left (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)))
        (Nat.max_eq_right (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)))
    rw [hmap]
    apply cmp_perm_unique (cmp_sorted _) (cmp_sorted _)
    exact List.mergeSort_perm _ _
  · rw [physicalOrder_map f xs ho hi]
    have hId : (physicalOrder xs).map (fun x => x) = physicalOrder xs := List.map_id _
    refine (List.map_inj_left.mpr ?_).trans hId
    intro a ha
    apply hf
    unfold physicalOrder at ha
    split at ha
    · exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
    · exact (List.not_mem_nil ha).elim

theorem physical_insert_ghost_code (xs : List Nat) {a b : Nat}
    (hna : a ∉ Strong.labels (physicalGraph xs)) (hnb : b ∉ Strong.labels (physicalGraph xs))
    (ho : Strong.owned a = Strong.owned b) :
    physicalGraph (xs.map (swapName a b)) = physicalGraph xs ∧
      physicalOrder (xs.map (swapName a b)) = physicalOrder xs := by
  apply proj_fixes_of_labels_fixed
  · intro x _
    exact swapName_owned ho x
  · intro x y _ _
    exact swapName_inj a b x y
  · intro x hx
    apply swapName_of_ne
    · exact fun he => hna (he ▸ hx)
    · exact fun he => hnb (he ▸ hx)


theorem physical_raw_stutter {c : Strong.Config} {s : Strong.State}
    {pre tail : List Nat} {h x y : Nat}
    (hh : pre.head? = some h) (hx : pre.getLast? = some x) (hy : tail.head? = some y)
    (ho : protects x y = false) (ha : protects h y = false)
    (hse : s.edges = physicalGraph (pre ++ tail)) (hso : s.order = physicalOrder (pre ++ tail)) :
    physicalRaw c s pre tail h x y = s := by
  have hh' : Strong.owned h = false := by
    simp [protects, Bool.or_eq_false_iff] at ha
    exact ha.1
  have hx' : Strong.owned x = false := by
    simp [protects, Bool.or_eq_false_iff] at ho
    exact ho.1
  have ht : (pre ++ tail).head? = some h := by simp [List.head?_append,hh]
  have hor : physicalOrder (pre ++ tail) = [] := by
    simp [physicalOrder,ht,hh']
  have hu : physicalOrder (pre.reverse ++ tail) = [] := by
    simp [physicalOrder_reversal hx,hx']
  have hf : physicalFee c h x y = 0 := by
    simp [physicalFee,protectedOld,ho,ha]
  rw [physicalRaw,physical_graph_stutter hh hx hy ho ha,hu,hf,← hor,← hse,← hso]
  cases s
  rfl

theorem trivial_head_pivot {pre tail : List Nat} {h : Nat}
    (hn : (pre ++ tail).Nodup) (hh : pre.head? = some h)
    (hx : pre.getLast? = some h) : pre.reverse ++ tail = pre ++ tail := by
  obtain ⟨body,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases body with
  | nil => rfl
  | cons b body =>
      have hm : h ∈ b :: body := by
        simp only [List.getLast?_cons_cons] at hx
        exact List.mem_of_getLast? hx
      exact ((List.nodup_cons.mp hn).1 (List.mem_append_left tail hm)).elim

end Pancake.StrongPackets
