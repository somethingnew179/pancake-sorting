import StrongPhysicalInduction
import ReducedLedger

namespace Pancake.StrongPhysicalCompleteness
open Strong StrongPackets StrongPhysicalEnds StrongRankClassification StrongPhysicalInduction

private theorem trace_perm {α : Type} {xs ys : List α} {ks : List (Cut α)}
    (tr : CutTrace xs ys ks) : xs.Perm ys := by
  induction tr with
  | nil => exact List.Perm.refl _
  | @cons a b _ _ _ _ _ _ _ ih => exact ((List.reverse_perm a).append_right b).symm.trans ih

private theorem trace_last {α : Type} {xs ys : List α} {ks : List (Cut α)}
    (tr : CutTrace xs ys ks) : xs.getLast? = ys.getLast? := by
  induction tr with
  | nil => rfl
  | @cons a b _ _ _ _ _ hb _ ih =>
    obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hb
    simpa [List.getLast?_append,List.getLast?_cons] using ih

theorem canonical_labels_named (c : Config) (a : Nat) (ha : a ∈ labels (canonical c)) : a ≤ 12 := by
  simp only [labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap] at ha
  obtain ⟨e,he,hm⟩ := ha
  obtain ⟨hs,hx,hy⟩ : e.1 ≤ e.2 ∧ e.1 ≤ 12 ∧ e.2 ≤ 12 := by
    rcases List.mem_append.mp he with hi|ht
    · exact initial_small_ordered c e hi
    · exact target_small_ordered e ht
  rcases (by simpa using hm : a = e.1 ∨ a = e.2) with rfl|rfl <;> assumption

private theorem fixedName_ne_ghost (b a : Nat) : fixedName b a ∉ ghosts := by
  unfold fixedName
  split
  · have H : a-b+1 ≤ 9 := by omega
    simp [ghosts]
    omega
  · split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    simp [ghosts]

private theorem initial_sort_idem (c : Config) : sortEdges (initial c) = initial c := by
  unfold initial
  apply sortEdges_of_perm
  exact List.mergeSort_perm _ _

private theorem start_graph (c : Config) : (start c).edges = initial c := by
  rw [start,normalize_edges]
  have F : (initial c).map (fun (a,b) =>
      edge (normalizeName ⟨initial c,[],0,[]⟩ a) (normalizeName ⟨initial c,[],0,[]⟩ b)) =
      initial c := by
    conv => rhs; rw [← List.map_id (initial c)]
    apply List.map_congr_left
    rintro ⟨a,b⟩ hm
    have gh := canonical_ghostfree c a b (List.mem_append_left target hm)
    change edge (normalizeName ⟨initial c,[],0,[]⟩ a)
      (normalizeName ⟨initial c,[],0,[]⟩ b) = (a,b)
    rw [normalizeName_fixed _ gh.1,normalizeName_fixed _ gh.2]
    have h := (initial_small_ordered c (a,b) hm).1
    exact Prod.ext (Nat.min_eq_left h) (Nat.max_eq_right h)
  rw [F, initial_sort_idem]

private theorem start_order (c : Config) : (start c).order = [] := by
  rw [start,normalize_order]
  rfl

private theorem start_visits (c : Config) : (start c).visits = [] := by
  have H : (c.need.filter fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  simpa [start,normalize] using congrArg (fun (t : List Nat) => t.mergeSort) H

private theorem start_fee (c : Config) : (start c).fee = 0 := rfl

theorem physical_rank_start_passport (c : Config) (pre tail : List Bool) :
    let b := reducedSize pre + keptSize c.left
    Passport c (start c) ((reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (fixedName b)) := by
  dsimp only
  constructor
  · rw [start_graph,reduced_initial_graph c pre tail]
  · rw [start_order,physicalOrder,List.head?_map,reducedStack_head]
    have hsz : 0 < keptSize c.left := by cases c.left <;> decide
    have H : owned (fixedName (reducedSize pre + keptSize c.left) 0) = false := by
      rw [owned_fixedName]
      exact decide_eq_false_iff_not.mpr (by omega)
    simp [H]
  · rw [start_graph]
    intro a ha
    apply known_admissible
    simp only [labels,List.mem_mergeSort,mem_eraseDups_std,List.mem_flatMap] at ha ⊢
    obtain ⟨e,he,hp⟩ := ha
    exact ⟨e,List.mem_append_left target he,hp⟩
  · intro a ha hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact False.elim (fixedName_ne_ghost _ _ ha)

theorem named_rank_core_present (b n : Nat) (hn : b+9 < n) :
    ∀ a ∈ Q, a ∈ (List.range n).map (fixedName b) ∧
      ((List.range n).map (fixedName b)).getLast? ≠ some a := by
  intro a ha
  change Nat at a
  have H : 1 ≤ a ∧ a ≤ 9 := by
    have H' : ∀ a ∈ Q, 1 ≤ a ∧ a ≤ 9 := by decide
    exact H' _ ha
  obtain ⟨h1,h9⟩ := H
  have f1 : a-1 < 9 := by omega
  have ha1 : a-1+1 = a := by omega
  have F : fixedName b (b+(a-1)) = a := (fixedName_local b (a-1) f1).trans ha1
  have fn : b+(a-1) < n := by omega
  have hn0 : n ≠ 0 := by omega
  constructor
  · exact List.mem_map.mpr ⟨b+(a-1),List.mem_range.mpr fn,F⟩
  · rw [List.getLast?_map,List.getLast?_range,if_neg hn0]
    intro he
    have E := fixedName_injective b (n-1) (b+(a-1)) ((Option.some.inj he).trans F.symm)
    have hne : n-1 ≠ b+(a-1) := by omega
    exact hne E

private theorem mk_known_target (c : Config) (b n : Nat) (hb : 1 ≤ b) (hn : b+9 < n)
    (alias : Nat → Nat) (ha : StableMap c alias) :
    physicalGraph (((List.range n).map (fixedName b)).map alias) = target := by
  rw [physicalGraph_map _ _ (fun x _ => ha.own x), reduced_target_graph b n hb hn]
  have he : target.map (mapProtectedEdge alias) = target := by
    conv => rhs; rw [← List.map_id target]
    apply List.map_congr_left
    rintro ⟨a,d⟩ hm
    have H := edge_mem_labels (List.mem_append_right (initial c) hm)
    change edge (alias a) (alias d) = (a,d)
    rw [ha.known _ H.1,ha.known _ H.2]
    have o := (target_small_ordered (a,d) hm).1
    exact Prod.ext (Nat.min_eq_left o) (Nat.max_eq_right o)
  rw [he]
  native_decide

private theorem target_order_alias (c : Config) (b n : Nat) (hb : 1 ≤ b) (hn : b+9 < n)
    (alias : Nat → Nat) (ha : StableMap c alias) :
    physicalOrder (((List.range n).map (fixedName b)).map alias) = [] := by
  have hn0 : n ≠ 0 := by omega
  have H : owned (fixedName b 0) = false := by
    rw [owned_fixedName]
    exact decide_eq_false_iff_not.mpr (by omega)
  simp [physicalOrder,List.head?_range,hn0,ha.own,H]

theorem certificate_fields (c : Config) (hc : c ∈ cases) :
    c.budget ≤ 4 ∧ c.need.mergeSort = c.need ∧ (∀ a ∈ c.need, a ∈ Q) := by
  have H : ∀ p ∈ cases, p.budget ≤ 4 ∧ p.need.mergeSort = p.need ∧
      (∀ a ∈ p.need, a ∈ Q) := by native_decide
  exact H c hc

/-- Finite atlas exclusions lift to the full concrete arbitrary ranked cut tape.
The only geometric inputs are ordinary nonidentity cuts, permanent sewn
seams (never deleted), and the required visits in that tape. No ghost, packet,
fee-reserve, or projected-path assumptions occur in this theorem. -/
theorem rank_trace_strong_no_low_budget
    (c : Config) (pre tail : List Bool) (n : Nat) (ks : List (Cut Nat))
    (hc : c ∈ cases) (hn : reducedSize pre + keptSize c.left + 9 < n)
    (tr : CutTrace (reducedStack 0 (pre ++ c.left :: c.right :: tail)) (List.range n) ks)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot)
    (noSewn : let b := reducedSize pre + keptSize c.left
      ∀ k ∈ ks, ¬ ((c.left = true ∧ edge k.pivot k.below = edge (b-1) b) ∨
        (c.right = true ∧ edge k.pivot k.below = edge (b+8) (b+9))))
    (visits : let b := reducedSize pre + keptSize c.left
      ∀ a ∈ c.need, ∃ k ∈ ks, fixedName b k.pivot = a) :
    ¬ rankRaw c pre tail n ks ≤ c.budget := by
  intro ht
  let b := reducedSize pre + keptSize c.left
  let init := (reducedStack 0 (pre ++ c.left :: c.right :: tail)).map (fixedName b)
  let goal := (List.range n).map (fixedName b)
  let named := ks.map (renameCut (fixedName b))
  have hb : 1 ≤ b := by
    have H : 1 ≤ keptSize c.left := by cases c.left <;> decide
    dsimp [b]; omega
  have trN : CutTrace init goal named := tr.map (fixedName b)
  have hid : StampPreserving c id := ⟨fun _ _ h => h,fun _ _ => rfl,fun _ => rfl⟩
  have rawEq : AtlasTotal c named = rankRaw c pre tail n ks := atlasRaw_eq_rankRaw c pre tail n id hid ks hn
  have hc' := certificate_fields c hc
  have hN : init.Nodup := (trace_perm trN).nodup_iff.mpr (by
    change ((List.range n).map (fixedName b)).Nodup
    rw [List.Nodup,List.pairwise_map]
    exact List.nodup_range.imp (fun ne v => ne (fixedName_injective _ _ _ v)))
  have hall : ∀ a ∈ Q, a ∈ init ∧ init.getLast? ≠ some a := by
    intro a ha
    obtain ⟨hm,hl⟩ := named_rank_core_present b n hn a ha
    exact ⟨(trace_perm trN).mem_iff.mpr hm,fun e => hl ((trace_last trN).symm.trans e)⟩
  have hnon : ∀ k ∈ named, k.oldHead ≠ k.pivot := by
    intro k hk he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    exact nontrivial d hd (fixedName_injective _ _ _ he)
  have hlock : ∀ k ∈ named, (protectedOld k.pivot k.below).any (locked c) = false := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    have H : locked c (edge (fixedName b d.pivot) (fixedName b d.below)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hp
      exact noSewn d hd ((locked_at_rank_iff_sewn c b hb d.pivot d.below id hid).mp hp)
    simp only [renameCut,protectedOld]
    split <;> simp [H]
  have hinit : AtlasReserve c init = 0 :=
    source_reserve_zero c init (reduced_initial_graph c pre tail)
  have hgoal : AtlasReserve c goal = 0 :=
    target_reserve_zero c goal (reduced_target_graph b n hb hn)
  have pass : Passport c (start c) (init.map id) := by
    rw [List.map_id]
    exact physical_rank_start_passport c pre tail
  have fee0 : ((start c).fee : Int) = AtlasTotal c [] := by
    rw [start_fee]
    rfl
  have seed : ∀ a ∈ Q, a ∈ (start c).visits → a ∈ c.need := by
    simp [start_visits]
  obtain ⟨s,f,hsf,reach,pass,_,seen⟩ :=
    lift_physical_trace (actualRenameAccounting c) (CutTrace.nil init) trN
      hinit hgoal hc'.1 (rawEq ▸ ht) hN hall hnon hlock
      (start c) id (StableMap.id c) pass fee0 (Reach.root) seed
  have hv : s.visits = c.need := by
    apply goal_visits_eq reach hc'.2.1
    intro a ha
    obtain ⟨k,hk,h⟩ := visits a ha
    apply (seen a (hc'.2.2 a ha)).mpr
    exact Or.inr ⟨⟨renameCut (fixedName b) k,List.mem_map.mpr ⟨k,hk,rfl⟩,h⟩,ha⟩
  have hge : s.edges = target := pass.graph.trans (mk_known_target c b n hb hn f hsf)
  have hoe : s.order = [] := pass.order.trans (target_order_alias c b n hb hn f hsf)
  have yes : isGoal c s = true := by simp [isGoal,hge,hoe,hv]
  rw [no_accepting_path c hc s reach] at yes
  contradiction

theorem rankEdgeIn_eq_appearsBit (xs : List Nat) (a b : Nat) :
    rankEdgeIn xs a b = Weak.appearsBit xs a b := by
  apply Bool.eq_iff_iff.mpr
  rw [rankEdgeIn,List.any_eq_true,Weak.appearsBit,decide_eq_true_eq,
    Weak.appears_iff_oriented_adj]
  constructor
  · rintro ⟨⟨x,y⟩,hm,h⟩
    rcases normEdge_eq_iff.mp (beq_iff_eq.mp h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · intro hm
    rcases hm with hm|hm
    · exact ⟨(a,b),hm,beq_iff_eq.mpr rfl⟩
    · exact ⟨(b,a),hm,beq_iff_eq.mpr (normEdge_eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩

theorem rankRaw_eq_appearsBit (c : Config) (pre tail : List Bool) (n : Nat) (ks : List (Cut Nat)) :
    rankRaw c pre tail n ks =
      rawTotal (rankIncidence (reducedSize pre + keptSize c.left))
        (Weak.appearsBit (reducedStack 0 (pre ++ c.left :: c.right :: tail)))
        (Weak.appearsBit (List.range n)) ks := by
  unfold rankRaw
  rw [show rankEdgeIn (reducedStack 0 (pre ++ c.left::c.right::tail)) =
      Weak.appearsBit (reducedStack 0 (pre ++ c.left::c.right::tail)) from
    funext (fun a => funext (fun d => rankEdgeIn_eq_appearsBit _ a d)),
    show rankEdgeIn (List.range n) = Weak.appearsBit (List.range n) from
      funext (fun a => funext (fun d => rankEdgeIn_eq_appearsBit _ a d))]

theorem rankIncidence_symm (b a d : Nat) : rankIncidence b a d = rankIncidence b d a := by
  unfold rankIncidence
  rw [Int.add_comm]

theorem rankIncidence_nonneg (b a d : Nat) : 0 ≤ rankIncidence b a d := by
  unfold rankIncidence
  split <;> split <;> decide

theorem certificate_budget (c : Config) (hc : c ∈ cases) :
    c.budget = 2 * c.need.length := by
  have H : ∀ c ∈ cases, c.budget = 2 * c.need.length := by native_decide
  exact H c hc

/-- Concrete full-path normalized strong fee is at least one plus the
number of required signed stitch visits, expressed here in raw units. -/
theorem rank_trace_strong_lower
    (c : Config) (pre tail : List Bool) (n : Nat) (ks : List (Cut Nat))
    (hc : c ∈ cases) (hn : reducedSize pre + keptSize c.left + 9 < n)
    (tr : CutTrace (reducedStack 0 (pre ++ c.left :: c.right :: tail)) (List.range n) ks)
    (nontrivial : ∀ k ∈ ks, k.oldHead ≠ k.pivot)
    (noSewn : let b := reducedSize pre + keptSize c.left
      ∀ k ∈ ks, ¬ ((c.left = true ∧ edge k.pivot k.below = edge (b-1) b) ∨
        (c.right = true ∧ edge k.pivot k.below = edge (b+8) (b+9))))
    (visits : let b := reducedSize pre + keptSize c.left
      ∀ a ∈ c.need, ∃ k ∈ ks, fixedName b k.pivot = a) :
    2 * (1 + (c.need.length : Int)) ≤ rankRaw c pre tail n ks := by
  have H := rank_trace_strong_no_low_budget c pre tail n ks hc hn tr nontrivial noSewn visits
  have hb := certificate_budget c hc
  rw [rankRaw_eq_appearsBit] at H ⊢
  obtain ⟨fee,hfee⟩ := Weak.normalized_fee_of_actual tr List.nodup_range
    (rankIncidence (reducedSize pre + keptSize c.left))
    (rankIncidence_symm _) (rankIncidence_nonneg _)
  rw [hfee] at H ⊢
  omega

end Pancake.StrongPhysicalCompleteness
