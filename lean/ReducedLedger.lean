import WeakSourceEdges
import FeePartition

namespace Pancake

theorem CutTrace.perm_endpoints {α : Type} {xs zs : List α} {ks : List (Cut α)}
    (tr : CutTrace xs zs ks) : xs.Perm zs := by
  induction tr with
  | nil => exact List.Perm.refl _
  | @cons a b q cut ks h x y rest ih =>
    exact (((List.reverse_perm a).append_right b).symm).trans ih

end Pancake

namespace Pancake.Weak

open StrongPackets

/-- Each adjacency is recorded once, with endpoints in increasing rank order. -/
def unorientedEdges (p : List Nat) : List (Nat × Nat) :=
  (adjacent p).map (fun q => edge q.1 q.2)

theorem edge_mem_unoriented_iff (p : List Nat) (x y : Nat) :
    edge x y ∈ unorientedEdges p ↔ appears p x y := by
  rw [appears_iff_oriented_adj,unorientedEdges]
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hp,he⟩ := List.mem_map.mp hm
    rcases (edge_eq_iff _ _ _ _).mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · intro hm
    rcases hm with hm|hm
    · exact List.mem_map.mpr ⟨(x,y),hm,rfl⟩
    · exact List.mem_map.mpr ⟨(y,x),hm,(edge_eq_iff _ _ _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩

private theorem unorientedEdges_nodup (p : List Nat) (hd : p.Nodup) :
    (unorientedEdges p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    cases xs with
    | nil => simp [unorientedEdges,adjacent]
    | cons b ys =>
      change (edge a b :: unorientedEdges (b::ys)).Nodup
      refine List.nodup_cons.mpr ⟨?_,ih ht⟩
      intro he
      rcases (appears_iff_oriented_adj _ _ _).mp ((edge_mem_unoriented_iff _ _ _).mp he) with h|h
      · exact hn (mem_adjacent_left h).1
      · exact hn (mem_adjacent_left h).2

private theorem edge_normal (q : Nat × Nat) (p : List Nat) (h : q ∈ unorientedEdges p) :
    edge q.1 q.2 = q := by
  obtain ⟨⟨a,b⟩,_,he⟩ := List.mem_map.mp h
  have E : edge a b = q := he
  rw [← E]
  have H : min a b ≤ max a b := by omega
  simp [edge,Nat.min_eq_left H,Nat.max_eq_right H]

private theorem symmetry_at_edge (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) (a b : Nat) :
    f (edge a b).1 (edge a b).2 = f a b := by
  by_cases hab : a ≤ b
  · simp [edge,Nat.min_eq_left hab,Nat.max_eq_right hab]
  · have hba : b ≤ a := by omega
    simpa [edge,Nat.min_eq_right hba,Nat.max_eq_left hba] using sym b a

private theorem adjacency_eq_unoriented_sum (f : Nat → Nat → Int)
    (sym : ∀ a b, f a b = f b a) (p : List Nat) :
    adjacencySum f p = ((unorientedEdges p).map fun q => f q.1 q.2).sum := by
  induction p with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      change f a b + adjacencySum f (b::ys) =
        f (edge a b).1 (edge a b).2 + ((unorientedEdges (b::ys)).map fun q => f q.1 q.2).sum
      rw [ih,symmetry_at_edge f sym]

/-- The actual I/T adjacency classifier of the displayed boundary list. -/
def appearsBit (p : List Nat) (a b : Nat) : Bool := decide (appears p a b)

theorem appearsBit_symm (p : List Nat) (a b : Nat) :
    appearsBit p a b = appearsBit p b a := by
  apply Bool.eq_iff_iff.mpr
  rw [appearsBit,appearsBit,decide_eq_true_eq,decide_eq_true_eq,appears_iff_oriented_adj,
    appears_iff_oriented_adj,or_comm]

private theorem weighted_filter_sum (f : Nat × Nat → Int) (g : Nat × Nat → Bool)
    (es : List (Nat × Nat)) :
    (es.map fun q => if g q then f q else 0).sum = ((es.filter g).map f).sum := by
  induction es with
  | nil => rfl
  | cons a xs ih =>
    cases h : g a <;> simp [h,ih]

private theorem mem_intersection_iff (p q : List Nat) (e : Nat × Nat) :
    e ∈ (unorientedEdges p).filter (fun a => appearsBit q a.1 a.2) ↔
      e ∈ unorientedEdges p ∧ e ∈ unorientedEdges q := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨hp,?_⟩
    rw [← edge_normal e p hp]
    exact (edge_mem_unoriented_iff _ _ _).mpr (of_decide_eq_true hq)
  · rintro ⟨hp,hq⟩
    refine ⟨hp,decide_eq_true ?_⟩
    apply (edge_mem_unoriented_iff _ _ _).mp
    rwa [edge_normal e p hp]

private theorem intersection_weights (p q : List Nat) (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) :
    adjacencySum (weightedMembership (appearsBit q) f) p =
      (((unorientedEdges p).filter fun a => appearsBit q a.1 a.2).map fun e => f e.1 e.2).sum := by
  rw [adjacency_eq_unoriented_sum _ (weightedMembership_symm (appearsBit_symm _) sym),
    ← weighted_filter_sum]
  rfl

theorem appear_boundary_all (p : List Nat) (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) :
    adjacencySum (weightedMembership (appearsBit p) f) p = adjacencySum f p := by
  rw [intersection_weights p p f sym,adjacency_eq_unoriented_sum _ sym]
  have h : (unorientedEdges p).filter (fun a => appearsBit p a.1 a.2) = unorientedEdges p := by
    apply List.filter_eq_self.mpr
    intro e he
    exact (List.mem_filter.mp ((mem_intersection_iff p p e).mpr ⟨he,he⟩)).2
  rw [h]

private theorem count_nodup_edge {α : Type} [DecidableEq α] (xs : List α) (hd : xs.Nodup) (e : α) :
    xs.count e = if e ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    by_cases h : a = e
    · subst a
      simp [List.count_eq_zero_of_not_mem hn]
    · have h' : e ≠ a := Ne.symm h
      simp [h,h',ih hd']

private theorem sum_int_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap a b l => simp; omega
  | trans h g ih1 ih2 => exact ih1.trans ih2

/-- With distinct endpoint stacks, the directed listings of common unordered
edges are a permutation and therefore carry the same total symmetric weight. -/
theorem appear_boundary_cross (p q : List Nat) (np : p.Nodup) (nq : q.Nodup)
    (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) :
    adjacencySum (weightedMembership (appearsBit q) f) p =
      adjacencySum (weightedMembership (appearsBit p) f) q := by
  rw [intersection_weights p q f sym,intersection_weights q p f sym]
  let a := (unorientedEdges p).filter (fun a => appearsBit q a.1 a.2)
  let b := (unorientedEdges q).filter (fun a => appearsBit p a.1 a.2)
  have he : a.Perm b := by
    rw [List.perm_iff_count]
    intro e
    have ndA : a.Nodup := (List.filter_sublist).nodup (unorientedEdges_nodup p np)
    have ndB : b.Nodup := (List.filter_sublist).nodup (unorientedEdges_nodup q nq)
    rw [count_nodup_edge a ndA e,count_nodup_edge b ndB e]
    have hh : e ∈ a ↔ e ∈ b := by
      dsimp [a,b]
      rw [mem_intersection_iff,mem_intersection_iff,and_comm]
    by_cases h : e ∈ a
    · simp [h,hh.mp h]
    · have h' : e ∉ b := fun he => h (hh.mpr he)
      simp [h,h']
  exact sum_int_perm (he.map fun e => f e.1 e.2)

theorem traceRawFee_even_appears {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (nd : zs.Nodup)
    (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) :
    2 ∣ rawTotal f (appearsBit xs) (appearsBit zs) ks := by
  have nxs := tr.perm_endpoints.nodup_iff.mpr nd
  exact traceRawFee_even tr f _ _ sym (appearsBit_symm _) (appearsBit_symm _)
    (adjacencySum (weightedMembership (appearsBit xs) f) zs)
    (appear_boundary_all xs f sym) (appear_boundary_all zs f sym) rfl
    (appear_boundary_cross xs zs nxs nd f sym)

end Pancake.Weak

namespace Pancake.Weak

open StrongPackets

theorem sorted_target_gap_complement (n a b : Nat) (ha : a < n) (hb : b < n) :
    weightedMembership (appearsBit (List.range n)) (fun _ _ => (2 : Int)) a b +
      2 * gapWeight a b = 2 := by
  have H : appears (List.range n) a b ↔ (a+1=b ∨ b+1=a) := by
    rw [appears_iff_oriented_adj]
    simp only [adjacent_range_iff,ha,hb,and_true]
    omega
  by_cases h : a+1=b ∨ b+1=a
  · have hh := H.mpr h
    simp [weightedMembership,appearsBit, gapWeight, h, hh]
  · have hh : ¬ appears (List.range n) a b := fun e => h (H.mp e)
    simp [weightedMembership,appearsBit, gapWeight, h, hh]

private theorem boundary_sum_gap_partition (p : List Nat) (n : Nat) (hn : ∀ a ∈ p, a < n) :
    adjacencySum (weightedMembership (appearsBit (List.range n)) (fun _ _ => (2 : Int))) p +
      2 * adjacencySum gapWeight p = adjacencySum (fun _ _ => (2 : Int)) p := by
  let f := weightedMembership (appearsBit (List.range n)) (fun _ _ => (2 : Int))
  induction p with
  | nil => simp [adjacencySum]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacencySum,border]
    | cons b ys =>
      have hi := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
      have ha := hn a (by simp)
      have hb := hn b (by simp)
      have H := sorted_target_gap_complement n a b ha hb
      change f a b + 2 * gapWeight a b = 2 at H
      change adjacencySum f (b::ys) + 2 * adjacencySum gapWeight (b::ys) =
        adjacencySum (fun _ _ => (2 : Int)) (b::ys) at hi
      change f a b + adjacencySum f (b::ys) +
        2 * (gapWeight a b + adjacencySum gapWeight (b::ys)) =
        2 + adjacencySum (fun _ _ => (2 : Int)) (b::ys)
      omega

/-- Assembly-facing total for any genuine unsigned history ending in the sorted
range. No incidence or common-edge count is assumed separately. -/
theorem wholeFee_of_sorted_actual {p : List Nat} {n : Nat} {ks : List (Cut Nat)}
    (tr : CutTrace p (List.range n) ks) :
    rawTotal (fun _ _ => 2) (appearsBit p) (appearsBit (List.range n)) ks =
      4 * ((ks.length : Int) - adjacencySum gapWeight p) := by
  let zs := List.range n
  let f : Nat → Nat → Int := fun _ _ => 2
  let common := adjacencySum (weightedMembership (appearsBit p) f) zs
  have np := tr.perm_endpoints.nodup_iff.mpr List.nodup_range
  have hs := appear_boundary_cross p zs np List.nodup_range f (fun _ _ => rfl)
  have he (a : Nat) (h : a ∈ p) : a < n :=
    List.mem_range.mp (tr.perm_endpoints.mem_iff.mp h)
  have hb := boundary_sum_gap_partition p n he
  change adjacencySum (weightedMembership (appearsBit zs) f) p +
      2 * adjacencySum gapWeight p = adjacencySum f p at hb
  rw [hs] at hb
  have H := traceRawFee tr f _ _ (fun _ _ => rfl)
    (appearsBit_symm _) (appearsBit_symm _) common
    (appear_boundary_all p f (fun _ _ => rfl)) (appear_boundary_all zs f (fun _ _ => rfl)) rfl hs
  have H2 : delWeight f ks = 2 * (ks.length : Int) := delWeight_constant ks 2
  rw [H2] at H
  change rawTotal (fun _ _ => 2) (appearsBit p) (appearsBit (List.range n)) ks =
    2 * (2 * (ks.length : Int) - adjacencySum f p + common) at H
  omega

theorem wholeFee_of_reduced_actual (fs : List Bool) {ks : List (Cut Nat)}
    (tr : CutTrace (reducedStack 0 fs) (List.range (reducedSize fs+1)) ks) :
    rawTotal (fun _ _ => 2) (appearsBit (reducedStack 0 fs))
      (appearsBit (List.range (reducedSize fs+1))) ks =
        4 * ((ks.length : Int) - (reducedGapCount fs : Int)) := by
  rw [wholeFee_of_sorted_actual tr,reducedStack_gaps]

end Pancake.Weak

namespace Pancake.Weak

/-- Symmetric nonnegative endpoint incidence has an exact natural normalized
fee; no rounding loss arises on an actual complete history. -/
theorem normalized_fee_of_actual {xs zs : List Nat} {ks : List (Cut Nat)}
    (tr : CutTrace xs zs ks) (nd : zs.Nodup)
    (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) (hn : ∀ a b, 0 ≤ f a b) :
    ∃ fee : Nat, rawTotal f (appearsBit xs) (appearsBit zs) ks = 2 * (fee : Int) := by
  obtain ⟨fee,hfee⟩ := traceRawFee_even_appears tr nd f sym
  have H := rawTotal_nonneg (f:=f) (i:=appearsBit xs) (t:=appearsBit zs) ks hn
  have hf : 0 ≤ fee := by omega
  exact ⟨fee.toNat,by rw [Int.toNat_of_nonneg hf]; exact hfee⟩

theorem normalized_fee_of_original (m : Nat) {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (f : Nat → Nat → Int) (sym : ∀ a b, f a b = f b a) (hn : ∀ a b, 0 ≤ f a b) :
    ∃ fee : Nat, rawTotal f (witnessInit m) (witnessTarget m) ks = 2 * (fee : Int) := by
  have nd : (List.range (13*m) ++ [13*m]).Nodup := by
    rw [← List.range_succ]
    exact List.nodup_range
  exact normalized_fee_of_actual tr nd f sym hn

theorem normalized_actual_reduced_budget (fs : List Bool) {ks : List (Cut Nat)}
    (tr : CutTrace (reducedStack 0 fs) (List.range (reducedSize fs+1)) ks)
    (f g : Nat → Nat → Int) (sf : ∀ a b, f a b = f b a) (sg : ∀ a b, g a b = g b a)
    (nf : ∀ a b, 0 ≤ f a b) (ng : ∀ a b, 0 ≤ g a b) (hd : ∀ a b, f a b + g a b ≤ 2) :
    let I := appearsBit (reducedStack 0 fs)
    let T := appearsBit (List.range (reducedSize fs+1))
    reducedGapCount fs ≤ ks.length ∧
      ∃ wf sf : Nat, rawTotal f I T ks = 2*(wf : Int) ∧ rawTotal g I T ks = 2*(sf : Int) ∧
        wf + sf ≤ 2*(ks.length - reducedGapCount fs) := by
  dsimp only
  let I := appearsBit (reducedStack 0 fs)
  let T := appearsBit (List.range (reducedSize fs+1))
  have raw := wholeFee_of_reduced_actual fs tr
  obtain ⟨wf,hw⟩ := normalized_fee_of_actual tr List.nodup_range f sf nf
  obtain ⟨sf,hS⟩ := normalized_fee_of_actual tr List.nodup_range g sg ng
  have tot := normalizedRegionBudget f g I T ks wf sf (reducedGapCount fs) hd hw hS raw
  have hp := rawTotal_nonneg (f:=fun _ _ => 2) (i:=I) (t:=T) ks (fun _ _ => Int.ofNat_nonneg 2)
  change rawTotal (fun _ _ => 2) (appearsBit (reducedStack 0 fs))
    (appearsBit (List.range (reducedSize fs+1))) ks ≥ 0 at hp
  rw [raw] at hp
  exact ⟨by omega,wf,sf,hw,hS,tot⟩

end Pancake.Weak
