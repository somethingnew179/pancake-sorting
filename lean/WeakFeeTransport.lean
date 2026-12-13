import WeakNoCut
import StrongProjection

namespace Pancake.Weak

/-- Only the four explicitly erased ranks of a flagged block can be absent
from the rank map. The bottom sentinel and all unflagged ranks are retained. -/
theorem rankMap_none_imp (a b : Nat) (fs : List Bool) (x : Nat)
    (none : rankMap a b fs x = none) :
    ∃ i, fs[i]? = some true ∧ a+13*i+9 ≤ x ∧ x ≤ a+13*i+12 := by
  induction fs generalizing a b with
  | nil => simp [rankMap] at none
  | cons e fs ih =>
    by_cases h : x < a+13
    · cases e
      · simp [rankMap,h,keptSize] at none
      · refine ⟨0,rfl,?_,by omega⟩
        by_cases f : x < a+9
        · simp [rankMap,h,keptSize,f] at none
        · omega
    · rw [rankMap_tail (by omega)] at none
      obtain ⟨i,hi,hl,hr⟩ := ih (a+13) (b+keptSize e) none
      exact ⟨i+1,hi,by omega,by omega⟩

theorem weak_of_body (i bottom x : Nat) (hb : x ≠ bottom)
    (lo : 13*i+9 ≤ x) (hi : x ≤ 13*i+12) : w (weakLabel i bottom x) = true := by
  have hz : weakZone i x = true := by
    simp [weakZone]
    omega
  rw [weakLabel,if_neg hb,if_pos hz,w]
  simp
  omega

theorem witnessRank_none_imp (m : Nat) (is : List Nat) (x : Nat)
    (hx : rankMap 0 0 (witnessFlags m is) x = none) :
    ∃ i ∈ is, w (weakLabel i (13*m) x) = true := by
  obtain ⟨i,hi,hL,hU⟩ := rankMap_none_imp 0 0 (witnessFlags m is) x hx
  have him : i < m := by
    by_cases h : i < m
    · exact h
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)] at hi
      contradiction
  have hm : i ∈ is := by
    have H := hi
    rw [List.getElem?_eq_getElem (by simpa using him)] at H
    simpa [witnessFlags] using H
  exact ⟨i,hm,weak_of_body i (13*m) x (by omega) (by omega) (by omega)⟩

/-- If a cut survives the joint erasure, its head, pivot and below vertex
all survive. Therefore its actual two seam edits are exactly the old edits
relabelled, not a cut exposed unintentionally by dropping a weak body. -/
theorem witness_kept_cut_names (m : Nat) (is : List Nat) (k : Cut Nat)
    (h : is.any (fun i => touchWitness m i k) = false) :
    let f := rankMap 0 0 (witnessFlags m is)
    ∃ head pivot below, f k.oldHead = some head ∧ f k.pivot = some pivot ∧ f k.below = some below := by
  dsimp only
  let f := rankMap 0 0 (witnessFlags m is)
  have ex (x : Nat) (loc : ∀ i ∈ is, w (weakLabel i (13*m) x) = false) : ∃ v, f x = some v := by
    cases e : f x with
    | none =>
      obtain ⟨i,hi,hh⟩ := witnessRank_none_imp m is x e
      rw [loc i hi] at hh
      contradiction
    | some a => exact ⟨a,rfl⟩
  have H (i : Nat) (hi : i ∈ is) :
      w (weakLabel i (13*m) k.oldHead) = false ∧
        w (weakLabel i (13*m) k.pivot) = false ∧
        w (weakLabel i (13*m) k.below) = false := by
    have hh := Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) i hi)
    simpa [touchWitness,relabelCut,touchesBlock,and_assoc] using hh
  obtain ⟨a,ha⟩ := ex k.oldHead (fun i hi => (H i hi).1)
  obtain ⟨b,hb⟩ := ex k.pivot (fun i hi => (H i hi).2.1)
  obtain ⟨c,hc⟩ := ex k.below (fun i hi => (H i hi).2.2)
  exact ⟨a,b,c,ha,hb,hc⟩

end Pancake.Weak

namespace Pancake

theorem rankMap_kept_head {α : Type} (f : α → Option Nat)
    {p : List α} {x : α} {a : Nat} (hx : p.head? = some x) (h : f x = some a) :
    (p.filterMap f).head? = some a := by
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp hx
  simp [List.filterMap_cons_some h]

theorem rankMap_kept_pivot {α : Type} (f : α → Option Nat)
    {p : List α} {x : α} {a : Nat} (hx : p.getLast? = some x) (h : f x = some a) :
    (p.filterMap f).getLast? = some a := by
  obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  simp [List.filterMap_append,List.getLast?_append,List.filterMap_cons_some h]

theorem SizedTrace.cut_at {α : Type} {p q : List α} {ks : List (Cut α)} {ops : List Nat}
    (tr : SizedTrace p q ks ops) (j : Nat) (hj : j < ops.length) :
    ∃ k pre tail, ks[j]? = some k ∧ ops[j]? = some pre.length ∧
      applyFlips p (ops.take j) = pre++tail ∧
      applyFlips p (ops.take (j+1)) = pre.reverse++tail ∧
      pre.head? = some k.oldHead ∧ pre.getLast? = some k.pivot ∧ tail.head? = some k.below := by
  induction tr generalizing j with
  | nil => simp at hj
  | @cons a b q k ks ns h x y rest ih =>
    cases j with
    | zero =>
      exact ⟨k,a,b,rfl,rfl,rfl,by simp [flip_at_append],h,x,y⟩
    | succ j =>
      have hl : j < ns.length := by simpa using hj
      obtain ⟨c,pre,tail,hc,hn,hpre,hpost,H,X,Y⟩ := ih j hl
      refine ⟨c,pre,tail,hc,hn,?_,?_,H,X,Y⟩
      · simpa only [List.take_succ_cons,applyFlips_cons,flip_at_append] using hpre
      · simpa only [List.take_succ_cons,applyFlips_cons,flip_at_append] using hpost

end Pancake

namespace Pancake.Weak

/-- Every reduced flip has a single retained original cut as its source.
All three names in the reduced cut are precisely rank-map images of the
three original boundary labels; no adjacency endpoint is invented. -/
theorem witness_canonical_cut_transport
    (m : Nat) (is : List Nat) (nd : is.Nodup)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (indices : ∀ i ∈ is, 0 < i ∧ i+2 ≤ m)
    (zero : ∀ i ∈ is, rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (j : Nat) (hj : j < (witnessCanonicalOps m is ks ops).length) :
    let fs := witnessFlags m is
    let f := rankMap 0 0 fs
    let stack := (witness m ++ [13*m]).filterMap f
    let qs := witnessCanonicalOps m is ks ops
    ∃ (index : Nat) (k : Cut Nat) (pre tail : List Nat) (h x y : Nat),
      ks[index]? = some k ∧ is.any (fun i => touchWitness m i k) = false ∧
      f k.oldHead = some h ∧ f k.pivot = some x ∧ f k.below = some y ∧
      applyFlips stack (qs.take j) = pre++tail ∧
      applyFlips stack (qs.take (j+1)) = pre.reverse++tail ∧
      pre.head? = some h ∧ pre.getLast? = some x ∧ tail.head? = some y := by
  dsimp only
  let f := rankMap 0 0 (witnessFlags m is)
  let keep := fun x => (f x).isSome
  have del (i) (hi : i ∈ is) (x) (hx : w (weakLabel i (13*m) x) = true) : keep x = false := by
    have hm := (indices i hi).2
    simp [keep,f,weak_label_removed m is i x hi (by omega) hx]
  have plan := witness_merged_weak_plan m is nd tr indices zero keep del
  obtain ⟨index,hmask,hilen,hpre,hpost⟩ := plan.scan_cut_at j hj
  obtain ⟨k,pre,tail,hk,_,H1,H2,Hh,Hx,Hy⟩ := tr.cut_at index hilen
  have hkkeep : is.any (fun i => touchWitness m i k) = false := by
    rw [List.getElem?_map,hk] at hmask
    simpa using hmask
  obtain ⟨h,x,y,hhead,hpivot,hbelow⟩ := witness_kept_cut_names m is k hkkeep
  refine ⟨index,k,pre.filterMap f,tail.filterMap f,h,x,y,hk,hkkeep,hhead,hpivot,hbelow,
    ?_,?_,rankMap_kept_head f Hh hhead,rankMap_kept_pivot f Hx hpivot,rankMap_kept_head f Hy hbelow⟩
  · have H := applyFlips_commute_rank f keep _ _ _ hpre rfl
    rw [H1] at H
    simpa only [List.filterMap_append,List.filterMap_reverse] using H
  · have H := applyFlips_commute_rank f keep _ _ _ hpost rfl
    rw [H2] at H
    simpa only [List.filterMap_append,List.filterMap_reverse] using H

end Pancake.Weak

namespace Pancake.Weak

theorem foreign_weak_outside_zone {i j bottom x : Nat} (h : i ≠ j)
    (hz : weakZone i x = true) : w (weakLabel j bottom x) = false := by
  apply Bool.eq_false_iff.mpr
  intro Hw
  obtain ⟨hl,hu⟩ := weak_if_body j bottom x Hw
  have H : weakZone j x = true := by simp [weakZone]; omega
  rw [weakZone_disjoint h x hz] at H
  contradiction

theorem allowedOld_pivot_local {x y : Nat} (h : allowedOld x y = true)
    (touch : w x = true ∨ w y = true) : x ≤ 5 := by
  have H := Bool.or_eq_true_iff.mpr touch
  unfold allowedOld at h
  simp only [H,Bool.true_and,Bool.not_not] at h
  have hs := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
  simp [sourceEdges,edge] at hs
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

theorem allowedNew_head_local {x y : Nat} (h : allowedNew x y = true)
    (touch : w x = true ∨ w y = true) : x ≤ 5 := by
  have H := Bool.or_eq_true_iff.mpr touch
  unfold allowedNew at h
  simp only [H,Bool.true_and,Bool.not_not] at h
  have hs := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
  simp [targetEdges,edge] at hs
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

/-- Only entry/return connectors can cause a foreign weak-region loss.
A non-detached valid touched cut has all three labels in its own zone. -/
theorem nondetached_touch_confined {k : Cut Nat}
    (valid : validCut k) (touch : touchesBlock k = true)
    (enter : detachEntry k.oldHead k.pivot k.below = false)
    (ret : detachExit k.oldHead k.pivot k.below = false) :
    k.oldHead ≤ 5 ∧ k.pivot ≤ 5 ∧ k.below ≤ 5 := by
  have both : (w k.pivot = true ∨ w k.below = true) ∧
      (w k.oldHead = true ∨ w k.below = true) := by
    cases hp : w k.pivot <;> cases hh : w k.oldHead <;> cases hy : w k.below <;>
      simp [hp,hh,hy,touchesBlock,detachEntry,detachExit] at touch enter ret ⊢
  exact ⟨allowedNew_head_local valid.2 both.2,allowedOld_pivot_local valid.1 both.1,
    local_below k valid touch⟩

theorem nondetached_erasure_no_foreign_weak {i j m : Nat} (ne : i ≠ j) (k : Cut Nat)
    (valid : validCut (relabelCut (weakLabel i (13*m)) k))
    (touch : touchWitness m i k = true)
    (ent : detachEntry (weakLabel i (13*m) k.oldHead) (weakLabel i (13*m) k.pivot)
      (weakLabel i (13*m) k.below) = false)
    (ret : detachExit (weakLabel i (13*m) k.oldHead) (weakLabel i (13*m) k.pivot)
      (weakLabel i (13*m) k.below) = false) :
    touchWitness m j k = false := by
  obtain ⟨h,x,y⟩ := nondetached_touch_confined valid touch ent ret
  obtain hw := foreign_weak_outside_zone ne (bottom:=13*m) (weak_label_local h)
  obtain xw := foreign_weak_outside_zone ne (bottom:=13*m) (weak_label_local x)
  obtain yw := foreign_weak_outside_zone ne (bottom:=13*m) (weak_label_local y)
  simp [touchWitness,relabelCut,touchesBlock,hw,xw,yw]

end Pancake.Weak

namespace Pancake

/-- A detached excursion's exterior connector is the same at return:
flips of the active arena cannot move the last element of the reversed
rigid exterior chunk nor alter the untouched suffix. -/
theorem detached_connector_exact {α : Type} (pre tail : List α) (middle : List Nat)
    (len : 4 < pre.length) (bounded : ∀ i ∈ middle, i ≤ 4) :
    let beforeExit := applyFlips (pre.reverse++tail) middle
    (beforeExit.take pre.length).getLast? = pre.head? ∧
    (beforeExit.drop pre.length).head? = tail.head? := by
  dsimp only
  have B : ∀ i ∈ middle, i ≤ pre.reverse.length := by
    intro i hi
    rw [List.length_reverse]
    have := bounded i hi
    omega
  rw [applyFlips_append_small _ _ _ B]
  have lp : (applyFlips pre.reverse middle).length = pre.length := by
    rw [applyFlips_length,List.length_reverse]
  rw [← lp,List.take_left,List.drop_left]
  refine ⟨?_,rfl⟩
  let L := pre.reverse.take 4
  let R := pre.reverse.drop 4
  have split : pre.reverse = L++R := (List.take_append_drop 4 pre.reverse).symm
  have lr : L.length = 4 := by simp [L,List.length_take]; omega
  have nR : R ≠ [] := by
    intro h
    have H := congrArg List.length split
    simp [h,lr] at H
    omega
  have H := applyFlips_append_small L R middle (by simpa [lr] using bounded)
  rw [← split] at H
  rw [H,List.getLast?_append,← List.getLast?_reverse,split,List.getLast?_append]
  cases hR : R with
  | nil => exact False.elim (nR hR)
  | cons a r =>
    cases e : (a::r).getLast? with
    | none => have he := List.getLast?_eq_none_iff.mp e; contradiction
    | some v => rfl

end Pancake

namespace Pancake.Weak

/-- At most one other weak region can be incident to the exterior
connector of a detached capsule; all such incidence is carried by the
single exterior endpoint, never by the selected block's entry guard. -/
theorem detached_connector_unique_region {i j k bottom g ext : Nat}
    (guard : g = 13*i+8 ∨ g = 13*i+13)
    (hitj : w (weakLabel j bottom ext) = true ∨ w (weakLabel j bottom g) = true)
    (hitk : w (weakLabel k bottom ext) = true ∨ w (weakLabel k bottom g) = true) : j = k := by
  have Hj := guard_outside_every_weak_body i j bottom
  have Hk := guard_outside_every_weak_body i k bottom
  rcases guard with g0|g1
  · simp only [g0,Hj.1,Hk.1] at hitj hitk
    simp only [Bool.false_eq_true,or_false] at hitj hitk
    obtain ⟨jl,ju⟩ := weak_if_body j bottom ext hitj
    obtain ⟨kl,ku⟩ := weak_if_body k bottom ext hitk
    omega
  · simp only [g1,Hj.2,Hk.2] at hitj hitk
    simp only [Bool.false_eq_true,or_false] at hitj hitk
    obtain ⟨jl,ju⟩ := weak_if_body j bottom ext hitj
    obtain ⟨kl,ku⟩ := weak_if_body k bottom ext hitk
    omega

end Pancake.Weak

namespace Pancake.Weak

/-- For an actually audited detached capsule, not just an abstract bounded
run, the original entry head is the original exit pivot, and the same
original guard lies below both seams. Wildcard relabeling may merge exterior
labels, but this equality is proved before that relabeling. -/
theorem audited_detached_connector {α : Type} (f : α → Nat) (P : List α)
    {p q r v : List Nat} (hmap : P.map f = p)
    {s t u out : State} {entry exit : Cut Nat} {n m g : Nat}
    {mid : List (Cut Nat)} {ops : List Nat}
    (enter : AuditedCut p s entry n q t)
    (inside : Inside g true q t mid ops r u)
    (leave : AuditedCut r u exit m v out)
    (hs : s.active = none) (ho : out.active = none)
    (bounds : arenaBounds p g) :
    let Q := applyFlips (flip n P) ops
    n=m ∧ (Q.take m).getLast? = P.head? ∧ (Q.drop m).head? = (P.drop n).head? := by
  dsimp only
  have pq : q.Perm p := enter.apply ▸ flip_perm n p
  have rq : r.Perm q := inside.trace.apply ▸ applyFlips_perm q ops
  have bq := arenaBounds_of_perm pq g bounds
  have br := arenaBounds_of_perm rq g bq
  have ha := inside.from_active
  have hz := inside.to_active
  have bounded := inside.uses_arena (fun _ => bq.1) (fun _ => bq.2.1)
  have Aq : (flip n P).map f = q := by rw [flip_map,hmap,enter.apply]
  have np : n ≤ p.length := by cases enter; simp
  have nr : m ≤ r.length := by cases leave; simp
  have pre : (p.take n).length = n := by simp [Nat.min_eq_left np]
  have he := enter.enter_detached hs ha
  have hsuf := leave.exit_detached hz ho
  have cut_same := detachedCut_before_exit_same (p.take n) (p.drop n) (r.take m) (r.drop m) g ops
      (by rw [pre]; exact he.1) bounded he.2.2 hsuf (by
        rw [List.take_append_drop,← inside.trace.apply]
        congr 1
        exact enter.apply) (by simpa using br.2.2)
  have hM : (r.take m).length = m := by simp [Nat.min_eq_left nr]
  rw [hM,pre] at cut_same
  have hhead : w entry.oldHead = false := by
    have H := enter.phase
    rw [cutPhase,hs,ha] at H
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp H).1).1
  have n4 : 4 < n := by
    apply Nat.lt_of_le_of_ne he.1
    intro e
    obtain ⟨Rt,Hb,Ht⟩ := enter.targetCert
    obtain ⟨len,hw⟩ := actual_detached_top4 Rt Hb Ht ha
    cases enter with
    | @mk a b _ _ _ h x y rs rt bs bt ss st cls =>
      have hh : entry.oldHead ∈ a := by
        obtain ⟨xs,he⟩ := List.head?_eq_some_iff.mp h
        rw [he]
        simp
      have H : entry.oldHead ∈ (List.take 4 (a.reverse ++ b)) := by
        have en := e
        rw [List.take_append_of_le_length (by simp; omega),List.take_of_length_le (by simp; omega)]
        simpa using hh
      have HH := hw _ H
      simp [hhead] at HH
  have hlen : n ≤ P.length := by
    have hp : P.length = p.length := by rw [← hmap,List.length_map]
    omega
  have HL : (P.take n).length = n := by simp [List.length_take,Nat.min_eq_left hlen]
  have H := detached_connector_exact (P.take n) (P.drop n) ops (by rw [HL]; exact n4) bounded
  rw [HL] at H
  have Hhead : (P.take n).head? = P.head? := by
    cases P with
    | nil => simp
    | cons hd tl =>
      cases n with
      | zero => omega
      | succ _ => rfl
  change (List.take n (applyFlips (flip n P) ops)).getLast? = _ ∧ _ at H
  rw [Hhead] at H
  exact ⟨cut_same.symm,by simpa only [cut_same] using H.1,by simpa only [cut_same] using H.2⟩

end Pancake.Weak

namespace Pancake

theorem rankMap_some_lower {a b x y : Nat} {fs : List Bool}
    (h : rankMap a b fs x = some y) : b ≤ y := by
  induction fs generalizing a b with
  | nil => simp [rankMap] at h; omega
  | cons e fs ih =>
    by_cases hlt : x < a+13
    · by_cases hk : x < a+keptSize e
      · simp [rankMap,hlt,hk] at h
        omega
      · simp [rankMap,hlt,hk] at h
    · rw [rankMap_tail (by omega)] at h
      have hh := ih h
      omega

/-- Renumbering retains both rank order and distinctness. -/
theorem rankMap_strict_of_retained {a b x y rx ry : Nat} {fs : List Bool}
    (ha : a ≤ x) (hxy : x < y)
    (hx : rankMap a b fs x = some rx) (hy : rankMap a b fs y = some ry) :
    rx < ry := by
  induction fs generalizing a b with
  | nil => simp [rankMap] at hx hy; omega
  | cons e fs ih =>
    by_cases hX : x < a+13
    · by_cases hK : x < a+keptSize e
      · have HX := hx
        simp [rankMap,hX,hK] at HX
        by_cases hY : y < a+13
        · by_cases hKY : y < a+keptSize e
          · have HY := hy
            simp [rankMap,hY,hKY] at HY
            omega
          · simp [rankMap,hY,hKY] at hy
        · rw [rankMap_tail (by omega)] at hy
          have high := rankMap_some_lower hy
          omega
      · simp [rankMap,hX,hK] at hx
    · rw [rankMap_tail (by omega)] at hx hy
      exact ih (by omega) hx hy

theorem rankMap_zero_injective {b x y rx ry : Nat} {fs : List Bool}
    (hx : rankMap 0 b fs x = some rx) (hy : rankMap 0 b fs y = some ry)
    (h : rx = ry) : x = y := by
  rcases Nat.lt_trichotomy x y with hxy| hxy | hyx
  · have := rankMap_strict_of_retained (Nat.zero_le _) hxy hx hy
    omega
  · exact hxy
  · have := rankMap_strict_of_retained (Nat.zero_le _) hyx hy hx
    omega

end Pancake

namespace Pancake

/-- A new target adjacency between ranked surviving vertices must be one
of the sewn guard pairs. All other target adjacencies were consecutive
already in the original order. -/
theorem rankMap_consecutive_comes_from {a b x y rx ry : Nat} {fs : List Bool}
    (ha : a ≤ x) (hxy : x < y)
    (hx : rankMap a b fs x = some rx) (hy : rankMap a b fs y = some ry)
    (hcon : rx + 1 = ry) :
    y = x+1 ∨ ∃ i, fs[i]? = some true ∧ x = a+13*i+8 ∧ y = a+13*i+13 := by
  induction fs generalizing a b with
  | nil => simp [rankMap] at hx hy; omega
  | cons e fs ih =>
    by_cases hX : x < a+13
    · by_cases hK : x < a+keptSize e
      · have HX := hx
        simp [rankMap,hX,hK] at HX
        by_cases hY : y < a+13
        · by_cases hKY : y < a+keptSize e
          · have HY := hy
            simp [rankMap,hY,hKY] at HY
            omega
          · simp [rankMap,hY,hKY] at hy
        · rw [rankMap_tail (by omega)] at hy
          have high := rankMap_some_lower hy
          have eq : ry = b+keptSize e := by omega
          have HA := rankMap_here_start (a+13) (b+keptSize e) fs
          have Yeq : y = a+13 := by
            by_cases h : a+13 < y
            · have := rankMap_strict_of_retained (Nat.le_refl _) h HA hy
              omega
            · omega
          cases e
          · simp [keptSize] at eq hK
            omega
          · simp [keptSize] at eq hK
            exact Or.inr ⟨0,rfl,by omega,by omega⟩
      · simp [rankMap,hX,hK] at hx
    · rw [rankMap_tail (by omega)] at hx hy
      rcases ih (by omega) hx hy with H|⟨i,hi,hl,hr⟩
      · exact .inl H
      · exact .inr ⟨i+1,hi,by omega,by omega⟩

end Pancake

namespace Pancake

theorem rankMap_consecutive_preserved {a b x rx ry : Nat} {fs : List Bool}
    (ha : a ≤ x) (hx : rankMap a b fs x = some rx)
    (hy : rankMap a b fs (x+1) = some ry) : rx+1 = ry := by
  induction fs generalizing a b with
  | nil => simp [rankMap] at hx hy; omega
  | cons e fs ih =>
    by_cases hX : x < a+13
    · by_cases hK : x < a+keptSize e
      · simp [rankMap,hX,hK] at hx
        by_cases hY : x+1 < a+13
        · by_cases hKY : x+1 < a+keptSize e
          · simp [rankMap,hY,hKY] at hy
            omega
          · simp [rankMap,hY,hKY] at hy
        · have HE : x+1 = a+13 := by omega
          rw [HE,rankMap_tail (by omega),rankMap_here_start] at hy
          cases e <;> simp [keptSize] at hy hK <;> omega
      · simp [rankMap,hX,hK] at hx
    · rw [rankMap_tail (by omega)] at hx hy
      exact ih (by omega) hx hy

end Pancake
