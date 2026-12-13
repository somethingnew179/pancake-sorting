import WeakSegments

namespace Pancake

/-- This records the actual sizes of the selected prefixes; relabeling can
merge exterior labels but cannot change these indices. -/
inductive SizedTrace {α : Type} : List α → List α → List (Cut α) → List Nat → Prop
  | nil (p : List α) : SizedTrace p p [] []
  | cons {a b q : List α} {k : Cut α} {ks : List (Cut α)} {ns : List Nat}
      (h : a.head? = some k.oldHead) (x : a.getLast? = some k.pivot)
      (y : b.head? = some k.below) (tail : SizedTrace (a.reverse ++ b) q ks ns) :
      SizedTrace (a ++ b) q (k :: ks) (a.length :: ns)

theorem CutTrace.sized {α : Type} {p q : List α} {ks : List (Cut α)} (H : CutTrace p q ks) :
    ∃ ns, SizedTrace p q ks ns := by
  induction H with
  | nil => exact ⟨[],SizedTrace.nil _⟩
  | cons h x y _ ih =>
    obtain ⟨ns,ht⟩ := ih
    exact ⟨_, SizedTrace.cons h x y ht⟩

theorem SizedTrace.forget {α : Type} {p q : List α} {ks : List (Cut α)} {ns : List Nat}
    (H : SizedTrace p q ks ns) : CutTrace p q ks := by
  induction H with
  | nil => exact .nil _
  | cons h x y _ ih => exact .cons h x y ih

theorem SizedTrace.apply {α : Type} {p q : List α} {ks : List (Cut α)} {ns : List Nat}
    (H : SizedTrace p q ks ns) : applyFlips p ns = q := by
  induction H with
  | nil => rfl
  | cons h x y _ ih => rw [applyFlips_cons,flip_at_append,ih]

theorem SizedTrace.map {α β : Type} {p q : List α} {ks : List (Cut α)} {ns : List Nat}
    (H : SizedTrace p q ks ns) (f : α → β) :
    SizedTrace (p.map f) (q.map f) (ks.map (fun k => ⟨f k.oldHead,f k.pivot,f k.below⟩)) ns := by
  induction H with
  | nil => exact .nil _
  | @cons a b q k ks ns h x y tail ih =>
    rw [List.map_append]
    simp only [List.map_cons]
    have K := SizedTrace.cons (a:=a.map f) (b:=b.map f)
      (k:=⟨f k.oldHead,f k.pivot,f k.below⟩) (by simp [List.head?_map,h])
      (by simp [List.getLast?_map,x]) (by simp [List.head?_map,y])
      (by simpa only [List.map_append,List.map_reverse] using ih)
    simpa only [List.length_map] using K

end Pancake

namespace Pancake.Weak

/-- Preserve the exact shared physical flip schedule in the audited weak
trace, even though wildcard relabeling is not injective. -/
theorem auditSizedTrace {xs zs : List Nat} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace xs zs ks ops) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7) (hg : canon zs = goal)
    {s : State} (hr : Reach s) (hstack : s.stack = canon xs) :
    ∃ t, AuditedTrace xs s ks ops zs t ∧ Walk s t ∧ t.stack = goal := by
  induction tr generalizing s with
  | nil => exact ⟨s,AuditedTrace.nil _ _,Walk.refl _,hstack.trans hg⟩
  | @cons pre suf zs k ks ops hh hx hy tail ih =>
    have hz' : (pre.reverse ++ suf).getLast? = some 7 :=
      (CutTrace.last_preserved' tail.forget).trans hz
    have hsuf : suf.getLast? = some 7 := by
      rw [List.getLast?_append] at hz'
      cases e : suf.getLast? with
      | none => have he := List.getLast?_eq_none_iff.mp e; simp [he] at hy
      | some x => simpa [e] using hz'
    obtain ⟨ho, hn⟩ := hv k (by simp)
    obtain ⟨u, hm, hstep, hu⟩ := mappedCut_step pre suf _ _ _ hh hx hy hsuf ho hn s hstack
    have hu' : u ∈ next s := List.mem_filterMap.mpr ⟨_, hm, hstep⟩
    have hru : Reach u := Reach.step hr hu'
    obtain ⟨t,atr,wt,htg⟩ := ih (fun j hj => hv j (by simp [hj])) hz hg hru hu
    have hwalk := Walk.step hu' wt
    have hub := accepting_prefix_no_bad hru wt htg
    have hsb := accepting_prefix_no_bad hr hwalk htg
    have hcut := reached_phaseCheck hr hm hstep hub
    rw [← hu] at hcut
    exact ⟨t,AuditedTrace.cons (AuditedCut.mk hh hx hy hr hru hsb hub hstack hu hcut) atr,
      hwalk,htg⟩

theorem audit_sized_witness_capsules {xs zs : List Nat} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace xs zs ks ops) (hv : ∀ k ∈ ks, validCut k)
    (hz : zs.getLast? = some 7) (hs : canon xs = start.stack) (hg : canon zs = goal) :
    ∃ t, CapsuleTrace xs start ks ops zs t ∧ t.stack = goal := by
  obtain ⟨t,htr,hwalk,ht⟩ := auditSizedTrace tr hv hz hg Reach.init hs.symm
  have hgood := accepting_is_good (walk_reach hwalk Reach.init) ht
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hgood).1).1
  have he : t.active = none := by cases h : t.active <;> simp [h] at hn ⊢
  exact ⟨t,htr.factor_capsules rfl he,ht⟩

end Pancake.Weak
