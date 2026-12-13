import WeakJointSegments
import MergePlans

namespace Pancake.Weak

private theorem map_all_touch (mid : List (Cut Nat)) (h : ∀ k ∈ mid, touchesBlock k = true) :
    mid.map touchesBlock = List.replicate mid.length true := by
  induction mid with
  | nil => rfl
  | cons k ks im =>
    have h1 := h k (by simp)
    have h2 : ∀ j ∈ ks, touchesBlock j = true := fun j hj => h j (by simp [hj])
    simp [h1,im h2,List.replicate_succ]

private theorem replicate_true_succ (n : Nat) :
    List.replicate (n+1) true = List.replicate n true ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: List.replicate (n + 1) true = true :: (List.replicate n true ++ [true])
    rw [ih]

/-- Single-block plan with precisely the weak-touch mask, using the same actual
prefix sizes as every other per-block plan. -/
theorem CapsuleTrace.toErasePlan
    {α : Type} (f : α → Nat) (keep : α → Bool)
    (hw : ∀ a, w (f a) = true → keep a = false)
    {p q : List Nat} {s t : State} {ks : List (Cut Nat)} {ops : List Nat}
    (tr : CapsuleTrace p s ks ops q t)
    (bound : ∀ g, g = 0 ∨ g = 5 → arenaBounds p g)
    (P : List α) (hmap : P.map f = p) :
    ErasePlan keep P ops (ks.map touchesBlock) := by
  induction tr generalizing P with
  | nil => exact ErasePlan.nil _
  | @outside p q r s t u k n ks ops ha hb cut tail ih =>
    have H := flip_perm n p
    rw [cut.apply] at H
    have Hmap : (flip n P).map f = q := by rw [flip_map,hmap,cut.apply]
    have HH := ih (fun g hg => arenaBounds_of_perm H g (bound g hg)) _ Hmap
    have hu := cut.inactive_untouched ha hb
    simpa [hu] using ErasePlan.keepFlip n HH
  | @capsule p q r v dst s t u a b first last n m g d mid tail midops tailops
      hs ent hc ret he rest ih =>
    have hsin := hc.from_active
    have hsout := hc.to_active
    obtain ⟨re,bb,st⟩ := ent.targetCert
    have hguard := reached_guard re bb hsin
    let eraseOps := n :: (midops ++ [m])
    have erased := matched_capsule_erases f keep hw P hmap ent hc ret hs he (bound g hguard)
    have hstep : applyFlips p eraseOps = v := by
      dsimp [eraseOps]
      rw [ent.apply,applyFlips_append,hc.trace.apply]
      exact ret.apply
    have hp := applyFlips_perm p eraseOps
    rw [hstep] at hp
    have hpmap : (applyFlips P eraseOps).map f = v := by rw [applyFlips_map,hmap,hstep]
    have ih' := ih (fun j hj => arenaBounds_of_perm hp j (bound j hj)) _ hpmap
    have hm : mid.map touchesBlock = List.replicate midops.length true := by
      rw [hc.trace.length_eq]
      exact map_all_touch mid hc.allTouches
    have E := ErasePlan.eraseCap n erased ih'
    have hRep : List.replicate (midops.length + 1) true =
        List.replicate midops.length true ++ [true] := by
      exact replicate_true_succ _
    simp [hm,ent.entry_touch hs hsin,ret.exit_touch hsout he,List.append_assoc,hRep] at E ⊢
    exact E

theorem single_witness_weak_plan (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)} {ops : List Nat}
    (tr : SizedTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks ops)
    (hz : rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0)
    (keep : Nat → Bool)
    (hw : ∀ x, w (weakLabel i (13*m) x) = true → keep x = false) :
    ErasePlan keep (witness m ++ [13*m]) ops
      (ks.map (fun k => touchesBlock (relabelCut (weakLabel i (13*m)) k))) := by
  let f := weakLabel i (13*m)
  have he : m = i+2+(m-(i+2)) := by omega
  have hstart := weak_witness_source i (m-(i+2)) hi m he
  have hgoal := weak_witness_goal i m hm
  have hsuf : ((List.range (13*m) ++ [13*m]).map f).getLast? = some 7 := by
    simp [f,List.map_append,List.getLast?_append,weakLabel]
  have htotal : weakRawTotal (ks.map (relabelCut f)) = 0 :=
    (witness_weak_fee_agrees i m hi hm ks).symm.trans hz
  have hvalid := weakRaw_zero_valid _ htotal
  have htr := tr.map f
  change SizedTrace _ _ (ks.map (relabelCut f)) ops at htr
  obtain ⟨t,ct,ht⟩ := audit_sized_witness_capsules htr hvalid hsuf hstart hgoal
  have out := ct.toErasePlan f keep hw (fun g hg => initial_arenaBounds hstart g hg) _ rfl
  simpa only [List.map_map,Function.comp_def] using out

end Pancake.Weak
