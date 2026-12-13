import WeakWitness

namespace Pancake

theorem adjacencySum_map {α β : Type} (f : β → β → Int) (g : α → β) (p : List α) :
    adjacencySum f (p.map g) = adjacencySum (fun a b => f (g a) (g b)) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      simp only [List.map_cons, adjacencySum, List.head?_cons, border] at *
      omega

theorem adjacencySum_mono {α : Type} (f g : α → α → Int) (p : List α)
    (h : ∀ a b, f a b ≤ g a b) : adjacencySum f p ≤ adjacencySum g p := by
  induction p with
  | nil => simp [adjacencySum, border]
  | cons a p ih =>
    cases p with
    | nil => simp [adjacencySum, border]
    | cons b p =>
      have hh := h a b
      simp only [adjacencySum, List.head?_cons, border] at *
      omega

end Pancake

namespace Pancake.Weak

def hitEdge (x y a b : Nat) : Int := if edge a b = edge x y then 1 else 0
def appears (p : List Nat) (x y : Nat) : Prop := 0 < adjacencySum (hitEdge x y) p

theorem edge_eq_iff (a b x y : Nat) :
    edge a b = edge x y ↔ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  by_cases hab : a ≤ b <;> by_cases hxy : x ≤ y
  · simp [edge,Nat.min_eq_left hab,Nat.max_eq_right hab,Nat.min_eq_left hxy,Nat.max_eq_right hxy]
    omega
  · have hh : y ≤ x := by omega
    simp [edge,Nat.min_eq_left hab,Nat.max_eq_right hab,Nat.min_eq_right hh,Nat.max_eq_left hh]
    omega
  · have hh : b ≤ a := by omega
    simp [edge,Nat.min_eq_right hh,Nat.max_eq_left hh,Nat.min_eq_left hxy,Nat.max_eq_right hxy]
    omega
  · have hh : b ≤ a := by omega
    have hh' : y ≤ x := by omega
    simp [edge,Nat.min_eq_right hh,Nat.max_eq_left hh,Nat.min_eq_right hh',Nat.max_eq_left hh']
    omega

private theorem pointwise_hit_map_le (f : Nat → Nat) (x y a b : Nat) :
    hitEdge x y a b ≤ hitEdge (f x) (f y) (f a) (f b) := by
  unfold hitEdge
  by_cases h : edge a b = edge x y
  · have hh : edge (f a) (f b) = edge (f x) (f y) := by
      rw [edge_eq_iff] at h ⊢
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    simp [h,hh]
  · simp [h]; split <;> decide

private theorem weakLabel_inv {i bottom a x : Nat} (h : weakLabel i bottom a = weakLabel i bottom x)
    (hx : weakLabel i bottom x ≤ 5) : a = x := by
  have ha : weakLabel i bottom a ≤ 5 := h ▸ hx -- rewrite direction below
  have haZ := weak_label_local ha
  have hxZ := weak_label_local hx
  have hab : a ≠ bottom := by
    intro he
    simp [weakLabel, he] at ha
  have hxb : x ≠ bottom := by
    intro he
    simp [weakLabel, he] at hx
  change (decide (13*i+8 ≤ a) && decide (a ≤ 13*i+13)) = true at haZ
  change (decide (13*i+8 ≤ x) && decide (x ≤ 13*i+13)) = true at hxZ
  rw [weakLabel, if_neg hab, if_pos (weak_label_local ha),
    weakLabel, if_neg hxb, if_pos (weak_label_local hx)] at h
  have hA := of_decide_eq_true (Bool.and_eq_true_iff.mp haZ).1
  have hX := of_decide_eq_true (Bool.and_eq_true_iff.mp hxZ).1
  omega

private theorem pointwise_hit_map_eq {i bottom x y : Nat}
    (hx : weakLabel i bottom x ≤ 5) (hy : weakLabel i bottom y ≤ 5) (a b : Nat) :
    hitEdge x y a b = hitEdge (weakLabel i bottom x) (weakLabel i bottom y)
      (weakLabel i bottom a) (weakLabel i bottom b) := by
  apply Int.le_antisymm (pointwise_hit_map_le _ _ _ _ _)
  unfold hitEdge
  by_cases h : edge (weakLabel i bottom a) (weakLabel i bottom b) =
    edge (weakLabel i bottom x) (weakLabel i bottom y)
  · have hh : edge a b = edge x y := by
      rw [edge_eq_iff] at h ⊢
      rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact .inl ⟨weakLabel_inv ha hx,weakLabel_inv hb hy⟩
      · exact .inr ⟨weakLabel_inv ha hy,weakLabel_inv hb hx⟩
    simp [hh,h]
  · simp [h]; split <;> decide

private theorem canonHit (x y : Nat) (h : x ≠ 6 ∨ y ≠ 6) (p : List Nat) :
    adjacencySum (hitEdge x y) (canon p) = adjacencySum (hitEdge x y) p := by
  apply canon_adjacency
  dsimp [hitEdge]
  simp only [edge_eq_iff]
  rcases h with h | h <;> simp [eq_comm,h]

theorem appears_map_imp {i bottom x y : Nat} {p : List Nat}
    (h : appears p x y) :
    appears (p.map (weakLabel i bottom)) (weakLabel i bottom x) (weakLabel i bottom y) := by
  unfold appears at h ⊢
  rw [adjacencySum_map]
  exact Int.lt_of_lt_of_le h (adjacencySum_mono _ _ _ (pointwise_hit_map_le _ _ _))

theorem appears_map_iff {i bottom x y : Nat} {p : List Nat}
    (hx : weakLabel i bottom x ≤ 5) (hy : weakLabel i bottom y ≤ 5) :
    appears (p.map (weakLabel i bottom)) (weakLabel i bottom x) (weakLabel i bottom y) ↔
      appears p x y := by
  unfold appears
  rw [adjacencySum_map]
  have h := funext fun a => funext (pointwise_hit_map_eq hx hy a)
  rw [← h]

private theorem token_le7 (i bottom x : Nat) : weakLabel i bottom x ≤ 7 := by
  by_cases h : x = bottom
  · simp [weakLabel,h]
  · by_cases hg : weakZone i x = true
    · have hhi := of_decide_eq_true (Bool.and_eq_true_iff.mp hg).2
      simp only [weakLabel,if_neg h,if_pos hg]
      omega
    · simp [weakLabel,h,hg]

private theorem is_weak_ne6 {x : Nat} (h : w x = true) : x ≠ 6 := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  omega

private theorem finiteClassifier :
    ∀ x y : Fin 8, (w x.val || w y.val) = true →
      ((sourceEdges.contains (edge x.val y.val) = true ↔ appears start.stack x.val y.val) ∧
       (targetEdges.contains (edge x.val y.val) = true ↔ appears goal x.val y.val) ∧
       ((sourceEdges.contains (edge x.val y.val) = true ∨
         targetEdges.contains (edge x.val y.val) = true) → x.val ≤ 5 ∧ y.val ≤ 5)) := by
  unfold appears
  native_decide

theorem sourceClassifier_witness (i m a b : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    (hw : (w (weakLabel i (13*m) a) || w (weakLabel i (13*m) b)) = true) :
    sourceEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)) = true ↔
      appears (witness m ++ [13*m]) a b := by
  let f := weakLabel i (13*m)
  let x : Fin 8 := ⟨f a, by dsimp [f]; have := token_le7 i (13*m) a; omega⟩
  let y : Fin 8 := ⟨f b, by dsimp [f]; have := token_le7 i (13*m) b; omega⟩
  have hf := finiteClassifier x y hw
  change (sourceEdges.contains (edge (f a) (f b)) = true ↔ appears start.stack (f a) (f b)) ∧ _ ∧
    ((sourceEdges.contains (edge (f a) (f b)) = true ∨
      targetEdges.contains (edge (f a) (f b)) = true) → f a ≤ 5 ∧ f b ≤ 5) at hf
  have hn : f a ≠ 6 ∨ f b ≠ 6 := (Bool.or_eq_true_iff.mp hw).imp is_weak_ne6 is_weak_ne6
  have H := weak_witness_source i (m-(i+2)) hi m (by omega)
  change canon ((witness m ++ [13*m]).map f) = start.stack at H
  have he : appears start.stack (f a) (f b) ↔ appears ((witness m ++ [13*m]).map f) (f a) (f b) := by
    unfold appears
    rw [← H, canonHit _ _ hn]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := hf.2.2 (.inl h)
    exact (appears_map_iff h1 h2).mp (he.mp (hf.1.mp h))
  · intro h
    exact hf.1.mpr (he.mpr (appears_map_imp h))

theorem targetClassifier_witness (i m a b : Nat) (hm : i+2 ≤ m)
    (hw : (w (weakLabel i (13*m) a) || w (weakLabel i (13*m) b)) = true) :
    targetEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)) = true ↔
      appears (List.range (13*m) ++ [13*m]) a b := by
  let f := weakLabel i (13*m)
  let x : Fin 8 := ⟨f a, by dsimp [f]; have := token_le7 i (13*m) a; omega⟩
  let y : Fin 8 := ⟨f b, by dsimp [f]; have := token_le7 i (13*m) b; omega⟩
  have hf := finiteClassifier x y hw
  change _ ∧ (targetEdges.contains (edge (f a) (f b)) = true ↔ appears goal (f a) (f b)) ∧
    ((sourceEdges.contains (edge (f a) (f b)) = true ∨
      targetEdges.contains (edge (f a) (f b)) = true) → f a ≤ 5 ∧ f b ≤ 5) at hf
  have hn : f a ≠ 6 ∨ f b ≠ 6 := (Bool.or_eq_true_iff.mp hw).imp is_weak_ne6 is_weak_ne6
  have H := weak_witness_goal i m hm
  change canon ((List.range (13*m) ++ [13*m]).map f) = goal at H
  have he : appears goal (f a) (f b) ↔ appears ((List.range (13*m) ++ [13*m]).map f) (f a) (f b) := by
    unfold appears
    rw [← H, canonHit _ _ hn]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := hf.2.2 (.inr h)
    exact (appears_map_iff h1 h2).mp (he.mp (hf.2.1.mp h))
  · intro h
    exact hf.2.1.mpr (he.mpr (appears_map_imp h))

instance (p : List Nat) (a b : Nat) : Decidable (appears p a b) :=
  inferInstanceAs (Decidable (0 < adjacencySum (hitEdge a b) p))

def witnessInit (m a b : Nat) : Bool := decide (appears (witness m ++ [13*m]) a b)
def witnessTarget (m a b : Nat) : Bool := decide (appears (List.range (13*m) ++ [13*m]) a b)
def witnessWeakIncidence (i m a b : Nat) : Int :=
  incidence (weakLabel i (13*m) a) (weakLabel i (13*m) b)

private theorem bits_agree {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem witness_classifier_eq (i m a b : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    (hw : (w (weakLabel i (13*m) a) || w (weakLabel i (13*m) b)) = true) :
    sourceEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)) = witnessInit m a b ∧
    targetEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)) = witnessTarget m a b := by
  constructor <;> apply bits_agree
  · simpa [witnessInit] using sourceClassifier_witness i m a b hi hm hw
  · simpa [witnessTarget] using targetClassifier_witness i m a b hm hw

private theorem rawDelete_weighted (n : Int) (a b : Bool) :
    n * rawDelete a b = n - (if a then n else 0) + (if b then n else 0) := by
  cases a <;> cases b <;> simp [rawDelete] <;> omega
private theorem rawInsert_weighted (n : Int) (a b : Bool) :
    n * rawInsert a b = n - (if b then n else 0) + (if a then n else 0) :=
  rawDelete_weighted n b a

private theorem globalDelete_project (i m a b : Nat) (hi : 0 < i) (hm : i+2 ≤ m) :
    witnessWeakIncidence i m a b * rawDelete (witnessInit m a b) (witnessTarget m a b) =
      witnessWeakIncidence i m a b * rawDelete
        (sourceEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)))
        (targetEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b))) := by
  by_cases hw : (w (weakLabel i (13*m) a) || w (weakLabel i (13*m) b)) = true
  · rw [(witness_classifier_eq i m a b hi hm hw).1, (witness_classifier_eq i m a b hi hm hw).2]
  · have H (s t : Bool) (hs : ¬(s || t) = true) : s = false ∧ t = false := by cases s <;> cases t <;> simp_all
    obtain ⟨hl,hr⟩ := H _ _ hw
    simp [witnessWeakIncidence,incidence,hl,hr]

private theorem globalInsert_project (i m a b : Nat) (hi : 0 < i) (hm : i+2 ≤ m) :
    witnessWeakIncidence i m a b * rawInsert (witnessInit m a b) (witnessTarget m a b) =
      witnessWeakIncidence i m a b * rawInsert
        (sourceEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b)))
        (targetEdges.contains (edge (weakLabel i (13*m) a) (weakLabel i (13*m) b))) := by
  by_cases hw : (w (weakLabel i (13*m) a) || w (weakLabel i (13*m) b)) = true
  · rw [(witness_classifier_eq i m a b hi hm hw).1, (witness_classifier_eq i m a b hi hm hw).2]
  · have H (s t : Bool) (hs : ¬(s || t) = true) : s = false ∧ t = false := by cases s <;> cases t <;> simp_all
    obtain ⟨hl,hr⟩ := H _ _ hw
    simp [witnessWeakIncidence,incidence,hl,hr]

/-- The actual witness's restricted endpoint fees equal the weak verifier's
relabeled fees, on any list of physical cuts. -/
theorem witness_weak_fee_agrees (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    (ks : List (Cut Nat)) :
    rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks =
      weakRawTotal (ks.map (relabelCut (weakLabel i (13*m)))) := by
  let f := witnessWeakIncidence i m
  let I := witnessInit m
  let T := witnessTarget m
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hd := globalDelete_project i m k.pivot k.below hi hm
    have ha := globalInsert_project i m k.oldHead k.below hi hm
    have hg : rawTotal f I T (k :: ks) =
        rawTotal f I T ks + f k.pivot k.below * rawDelete (I k.pivot k.below) (T k.pivot k.below) +
          f k.oldHead k.below * rawInsert (I k.oldHead k.below) (T k.oldHead k.below) := by
      rw [rawDelete_weighted,rawInsert_weighted]
      unfold rawTotal
      simp only [delWeight,addWeight,List.map_cons,List.sum_cons,weightedMembership]
      omega
    change rawTotal f I T (k :: ks) =
      weakRawStep (relabelCut (weakLabel i (13*m)) k) + weakRawTotal (ks.map (relabelCut (weakLabel i (13*m))))
    rw [hg, ih]
    change f k.pivot k.below * rawDelete (I k.pivot k.below) (T k.pivot k.below) = _ at hd
    change f k.oldHead k.below * rawInsert (I k.oldHead k.below) (T k.oldHead k.below) = _ at ha
    rw [hd, ha]
    unfold weakRawStep relabelCut witnessWeakIncidence
    dsimp only
    omega

/-- The 5+d weak-region quota is now stated using the original witness
adjacency sets and ordinary cuts, not an assumed projected fee. -/
theorem actual_witness_unpaid_weak_exact_count (i m : Nat) (hi : 0 < i) (hm : i+2 ≤ m)
    {ks : List (Cut Nat)}
    (tr : CutTrace (witness m ++ [13*m]) (List.range (13*m) ++ [13*m]) ks)
    (hz : rawTotal (witnessWeakIncidence i m) (witnessInit m) (witnessTarget m) ks = 0) :
    touchingCuts (ks.map (relabelCut (weakLabel i (13*m)))) =
      5 + excursionEntries (ks.map (relabelCut (weakLabel i (13*m)))) := by
  apply witness_unpaid_weak_exact_count i m hi hm tr
  exact (witness_weak_fee_agrees i m hi hm ks).symm.trans hz

end Pancake.Weak
