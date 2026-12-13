import StrongPhysicalEdit
import FeePartition

namespace Pancake

theorem rawTotal_append (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (a b : List (Cut Nat)) :
    rawTotal f I T (a++b) = rawTotal f I T a + rawTotal f I T b := by
  induction a with
  | nil => simp [rawTotal,delWeight,addWeight]
  | cons k ks ih => rw [List.cons_append,rawTotal_cons,rawTotal_cons,ih,Int.add_assoc]

/-- Every exact lifetime-respecting prefix leaves enough budget to remove
all unfinished temporary edges, because the supplied suffix really does
remove them by the sorted target. -/
theorem physical_prefix_reserve {xs ys zs : List Nat} {pre post : List (Cut Nat)}
    (tr1 : CutTrace xs ys pre) (tr2 : CutTrace ys zs post)
    (f : Nat → Nat → Int) (I T : Nat → Nat → Bool)
    (hf : ∀ a b, f a b = f b a) (hI : ∀ a b, I a b = I b a)
    (hT : ∀ a b, T a b = T b a) (hn : ∀ a b, 0 ≤ f a b)
    (hx : adjacencySum (temporaryWeight f I T) xs = 0)
    (hz : adjacencySum (temporaryWeight f I T) zs = 0)
    (budget : Int) (hb : rawTotal f I T (pre++post) ≤ budget) :
    rawTotal f I T pre + adjacencySum (temporaryWeight f I T) ys ≤ budget ∧
    adjacencySum (temporaryWeight f I T) ys ≤ rawTotal f I T pre := by
  have H := live_temp_pays_twice tr1 tr2 f I T hf hI hT hn hx hz
  rw [rawTotal_append] at hb
  omega

end Pancake

namespace Pancake.StrongPackets

open Strong

def atlasI (c : Config) (a b : Nat) : Bool := (initial c).contains (edge a b)
def atlasT (a b : Nat) : Bool := target.contains (edge a b)
def atlasIncidence (a b : Nat) : Int := incident (edge a b)

theorem atlasI_symm (c : Config) (a b : Nat) : atlasI c a b = atlasI c b a := by
  simp [atlasI,edge,Nat.min_comm,Nat.max_comm]

theorem atlasT_symm (a b : Nat) : atlasT a b = atlasT b a := by
  simp [atlasT,edge,Nat.min_comm,Nat.max_comm]

theorem atlasIncidence_symm (a b : Nat) : atlasIncidence a b = atlasIncidence b a := by
  simp [atlasIncidence,edge,Nat.min_comm,Nat.max_comm]

theorem atlasIncidence_nonneg (a b : Nat) : 0 ≤ atlasIncidence a b :=
  by unfold atlasIncidence; omega

theorem atlas_toll_delete_int (i t : Bool) : (toll i t : Int) = rawDelete i t := by
  cases i <;> cases t <;> decide

theorem endpoint_delete_swap (i t : Bool) : rawDelete t i = rawInsert i t := by
  cases i <;> cases t <;> decide

theorem atlas_toll_add_int (i t : Bool) : (toll t i : Int) = rawInsert i t := by
  cases i <;> cases t <;> decide

theorem incident_edge_unprotected {a b : Nat} (h : protects a b = false) :
    incident (edge a b) = 0 := by
  have H : owned a = false ∧ owned b = false := by simpa [protects] using h
  by_cases hab : a ≤ b
  · simp [incident,edge,Nat.min_eq_left hab,Nat.max_eq_right hab,H.1,H.2]
  · have hba : b ≤ a := by omega
    simp [incident,edge,Nat.min_eq_right hba,Nat.max_eq_left hba,H.1,H.2]

/-- The exact one-step cost of the named strong graph is the endpoint fee,
not just a bound or a parity approximation. -/
theorem atlas_physicalFee_rawStep (c : Config) (k : Cut Nat) :
    (physicalFee c k.oldHead k.pivot k.below : Int) =
      rawStep atlasIncidence (atlasI c) atlasT k := by
  unfold physicalFee rawStep atlasIncidence atlasI atlasT delCost addCost
  cases hd : protects k.pivot k.below <;> cases ha : protects k.oldHead k.below <;>
    simp [protectedOld,hd,ha,incident_edge_unprotected,Int.natCast_add,Int.natCast_mul,
      atlas_toll_delete_int,atlas_toll_add_int,endpoint_delete_swap]

theorem adjacencySum_eq_adjacent_sum (f : Nat → Nat → Int) (xs : List Nat) :
    adjacencySum f xs = ((adjacent xs).map fun (a,b) => f a b).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys => simpa [adjacencySum,border,adjacent] using congrArg (f a b + ·) ih

end Pancake.StrongPackets

namespace Pancake.StrongPackets

open Strong

private theorem sum_nat_perm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap a b l => simp; omega
  | trans h g ih1 ih2 => exact ih1.trans ih2

/-- The budget reserved in the implementation is the exact current
temporary strong incidence in the physical stack. -/
theorem physical_reserve_eq_graph (c : Config) (xs : List Nat) :
    adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs =
      (((physicalGraph xs).filter fun e => !(canonical c).contains e).map incident).sum := by
  have P := (physicalGraph_perm (xs:=xs)).filter (fun e => !(canonical c).contains e)
  rw [sum_nat_perm (P.map incident),physicalEdges_eq_flatMap,adjacencySum_eq_adjacent_sum]
  induction adjacent xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a,b⟩ := hd
    by_cases h : protects a b = true
    · by_cases C : (initial c).contains (edge a b) || target.contains (edge a b)
      · have C' : (canonical c).contains (edge a b) = true := by
          simpa [canonical] using C
        have Z : temporaryWeight atlasIncidence (atlasI c) atlasT a b = 0 := by
          unfold temporaryWeight atlasI atlasT
          rw [if_pos C]
        simp only [List.flatMap_cons,protectedSeam,h,if_true,List.singleton_append,
          List.filter_cons,C',Bool.not_true,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,
          Z,Int.zero_add]
        exact ih
      · have C' : (canonical c).contains (edge a b) = false := by
          simpa [canonical,Bool.eq_false_iff] using C
        have Z : temporaryWeight atlasIncidence (atlasI c) atlasT a b = incident (edge a b) := by
          unfold temporaryWeight atlasI atlasT
          rw [if_neg C]
          rfl
        simp only [List.flatMap_cons,protectedSeam,h,if_true,List.singleton_append,
          List.filter_cons,C',Bool.not_false,List.map_cons,List.sum_cons,Z,Int.natCast_add]
        simpa only [protectedSeam] using congrArg (fun z : Int => (incident (edge a b) : Int) + z) ih
    · have h' : protects a b = false := Bool.eq_false_iff.mpr h
      simpa [protectedSeam,h',temporaryWeight,atlasIncidence,incident_edge_unprotected h'] using ih

/-- Prefix budget test for a fixed alphabet code; no overestimate of the
abstract required reserve is introduced at a physical vertex. -/
theorem physical_atlas_allowed_of_fee
    (c : Config) (s : State) (xs : List Nat) {spent remaining : Int}
    (hgraph : s.edges = physicalGraph xs) (hfee : (s.fee : Int) = spent)
    (hrem : adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs ≤ remaining)
    (hbudget : spent + remaining ≤ c.budget) : allowed c s = true := by
  unfold allowed
  rw [hgraph,decide_eq_true_eq]
  have H := physical_reserve_eq_graph c xs
  apply Int.ofNat_le.mp
  rw [Int.natCast_add,hfee,← H]
  omega

end Pancake.StrongPackets

namespace Pancake.StrongPackets

open Strong

theorem atlas_allowed_and_paid_on_prefix
    {xs ys zs : List Nat} {pre post : List (Cut Nat)}
    (tr1 : CutTrace xs ys pre) (tr2 : CutTrace ys zs post)
    (c : Config) (s : State)
    (hgraph : s.edges = physicalGraph ys)
    (hfee : (s.fee : Int) = rawTotal atlasIncidence (atlasI c) atlasT pre)
    (hx : adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) xs = 0)
    (hz : adjacencySum (temporaryWeight atlasIncidence (atlasI c) atlasT) zs = 0)
    (hbudget : rawTotal atlasIncidence (atlasI c) atlasT (pre++post) ≤ c.budget) :
    allowed c s = true ∧
      ((s.edges.filter fun e => !(canonical c).contains e).map incident).sum ≤ s.fee := by
  obtain ⟨hb,hpaid⟩ := physical_prefix_reserve tr1 tr2 atlasIncidence (atlasI c) atlasT
    atlasIncidence_symm (atlasI_symm c) atlasT_symm atlasIncidence_nonneg hx hz c.budget hbudget
  refine ⟨physical_atlas_allowed_of_fee c s ys hgraph hfee (Int.le_refl _) hb,?_⟩
  apply Int.ofNat_le.mp
  rw [hgraph,← physical_reserve_eq_graph c ys,hfee]
  exact hpaid

end Pancake.StrongPackets
