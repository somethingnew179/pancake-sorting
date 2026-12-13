import Std

namespace Pancake

/-- Each live temporary protected edge has needed one unit on creation and needs
one on deletion. The other fees only consume budget. -/
theorem liveTemporary_bound (budget live paid remaining : Nat)
    (created : live ≤ paid) (removed : live ≤ remaining)
    (budgetLaw : paid + remaining ≤ budget) : 2 * live ≤ budget := by omega

/-- At each step with total budget at most four, at most two currently live exterior
anonymous endpoints and at most two fresh names are needed. This is the numerical
part only; constructing the consistent injection into the four ghost names is separate. -/
theorem ghostBudget (liveEdges liveExterior fresh paid remaining : Nat)
    (eachTouch : liveExterior ≤ liveEdges) (atMostTwoNew : fresh ≤ 2)
    (created : liveEdges ≤ paid) (removed : liveEdges ≤ remaining)
    (budgetLaw : paid + remaining ≤ 4) : liveExterior + fresh ≤ 4 := by
  have hh := liveTemporary_bound 4 liveEdges paid remaining created removed budgetLaw
  omega

end Pancake
