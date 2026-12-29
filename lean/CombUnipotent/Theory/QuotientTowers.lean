import CombUnipotent.Theory.TowerSource
import CombUnipotent.Theory.GoodCoinvariantScoped

/-! # Identifying a tower by its underlying smooth pairs and the quotient construction -/

namespace BMSZ.Theory
open GoodCoinvariant

/-- This comparison for the older conditional theorems specifies the actual atlas,
tensor and Hausdorff quotient. The same smooth categories and pairs must occur in
the scope. There is no separate choice of permitted towers. -/
def Tower.FromPairs (T : Tower) (D : LocalData) : Prop :=
  ∃ (M : Models) (k : M.Stable), M.Registered D ∧ T = M.tower k

end BMSZ.Theory
