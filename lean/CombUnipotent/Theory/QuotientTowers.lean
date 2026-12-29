import CombUnipotent.Theory.TowerSource
import CombUnipotent.Theory.GoodCoinvariantScoped

/-! # Identifying a tower by its underlying smooth pairs and the quotient construction -/

namespace BMSZ.Theory
open GoodCoinvariant

/-- The actual tensor and Hausdorff quotient at every allowed pair, with
a real chart for every signature used by the parameters. -/
def Tower.FromPairs (T : Tower) : Prop :=
  ∃ (M : Models) (k : M.Stable), M.Registered ∧ T = M.tower k

/-- A quotient tower identifies itself using its own chart data. -/
theorem GoodCoinvariant.Models.Registered.tower {M : Models}
    (r : M.Registered) (k : M.Stable) : (M.tower k).FromPairs :=
  ⟨M,k,r,rfl⟩

end BMSZ.Theory
