import CombUnipotent.Howe.RealModel
import CombUnipotent.Howe.RealDuality

/-! # Howe duality and smooth quotient closure in real coordinates -/

namespace BMSZ.Theory.GoodCoinvariant.Pair.RealModel
open BMSZ.Theory.GoodCoinvariant

/-- A change of coordinates preserves uniqueness on both sides and multiplicity one. -/
theorem duality {Q : GoodCoinvariant.Pair} (h : Q.RealModel) :
  Q.Howe := by
  rcases h with ⟨S, A, P, hc⟩
  rcases hc with ⟨c⟩
  exact c.howe P.howe

/-- The target chart reflects smooth membership of the full quotient. -/
theorem closed {Q : GoodCoinvariant.Pair} (h : Q.RealModel) :
  Q.Closed := by
  obtain ⟨_, _, P, ⟨c⟩⟩ := h
  exact Pair.Coordinates.closed c P.howeClosure

end BMSZ.Theory.GoodCoinvariant.Pair.RealModel
