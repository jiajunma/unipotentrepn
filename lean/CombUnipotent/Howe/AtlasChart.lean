import CombUnipotent.Howe.RealChart
import CombUnipotent.Theory.GoodCoinvariantLength
import CombUnipotent.Howe.SmoothSignature

/-! # The real chart of the normalized atlas -/

namespace BMSZ.Howe.SmoothTower
open BMSZ.Theory BMSZ.Orbit
open BMSZ.Analysis (Kind)

/-- The identity chart works even on the auxiliary group off the valid range. -/
theorem atlas_chart (s : Kind) (z : Signs) :
  (GoodCoinvariant.category (BMSZ.Howe.SmoothTower.atlas s z)).RealChart := by
  exact ⟨BMSZ.Howe.SmoothTower.groupAt s z, BMSZ.Howe.SmoothTower.cover s z, MulEquiv.refl _, fun _ ↦ Iff.rfl⟩

end BMSZ.Howe.SmoothTower
