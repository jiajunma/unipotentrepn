import CombUnipotent.LeviExtension.InducedCThreeApply
import CombUnipotent.LeviExtension.InducedCThreeNormalized
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Covariance on the entire compact overlap. -/
theorem invertedCompact_overlap (S : Sections D X Y) (y : Y.V) (q : Q) (k : K) (e : (q : G) = (k : G)) (hδ : D.δ q = 1) (l : K) : invertedCompact S y (l * k) = X.act (S.levi q⁻¹) (invertedCompact S y l) := by
  rw [invertedCompact_apply S y (l * k), invertedCompact_apply S y l]
  rw [show ((l * k : K) : G) = (l : G) * (q : G) by
    rw [Subgroup.coe_mul, ← e]]
  rw [invertedSection_normalized S y (l : G) q]
  simp [hδ]

end BMSZ.Theory.LeviExtension
