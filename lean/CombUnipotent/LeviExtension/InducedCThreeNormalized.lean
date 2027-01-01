import CombUnipotent.LeviExtension.InducedCThreeRaw
import CombUnipotent.LeviExtension.InducedCThreeInverse
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Right covariance has the inverse square root of the parabolic modulus. -/
theorem invertedSection_normalized (S : Sections D X Y) (y : Y.V) (a : G) (q : Q) : invertedSection S y (a * (q : G)) = (Real.sqrt (D.δ q) : ℂ)⁻¹ • X.act (S.levi q⁻¹) (invertedSection S y a) := by
  rw [invertedSection_right S y a q, modulus_inverse_value D q]

end BMSZ.Theory.LeviExtension
