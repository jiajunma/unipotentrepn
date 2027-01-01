import CombUnipotent.LeviExtension.InducedJTwoRead
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Local factorization puts the inverse compact variable in the section. -/
theorem invertedValue_factor (S : Sections D X Y) (k : K) (y : Y.V) (g : G) (p : Q) (c : K) (he : (k : G)⁻¹ * g = (p : G) * (c : G) * (k : G)⁻¹) : invertedValue S k (Y.act g y) = normalizedOperator S p (invertedValue S (k * c⁻¹) y) := by
  rw [invertedValue_apply, S.translate g ((k : G)⁻¹) y, he, mul_assoc,
    S.covariance p ((c : G) * (k : G)⁻¹) y, invertedValue_apply]
  have hc : ((k * c⁻¹ : K) : G)⁻¹ = (c : G) * (k : G)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  rw [hc]
  rfl

end BMSZ.Theory.LeviExtension
