import CombUnipotent.LeviExtension.InducedCThreeKernel
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Inverse restriction is faithful on the given section space. -/
theorem invertedCompact_injective (S : Sections D X Y) : Function.Injective (invertedCompact S) := by
  intro y₁ y₂ h
  apply sub_eq_zero.mp
  apply invertedCompact_kernel S
  rw [map_sub, h, sub_self]

end BMSZ.Theory.LeviExtension
