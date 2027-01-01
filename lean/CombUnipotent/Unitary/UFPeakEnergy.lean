import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Finite sums of squared norms of continuous maps are continuous. -/
theorem continuous_family_energy {X : Type} [TopologicalSpace X] (s : Finset ι) (f : ι → X → V) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : X => ∑ i ∈ s, ‖f i x‖ ^ 2) := by
  apply continuous_finsetSum s
  intro i hi
  exact (hf i hi).norm.pow 2

end BMSZ.Theory.Paper.JAMS
