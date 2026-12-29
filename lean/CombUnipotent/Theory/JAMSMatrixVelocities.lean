import CombUnipotent.Theory.JAMSConjugateVelocity

/-! # Tangent vectors and conjugation invariance of the real subspace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_velocity_exists {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ M) (ht : Continuous
    T) (hr : ∀ g, T g - T g⁻¹ ∈ V) {c : ℝ → G} (hc : Direction c) :
    ∃ X : V, HasDerivAt (T ∘ c) X.val 0 := by
  obtain ⟨x, hx⟩ := matrix_velocity_ambient T ht hc
  have hxV : x ∈ V := matrix_velocity_mem T V hr hc hx
  exact ⟨⟨x, hxV⟩, hx⟩

theorem matrix_conjugate_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) (g : G) (X : V) :
    T g * X.val * T g⁻¹ ∈ V := by
  obtain ⟨c, hc, hx⟩ := matrix_velocity_lift T V he X
  exact matrix_velocity_mem T V hr
    (BMSZ.Theory.GoodOscillator.conjugate_direction g hc)
    (matrix_conjugate_velocity T hc hx g)

end BMSZ.Theory.Paper.JAMS.Family
