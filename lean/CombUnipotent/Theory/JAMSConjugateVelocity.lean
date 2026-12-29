import CombUnipotent.Theory.JAMSGroupVelocities

/-! # Velocities under conjugation in a real matrix algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_conjugate_velocity {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing
    M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) {c : ℝ → G} (hc : Direction c) {x :
    M} (hx : HasDerivAt (T ∘ c) x 0) (g : G) :
    HasDerivAt (fun t ↦ T (g * c t * g⁻¹)) (T g * x * T g⁻¹) 0 := by
  simpa only [Function.comp_def, map_mul] using (hx.const_mul (T g)).mul_const (T g⁻¹)

end BMSZ.Theory.Paper.JAMS.Family
