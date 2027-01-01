import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- The fibre action respects complex scalars. -/
theorem window_tower (N : Fibre R) :
    letI := windowAction N
    IsScalarTower ℂ R N.V := by
  letI := windowAction N
  constructor
  intro c a x
  change N.d (c • a) x = c • N.d a x
  simp only [map_smul, LinearMap.smul_apply]

end BMSZ.Counting.Continuation.AV.Packet
