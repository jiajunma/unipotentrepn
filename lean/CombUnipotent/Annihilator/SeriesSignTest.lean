import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Evaluation commutes with the sign projection. -/
theorem cube_test (A : Finset ι) (T : (ι → Bool) → V →ₗ[ℂ] ℂ) (x : V) :
    cubeTest A T x = cubeRead A (fun s ↦ T s x) := by
  simp only [cubeTest, cubeRead, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
