import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignDiagonal
import CombUnipotent.Annihilator.SeriesSignCount

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- A monomial reads its own coefficient as one. -/
theorem cube_self (A : Finset ι) : cubeRead A (cubeWord A) = 1 := by
  unfold cubeRead
  simp_rw [cube_diagonal]
  have hsum : (∑ _s : ι → Bool, (1 : ℂ)) = (Fintype.card (ι → Bool) : ℂ) := by
    simp
  rw [hsum]
  exact inv_mul_cancel₀ (cube_count ι)

end BMSZ.Counting.Continuation.AV.Packet
