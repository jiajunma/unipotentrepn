import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Extracting a coefficient commutes with scalar multiplication. -/
theorem cube_scale (A : Finset ι) (c : ℂ) (f : (ι → Bool) → ℂ) :
    cubeRead A (fun s ↦ c * f s) = c * cubeRead A f := by
  unfold cubeRead
  have h : (∑ s : ι → Bool, cubeWord A s * (c * f s)) =
      c * ∑ s : ι → Bool, cubeWord A s * f s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  rw [h]
  ring

end BMSZ.Counting.Continuation.AV.Packet
