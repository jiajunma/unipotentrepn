import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignInvolutive

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Changing an axis permutes the sign cube. -/
theorem cube_sum (i : ι) (f : (ι → Bool) → ℂ) : (∑ s : ι → Bool, f (cubeChange i s)) = ∑ s : ι → Bool, f s := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := cubeChange i
      invFun := cubeChange i
      left_inv := cube_involutive i
      right_inv := cube_involutive i }
  exact Equiv.sum_comp e f

end BMSZ.Counting.Continuation.AV.Packet
