import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignSum

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- An odd function under an axis change has zero total. -/
theorem cube_cancel (i : ι) (f : (ι → Bool) → ℂ) (ho : ∀ s, f (cubeChange i s) = -f s) : (∑ s : ι → Bool, f s) = 0 := by
  have h' : (∑ s : ι → Bool, f s) = -(∑ s : ι → Bool, f s) := by
    calc
      (∑ s : ι → Bool, f s) = ∑ s : ι → Bool, f (cubeChange i s) := (cube_sum i f).symm
      _ = ∑ s : ι → Bool, -f s := Finset.sum_congr rfl (fun s _ => ho s)
      _ = -(∑ s : ι → Bool, f s) := Finset.sum_neg_distrib f
  have h2 : (2 : ℂ) * (∑ s : ι → Bool, f s) = 0 := by
    linear_combination h'
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end BMSZ.Counting.Continuation.AV.Packet
