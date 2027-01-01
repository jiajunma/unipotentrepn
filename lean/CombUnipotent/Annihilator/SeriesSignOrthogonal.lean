import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignDifferent
import CombUnipotent.Annihilator.SeriesSignMismatch

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Distinct sign monomials are orthogonal. -/
theorem cube_orthogonal (A B : Finset ι) (hne : A ≠ B) :
    (∑ s : ι → Bool, cubeWord A s * cubeWord B s) = 0 := by
  rcases cube_different A B hne with ⟨i, ha, hb⟩ | ⟨i, hb, ha⟩
  · exact cube_mismatch A B i ha hb
  · calc
      (∑ s : ι → Bool, cubeWord A s * cubeWord B s) =
          ∑ s : ι → Bool, cubeWord B s * cubeWord A s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact mul_comm _ _
      _ = 0 := cube_mismatch B A i hb ha

end BMSZ.Counting.Continuation.AV.Packet
