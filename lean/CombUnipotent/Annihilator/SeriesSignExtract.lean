import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignAdditive
import CombUnipotent.Annihilator.SeriesSignScale
import CombUnipotent.Annihilator.SeriesSignDelta

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Reading a sign polynomial sums exactly the matching weights. -/
theorem cube_extract (A : Finset ι)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ) :
    cubeRead A (fun s ↦ ∑ k ∈ u, w k * cubeWord (F k) s) = ∑ k ∈ u, if A = F k then w k else 0 := by
  rw [cube_additive A u (fun k s ↦ w k * cubeWord (F k) s)]
  apply Finset.sum_congr rfl
  intro k _
  rw [cube_scale A (w k) (cubeWord (F k)), cube_delta A (F k)]
  by_cases h : A = F k <;> simp [h]

end BMSZ.Counting.Continuation.AV.Packet
