import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayEigenNil
import CombUnipotent.Annihilator.SeriesRayEigenAppend
import CombUnipotent.Annihilator.SeriesRayAxisSymbol

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Collect the polynomial symbols over an ordered list of axes. -/
theorem ray_list_symbol (ls : List ℂ) (w : List ι) (x : ι → ℝ) :
    rayEigenvalue (w.flatMap (rayAxisTests ls)) x = (w.map (fun i ↦ raySymbol ls (x i))).prod := by
  induction w with
  | nil =>
      simp only [List.flatMap_nil, List.map_nil, List.prod_nil, ray_eigen_nil]
  | cons i w ih =>
      simp only [List.flatMap_cons, ray_eigen_append, ray_axis_symbol, ih, List.map_cons, List.prod_cons]

end BMSZ.Counting.Continuation.AV.Packet
